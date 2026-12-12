import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Nudged elastic bands and climbing images

The two force laws are specified by virtual work on longitudinal and transverse
displacements. The harmonic energy uses the zero-rest-length, scalar segment
length spring model of Henkelman, Uberuaga and Jonsson (JCP 113, 9901, 2000).
At an interior image the incoming and outgoing lengths are distances to its
neighbors. Their signed changes in the longitudinal spring coordinate are +s
and -s. This is the NEB spacing force, not the Cartesian derivative of a bent
polygon's total spring energy. Tangents are supplied by the path discretization.
-/

namespace ChemPaperLib.ComputationalChemistry.NudgedElasticBand

noncomputable section

open scoped RealInnerProductSpace ContDiff
open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Residual after removing the component along a unit tangent. -/
def normalPart (t v : E) : E := v - ⟪t, v⟫ • t

/-- Sum of the two harmonic energies after a longitudinal displacement. -/
def springEnergy (kL kR l r s : ℝ) : ℝ :=
  (kL * (l + s) ^ 2 + kR * (r - s) ^ 2) / 2

/-- Spring work per unit forward displacement. -/
def springWork (kL kR l r : ℝ) : ℝ := -deriv (springEnergy kL kR l r) 0

theorem harmonic_spring_work (kL kR l r : ℝ) :
    springWork kL kR l r = kR * r - kL * l := by
  have h := (((((hasDerivAt_const 0 l).add (hasDerivAt_id (0 : ℝ))).pow 2).const_mul kL).add
    ((((hasDerivAt_const 0 r).sub (hasDerivAt_id (0 : ℝ))).pow 2).const_mul kR)).div_const 2
  unfold springWork springEnergy
  rw [show deriv (fun s : ℝ => (kL * (l + s) ^ 2 + kR * (r - s) ^ 2) / 2) 0 = _ from h.deriv]
  simp only [Pi.add_apply, Pi.sub_apply, id_eq, add_zero, sub_zero]
  ring

/-- A nudged force does spring work along the tangent and physical work on
every normal displacement. The physical force is the negative energy gradient. -/
def IsBandForce (t f : E) (kL kR l r : ℝ) (F : E) : Prop :=
  ⟪t, F⟫ = springWork kL kR l r ∧
    ∀ w : E, ⟪t, w⟫ = 0 → ⟪F, w⟫ = ⟪f, w⟫

private theorem tangent_normal {t : E} (ht : ‖t‖ = 1) (v : E) :
    ⟪t, normalPart t v⟫ = 0 := by
  simp [normalPart, inner_sub_right, real_inner_smul_right, ht]

private theorem work_iff {t f F : E} (ht : ‖t‖ = 1) (a : ℝ) :
    (⟪t, F⟫ = a ∧ ∀ w : E, ⟪t, w⟫ = 0 → ⟪F, w⟫ = ⟪f, w⟫) ↔
      F = normalPart t f + a • t := by
  constructor
  · rintro ⟨h, hn⟩
    apply ext_inner_right ℝ
    intro w
    have hw := hn (normalPart t w) (tangent_normal ht w)
    simp only [normalPart, inner_sub_right, real_inner_smul_right] at hw
    rw [real_inner_comm t F, real_inner_comm t f, h] at hw
    simp only [normalPart, inner_add_left, inner_sub_left, real_inner_smul_left]
    nlinarith
  · rintro rfl
    constructor
    · simp [inner_add_right, tangent_normal ht, real_inner_smul_right, ht]
    · intro w hw
      simp [normalPart, inner_add_left, inner_sub_left, real_inner_smul_left, hw]

theorem band_force_iff_projection {t f F : E} (ht : ‖t‖ = 1) (kL kR l r : ℝ) :
    IsBandForce t f kL kR l r F ↔
      F = normalPart t f + (kR * r - kL * l) • t := by
  rw [IsBandForce, harmonic_spring_work, work_iff ht]

/-- Changing springs at a fixed geometry preserves its entire normal force. -/
theorem band_force_components {t f F : E} {kL kR l r : ℝ} (ht : ‖t‖ = 1)
    (h : IsBandForce t f kL kR l r F) :
    normalPart t F = normalPart t f ∧ ⟪t, F⟫ = kR * r - kL * l := by
  have ha := h.1.trans (harmonic_spring_work ..)
  refine ⟨?_, ha⟩
  unfold normalPart
  rw [ha, (band_force_iff_projection ht ..).mp h]
  simp [normalPart]

theorem band_equilibrium_iff {t f : E} (ht : ‖t‖ = 1) (kL kR l r : ℝ) :
    IsBandForce t f kL kR l r 0 ↔ normalPart t f = 0 ∧ kL * l = kR * r := by
  constructor
  · intro h
    obtain ⟨hn, ha⟩ := band_force_components ht h
    simp [normalPart] at hn
    simp at ha
    exact ⟨hn.symm, by linarith⟩
  · rintro ⟨hn, ha⟩
    rw [band_force_iff_projection ht, hn, ha, sub_self, zero_smul, add_zero]

/-- Equilibrium at each ordinary image gives constant tension throughout the
chain. At fixed total polygonal length, spacing is inversely proportional to
stiffness. A climbing image can bound two separately balanced chains. -/
theorem equilibrium_segment_spacing {n : ℕ} (x : Fin (n + 2) → E)
    (t f : Fin n → E) (k : Fin (n + 1) → ℝ) (hk : ∀ i, 0 < k i)
    (ht : ∀ i, ‖t i‖ = 1)
    (h : ∀ i : Fin n, IsBandForce (t i) (f i) (k i.castSucc) (k i.succ)
      (dist (x i.castSucc.castSucc) (x i.castSucc.succ))
      (dist (x i.succ.castSucc) (x i.succ.succ)) 0) :
    let d := fun i : Fin (n + 1) => dist (x i.castSucc) (x i.succ)
    (∀ i, normalPart (t i) (f i) = 0) ∧
      ∀ i, d i = (∑ j, d j) / (∑ j, (k j)⁻¹) / k i := by
  intro d
  have hb (i : Fin n) := (band_equilibrium_iff (ht i) ..).mp (h i)
  refine ⟨fun i => (hb i).1, ?_⟩
  let c := k 0 * d 0
  have hc (i : Fin (n + 1)) : k i * d i = c := by
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih => exact (hb j).2.symm.trans ih
  have hd (i) : d i = c * (k i)⁻¹ := by
    rw [← hc i]
    field_simp [(hk i).ne']
  have hs : ∑ j, d j = c * ∑ j, (k j)⁻¹ := by rw [mul_sum]; exact sum_congr rfl fun j _ => hd j
  have hp : 0 < ∑ j, (k j)⁻¹ := sum_pos (fun j _ => inv_pos.mpr (hk j)) univ_nonempty
  intro i
  rw [hs, mul_div_cancel_right₀ _ hp.ne', hd, div_eq_mul_inv]

/-- The physical force does strictly downhill energy work in the normal
motion whenever its normal component is nonzero. -/
theorem normal_energy_derivative {V : E → ℝ} {x t g F : E} {kL kR l r : ℝ}
    [CompleteSpace E] (ht : ‖t‖ = 1) (hg : HasGradientAt V g x)
    (h : IsBandForce t (-g) kL kR l r F) :
    fderiv ℝ V x (normalPart t F) = -‖normalPart t F‖ ^ 2 := by
  let w := normalPart t F
  have hn := h.2 w (tangent_normal ht F)
  have ho := tangent_normal ht F
  have hw : ⟪w, w⟫ = ⟪F, w⟫ := by
    change ⟪F - ⟪t, F⟫ • t, w⟫ = _
    simp [inner_sub_left, real_inner_smul_left, show ⟪t, w⟫ = 0 from ho]
  rw [hg.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply]
  change ⟪g, w⟫ = -‖w‖ ^ 2
  rw [← real_inner_self_eq_norm_sq, hw, hn, inner_neg_left, neg_neg]

/-- At the climbing image, the physical work changes sign along the tangent. -/
def IsClimbingForce (t f F : E) : Prop :=
  ⟪t, F⟫ = -⟪t, f⟫ ∧
    ∀ w : E, ⟪t, w⟫ = 0 → ⟪F, w⟫ = ⟪f, w⟫

theorem climbing_force_iff_reflection {t f F : E} (ht : ‖t‖ = 1) :
    IsClimbingForce t f F ↔ F = f - (2 * ⟪t, f⟫) • t := by
  rw [IsClimbingForce, work_iff ht]
  simp only [normalPart, two_mul, add_smul, neg_smul]
  abel_nf

private theorem climbing_zero_iff {t f : E} (ht : ‖t‖ = 1) :
    IsClimbingForce t f 0 ↔ f = 0 := by
  constructor
  · intro h
    have ha : ⟪t, f⟫ = 0 := by simpa using h.1.symm
    simpa [ha] using ((climbing_force_iff_reflection ht).mp h).symm
  · rintro rfl
    simp [IsClimbingForce]

theorem climbing_equilibrium_iff_stationary [CompleteSpace E] {t x : E} {V : E → ℝ}
    (ht : ‖t‖ = 1) (hV : DifferentiableAt ℝ V x) :
    IsClimbingForce t (-gradient V x) 0 ↔ fderiv ℝ V x = 0 := by
  rw [climbing_zero_iff ht, neg_eq_zero, hV.hasGradientAt.hasFDerivAt.fderiv]
  exact ((InnerProductSpace.toDual ℝ E).map_eq_zero_iff).symm

/-- The actual second Frechet derivative, in two displacement directions. -/
abbrev hessian (V : E → ℝ) (x : E) := fderiv ℝ (fderiv ℝ V) x

/-- Nondegenerate critical point of index one: a negative direction exists
and every negative definite subspace has dimension at most one. -/
def FirstOrderSaddle (V : E → ℝ) (x : E) : Prop :=
  fderiv ℝ V x = 0 ∧ Function.Injective (hessian V x) ∧
    (∃ v, hessian V x v v < 0) ∧
    ∀ S : Submodule ℝ E, (∀ v ∈ S, v ≠ 0 → hessian V x v v < 0) →
      Module.finrank ℝ S ≤ 1

/-- Mixed curvature between the tangent and the normal space may be nonzero. -/
theorem climbing_image_first_order_saddle [CompleteSpace E] [FiniteDimensional ℝ E]
    {t x : E} {V : E → ℝ} (ht : ‖t‖ = 1) (hV : ContDiffAt ℝ 2 V x)
    (h : IsClimbingForce t (-gradient V x) 0)
    (hneg : hessian V x t t < 0)
    (hpos : ∀ w : E, ⟪t, w⟫ = 0 → w ≠ 0 → 0 < hessian V x w w) :
    FirstOrderSaddle V x := by
  have hsym := hV.isSymmSndFDerivAt (by simp)
  refine ⟨(climbing_equilibrium_iff_stationary ht (hV.differentiableAt (by decide))).mp h,
    ?_, ⟨t, hneg⟩, ?_⟩
  · apply (injective_iff_map_eq_zero (hessian V x)).2
    intro v hv
    let a := ⟪t, v⟫
    have hvv (w : E) : hessian V x v w = 0 := by rw [hv]; rfl
    have htv : hessian V x t v = 0 := (hsym t v).trans (hvv t)
    have hw : hessian V x (normalPart t v) (normalPart t v) = a ^ 2 * hessian V x t t := by
      simp [normalPart, map_sub, map_smul, hv, htv, a, pow_two, mul_assoc]
    have hzero : normalPart t v = 0 := by
      by_contra hn
      have hp := hpos _ (tangent_normal ht v) hn
      rw [hw] at hp
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hneg.le)) hp
    have ha : a = 0 := by
      rw [hzero] at hw
      simp only [map_zero] at hw
      rcases mul_eq_zero.mp hw.symm with hz | hz
      · exact sq_eq_zero_iff.mp hz
      · exact (hneg.ne hz).elim
    simpa [normalPart, show ⟪t, v⟫ = 0 from ha] using hzero
  · intro S hS
    let L := (innerSL ℝ t).toLinearMap.comp S.subtype
    have hi : Function.Injective L := by
      apply (injective_iff_map_eq_zero L).2
      intro v hv
      apply Subtype.ext
      by_contra hn
      exact (hS v v.property hn).not_gt (hpos v hv hn)
    simpa using LinearMap.finrank_le_finrank_of_injective hi

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- The largest sampled energy rise is attained at the highest image. -/
theorem sampled_activation_barrier {n : ℕ} (V : E → ℝ) (x : Fin (n + 1) → E)
    (c : Fin (n + 1)) (hc : ∀ i, V (x i) ≤ V (x c)) :
    univ.sup' univ_nonempty (fun i => V (x i) - V (x 0)) = V (x c) - V (x 0) := by
  exact le_antisymm (sup'_le _ _ fun i _ => sub_le_sub_right (hc i) _)
    (le_sup' (fun i => V (x i) - V (x 0)) (mem_univ c))

/-- The largest energy rise along a continuous path starting at a. -/
def pathBarrier (V : E → ℝ) {a b : E} (p : Path a b) : ℝ :=
  sSup (Set.range fun u => V (p u) - V a)

omit [InnerProductSpace ℝ E] in
/-- A dividing surface separates the endpoints. If its energy is bounded
below by the saddle energy, and one connecting path stays below that height,
the minimax activation barrier is exactly the saddle's energy rise. -/
theorem minimax_activation_barrier {a b saddle : E} (V q : E → ℝ)
    (hV : Continuous V) (hq : Continuous q) (ha : q a ≤ 0) (hb : 0 ≤ q b)
    (hcut : ∀ z, q z = 0 → V saddle ≤ V z)
    (p : Path a b) (hp : ∀ u, V (p u) ≤ V saddle) :
    sInf (Set.range fun γ : Path a b => pathBarrier V γ) = V saddle - V a := by
  have lower (γ : Path a b) : V saddle - V a ≤ pathBarrier V γ := by
    obtain ⟨u, hu⟩ := intermediate_value_univ 0 1 (hq.comp γ.continuous)
      (show (0 : ℝ) ∈ Set.Icc (q (γ 0)) (q (γ 1)) by simpa using And.intro ha hb)
    have hcont : Continuous (fun v => V (γ v) - V a) :=
      (hV.comp γ.continuous).sub continuous_const
    exact (sub_le_sub_right (hcut _ hu) _).trans
      (le_csSup (isCompact_range hcont).bddAbove ⟨u, rfl⟩)
  apply IsLeast.csInf_eq
  refine ⟨⟨p, le_antisymm ?_ (lower p)⟩, ?_⟩
  · exact csSup_le (Set.range_nonempty _) fun _ ⟨u, hu⟩ => hu ▸ sub_le_sub_right (hp u) _
  · rintro _ ⟨γ, rfl⟩
    exact lower γ

/-- A smooth double well with a flat barrier at the origin. -/
def flatDoubleWell (x : ℝ) : ℝ := (1 - x ^ 4) ^ 2

private theorem flat_deriv (x : ℝ) :
    HasDerivAt flatDoubleWell (-8 * x ^ 3 * (1 - x ^ 4)) x := by
  convert (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).pow 4)).pow 2) using 1 <;>
    first | rfl | (simp; ring)

private theorem flat_second_derivative : HasDerivAt (deriv flatDoubleWell) 0 0 := by
  rw [deriv_eq flat_deriv]
  have h := ((((hasDerivAt_id (0 : ℝ)).pow 3).const_mul (-8 : ℝ)).mul
    ((hasDerivAt_const 0 (1 : ℝ)).sub ((hasDerivAt_id 0).pow 4)))
  change HasDerivAt (fun z : ℝ => -8 * z ^ 3 * (1 - z ^ 4)) _ 0 at h
  simpa only [Pi.sub_apply, Pi.pow_apply, id_eq, Nat.reduceSub, Nat.cast_ofNat,
    zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul,
    add_zero] using h

/-- Both endpoints are global minima. The unique highest point between them
has zero climbing force and vanishing Hessian despite smoothness. -/
theorem smooth_single_barrier_degenerate :
    ContDiff ℝ ∞ flatDoubleWell ∧
    (∀ z, flatDoubleWell (-1) ≤ flatDoubleWell z ∧ flatDoubleWell 1 ≤ flatDoubleWell z) ∧
    (∀ z ∈ Set.Icc (-1 : ℝ) 1, z ≠ 0 → flatDoubleWell z < flatDoubleWell 0) ∧
    (∀ z ∈ Set.Ioo (-1 : ℝ) 1, deriv flatDoubleWell z = 0 ↔ z = 0) ∧
    IsClimbingForce (1 : ℝ) (-gradient flatDoubleWell 0) 0 ∧
    deriv (deriv flatDoubleWell) 0 = 0 ∧ ¬ FirstOrderSaddle flatDoubleWell 0 := by
  have hd := flat_deriv 0
  have hzero : fderiv ℝ flatDoubleWell 0 = 0 := by
    rw [hd.hasFDerivAt.fderiv]
    norm_num
  refine ⟨by unfold flatDoubleWell; fun_prop, ?_, ?_, ?_,
    (climbing_equilibrium_iff_stationary (by norm_num) hd.differentiableAt).mpr hzero,
    flat_second_derivative.deriv, ?_⟩
  · intro z
    norm_num [flatDoubleWell]
    positivity
  · rintro z ⟨hl, hr⟩ hz
    have hsq : z ^ 2 ≤ 1 := by nlinarith [mul_nonneg (by linarith : 0 ≤ z + 1) (by linarith : 0 ≤ 1 - z)]
    have hfour : z ^ 4 ≤ 1 := by nlinarith [sq_nonneg z, mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hsq)]
    have hstrict : 0 < z ^ 4 := Even.pow_pos (by decide : Even 4) hz
    unfold flatDoubleWell
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - z ^ 4) (by linarith : 0 ≤ z ^ 4)]
  · rintro z ⟨hl, hr⟩
    have hsq : z ^ 2 < 1 := by
      nlinarith [mul_pos (by linarith : 0 < z + 1) (by linarith : 0 < 1 - z)]
    have hfour : z ^ 4 < 1 := by
      nlinarith [pow_lt_one₀ (sq_nonneg z) hsq (by decide : 2 ≠ 0)]
    rw [(flat_deriv z).deriv]
    simp [mul_eq_zero, (sub_pos.mpr hfour).ne']
  · intro hs
    obtain ⟨v, hv⟩ := hs.2.2.1
    have hmap (z : ℝ) : fderiv ℝ flatDoubleWell z =
        (deriv flatDoubleWell z) • ContinuousLinearMap.id ℝ ℝ := by
      apply ContinuousLinearMap.ext
      intro w
      simp [mul_comm]
    have hH := flat_second_derivative.smul_const (ContinuousLinearMap.id ℝ ℝ)
    unfold hessian at hv
    rw [show fderiv ℝ flatDoubleWell = _ from funext hmap] at hv
    rw [hH.hasFDerivAt.fderiv] at hv
    simp at hv

/-- If geometry, forces and lengths converge and the residual tends to zero,
the limit satisfies the discrete path and spacing conditions. -/
theorem band_limit_equilibrium {t f F : ℕ → E} {l r : ℕ → ℝ} {T G : E} {L R kL kR : ℝ}
    (ht : ∀ j, ‖t j‖ = 1) (h : ∀ j, IsBandForce (t j) (f j) kL kR (l j) (r j) (F j))
    (htl : Filter.Tendsto t Filter.atTop (nhds T))
    (hfl : Filter.Tendsto f Filter.atTop (nhds G))
    (hll : Filter.Tendsto l Filter.atTop (nhds L))
    (hrl : Filter.Tendsto r Filter.atTop (nhds R))
    (hres : Filter.Tendsto F Filter.atTop (nhds 0)) :
    normalPart T G = 0 ∧ kL * L = kR * R := by
  have hunit : ‖T‖ = 1 := tendsto_nhds_unique htl.norm
    (by simpa only [ht] using (tendsto_const_nhds (x := (1 : ℝ)) (f := Filter.atTop (α := ℕ))))
  apply (band_equilibrium_iff hunit ..).mp
  apply (band_force_iff_projection hunit ..).mpr
  have hn := hfl.sub ((htl.inner (𝕜 := ℝ) hfl).smul htl)
  have hs := ((tendsto_const_nhds (x := kR)).mul hrl).sub
    ((tendsto_const_nhds (x := kL)).mul hll)
  apply tendsto_nhds_unique hres
  have he : F = fun j => normalPart (t j) (f j) + (kR * r j - kL * l j) • t j :=
    funext fun j => (band_force_iff_projection (ht j) ..).mp (h j)
  rw [he]
  exact hn.add (hs.smul htl)

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def point (x y : ℝ) : Plane := !₂[x, y]

def horizontal : Plane := EuclideanSpace.single 0 1

/-- Double well with a curved transverse valley. -/
def curvedWell (z : Plane) : ℝ :=
  (1 - (z 0) ^ 2) ^ 2 + (z 1 - z 0 * (1 - (z 0) ^ 2)) ^ 2

private theorem curved_normal_work (z w : Plane) (hw : w 0 = 0) :
    ⟪gradient curvedWell z, w⟫ = 2 * (z 1 - z 0 * (1 - (z 0) ^ 2)) * w 1 := by
  have hx := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := z)
  have hy := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := z)
  have hq := (hasFDerivAt_const (1 : ℝ) z).sub (hx.pow 2)
  have h := (hq.pow 2).add ((hy.sub (hx.mul hq)).pow 2)
  change HasFDerivAt curvedWell _ z at h
  rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient, h.fderiv]
  simp [EuclideanSpace.proj, PiLp.proj_apply, hw]

private theorem horizontal_work (w : Plane) : ⟪horizontal, w⟫ = w 0 := by
  simp [horizontal, EuclideanSpace.inner_single_left]

private theorem valley_equilibrium (x kL kR l r : ℝ) (hk : kL * l = kR * r) :
    IsBandForce horizontal (-gradient curvedWell (point x (x * (1 - x ^ 2)))) kL kR l r 0 := by
  refine ⟨by simp [harmonic_spring_work, hk], ?_⟩
  intro w hw
  rw [horizontal_work] at hw
  rw [inner_zero_left, inner_neg_left, curved_normal_work _ w hw]
  change 0 = -(2 * (x * (1 - x ^ 2) - x * (1 - x ^ 2)) * w 1)
  ring

private theorem plane_distance (x y a b : ℝ) :
    dist (point x y) (point a b) ^ 2 = (x - a) ^ 2 + (y - b) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  change dist x a ^ 2 + dist y b ^ 2 = _
  simp [Real.dist_eq]

private theorem center_lengths :
    dist (point (-1) 0) (point 0 0) = 1 ∧ dist (point 0 0) (point 1 0) = 1 := by
  constructor <;> nlinarith [plane_distance (-1) 0 0 0, plane_distance 0 0 1 0,
    dist_nonneg (x := point (-1) 0) (y := point 0 0),
    dist_nonneg (x := point 0 0) (y := point 1 0)]

/-- The centered secant is horizontal. The three-image band is at rest, yet
its straight interpolant has nonzero normal work halfway along its right edge. -/
theorem discrete_equilibrium_misses_continuous_path :
    point 1 0 - point (-1) 0 = (2 : ℝ) • horizontal ∧
    IsBandForce horizontal (-gradient curvedWell (point 0 0)) 1 1
      (dist (point (-1) 0) (point 0 0)) (dist (point 0 0) (point 1 0)) 0 ∧
    ⟪horizontal, point 0 1⟫ = 0 ∧
    ⟪-gradient curvedWell (point (1 / 2) 0), point 0 1⟫ = 3 / 4 := by
  refine ⟨?_, ?_, horizontal_work _, ?_⟩
  · ext i
    fin_cases i <;> norm_num [point, horizontal, PiLp.single_apply, EuclideanSpace.single]
  · rw [center_lengths.1, center_lengths.2]
    simpa using valley_equilibrium 0 1 1 1 1 rfl
  · rw [inner_neg_left, curved_normal_work _ _ (by rfl)]
    norm_num [point]

/-- With the same endpoints, potential and centered secant, unequal positive
spring constants support a bent equilibrium polygon. The old straight band
ceases to be at rest. Thus fixed-geometry normal-force invariance gives no
unconditional invariance theorem for a finite interpolated polygon. -/
theorem unequal_springs_change_discrete_polygon :
    let a := point (-1) 0
    let b := point 1 0
    let q := point (1 / 2) (3 / 8)
    let l := dist a q
    let r := dist q b
    0 < r ∧ r < l ∧ q 1 ≠ 0 ∧
      IsBandForce horizontal (-gradient curvedWell q) r l l r 0 ∧
      ¬ IsBandForce horizontal (-gradient curvedWell (point 0 0)) r l
        (dist a (point 0 0)) (dist (point 0 0) b) 0 := by
  intro a b q l r
  have hls : l ^ 2 = 153 / 64 := by
    dsimp only [l, a, q]
    rw [plane_distance]
    norm_num
  have hrs : r ^ 2 = 25 / 64 := by
    dsimp only [r, b, q]
    rw [plane_distance]
    norm_num
  have hr : 0 < r := by nlinarith [show 0 ≤ r from dist_nonneg]
  have hrl : r < l := by nlinarith [show 0 ≤ l from dist_nonneg, sq_nonneg (l - r)]
  refine ⟨hr, hrl, by norm_num [q, point], ?_, ?_⟩
  · have hy : (3 / 8 : ℝ) = 1 / 2 * (1 - (1 / 2) ^ 2) := by norm_num
    dsimp only [q]
    rw [hy]
    exact valley_equilibrium _ _ _ _ _ (mul_comm ..)
  · intro h
    have he := h.1
    change ⟪horizontal, (0 : Plane)⟫ = springWork r l
      (dist (point (-1) 0) (point 0 0)) (dist (point 0 0) (point 1 0)) at he
    rw [inner_zero_right, harmonic_spring_work, center_lengths.1, center_lengths.2] at he
    linarith

/-- A local physical model supplies a unit tangent and two positive edge
stiffnesses. Physical force is obtained by differentiating the potential. -/
structure ModelAssumptions (V : E → ℝ) (x t : E) (kL kR : ℝ) : Prop where
  differentiable : DifferentiableAt ℝ V x
  unitTangent : ‖t‖ = 1
  positiveLeft : 0 < kL
  positiveRight : 0 < kR

private theorem model_witness : ModelAssumptions (fun x : ℝ => x ^ 2) 0 1 1 2 :=
  ⟨by fun_prop, by norm_num, by norm_num, by norm_num⟩

theorem modelAssumptions_bridge [CompleteSpace E] {V : E → ℝ} {t x : E} {kL kR : ℝ}
    (m : ModelAssumptions V x t kL kR) (prev next : E) :
    (IsBandForce t (-gradient V x) kL kR (dist prev x) (dist x next) 0 ↔
      normalPart t (-gradient V x) = 0 ∧ dist x next = kL / kR * dist prev x) ∧
    0 < kL / kR ∧ (IsClimbingForce t (-gradient V x) 0 ↔ fderiv ℝ V x = 0) := by
  refine ⟨?_, div_pos m.positiveLeft m.positiveRight,
    climbing_equilibrium_iff_stationary m.unitTangent m.differentiable⟩
  rw [band_equilibrium_iff m.unitTangent]
  apply and_congr_right
  intro _
  field_simp [m.positiveRight.ne']
  constructor <;> intro h <;> linarith

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions (fun x : ℝ => x ^ 2) 0 1 1 2) :=
  ⟨model_witness⟩

end ChemPaperLib.ComputationalChemistry.NudgedElasticBand
