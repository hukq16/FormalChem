import ChemPaperLib.PolymerAndSoftMatter.FreelyJointedChain
import Mathlib.Data.Nat.Dist
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Persistence length of a worm-like chain

## ModelAssumptions

The discrete chain has unit tangents, a fixed bond angle, and a symmetric
choice of transverse direction. Each pair of opposite azimuths has mean
outgoing tangent equal to the axial projection of the incoming tangent.
The state can include a complete moving frame. Only this first moment enters
the correlation, so a finite symmetric azimuth quadrature suffices.

The continuum chain has homogeneous positive persistence length, with no
excluded volume, external field or torsional coupling. Its squared endpoint
displacement is averaged by integrating the two-tangent correlation over
the contour square.

Reference: O. Kratky and G. Porod, *Röntgenuntersuchung gelöster
Fadenmoleküle*, Recl. Trav. Chim. Pays-Bas **68** (1949), 1106–1122.
-/

namespace ChemPaperLib.PolymerAndSoftMatter.PersistenceLength

open Filter Set MeasureTheory
open scoped Topology
open FreelyJointedChain (projection squaredLength)

noncomputable section

/-- A finite symmetric quadrature of the freely rotating one-bond transition.
The Boolean selects one of the two opposite azimuths in a pair. -/
structure ModelAssumptions (State Azimuth : Type*) (α : ℝ) where
  cosine_mem : α ∈ Ioo 0 1
  tangent : State → Fin 3 → ℝ
  turn : State → Azimuth → Bool → State
  unit : ∀ q, squaredLength (tangent q) = 1
  fixed_angle : ∀ q a ε, projection (tangent q) (tangent (turn q a ε)) = α
  opposite : ∀ q a k, tangent (turn q a true) k + tangent (turn q a false) k =
    2 * α * tangent q k

variable {S A : Type*} {α : ℝ}

/-- A concrete realization at every admissible bond angle. In this planar
example there is a single azimuth pair and turns are independent fair signs. -/
def planarChain (hα : α ∈ Ioo 0 1) : ModelAssumptions ℝ Unit α where
  cosine_mem := hα
  tangent q := ![Real.cos q, Real.sin q, 0]
  turn q _ ε := if ε then q + Real.arccos α else q - Real.arccos α
  unit q := by
    simp [squaredLength, Fin.sum_univ_succ, add_comm]
  fixed_angle q _ ε := by
    have hcos := Real.cos_arccos (by linarith [hα.1] : -1 ≤ α) hα.2.le
    cases ε <;> simp [projection, Fin.sum_univ_succ, Real.cos_add, Real.cos_sub,
      Real.sin_add, Real.sin_sub, hcos] <;> nlinarith [Real.sin_sq_add_cos_sq q,
        congrArg (α * ·) (Real.sin_sq_add_cos_sq q)]
  opposite q _ k := by
    have hcos := Real.cos_arccos (by linarith [hα.1] : -1 ≤ α) hα.2.le
    fin_cases k <;> simp [Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub, hcos] <;> ring

/-- Conditional expectation of the projection after a given number of bonds. -/
def expectedProjection [Fintype A] (M : ModelAssumptions S A α) (v : Fin 3 → ℝ) :
    ℕ → S → ℝ
  | 0, q => projection v (M.tangent q)
  | n + 1, q => (∑ a : A, (expectedProjection M v n (M.turn q a true) +
      expectedProjection M v n (M.turn q a false)) / 2) / Fintype.card A

private theorem propagate [Fintype A] [Nonempty A] (M : ModelAssumptions S A α)
    (v : Fin 3 → ℝ) (n : ℕ) (q : S) :
    expectedProjection M v n q = α ^ n * projection v (M.tangent q) := by
  induction n generalizing q with
  | zero => simp [expectedProjection]
  | succ n ih =>
    have pair (a : A) : projection v (M.tangent (M.turn q a true)) +
        projection v (M.tangent (M.turn q a false)) = 2 * α * projection v (M.tangent q) := by
      unfold projection
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [← mul_add, M.opposite]
      ring
    simp only [expectedProjection, ih, ← mul_add, pair]
    simp [pow_succ, Fintype.card_ne_zero, mul_assoc]
    ring

/-- Condition on the entire state at the earlier of the two bonds. The answer
is independent of this state, hence also of its initial distribution. -/
theorem discrete_tangent_correlation [Fintype A] [Nonempty A] (M : ModelAssumptions S A α)
    (i j : ℕ) (q : S) :
    expectedProjection M (M.tangent q) (Nat.dist i j) q = α ^ Nat.dist i j := by
  rw [propagate]
  have h := M.unit q
  simpa [projection, squaredLength, ← sq] using congrArg (α ^ Nat.dist i j * ·) h

/-- On a uniform subdivision of the full contour the endpoint separation is
exactly L. This identity already holds before taking the continuum limit. -/
theorem uniform_mesh_correlation [Fintype A] [Nonempty A] {L p : ℝ} {n : ℕ} (hn : 0 < n)
    (M : ModelAssumptions S A (Real.exp (-(L / n) / p))) (q : S) :
    expectedProjection M (M.tangent q) n q = Real.exp (-L / p) := by
  have h := discrete_tangent_correlation M 0 n q
  rw [Nat.dist_zero_left, ← Real.exp_nat_mul] at h
  rw [h]
  congr 1
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- With exponential mesh calibration, round any contour separation down to
a whole number of bonds. The omitted contour length is less than one mesh. -/
theorem discrete_continuum_limit {s p : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun b : ℝ => Real.exp (-b / p) ^ ⌊s / b⌋₊) (𝓝[>] 0)
      (𝓝 (Real.exp (-s / p))) := by
  have hb : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hmesh : Tendsto (fun b : ℝ => (⌊s / b⌋₊ : ℝ) * b) (𝓝[>] 0) (𝓝 s) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun b : ℝ => s - b)
      (h := fun _ => s) (by simpa using tendsto_const_nhds.sub hb) tendsto_const_nhds
    · filter_upwards [self_mem_nhdsWithin] with b hb'
      have h := (div_lt_iff₀ (show 0 < b from hb')).mp (Nat.lt_floor_add_one (s / b))
      linarith
    · filter_upwards [self_mem_nhdsWithin] with b hb'
      exact (le_div_iff₀ (show 0 < b from hb')).mp (Nat.floor_le (div_nonneg hs hb'.le))
  convert (hmesh.neg.div_const p).rexp using 1
  funext b
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- Apply the mesh limit to conditional tangent products of actual discrete
chains. States and azimuth sets can vary with the mesh index. -/
theorem chain_continuum_limit {ι : Type*} {l : Filter ι} {b : ι → ℝ} {s p : ℝ}
    (hs : 0 ≤ s) (hb : Tendsto b l (𝓝[>] 0))
    {State Azimuth : ι → Type*} [∀ i, Fintype (Azimuth i)] [∀ i, Nonempty (Azimuth i)]
    (M : ∀ i, ModelAssumptions (State i) (Azimuth i) (Real.exp (-(b i) / p)))
    (q : ∀ i, State i) :
    Tendsto (fun i => expectedProjection (M i) ((M i).tangent (q i)) ⌊s / b i⌋₊ (q i)) l
      (𝓝 (Real.exp (-s / p))) := by
  apply ((discrete_continuum_limit hs).comp hb).congr
  intro i
  simpa [Nat.dist_zero_left] using (discrete_tangent_correlation (M i) 0 ⌊s / b i⌋₊ (q i)).symm

/-- First-order calibration gives the same continuum limit on a uniform mesh. -/
theorem linear_calibration_limit (L p : ℝ) :
    Tendsto (fun n : ℕ => (1 - (L / n) / p) ^ n) atTop (𝓝 (Real.exp (-L / p))) := by
  apply (Real.tendsto_one_add_div_pow_exp (-L / p)).congr
  intro n
  congr 1
  ring

/-- The semigroup law propagates the right derivative at zero. The integrating
factor then has zero right derivative everywhere on the half-line. -/
theorem semigroup_characterization {C : ℝ → ℝ} {p : ℝ}
    (hc : ContinuousOn C (Ici 0)) (h0 : C 0 = 1)
    (hadd : ∀ x ≥ 0, ∀ t ≥ 0, C (x + t) = C x * C t)
    (hd : HasDerivWithinAt C (-1 / p) (Ici 0) 0) {s : ℝ} (hs : 0 ≤ s) :
    C s = Real.exp (-s / p) := by
  have shift (x : ℝ) (hx : 0 ≤ x) : HasDerivWithinAt C (C x * (-1 / p)) (Ici x) x := by
    have he : HasDerivWithinAt C (-1 / p) (Ici 0) (x - x) := sub_self x ▸ hd
    have hd' := he.comp (h := fun y : ℝ => y - x) x (((hasDerivAt_id' x).sub_const x).hasDerivWithinAt (s := Ici x))
      (show MapsTo (fun y : ℝ => y - x) (Ici x) (Ici 0) from fun y hy => (show 0 ≤ y - x from sub_nonneg.mpr hy))
    apply ((hd'.const_mul (C x)).congr_deriv (by ring)).congr_of_mem _ (Set.mem_Ici.mpr le_rfl)
    intro y hy
    simpa using hadd x hx (y - x) (sub_nonneg.mpr hy)
  let F := fun x : ℝ => C x * Real.exp (x / p)
  have cont : ContinuousOn F (Icc 0 s) :=
    (hc.mono Icc_subset_Ici_self).mul (by fun_prop)
  have zero (x : ℝ) (hx : x ∈ Ico 0 s) : HasDerivWithinAt F 0 (Ici x) x := by
    have h := (shift x hx.1).mul (((hasDerivAt_id' x).div_const p).exp.hasDerivWithinAt)
    exact h.congr_deriv (by ring)
  have h := constant_of_has_deriv_right_zero cont zero s ⟨hs, le_rfl⟩
  simp [F, h0] at h
  rw [neg_div, Real.exp_neg, ← one_div, eq_div_iff (Real.exp_pos _).ne']
  exact h

/-- Mean square endpoint displacement of the continuum chain. -/
def meanSquare (L p : ℝ) : ℝ :=
  ∫ s in 0..L, ∫ t in 0..L, Real.exp (-|s - t| / p)

/-- Starting with the random endpoint itself, expand its squared length,
then exchange the path average with the two contour integrals by Fubini.
Only the tangent correlation on the physical contour is prescribed. -/
theorem endpoint_meanSquare_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {L p : ℝ} (hL : 0 ≤ L) (u : Ω → ℝ → Fin 3 → ℝ)
    (hu : ∀ᵐ ω ∂μ, ∀ k, IntervalIntegrable (fun s => u ω s k) volume 0 L)
    (hpair : Integrable (fun z : Ω × ℝ × ℝ => projection (u z.1 z.2.1) (u z.1 z.2.2))
      (μ.prod ((volume.restrict (Ioc 0 L)).prod (volume.restrict (Ioc 0 L)))))
    (hcorr : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
      (∫ ω, projection (u ω s) (u ω t) ∂μ) = Real.exp (-|s - t| / p)) :
    (∫ ω, squaredLength (fun k => ∫ s in 0..L, u ω s k) ∂μ) = meanSquare L p := by
  let ν := volume.restrict (Ioc 0 L)
  let K := fun (ω : Ω) (z : ℝ × ℝ) => projection (u ω z.1) (u ω z.2)
  have hK : Integrable (Function.uncurry K) (μ.prod (ν.prod ν)) := hpair
  calc
    _ = ∫ ω, ∫ z, K ω z ∂ν.prod ν ∂μ := by
      apply integral_congr_ae
      filter_upwards [hu] with ω hω
      have hi (k : Fin 3) : Integrable (fun s => u ω s k) ν := (hω k).1
      unfold K projection squaredLength
      rw [integral_finsetSum _ (fun k _ => (hi k).mul_prod (hi k))]
      apply Finset.sum_congr rfl
      intro k _
      simpa only [sq, intervalIntegral.integral_of_le hL, ν] using
        (integral_prod_mul (μ := ν) (ν := ν) (fun s => u ω s k) (fun t => u ω t k)).symm
    _ = ∫ z, ∫ ω, K ω z ∂μ ∂ν.prod ν := integral_integral_swap hK
    _ = ∫ s in 0..L, ∫ t in 0..L, ∫ ω, K ω (s, t) ∂μ := by
      simp only [intervalIntegral.integral_of_le hL]
      exact integral_prod _ hK.integral_prod_right
    _ = meanSquare L p := by
      apply intervalIntegral.integral_congr
      intro s hs
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hL] at hs ht
      exact hcorr s hs t ht

private def primitive (p x : ℝ) := p * (1 - Real.exp (-x / p))

private theorem decay_deriv (p x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-t / p)) (Real.exp (-x / p) * (-1 / p)) x :=
  ((hasDerivAt_id' x).neg.div_const p).exp

private theorem primitive_deriv {p : ℝ} (hp : 0 < p) (x : ℝ) :
    HasDerivAt (primitive p) (Real.exp (-x / p)) x := by
  exact (((decay_deriv p x).const_sub 1).const_mul p).congr_deriv (by field_simp)

private theorem decay_integral {p : ℝ} (hp : 0 < p) (a : ℝ) :
    (∫ t in 0..a, Real.exp (-t / p)) = primitive p a := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := a)
    (fun x _ => primitive_deriv hp x) ((by fun_prop : Continuous _).intervalIntegrable ..)
  simpa [primitive] using h

private theorem inner_integral {L p s : ℝ} (hp : 0 < p) (hs : s ∈ Icc 0 L) :
    (∫ t in 0..L, Real.exp (-|s - t| / p)) = primitive p s + primitive p (L - s) := by
  have hc : Continuous (fun t : ℝ => Real.exp (-|s - t| / p)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 s) (hc.intervalIntegrable s L)]
  congr 1
  · calc
      _ = ∫ t in 0..s, Real.exp (-(s - t) / p) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hs.1] at ht
        dsimp only
        rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]
      _ = _ := by
        simpa using (intervalIntegral.integral_comp_sub_left (fun t => Real.exp (-t / p))
          (a := 0) (b := s) s).trans (by simpa using decay_integral hp s)
  · calc
      _ = ∫ t in s..L, Real.exp (-(t - s) / p) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hs.2] at ht
        dsimp only
        rw [abs_of_nonpos (sub_nonpos.mpr ht.1)]
        simp
      _ = _ := by
        simpa using (intervalIntegral.integral_comp_sub_right (fun t => Real.exp (-t / p))
          (a := s) (b := L) s).trans (by simpa using decay_integral hp (L - s))

private theorem meanSquare_eq {L p : ℝ} (hL : 0 ≤ L) (hp : 0 < p) :
    meanSquare L p = 2 * p * (L - primitive p L) := by
  have hc : Continuous (primitive p) := by unfold primitive; fun_prop
  have hsingle : (∫ s in 0..L, primitive p s) = p * (L - primitive p L) := by
    simp only [primitive, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable ..)
      ((by fun_prop : Continuous (fun s : ℝ => Real.exp (-s / p))).intervalIntegrable ..),
      decay_integral hp]
    simp [primitive]
  unfold meanSquare
  rw [intervalIntegral.integral_congr (g := fun s => primitive p s + primitive p (L - s))
    (fun s hs => inner_integral hp (by rwa [uIcc_of_le hL] at hs)),
    intervalIntegral.integral_add (hc.intervalIntegrable ..)
      ((show Continuous (fun x => primitive p (L - x)) from hc.comp (continuous_const.sub continuous_id)).intervalIntegrable ..),
    intervalIntegral.integral_comp_sub_left]
  simp [hsingle]
  ring

/-- Kratky–Porod formula from the two triangular regions of the contour square. -/
theorem kratky_porod_formula {L p : ℝ} (hL : 0 < L) (hp : 0 < p) :
    meanSquare L p = 2 * p * L * (1 - p / L * (1 - Real.exp (-L / p))) := by
  rw [meanSquare_eq hL.le hp, primitive]
  field_simp

/-- Integration by lag: pairs at separation x carry the weight 2(L-x). -/
private theorem weighted_integral {L p : ℝ} (hL : 0 ≤ L) (hp : 0 < p) :
    meanSquare L p = ∫ x in 0..L, 2 * (L - x) * Real.exp (-x / p) := by
  let F := fun x : ℝ => 2 * p * ((x - L + p) * Real.exp (-x / p))
  have hd (x : ℝ) : HasDerivAt F (2 * (L - x) * Real.exp (-x / p)) x := by
    have h := ((((hasDerivAt_id' x).sub_const L).add_const p).mul (decay_deriv p x)).const_mul (2 * p)
    exact h.congr_deriv (by field_simp; ring)
  rw [meanSquare_eq hL hp, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((by fun_prop : Continuous _).intervalIntegrable ..)]
  simp [F, primitive]
  ring

theorem strictMono_length {p : ℝ} (hp : 0 < p) :
    StrictMonoOn (fun L => meanSquare L p) (Ici 0) := by
  let F := fun x : ℝ => 2 * p * (x - primitive p x)
  have h : StrictMonoOn F (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · unfold F primitive
      fun_prop
    · intro x hx
      rw [interior_Ici] at hx
      have hd := ((hasDerivAt_id' x).sub (primitive_deriv hp x)).const_mul (2 * p)
      change 0 < deriv (fun x => 2 * p * (x - primitive p x)) x
      rw [show deriv (fun x => 2 * p * (x - primitive p x)) x = _ from hd.deriv]
      exact mul_pos (by positivity) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
        (neg_neg_of_pos (show 0 < x from hx)) hp)))
  intro x hx y hy hxy
  simpa only [meanSquare_eq hx hp, meanSquare_eq hy hp] using h hx hy hxy

theorem meanSquare_pos {L p : ℝ} (hL : 0 < L) (hp : 0 < p) : 0 < meanSquare L p := by
  simpa [meanSquare] using strictMono_length hp (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr hL.le) hL

private theorem weighted_lt {L : ℝ} (hL : 0 < L) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hfg : ∀ x > 0, f x < g x) :
    (∫ x in 0..L, 2 * (L - x) * f x) < ∫ x in 0..L, 2 * (L - x) * g x := by
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hL
    (by fun_prop) (by fun_prop)
  · intro x hx
    exact mul_le_mul_of_nonneg_left (hfg x hx.1).le (mul_nonneg (by norm_num) (sub_nonneg.mpr hx.2))
  · refine ⟨L / 2, ⟨by linarith, by linarith⟩, ?_⟩
    exact mul_lt_mul_of_pos_left (hfg _ (by positivity)) (by linarith)

theorem strictMono_persistence {L : ℝ} (hL : 0 < L) :
    StrictMonoOn (meanSquare L) (Ioi 0) := by
  intro p hp q hq hpq
  rw [weighted_integral hL.le hp, weighted_integral hL.le hq]
  apply weighted_lt hL (by fun_prop) (by fun_prop)
  intro x hx
  apply Real.exp_lt_exp.mpr
  rw [neg_div, neg_div, neg_lt_neg_iff]
  exact div_lt_div_of_pos_left hx hp hpq

private theorem rod_integrals (L p : ℝ) :
    (∫ x in 0..L, 2 * (L - x) * (1 - x / p)) = L ^ 2 - L ^ 3 / (3 * p) ∧
    (∫ x in 0..L, 2 * (L - x) * 1) = L ^ 2 := by
  let F := fun x : ℝ => 2 * L * x - x ^ 2
  have hF (x : ℝ) : HasDerivAt F (2 * (L - x)) x := by
    exact (((hasDerivAt_id' x).const_mul (2 * L)).sub ((hasDerivAt_id' x).pow 2)).congr_deriv (by ring)
  let G := fun x : ℝ => F x - (L * x ^ 2 - 2 / 3 * x ^ 3) / p
  have hG (x : ℝ) : HasDerivAt G (2 * (L - x) * (1 - x / p)) x := by
    have hd := ((((hasDerivAt_id' x).pow 2).const_mul L).sub
      (((hasDerivAt_id' x).pow 3).const_mul (2 / 3))).div_const p
    exact ((hF x).sub hd).congr_deriv (by ring)
  constructor
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hG x)
      ((by fun_prop : Continuous _).intervalIntegrable ..)]
    simp [G, F]
    ring
  · simp only [mul_one]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
      ((by fun_prop : Continuous _).intervalIntegrable ..)]
    simp [F]
    ring

/-- Both signs are strict at finite positive length and stiffness. -/
theorem coil_error {L p : ℝ} (hL : 0 < L) (hp : 0 < p) :
    0 < 2 * p * L - meanSquare L p ∧ 2 * p * L - meanSquare L p < 2 * p ^ 2 := by
  rw [meanSquare_eq hL.le hp, primitive]
  have he := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hL) hp)
  have he' := Real.exp_pos (-L / p)
  constructor <;> nlinarith [mul_pos (sq_pos_of_pos hp) (sub_pos.mpr he),
    mul_pos (sq_pos_of_pos hp) he']

theorem meanSquare_lt_min {L p : ℝ} (hL : 0 < L) (hp : 0 < p) :
    meanSquare L p < min (L ^ 2) (2 * p * L) := by
  apply lt_min
  · rw [weighted_integral hL.le hp, ← (rod_integrals L p).2]
    exact weighted_lt hL (by fun_prop) continuous_const fun x hx =>
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hx) hp)
  · linarith [(coil_error hL hp).1]

theorem rod_bounds {L p : ℝ} (hL : 0 < L) (hp : 0 < p) :
    1 - (L / p) / 3 ≤ meanSquare L p / L ^ 2 ∧ meanSquare L p / L ^ 2 ≤ 1 := by
  have hlo : L ^ 2 - L ^ 3 / (3 * p) ≤ meanSquare L p := by
    rw [← (rod_integrals L p).1, weighted_integral hL.le hp]
    apply intervalIntegral.integral_mono_on hL.le
      ((by fun_prop : Continuous _).intervalIntegrable ..)
      ((by fun_prop : Continuous _).intervalIntegrable ..)
    intro x hx
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (sub_nonneg.mpr hx.2))
    simpa only [neg_div, sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-x / p)
  constructor
  · apply (le_div_iff₀ (sq_pos_of_pos hL)).mpr
    convert hlo using 1
    ring
  · apply (div_le_iff₀ (sq_pos_of_pos hL)).mpr
    simpa using ((meanSquare_lt_min hL hp).le.trans (min_le_left ..))

/-- The two lengths can vary together along any filter. -/
theorem rod_limit {ι : Type*} {l : Filter ι} {L p : ι → ℝ}
    (hL : ∀ᶠ i in l, 0 < L i) (hp : ∀ᶠ i in l, 0 < p i)
    (hr : Tendsto (fun i => L i / p i) l (𝓝 0)) :
    Tendsto (fun i => meanSquare (L i) (p i) / L i ^ 2) l (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun i => 1 - (L i / p i) / 3) (h := fun _ => 1)
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hr.div_const 3)) tendsto_const_nhds
  · filter_upwards [hL, hp] with i h₁ h₂ using (rod_bounds h₁ h₂).1
  · filter_upwards [hL, hp] with i h₁ h₂ using (rod_bounds h₁ h₂).2

theorem coil_limit {ι : Type*} {l : Filter ι} {L p : ι → ℝ}
    (hL : ∀ᶠ i in l, 0 < L i) (hp : ∀ᶠ i in l, 0 < p i)
    (hr : Tendsto (fun i => L i / p i) l atTop) :
    Tendsto (fun i => meanSquare (L i) (p i) / (2 * p i * L i)) l (𝓝 1) := by
  have hinv := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun i => 1 - 1 / (L i / p i)) (h := fun _ => 1)
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv) tendsto_const_nhds
  · filter_upwards [hL, hp] with i h₁ h₂
    apply (le_div_iff₀ (by positivity)).mpr
    have h := (coil_error h₁ h₂).2
    rw [show (1 - 1 / (L i / p i)) * (2 * p i * L i) =
      2 * p i * L i - 2 * p i ^ 2 by field_simp]
    linarith
  · filter_upwards [hL, hp] with i h₁ h₂
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [(coil_error h₁ h₂).1]

/-- For N Kuhn segments of length 2p the comparison denominator is the
actual freely jointed endpoint second moment evaluated on its path space. -/
theorem kuhn_chain_limit {p : ℝ} (hp : 0 < p) :
    Tendsto (fun N : ℕ => meanSquare (N * (2 * p)) p /
      FreelyJointedChain.mean N (fun q => squaredLength (FreelyJointedChain.endpoint (2 * p) q)))
      atTop (𝓝 1) := by
  have hL : ∀ᶠ N : ℕ in atTop, 0 < (N : ℝ) * (2 * p) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have hr : Tendsto (fun N : ℕ => (N : ℝ) * (2 * p) / p) atTop atTop := by
    simpa [mul_assoc, hp.ne', mul_div_assoc] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (by norm_num : (0 : ℝ) < 2)
  convert coil_limit hL (Filter.Eventually.of_forall (fun _ => hp)) hr using 1
  funext N
  rw [FreelyJointedChain.endpoint_mean_square]
  ring

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions ℝ Unit (1 / 2)) :=
  ⟨planarChain (by constructor <;> norm_num)⟩

end ChemPaperLib.PolymerAndSoftMatter.PersistenceLength
