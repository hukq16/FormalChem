import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.BilinearForm.Hom
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic

/-!
# Geometry optimization on a potential-energy surface

Coordinates for the spectral tests are displacements from the critical geometry
in a real orthonormal Hessian eigenbasis. Repeated eigenvalues are indexed with
multiplicity. A transverse minimum and a descending direction characterize a
saddle of index one at a nondegenerate point in dimension at least two.

The Hessian BFGS update acts on bilinear forms, with gradient differences in
the dual space. The convergence results distinguish Wolfe decrease, gradient
convergence under an angle bound, and the rate of a full Newton step.
For the line-search and BFGS methods see J. Nocedal and S. Wright,
Numerical Optimization, second edition (2006), Chapters 3 and 6.
-/

namespace ChemPaperLib.ComputationalChemistry.GeometryOptimization

noncomputable section

open Filter Set
open scoped Topology BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → ℝ} {g : E → E →L[ℝ] ℝ} {H : E →L[ℝ] E →L[ℝ] ℝ}

/-- Uniform second-order remainder at a stationary geometry. -/
private theorem taylor_bound (df : ∀ᶠ x in 𝓝 0, HasFDerivAt f (g x) x)
    (dg : HasFDerivAt g H 0) (stat : g 0 = 0) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ v in 𝓝 (0 : E), |f v - f 0 - H v v / 2| ≤ c * ‖v‖ ^ 2 := by
  have he := (Asymptotics.isLittleO_iff.mp
    (hasFDerivAt_iff_isLittleO_nhds_zero.mp dg)) hc
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.mp (he.and df)
  apply Metric.eventually_nhds_iff_ball.mpr
  refine ⟨r, hr, fun v hv => ?_⟩
  have hv' : ‖v‖ < r := by simpa using hv
  let F (t : ℝ) := f (t • v) - t ^ 2 * H v v / 2
  let D (t : ℝ) := g (t • v) v - t * H v v
  have inBall (t : ℝ) (ht : t ∈ Icc 0 1) : t • v ∈ Metric.ball (0 : E) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hv'
  have hD (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt F (D t) t := by
    have hl := (hb _ (inBall t ht)).2.comp_hasDerivAt t ((hasDerivAt_id t).smul_const v)
    have hq := (((hasDerivAt_id t).pow 2).mul_const (H v v)).div_const 2
    convert hl.sub hq using 1
    · rfl
    · simp [D]; ring
  obtain ⟨t, ht, hmv⟩ := exists_hasDerivAt_eq_slope F D (zero_lt_one : (0:ℝ) < 1)
    (fun x hx => (hD x hx).continuousAt.continuousWithinAt) (fun x hx => hD x ⟨hx.1.le, hx.2.le⟩)
  have hn : ‖t • v‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
  have htball : t • v ∈ Metric.ball (0 : E) r := by simpa using hn.trans_lt hv'
  have hh : ‖g (t • v) - H (t • v)‖ ≤ c * ‖t • v‖ := by
    simpa [stat] using (hb _ htball).1
  have ha := (g (t • v) - H (t • v)).le_opNorm v
  have hval : D t = f v - f 0 - H v v / 2 := by
    simp [F] at hmv; linarith
  rw [← hval]
  calc |D t| = ‖(g (t • v) - H (t • v)) v‖ := by simp [D, Real.norm_eq_abs]
       _ ≤ ‖g (t • v) - H (t • v)‖ * ‖v‖ := ha
       _ ≤ (c * ‖v‖) * ‖v‖ := by gcongr; exact hh.trans (by gcongr)
       _ = _ := by ring

/-- Positive coercivity of the Hessian gives a strict local minimum. -/
private theorem strict_minimum_of_coercive_hessian (df : ∀ᶠ x in 𝓝 0, HasFDerivAt f (g x) x)
    (dg : HasFDerivAt g H 0) (stat : g 0 = 0) {m : ℝ} (hm : 0 < m)
    (lower : ∀ v, m * ‖v‖ ^ 2 ≤ H v v) :
    ∀ᶠ v in 𝓝 (0 : E), v ≠ 0 → f 0 < f v := by
  filter_upwards [taylor_bound df dg stat (show 0 < m / 4 by positivity)] with v hv hne
  have hp : 0 < m * ‖v‖ ^ 2 := mul_pos hm (sq_pos_of_pos (norm_pos_iff.mpr hne))
  linarith [(abs_le.mp hv).1, lower v]

/-- A local minimum on a linear subspace has nonnegative curvature on that subspace. -/
theorem curvature_nonnegative_on_minimum (df : ∀ᶠ x in 𝓝 0, HasFDerivAt f (g x) x)
    (dg : HasFDerivAt g H 0) (stat : g 0 = 0) (S : Submodule ℝ E)
    (hm : IsLocalMinOn f (S : Set E) 0) {v : E} (hv : v ∈ S) : 0 ≤ H v v := by
  by_contra! hneg
  have hv0 : v ≠ 0 := by rintro rfl; simp at hneg
  let c := -H v v / (4 * ‖v‖ ^ 2)
  have hc : 0 < c := div_pos (neg_pos.mpr hneg) (by positivity)
  have hc' : c * ‖v‖ ^ 2 = -H v v / 4 := by
    dsimp [c]; field_simp [norm_ne_zero_iff.mpr hv0]
  have ht : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) := by
    have hc0 : Continuous (fun t : ℝ => t • v) := by fun_prop
    simpa using (hc0.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hm' : ∀ᶠ x in 𝓝 (0:E), x ∈ S → f 0 ≤ f x := eventually_nhdsWithin_iff.mp hm
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, htp, hrem, hmin⟩ := (hpos.and ((ht.eventually (taylor_bound df dg stat hc)).and
      (ht.eventually hm'))).exists
  have hb := (abs_le.mp hrem).2
  have hd := hmin (S.smul_mem t hv)
  simp only [map_smul, smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs,
    abs_of_pos htp] at hb
  nlinarith [show t ^ 2 * (c * ‖v‖ ^ 2) = t ^ 2 * (-H v v / 4) by rw [hc'],
    mul_neg_of_pos_of_neg (sq_pos_of_pos htp) hneg]

/-- At a nondegenerate stationary geometry, a local minimum is equivalent
to a positive definite Hessian, in arbitrary finite-dimensional coordinates. -/
theorem minimum_iff_positive_definite_hessian [FiniteDimensional ℝ E]
    (df : ∀ᶠ x in 𝓝 0, HasFDerivAt f (g x) x) (dg : HasFDerivAt g H 0)
    (stat : g 0 = 0) (nondeg : Function.Injective H) :
    IsLocalMin f 0 ↔ ∀ v : E, v ≠ 0 → 0 < H v v := by
  constructor
  · intro hmin v hv
    have psd (w : E) : 0 ≤ H w w := curvature_nonnegative_on_minimum df dg stat
      (⊤ : Submodule ℝ E) (hmin.isLocalMinOn Set.univ) (by trivial)
    by_contra! hn
    have hnull := le_antisymm hn (psd v)
    apply hv
    apply nondeg
    ext w
    have sym := second_derivative_symmetric_of_eventually_of_real df dg v w
    have hq (t : ℝ) : 0 ≤ H w w * (t*t) + (2 * H v w) * t + H v v := by
      have h := psd (v + t • w)
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul] at h
      rw [← sym] at h
      linarith
    have hd := discrim_le_zero hq
    simp [discrim, hnull] at hd
    simp only [map_zero, zero_apply]
    nlinarith [sq_nonneg (H v w)]
  · intro pd
    rcases subsingleton_or_nontrivial E with h | h
    · exact Filter.Eventually.of_forall fun x => (Subsingleton.elim x 0) ▸ le_rfl
    have cont : Continuous (fun v : E => H v v) := by fun_prop
    obtain ⟨w, hw, least⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) cont.continuousOn
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw
    have lower (v : E) : H w w * ‖v‖ ^ 2 ≤ H v v := by
      by_cases hv : v = 0
      · simp [hv]
      have hu : (‖v‖⁻¹ : ℝ) • v ∈ Metric.sphere (0 : E) 1 := by
        simpa using norm_smul_inv_norm (𝕜 := ℝ) hv
      have hle := least hu
      change H w w ≤ H (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) at hle
      simp only [map_smul, smul_apply, smul_eq_mul] at hle
      field_simp [norm_pos_iff.mpr hv] at hle
      linarith
    filter_upwards [strict_minimum_of_coercive_hessian df dg stat (pd w hw0) lower] with v hv
    by_cases h0 : v = 0
    · simp [h0]
    · exact (hv h0).le

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Diagonal expression of the actual second derivative in normal coordinates. -/
def InEigenCoordinates (A : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ) (lam : ι → ℝ) : Prop :=
  ∀ v, A v v = ∑ i, lam i * v i ^ 2

omit [Nonempty ι] in
private theorem axis_value {A : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ} {lam : ι → ℝ}
    (spec : InEigenCoordinates A lam) (i : ι) : A (Pi.single i 1) (Pi.single i 1) = lam i := by
  simpa [Pi.single_apply] using spec (Pi.single i 1)

omit [DecidableEq ι] in
private theorem coercive_on_support {A : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ} {lam : ι → ℝ}
    (spec : InEigenCoordinates A lam) (nz : ∀ i, lam i ≠ 0) :
    ∃ m > 0, ∀ v : (ι → ℝ), (∀ i, lam i < 0 → v i = 0) → m * ‖v‖ ^ 2 ≤ A v v := by
  obtain ⟨k, _, hk⟩ := Finset.univ.exists_min_image (fun i => |lam i|) Finset.univ_nonempty
  refine ⟨|lam k|, abs_pos.mpr (nz k), fun v hv => ?_⟩
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image (fun i => ‖v i‖) Finset.univ_nonempty
  have hn : ‖v‖ = ‖v j‖ := le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => hj i (Finset.mem_univ i))
    (norm_le_pi_norm v j)
  have he (i : ι) : |lam i| * v i ^ 2 = lam i * v i ^ 2 := by
    by_cases h : lam i < 0
    · simp [hv i h]
    · rw [abs_of_nonneg (le_of_not_gt h)]
  rw [spec v, hn, Real.norm_eq_abs, sq_abs]
  calc |lam k| * v j ^ 2 ≤ |lam j| * v j ^ 2 :=
         mul_le_mul_of_nonneg_right (hk j (Finset.mem_univ _)) (sq_nonneg _)
       _ = lam j * v j ^ 2 := he j
       _ ≤ _ := Finset.single_le_sum (f := fun i => lam i * v i ^ 2)
         (fun i _ => by rw [← he i]; positivity) (Finset.mem_univ _)

variable {F : (ι → ℝ) → ℝ} {G : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ} {A : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ} {lam : ι → ℝ}

/-- The nondegenerate local minimum test, including necessity. -/
theorem minimum_iff_positive_eigenvalues (df : ∀ᶠ x in 𝓝 0, HasFDerivAt F (G x) x)
    (dg : HasFDerivAt G A 0) (stat : G 0 = 0) (spec : InEigenCoordinates A lam)
    (nz : ∀ i, lam i ≠ 0) : IsLocalMin F 0 ↔ ∀ i, 0 < lam i := by
  constructor
  · intro hm i
    have hh := curvature_nonnegative_on_minimum df dg stat (⊤ : Submodule ℝ (ι → ℝ))
      (hm.isLocalMinOn Set.univ) (v := Pi.single i 1) (by trivial)
    exact lt_of_le_of_ne (axis_value spec i ▸ hh) (nz i).symm
  · intro hp
    obtain ⟨m, hm, hb⟩ := coercive_on_support spec nz
    change ∀ᶠ v in 𝓝 (0 : ι → ℝ), F 0 ≤ F v
    filter_upwards [strict_minimum_of_coercive_hessian df dg stat hm
      (fun v => hb v fun i hi => ((hp i).not_gt hi).elim)] with v hv
    by_cases h : v = 0
    · simp [h]
    · exact (hv h).le

/-- In dimension at least two, test an index-one saddle by a transverse
hyperplane minimum and failure of the unrestricted minimum test. -/
theorem index_one_iff_unique_negative [Nontrivial ι] (df : ∀ᶠ x in 𝓝 0, HasFDerivAt F (G x) x)
    (dg : HasFDerivAt G A 0) (stat : G 0 = 0) (spec : InEigenCoordinates A lam)
    (nz : ∀ i, lam i ≠ 0) :
    ((∃ L : Module.Dual ℝ (ι → ℝ), L ≠ 0 ∧ IsLocalMinOn F (LinearMap.ker L : Set (ι → ℝ)) 0) ∧
      ¬ IsLocalMin F 0) ↔ ∃! i, lam i < 0 := by
  constructor
  · rintro ⟨⟨L, _, hS⟩, hn⟩
    have bad : ¬ ∀ i, 0 < lam i := fun h => hn ((minimum_iff_positive_eigenvalues df dg stat spec nz).2 h)
    push Not at bad
    obtain ⟨i, hi⟩ := bad
    have hi' := lt_of_le_of_ne hi (nz i)
    refine ⟨i, hi', fun j hj => ?_⟩
    by_contra hji
    let e (k : ι) : ι → ℝ := Pi.single k 1
    have hL : L (e j) ≠ 0 := by
      intro hz
      have h := curvature_nonnegative_on_minimum df dg stat (LinearMap.ker L) hS
        (v := e j) (LinearMap.mem_ker.mpr hz)
      exact hj.not_ge ((axis_value spec j) ▸ h)
    let v : ι → ℝ := L (e j) • e i - L (e i) • e j
    have hv : v ∈ LinearMap.ker L := by simp [v, LinearMap.mem_ker, mul_comm]
    have hh := curvature_nonnegative_on_minimum df dg stat (LinearMap.ker L) hS hv
    have heq (k : ι) (hki : k ≠ i) (hkj : k ≠ j) : v k = 0 := by
      simp [v, e, hki, hkj]
    have hvi : v i ≠ 0 := by simpa [v, e, Pi.single_apply, hji, Ne.symm hji] using hL
    have hbad : (∑ k, lam k * v k ^ 2) < 0 := by
      apply Finset.sum_neg'
      · intro k _
        by_cases hki : k = i
        · subst k; exact mul_nonpos_of_nonpos_of_nonneg hi (sq_nonneg _)
        by_cases hkj : k = j
        · subst k; exact mul_nonpos_of_nonpos_of_nonneg hj.le (sq_nonneg _)
        simp [heq k hki hkj]
      · exact ⟨i, Finset.mem_univ _, mul_neg_of_neg_of_pos hi' (sq_pos_of_ne_zero hvi)⟩
    exact hbad.not_ge (spec v ▸ hh)
  · rintro ⟨i, hi, huniq⟩
    let L : Module.Dual ℝ (ι → ℝ) := LinearMap.proj i
    have hL : L ≠ 0 := by
      intro hz
      have := LinearMap.congr_fun hz (Pi.single i (1 : ℝ))
      simp [L] at this
    refine ⟨⟨L, hL, ?_⟩, fun hm => hi.not_gt ((minimum_iff_positive_eigenvalues
      df dg stat spec nz).1 hm i)⟩
    obtain ⟨m, hm, hb⟩ := coercive_on_support spec nz
    change ∀ᶠ v in 𝓝[(LinearMap.ker L : Set (ι → ℝ))] 0, F 0 ≤ F v
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [taylor_bound df dg stat (show 0 < m / 4 by positivity)] with v hv hker
    have hh := hb v (fun j hj => huniq j hj ▸ (LinearMap.mem_ker.mp hker : v i = 0))
    linarith [(abs_le.mp hv).1, mul_nonneg hm.le (sq_nonneg ‖v‖)]

/-- An index-one critical point has both higher and lower energies in every neighborhood. -/
theorem index_one_has_higher_and_lower [Nontrivial ι] (df : ∀ᶠ x in 𝓝 0, HasFDerivAt F (G x) x)
    (dg : HasFDerivAt G A 0) (stat : G 0 = 0) (spec : InEigenCoordinates A lam)
    (nz : ∀ i, lam i ≠ 0) (oneNeg : ∃! i, lam i < 0) :
    (∃ᶠ v in 𝓝 (0 : ι → ℝ), F v < F 0) ∧ (∃ᶠ v in 𝓝 (0 : ι → ℝ), F 0 < F v) := by
  obtain ⟨i, hi, hu⟩ := oneNeg
  obtain ⟨j, hj⟩ := exists_ne i
  have hp : 0 < lam j := lt_of_le_of_ne (le_of_not_gt fun h => hj (hu j h)) (nz j).symm
  constructor
  · intro h
    have hm : IsLocalMin F 0 := h.mono fun v hv => le_of_not_gt hv
    exact hi.not_gt ((minimum_iff_positive_eigenvalues df dg stat spec nz).1 hm i)
  · by_contra! hh
    have hmin : IsLocalMin (fun v => -F v) 0 := by
      filter_upwards [hh] with v hv; linarith
    have hq := curvature_nonnegative_on_minimum (f := fun v => -F v) (g := -G) (H := -A)
      (df.mono fun x h => h.neg) dg.neg
      (by change -G 0 = 0; rw [stat, neg_zero]) (⊤ : Submodule ℝ (ι → ℝ))
      (hmin.isLocalMinOn Set.univ) (v := Pi.single j 1) (by trivial)
    simp [axis_value spec j] at hq
    linarith

/-- A strict quartic minimum with zero gradient and zero Hessian. -/
theorem quartic_degenerate_minimum :
    (∀ x : ℝ, x ≠ 0 → (0 : ℝ) ^ 4 < x ^ 4) ∧
    deriv (fun x : ℝ => x ^ 4) 0 = 0 ∧ deriv (deriv (fun x : ℝ => x ^ 4)) 0 = 0 := by
  have hd : deriv (fun x : ℝ => x ^ 4) = fun x => 4 * x ^ 3 := by
    funext x; simp
  rw [hd]
  refine ⟨fun x hx => by simpa using (show Even 4 by decide).pow_pos hx, by norm_num, ?_⟩
  simp

section Update
variable {U : Type*} [AddCommGroup U] [Module ℝ U]

/-- Positive definiteness of the quadratic form associated with a bilinear form. -/
def Positive (B : LinearMap.BilinForm ℝ U) := ∀ v : U, v ≠ 0 → 0 < B v v

/-- Direct Hessian BFGS update with displacement s and gradient change y. -/
def bfgs (B : LinearMap.BilinForm ℝ U) (s : U) (y : Module.Dual ℝ U) :
    LinearMap.BilinForm ℝ U :=
  B - (B s s)⁻¹ • LinearMap.BilinForm.linMulLin (B s) (B s) +
    (y s)⁻¹ • LinearMap.BilinForm.linMulLin y y

private theorem bfgs_apply (B : LinearMap.BilinForm ℝ U) (s u v : U) (y : Module.Dual ℝ U) :
    bfgs B s y u v = B u v - B s u * B s v / B s s + y u * y v / y s := by
  simp [bfgs, div_eq_inv_mul]

theorem bfgs_secant {B : LinearMap.BilinForm ℝ U} {s : U} {y : Module.Dual ℝ U}
    (pd : Positive B) (curv : 0 < y s) : bfgs B s y s = y := by
  have hs : s ≠ 0 := by rintro rfl; simp at curv
  ext v
  rw [bfgs_apply]
  field_simp [(pd s hs).ne', curv.ne']
  ring

theorem bfgs_symmetric {B : LinearMap.BilinForm ℝ U} (sym : B.IsSymm)
    (s : U) (y : Module.Dual ℝ U) : (bfgs B s y).IsSymm := by
  refine ⟨fun u v => ?_⟩
  rw [bfgs_apply, bfgs_apply, sym.eq u v, mul_comm (B s u), mul_comm (y u)]

/-- Complete the square in the old metric. The secant curvature controls
the only direction where the projected old form can vanish. -/
theorem bfgs_positive_definite {B : LinearMap.BilinForm ℝ U} {s : U} {y : Module.Dual ℝ U}
    (sym : B.IsSymm) (pd : Positive B) (curv : 0 < y s) : Positive (bfgs B s y) := by
  have hs : s ≠ 0 := by rintro rfl; simp at curv
  have hbs := pd s hs
  intro v hv
  let a := B s v / B s s
  let w := v - a • s
  have decomp : bfgs B s y v v = B w w + (y v) ^ 2 / y s := by
    rw [bfgs_apply]
    simp [w, a, sym.eq v s]
    field_simp [hbs.ne', curv.ne']
    ring
  rw [decomp]
  by_cases hw : w = 0
  · have he : v = a • s := sub_eq_zero.mp hw
    have ha : a ≠ 0 := by intro h; exact hv (by simpa [h] using he)
    have hy : y v ≠ 0 := by rw [he, map_smul]; exact mul_ne_zero ha curv.ne'
    simpa [hw] using div_pos (sq_pos_of_ne_zero hy) curv
  · exact add_pos_of_pos_of_nonneg (pd w hw) (div_nonneg (sq_nonneg _) curv.le)

/-- Data for one positive-curvature quasi-Newton update. -/
structure ModelAssumptions (U : Type*) [AddCommGroup U] [Module ℝ U] where
  metric : LinearMap.BilinForm ℝ U
  step : U
  change : Module.Dual ℝ U
  symmetric : metric.IsSymm
  definite : Positive metric
  curvature : 0 < change step

private theorem assumptions_inhabited : Nonempty (ModelAssumptions ℝ) := by
  let I := LinearMap.id (R := ℝ) (M := ℝ)
  exact ⟨⟨LinearMap.BilinForm.linMulLin I I, 1, I, ⟨fun x y => mul_comm x y⟩,
    fun x hx => mul_self_pos.mpr hx, zero_lt_one⟩⟩

theorem modelAssumptions_bridge (M : ModelAssumptions U) :
    let B := bfgs M.metric M.step M.change
    B.IsSymm ∧ Positive B ∧ B M.step = M.change :=
  ⟨bfgs_symmetric M.symmetric _ _, bfgs_positive_definite M.symmetric M.definite M.curvature,
    bfgs_secant M.definite M.curvature⟩

end Update

/-- Weak Wolfe conditions. Both slopes are evaluated on the accepted
displacement, so the positive line-search length is already included. -/
structure Wolfe (c1 c2 old new d0 d1 : ℝ) : Prop where
  sufficient : 0 < c1
  ordered : c1 < c2
  curvatureConstant : c2 < 1
  descent : d0 < 0
  armijo : new ≤ old + c1 * d0
  curvature : c2 * d0 ≤ d1

/-- The Wolfe curvature test supplies the positive denominator in BFGS. -/
theorem wolfe_positive_curvature {c1 c2 a b : ℝ} {g0 g1 : E →L[ℝ] ℝ} {s : E}
    (w : Wolfe c1 c2 a b (g0 s) (g1 s)) : 0 < (g1 - g0) s := by
  change 0 < g1 s - g0 s
  linarith [w.curvature, mul_pos (sub_pos.mpr w.curvatureConstant) (neg_pos.mpr w.descent)]

/-- A uniform descent angle, a Lipschitz gradient along the steps and a
lower energy bound force the full sequence of derivative norms to zero. -/
theorem wolfe_gradient_tends_to_zero (f : E → ℝ) (x : ℕ → E) {c1 c2 L m : ℝ}
    (hL : 0 < L) (hm : 0 < m) (lower : BddBelow (range (f ∘ x)))
    (lip : ∀ n, ‖fderiv ℝ f (x (n+1)) - fderiv ℝ f (x n)‖ ≤ L * ‖x (n+1) - x n‖)
    (angle : ∀ n, m * ‖fderiv ℝ f (x n)‖ * ‖x (n+1) - x n‖ ≤
      -(fderiv ℝ f (x n) (x (n+1) - x n)))
    (wolfe : ∀ n, Wolfe c1 c2 (f (x n)) (f (x (n+1)))
      (fderiv ℝ f (x n) (x (n+1) - x n)) (fderiv ℝ f (x (n+1)) (x (n+1) - x n))) :
    Tendsto (fun n => ‖fderiv ℝ f (x n)‖) atTop (𝓝 0) := by
  let K := c1 * m * ((1 - c2) * m / L)
  have h1 := (wolfe 0).sufficient
  have h2 := sub_pos.mpr (wolfe 0).curvatureConstant
  have hK : 0 < K := by dsimp [K]; positivity
  have estimate (n : ℕ) : K * ‖fderiv ℝ f (x n)‖ ^ 2 ≤ f (x n) - f (x (n+1)) := by
    let s := x (n+1) - x n
    let a := fderiv ℝ f (x n)
    let b := fderiv ℝ f (x (n+1))
    have w : Wolfe c1 c2 _ _ (a s) (b s) := wolfe n
    have hs : 0 < ‖s‖ := norm_pos_iff.mpr (by intro h; simpa [h] using w.descent)
    have hb : b s - a s ≤ L * ‖s‖ * ‖s‖ := calc
      _ ≤ ‖(b - a) s‖ := le_abs_self _
      _ ≤ ‖b - a‖ * ‖s‖ := (b - a).le_opNorm s
      _ ≤ _ := mul_le_mul_of_nonneg_right (lip n) hs.le
    have hc : (1 - c2) * (m * ‖a‖) ≤ L * ‖s‖ := by
      apply le_of_mul_le_mul_right _ hs
      linarith [mul_le_mul_of_nonneg_left (angle n : m * ‖a‖ * ‖s‖ ≤ -(a s)) h2.le,
        w.curvature]
    have hs' : (1 - c2) * m / L * ‖a‖ ≤ ‖s‖ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hL]; linarith
    calc K * ‖a‖ ^ 2 = c1 * (m * ‖a‖ * ((1-c2) * m / L * ‖a‖)) := by dsimp [K]; ring
         _ ≤ c1 * (m * ‖a‖ * ‖s‖) := by gcongr
         _ ≤ c1 * -(a s) := by gcongr; exact angle n
         _ ≤ _ := by linarith [w.armijo]
  have anti : Antitone (f ∘ x) := antitone_nat_of_succ_le fun n => by
    have := estimate n
    exact sub_nonneg.mp ((mul_nonneg hK.le (sq_nonneg _)).trans this)
  have hf := tendsto_atTop_ciInf anti lower
  have hd : Tendsto (fun n => (f (x n) - f (x (n+1))) / K) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (hf.sub (hf.comp (tendsto_add_atTop_nat 1))).div_const K
  have hsquare := squeeze_zero (fun n => sq_nonneg ‖fderiv ℝ f (x n)‖)
    (fun n => (le_div_iff₀ hK).mpr (by simpa [mul_comm] using estimate n)) hd
  simpa [Real.sqrt_sq (norm_nonneg _), Function.comp_def] using
    (Real.continuous_sqrt.tendsto 0).comp hsquare

/-- Every convergent subsequence has stationary limit if the gradient is
continuous there and the derivative norms tend to zero. -/
theorem cluster_point_stationary (f : E → ℝ) (x : ℕ → E) {z : E} {k : ℕ → ℕ}
    (hk : StrictMono k) (hx : Tendsto (x ∘ k) atTop (𝓝 z)) (smooth : ContDiffAt ℝ 1 f z)
    (hg : Tendsto (fun n => ‖fderiv ℝ f (x n)‖) atTop (𝓝 0)) :
    fderiv ℝ f z = 0 := by
  have hc : ContinuousAt (fderiv ℝ f) z := smooth.continuousAt_fderiv (by norm_num)
  exact norm_eq_zero.mp (tendsto_nhds_unique (hc.norm.tendsto.comp hx) (hg.comp hk.tendsto_atTop))

/-- Full Newton steps have a uniform quadratic error bound on a convex
neighborhood with Lipschitz Hessian and uniformly bounded inverse Hessian. -/
theorem full_newton_quadratic_bound {D : Set E} (conv : Convex ℝ D)
    (energy : E → ℝ) (A : E → E →L[ℝ] E →L[ℝ] ℝ)
    (diff : ∀ u ∈ D, HasFDerivWithinAt (fderiv ℝ energy) (A u) D u)
    {x z p : E} (hx : x ∈ D) (hz : z ∈ D)
    (stat : fderiv ℝ energy z = 0) (step : A x p = -fderiv ℝ energy x)
    {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (lip : ∀ u ∈ D, ‖A u - A x‖ ≤ L * ‖u - x‖)
    (invBound : ∀ v, ‖v‖ ≤ M * ‖A x v‖) : ‖x + p - z‖ ≤ M * L * ‖x - z‖ ^ 2 := by
  let S := segment ℝ x z
  have sub : S ⊆ D := conv.segment_subset hx hz
  have rem := (convex_segment x z).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun u hu => (diff u (sub hu)).mono sub) (φ := A x)
    (C := L * ‖z - x‖) (fun u hu => (lip u (sub hu)).trans
      (mul_le_mul_of_nonneg_left (by
        have hb : z ∈ Metric.closedBall x ‖z - x‖ := by simp [dist_eq_norm]
        have h0 : x ∈ Metric.closedBall x ‖z - x‖ := Metric.mem_closedBall_self (norm_nonneg _)
        simpa only [dist_eq_norm] using
          (show dist u x ≤ ‖z - x‖ from (convex_closedBall x _).segment_subset h0 hb hu))
        hL)) (left_mem_segment ℝ x z) (right_mem_segment ℝ x z)
  have iden : A x (x + p - z) = fderiv ℝ energy z - fderiv ℝ energy x - A x (z - x) := by
    simp [stat, step]; abel
  calc ‖x + p - z‖ ≤ M * ‖A x (x + p - z)‖ := invBound _
       _ ≤ M * (L * ‖z - x‖ * ‖z - x‖) := by rw [iden]; gcongr
       _ = _ := by rw [norm_sub_rev]; ring

/-- Isotropic harmonic potential in three Cartesian coordinates. -/
def harmonicEnergy (x : Fin 3 → ℝ) := (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / 2

private theorem harmonic_gradient (x v : Fin 3 → ℝ) :
    fderiv ℝ harmonicEnergy x v = x 0 * v 0 + x 1 * v 1 + x 2 * v 2 := by
  let P (i : Fin 3) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i
  have h (i : Fin 3) := (P i).hasFDerivAt (x := x)
  have hd := (((h 0).mul (h 0)).add ((h 1).mul (h 1))).add ((h 2).mul (h 2))
  have he := hd.const_smul (1/2 : ℝ)
  have eqf : harmonicEnergy = fun z => (1/2 : ℝ) •
      ((P 0 z * P 0 z + P 1 z * P 1 z) + P 2 z * P 2 z) := by
    funext z; simp [harmonicEnergy, P]; ring
  change harmonicEnergy = (1/2 : ℝ) • ((⇑(P 0) * ⇑(P 0) + ⇑(P 1) * ⇑(P 1)) + ⇑(P 2) * ⇑(P 2)) at eqf
  rw [eqf, he.fderiv]
  simp [P]; ring

private theorem harmonic_bounded (r : ℝ) : Bornology.IsBounded {v | harmonicEnergy v ≤ r} := by
  apply (Metric.isBounded_closedBall (x := (0 : Fin 3 → ℝ)) (r := |r| + 1)).subset
  intro v hv
  change (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) / 2 ≤ r at hv
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ |r| + 1)).mpr
  intro i
  rw [Real.norm_eq_abs]
  have h := sq_nonneg (|v i| - 1)
  rw [sub_sq, sq_abs] at h
  fin_cases i <;> dsimp at * <;>
    linarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), le_abs_self r]

private def pathPoint (t e : ℝ) : Fin 3 → ℝ := ![1, 6*t, e*t]

/-- A sum of three weighted squares in independent linear coordinates. The
first coordinate compensates for the nonzero limiting gradient, while the
other two give the required action on consecutive displacements. -/
private def pathMetric (t e : ℝ) : LinearMap.BilinForm ℝ (Fin 3 → ℝ) :=
  let P (i : Fin 3) : Module.Dual ℝ (Fin 3 → ℝ) := LinearMap.proj i
  let u := t⁻¹ • P 0
  let v := (-2 : ℝ) • P 1 + e • P 2
  let w := P 1 + (2*e) • P 2 + (5/8 : ℝ) • u
  LinearMap.BilinForm.linMulLin u u + (1/5 : ℝ) • LinearMap.BilinForm.linMulLin v v +
    (6/55 : ℝ) • LinearMap.BilinForm.linMulLin w w

private theorem pathMetric_apply (t e : ℝ) (u v : Fin 3 → ℝ) :
    pathMetric t e u v =
      (u 0 / t) * (v 0 / t) +
      ((-2 * u 1 + e * u 2) * (-2 * v 1 + e * v 2)) / 5 +
      (6/55) * (u 1 + 2*e*u 2 + (5/8)*(u 0/t)) *
        (v 1 + 2*e*v 2 + (5/8)*(v 0/t)) := by
  simp [pathMetric, div_eq_inv_mul]; ring

private theorem pathMetric_pd {t e : ℝ} (ht : t ≠ 0) (he : e ≠ 0) :
    Positive (pathMetric t e) := by
  intro v hv
  rw [pathMetric_apply]
  let a := v 0 / t
  let b := -2 * v 1 + e * v 2
  let c := v 1 + 2*e*v 2 + (5/8)*a
  change 0 < a*a + b*b/5 + (6/55)*c*c
  by_contra! hn
  have ha : a = 0 := by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg a]
  have hb : b = 0 := by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg a]
  have hc : c = 0 := by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg a]
  have hv0 := (div_eq_zero_iff.mp ha).resolve_right ht
  change -2 * v 1 + e * v 2 = 0 at hb
  change v 1 + 2*e*v 2 + (5/8)*a = 0 at hc
  have hv1 : v 1 = 0 := by linarith
  have hv2 : v 2 = 0 := (mul_eq_zero.mp (by linarith : e * v 2 = 0)).resolve_left he
  exact hv (by funext i; fin_cases i <;> assumption)

private theorem path_step {t e : ℝ} (ht : 0 < t) (he : e = 1 ∨ e = -1) :
    let x := pathPoint t e
    let z := pathPoint (t/2) (-e)
    let s := z - x
    (∀ v, pathMetric t e s v = -(9/22) * fderiv ℝ harmonicEnergy x v) ∧
    (∀ v, pathMetric (t/2) (-e) s v =
      fderiv ℝ harmonicEnergy z v - fderiv ℝ harmonicEnergy x v) ∧
    Wolfe (1/4) (3/4) (harmonicEnergy x) (harmonicEnergy z)
      (fderiv ℝ harmonicEnergy x s) (fderiv ℝ harmonicEnergy z s) := by
  dsimp only
  rcases he with rfl | rfl <;> constructor
  all_goals first
    | intro v; rw [pathMetric_apply, harmonic_gradient]; simp [pathPoint]; field_simp [ht.ne']; ring
    | constructor
      · intro v; rw [pathMetric_apply, harmonic_gradient, harmonic_gradient]
        simp [pathPoint]; field_simp [ht.ne']; ring
      · rw [harmonic_gradient, harmonic_gradient]
        constructor <;> norm_num [harmonicEnergy, pathPoint] <;> nlinarith [sq_pos_of_pos ht]

/-- Positive definite Hessian approximations, even with the secant equation,
can converge to a nonstationary point on a coercive analytic quadratic.
The iterates are (1, 6 * 2^(-n), (-1/2)^n) and the accepted step
length is 9/22. They approach (1, 0, 0), where the first partial derivative
is one. -/
theorem wolfe_secant_nonstationary_limit :
    (∀ r, Bornology.IsBounded {v | harmonicEnergy v ≤ r}) ∧ ContDiff ℝ ⊤ harmonicEnergy ∧
    ∃ (x : ℕ → Fin 3 → ℝ) (B : ℕ → LinearMap.BilinForm ℝ (Fin 3 → ℝ)) (z : Fin 3 → ℝ),
      Tendsto x atTop (𝓝 z) ∧ fderiv ℝ harmonicEnergy z ≠ 0 ∧
      ∀ n, let s := x (n+1) - x n
           (B n).IsSymm ∧ Positive (B n) ∧
           (∀ v, B n s v = -(9/22) * fderiv ℝ harmonicEnergy (x n) v) ∧
           (∀ v, B (n+1) s v = fderiv ℝ harmonicEnergy (x (n+1)) v -
             fderiv ℝ harmonicEnergy (x n) v) ∧
           Wolfe (1/4) (3/4) (harmonicEnergy (x n)) (harmonicEnergy (x (n+1)))
             (fderiv ℝ harmonicEnergy (x n) s) (fderiv ℝ harmonicEnergy (x (n+1)) s) := by
  let t (n : ℕ) := (1/2 : ℝ)^n
  let e (n : ℕ) := (-1 : ℝ)^n
  have hlim : Tendsto t atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine ⟨harmonic_bounded, by unfold harmonicEnergy; fun_prop,
    fun n => pathPoint (t n) (e n), fun n => pathMetric (t n) (e n), ![1,0,0], ?_, ?_, ?_⟩
  · apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · exact tendsto_const_nhds
    · simpa [pathPoint] using hlim.const_mul 6
    · change Tendsto (fun n : ℕ => (-1 : ℝ)^n * (1/2 : ℝ)^n) atTop (𝓝 0)
      simp_rw [← mul_pow]
      exact tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  · intro hz
    have h := congrArg (fun l : (Fin 3 → ℝ) →L[ℝ] ℝ => l ![1,0,0]) hz
    change fderiv ℝ harmonicEnergy ![1,0,0] ![1,0,0] = 0 at h
    norm_num [harmonic_gradient] at h
  · intro n
    have ht : 0 < t n := by dsimp [t]; positivity
    have he : e n = 1 ∨ e n = -1 := neg_one_pow_eq_or ℝ n
    have hsucc : t (n+1) = t n / 2 := by simp [t, pow_succ, div_eq_mul_inv, mul_comm]
    have esucc : e (n+1) = -e n := by simp [e, pow_succ]
    dsimp only
    rw [hsucc, esucc]
    refine ⟨⟨fun u v => by rw [pathMetric_apply, pathMetric_apply]; ring⟩,
      pathMetric_pd ht.ne' (by rcases he with h | h <;> rw [h] <;> norm_num), path_step ht he⟩

/-- On the unit quadratic BFGS retains the exact Hessian. Half Newton steps
satisfy strong Wolfe and converge linearly from any positive starting point,
with no eventual quadratic error constant. -/
theorem damped_newton_wolfe_not_quadratic (a : ℝ) (ha : 0 < a) :
    let f := fun u : ℝ => u ^ 2 / 2
    let x := fun n : ℕ => a * (1/2 : ℝ)^n
    let I := LinearMap.id (R := ℝ) (M := ℝ)
    let B := LinearMap.BilinForm.linMulLin I I
    IsLocalMin f 0 ∧ deriv f 0 = 0 ∧ (∀ u, deriv (deriv f) u = 1) ∧ Tendsto x atTop (𝓝 0) ∧
    (∀ n, x (n+1) = x n - (1/2) * deriv f (x n) ∧
      bfgs B (x (n+1) - x n) ((deriv f (x (n+1)) - deriv f (x n)) • I) = B ∧
      |deriv f (x (n+1)) * (x (n+1) - x n)| ≤ (3/4) * |deriv f (x n) * (x (n+1) - x n)| ∧
      Wolfe (1/4) (3/4) (f (x n)) (f (x (n+1))) (deriv f (x n) * (x (n+1) - x n))
        (deriv f (x (n+1)) * (x (n+1) - x n))) ∧
    ¬ ∃ C : ℝ, ∀ᶠ n in atTop, |x (n+1)| ≤ C * |x n|^2 := by
  intro f x I B
  have df : deriv f = id := by
    funext u
    simp [f]
  have hx (n : ℕ) : 0 < x n := by dsimp [x]; positivity
  have step (n : ℕ) : x (n+1) = x n / 2 := by simp [x, pow_succ]; ring
  have lim : Tendsto x atTop (𝓝 0) := by
    simpa [x] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1)).const_mul a
  rw [df]
  have min0 : IsLocalMin f 0 := Filter.Eventually.of_forall fun u => by
    simp [f]; positivity
  refine ⟨min0, rfl, by simp, lim, fun n => ?_, ?_⟩
  · rw [step]; simp only [id_eq]
    refine ⟨by ring, ?_, ?_, ?_⟩
    · apply LinearMap.ext
      intro u
      apply LinearMap.ext
      intro v
      rw [bfgs_apply]
      simp [I, B]
      ring
    · rw [abs_mul, abs_mul, abs_of_pos (hx n), abs_of_pos (half_pos (hx n))]
      nlinarith [mul_nonneg (hx n).le (abs_nonneg (x n / 2 - x n))]
    constructor <;> norm_num [f] <;> nlinarith [sq_pos_of_pos (hx n)]
  · rintro ⟨C, hC⟩
    have small : ∀ᶠ n in atTop, C * x n < 1/2 :=
      (show Tendsto (fun n => C * x n) atTop (𝓝 0) by simpa using lim.const_mul C).eventually_lt_const
        (by norm_num)
    obtain ⟨n, hn, hsmall⟩ := (hC.and small).exists
    rw [abs_of_pos (hx _), abs_of_pos (hx _), step] at hn
    nlinarith [mul_lt_mul_of_pos_right hsmall (hx n)]

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions ℝ) :=
  assumptions_inhabited

end ChemPaperLib.ComputationalChemistry.GeometryOptimization
