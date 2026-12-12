import ChemPaperLib.SurfaceAndCatalysis.ArrheniusLaw
import ChemPaperLib.Dynamics.Flow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Thermal desorption under a linear temperature ramp

With temperature-independent prefactor and activation energy, the Polanyi–Wigner
law gives an exponential coverage profile for first-order desorption and an affine
reciprocal coverage profile for second-order desorption. Both use the integral of
the upstream Arrhenius rate along the ramp. The first-order peak obeys the exact
Redhead equation and the Kissinger line has slope `-E/R`. Its location is
independent of initial coverage, while its height scales with initial coverage.
For the second-order law, increasing initial coverage lowers the interior peak
temperature at fixed starting temperature. A ramp starting above a stationary
peak can attain its largest measured rate at its initial endpoint.

## ModelAssumptions

A uniform surface desorbs without readsorption or lateral interactions. The ramp
starts at positive temperature with positive heating rate and initial site fraction
in (0,1]. The prefactor, activation energy, and gas constant are positive and
constant throughout the run. The first- and second-order laws differ by the power
of the instantaneous site fraction in the desorption rate.

## stage2_catalog_fix (CAT-SURF-021)

KT3 reverses the heating-rate dependence. The positive first-order peak temperature
strictly increases with heating rate. For KT2 the energy approximation has
relative error at most 2% on the explicit window `25 ≤ E/(R T_p) ≤ 40`.
A bound on the prefactor alone does not specify this window.

Reference: P. A. Redhead, Thermal desorption of gases, Vacuum 12 (1962), 203–211.
-/

namespace ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption

open ChemPaperLib.Kinetics.ArrheniusLaw
  (arrhenius arrhenius_pos arrhenius_hasDerivAt arrhenius_lt_preExp arrhenius_strictMonoOn_of_pos)
open Set Filter
open scoped Topology

noncomputable section

/-- Physical parameters of a uniform-surface desorption run. -/
structure ModelAssumptions where
  energy : ℝ
  prefactor : ℝ
  heatingRate : ℝ
  gasConstant : ℝ
  initialTemp : ℝ
  initialCoverage : ℝ
  energy_pos : 0 < energy
  prefactor_pos : 0 < prefactor
  heatingRate_pos : 0 < heatingRate
  gasConstant_pos : 0 < gasConstant
  initialTemp_pos : 0 < initialTemp
  initialCoverage_mem : initialCoverage ∈ Ioc 0 1

/-- Accumulated Arrhenius rate over the ramp, `∫_{T₀}^{T} k(u) du` with `k = arrhenius ν E R`. -/
def desorptionIntegral (E ν R T₀ T : ℝ) : ℝ := ∫ u in T₀..T, arrhenius ν E R u

/-- Temperature-domain coverage `θ(T) = θ₀ exp(-(1/β) ∫_{T₀}^{T} k(u) du)`. -/
def coverage (θ₀ E ν β R T₀ T : ℝ) : ℝ :=
  θ₀ * Real.exp (-(desorptionIntegral E ν R T₀ T) / β)

/-- Desorption rate `r(T) = k(T) θ(T)`. -/
def desorptionRate (θ₀ E ν β R T₀ T : ℝ) : ℝ :=
  arrhenius ν E R T * coverage θ₀ E ν β R T₀ T

/-- The exact Redhead peak condition at temperature `T`. -/
def IsPeak (E ν β R T : ℝ) : Prop := E / (R * T ^ 2) = arrhenius ν E R T / β

/-- Monotone reduction of the peak condition: `peakFn E R T = ν/β ↔ IsPeak`. -/
def peakFn (E R T : ℝ) : ℝ := E / (R * T ^ 2) * Real.exp (E / (R * T))

/-- Sign factor of `r'`: `r'(T) = r(T) · peakSlopeFactor`. -/
def peakSlopeFactor (E ν β R T : ℝ) : ℝ := E / (R * T ^ 2) - arrhenius ν E R T / β

/-- Finite positive temperature whose rate strictly exceeds every competitor. -/
def IsStrictPeak (v : ℝ → ℝ) (u : ℝ) : Prop :=
  0 < u ∧ ∀ T, 0 < T → T ≠ u → v T < v u

/-- Strict rise up to the peak, strict fall afterwards, and global optimality. -/
def BellShapedAt (v : ℝ → ℝ) (u : ℝ) : Prop :=
  StrictMonoOn v (Ioc 0 u) ∧ StrictAntiOn v (Ici u) ∧ IsStrictPeak v u

/-- The Arrhenius rate constant is continuous on the positive temperature axis. -/
theorem arrhenius_continuousOn_Ioi {ν E R : ℝ} (hν : 0 < ν) (hR : 0 < R) :
    ContinuousOn (arrhenius ν E R) (Ioi 0) :=
  fun _ hu => (arrhenius_hasDerivAt hν hR hu).continuousAt.continuousWithinAt

/-- The accumulated rate integrates a positive continuous integrand: fundamental theorem. -/
theorem desorptionIntegral_hasDerivAt {E ν R T₀ T : ℝ} (hν : 0 < ν) (hR : 0 < R)
    (hT₀ : 0 < T₀) (hT : 0 < T) :
    HasDerivAt (fun s => desorptionIntegral E ν R T₀ s) (arrhenius ν E R T) T := by
  have hcont := arrhenius_continuousOn_Ioi (E := E) hν hR
  have hsub : uIcc T₀ T ⊆ Ioi 0 := fun x hx =>
    lt_of_lt_of_le (lt_min hT₀ hT) hx.1
  have hmeas : StronglyMeasurableAtFilter (arrhenius ν E R) (𝓝 T) :=
    ⟨Ioi 0, Ioi_mem_nhds hT, hcont.aestronglyMeasurable measurableSet_Ioi⟩
  exact intervalIntegral.integral_hasDerivAt_right ((hcont.mono hsub).intervalIntegrable)
    hmeas ((arrhenius_hasDerivAt hν hR hT).continuousAt)

/-- Coverage in the paper's form `θ₀ exp(-(ν/β) ∫ exp(-E/(R u)) du)`. -/
theorem coverage_eq_redhead_form {θ₀ E ν β R T₀ T : ℝ} :
    coverage θ₀ E ν β R T₀ T
      = θ₀ * Real.exp (-(ν / β) * ∫ u in T₀..T, Real.exp (-(E / (R * u)))) := by
  unfold coverage desorptionIntegral
  rw [show (∫ u in T₀..T, arrhenius ν E R u)
        = ∫ u in T₀..T, ν * Real.exp (-(E / (R * u))) from rfl,
      intervalIntegral.integral_const_mul,
      show -(ν * ∫ u in T₀..T, Real.exp (-(E / (R * u)))) / β
        = -(ν / β) * ∫ u in T₀..T, Real.exp (-(E / (R * u))) from by ring]

/-- The coverage is strictly positive. -/
theorem coverage_pos {θ₀ E ν β R T₀ T : ℝ} (hθ₀ : 0 < θ₀) :
    0 < coverage θ₀ E ν β R T₀ T :=
  mul_pos hθ₀ (Real.exp_pos _)

/-- The coverage is exactly linear in the initial coverage `θ₀`. -/
theorem coverage_linear_in_initial {θ₀ E ν β R T₀ T : ℝ} :
    coverage θ₀ E ν β R T₀ T = θ₀ * coverage 1 E ν β R T₀ T := by
  unfold coverage; ring

/-- At the start of the ramp the coverage equals the initial coverage. -/
theorem coverage_initial {θ₀ E ν β R T₀ : ℝ} :
    coverage θ₀ E ν β R T₀ T₀ = θ₀ := by
  unfold coverage desorptionIntegral
  rw [intervalIntegral.integral_same]; simp

/-- Temperature-domain coverage ODE factor: `θ'(T) = -(k(T)/β) θ(T)`. -/
theorem coverage_hasDerivAt {θ₀ E ν β R T₀ T : ℝ} (hν : 0 < ν) (hR : 0 < R)
    (hT₀ : 0 < T₀) (hT : 0 < T) :
    HasDerivAt (coverage θ₀ E ν β R T₀)
      (-(arrhenius ν E R T) / β * coverage θ₀ E ν β R T₀ T) T := by
  have h := ((((desorptionIntegral_hasDerivAt (E := E) hν hR hT₀ hT).neg).div_const β).exp).const_mul θ₀
  rw [show -(arrhenius ν E R T) / β * coverage θ₀ E ν β R T₀ T
        = θ₀ * (Real.exp (-(desorptionIntegral E ν R T₀ T) / β) * (-(arrhenius ν E R T) / β))
      from by unfold coverage; ring]
  exact h

/-- The coverage is strictly decreasing along the ramp. -/
theorem coverage_strictAntiOn {θ₀ E ν β R T₀ : ℝ} (hθ₀ : 0 < θ₀) (hν : 0 < ν)
    (hβ : 0 < β) (hR : 0 < R) (hT₀ : 0 < T₀) :
    StrictAntiOn (coverage θ₀ E ν β R T₀) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun T hT => (coverage_hasDerivAt hν hR hT₀ hT).continuousAt.continuousWithinAt)
  intro T hT
  rw [interior_Ioi] at hT
  rw [(coverage_hasDerivAt hν hR hT₀ hT).deriv]
  exact mul_neg_of_neg_of_pos
    (div_neg_of_neg_of_pos (neg_lt_zero.mpr (arrhenius_pos hν)) hβ) (coverage_pos hθ₀)

/-- The first-order Polanyi–Wigner law `dθ/dt = -k(T(t)) θ(t)` under the linear ramp
`T(t) = T₀ + β t`, with `k = arrhenius ν E R` reused from `SurfaceAndCatalysis.ArrheniusLaw`. -/
theorem tpd_ode {θ₀ E ν β R T₀ t : ℝ} (hν : 0 < ν) (hβ : 0 < β) (hR : 0 < R)
    (hT₀ : 0 < T₀) (ht : 0 ≤ t) :
    HasDerivAt (fun s => coverage θ₀ E ν β R T₀ (T₀ + β * s))
      (-(arrhenius ν E R (T₀ + β * t)) * coverage θ₀ E ν β R T₀ (T₀ + β * t)) t := by
  have hS : 0 < T₀ + β * t := by have := mul_nonneg hβ.le ht; linarith
  have hlin : HasDerivAt (fun s => T₀ + β * s) β t := by
    simpa using ((hasDerivAt_id t).const_mul β).const_add T₀
  have hcomp := (coverage_hasDerivAt (θ₀ := θ₀) (E := E) (β := β) hν hR hT₀ hS).comp t hlin
  rw [show -(arrhenius ν E R (T₀ + β * t)) * coverage θ₀ E ν β R T₀ (T₀ + β * t)
        = (-(arrhenius ν E R (T₀ + β * t)) / β * coverage θ₀ E ν β R T₀ (T₀ + β * t)) * β
      from by field_simp]
  exact hcomp

/-- Autonomous field `(θ, T) ↦ (-k(T) θ, β)` whose forward solution is the TPD trajectory. -/
def tpdField (E ν β R : ℝ) : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
  fun s => ![-(arrhenius ν E R (s 1)) * s 0, β]

/-- Initial state `(θ₀, T₀)` of the augmented autonomous system. -/
def tpdInit (θ₀ T₀ : ℝ) : Fin 2 → ℝ := ![θ₀, T₀]

/-- The coupled trajectory `t ↦ (θ(T₀ + β t), T₀ + β t)`. -/
def tpdTraj (θ₀ E ν β R T₀ : ℝ) : ℝ → (Fin 2 → ℝ) :=
  fun t => ![coverage θ₀ E ν β R T₀ (T₀ + β * t), T₀ + β * t]

/-- The trajectory solves the autonomous field everywhere on the ramp. -/
theorem tpdTraj_hasDerivAt {θ₀ E ν β R T₀ t : ℝ} (hν : 0 < ν) (hβ : 0 < β) (hR : 0 < R)
    (hT₀ : 0 < T₀) (ht : 0 ≤ t) :
    HasDerivAt (tpdTraj θ₀ E ν β R T₀) (tpdField E ν β R (tpdTraj θ₀ E ν β R T₀ t)) t := by
  have hcov := tpd_ode (θ₀ := θ₀) (E := E) hν hβ hR hT₀ ht
  have hlin : HasDerivAt (fun s => T₀ + β * s) β t := by
    simpa using ((hasDerivAt_id t).const_mul β).const_add T₀
  rw [hasDerivAt_pi]
  intro i
  fin_cases i <;>
    simp only [tpdTraj, tpdField, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact hcov
  · exact hlin

/-- The TPD trajectory is a global forward solution of the augmented autonomous system,
reusing `ChemPaperLib.Dynamics.IsGlobalForwardSolution`. -/
theorem tpd_isGlobalForwardSolution {θ₀ E ν β R T₀ : ℝ} (hν : 0 < ν) (hβ : 0 < β)
    (hR : 0 < R) (hT₀ : 0 < T₀) :
    ChemPaperLib.Dynamics.IsGlobalForwardSolution (tpdField E ν β R) (tpdInit θ₀ T₀)
      (tpdTraj θ₀ E ν β R T₀) := by
  have hinit : tpdTraj θ₀ E ν β R T₀ 0 = tpdInit θ₀ T₀ := by
    simp only [tpdTraj, tpdInit, mul_zero, add_zero, coverage_initial]
  exact ⟨⟨hinit, fun t ht => (tpdTraj_hasDerivAt hν hβ hR hT₀ ht).hasDerivWithinAt⟩,
    fun t ht => tpdTraj_hasDerivAt hν hβ hR hT₀ ht.le⟩

/-- The desorption rate is strictly positive. -/
theorem desorptionRate_pos {θ₀ E ν β R T₀ T : ℝ} (hθ₀ : 0 < θ₀) (hν : 0 < ν) :
    0 < desorptionRate θ₀ E ν β R T₀ T :=
  mul_pos (arrhenius_pos hν) (coverage_pos hθ₀)

/-- The desorption rate is exactly proportional to the initial coverage; in particular the
peak height scales linearly with `θ₀`. -/
theorem desorptionRate_proportional {θ₀ E ν β R T₀ T : ℝ} :
    desorptionRate θ₀ E ν β R T₀ T = θ₀ * desorptionRate 1 E ν β R T₀ T := by
  unfold desorptionRate; rw [coverage_linear_in_initial]; ring

/-- Derivative of the desorption rate: `r'(T) = r(T) · (E/(R T²) - k(T)/β)`. -/
theorem desorptionRate_hasDerivAt {θ₀ E ν β R T₀ T : ℝ} (hν : 0 < ν) (hR : 0 < R)
    (hT₀ : 0 < T₀) (hT : 0 < T) :
    HasDerivAt (desorptionRate θ₀ E ν β R T₀)
      (desorptionRate θ₀ E ν β R T₀ T * peakSlopeFactor E ν β R T) T := by
  have hc := coverage_hasDerivAt (θ₀ := θ₀) (E := E) (β := β) hν hR hT₀ hT
  apply ((arrhenius_hasDerivAt (Ea := E) hν hR hT).fun_mul hc).congr_deriv
  unfold desorptionRate peakSlopeFactor
  ring

/-- The peak predicate is exactly the vanishing of the slope factor. -/
theorem isPeak_iff_slope_zero {E ν β R T : ℝ} :
    IsPeak E ν β R T ↔ peakSlopeFactor E ν β R T = 0 := by
  unfold IsPeak peakSlopeFactor; rw [sub_eq_zero]

/-- Redhead's stationarity condition: `r'(T) = 0 ↔ E/(R T²) = (ν/β) exp(-E/(R T))`. The
right-hand side is independent of the initial coverage `θ₀`. -/
theorem peak_condition {θ₀ E ν β R T₀ T : ℝ} (hθ₀ : 0 < θ₀) (hν : 0 < ν)
    (hR : 0 < R) (hT₀ : 0 < T₀) (hT : 0 < T) :
    deriv (desorptionRate θ₀ E ν β R T₀) T = 0
      ↔ E / (R * T ^ 2) = (ν / β) * Real.exp (-(E / (R * T))) := by
  have hpos : 0 < desorptionRate θ₀ E ν β R T₀ T := desorptionRate_pos hθ₀ hν
  rw [(desorptionRate_hasDerivAt hν hR hT₀ hT).deriv, mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h hpos.ne'
    · rw [peakSlopeFactor, sub_eq_zero] at h
      rw [h, show arrhenius ν E R T = ν * Real.exp (-(E / (R * T))) from rfl]; ring
  · intro h
    refine Or.inr ?_
    rw [peakSlopeFactor, sub_eq_zero, h,
      show arrhenius ν E R T = ν * Real.exp (-(E / (R * T))) from rfl]; ring

/-- The peak condition, hence the peak location, does not depend on the initial coverage. -/
theorem peak_condition_independent_of_initialCoverage {θ₀ θ₀' E ν β R T₀ T₀' T : ℝ}
    (hθ₀ : 0 < θ₀) (hθ₀' : 0 < θ₀') (hν : 0 < ν) (hR : 0 < R)
    (hT₀ : 0 < T₀) (hT₀' : 0 < T₀') (hT : 0 < T) :
    deriv (desorptionRate θ₀ E ν β R T₀) T = 0
      ↔ deriv (desorptionRate θ₀' E ν β R T₀') T = 0 := by
  rw [peak_condition hθ₀ hν hR hT₀ hT, peak_condition hθ₀' hν hR hT₀' hT]

/-- The slope factor is strictly decreasing: `E/(R T²)` falls and `k(T)/β` rises. -/
theorem peakSlopeFactor_strictAntiOn {E ν β R : ℝ} (hE : 0 < E) (hν : 0 < ν) (hβ : 0 < β)
    (hR : 0 < R) : StrictAntiOn (peakSlopeFactor E ν β R) (Ioi 0) := by
  intro a ha b hb hab
  have ha0 : 0 < a := ha
  have h1 : E / (R * b ^ 2) < E / (R * a ^ 2) :=
    div_lt_div_of_pos_left hE (mul_pos hR (pow_pos ha0 2))
      (mul_lt_mul_of_pos_left (by nlinarith [ha0, hab] : a ^ 2 < b ^ 2) hR)
  have harr : arrhenius ν E R a < arrhenius ν E R b :=
    arrhenius_strictMonoOn_of_pos hν hE hR ha hb hab
  have h2 : arrhenius ν E R a / β < arrhenius ν E R b / β := by
    have := mul_lt_mul_of_pos_right harr (inv_pos.mpr hβ)
    simpa [div_eq_mul_inv] using this
  simp only [peakSlopeFactor]
  linarith

/-- The slope factor is continuous on the positive temperature axis. -/
theorem peakSlopeFactor_continuousOn {E ν β R : ℝ} (hν : 0 < ν) (hR : 0 < R) :
    ContinuousOn (peakSlopeFactor E ν β R) (Ioi 0) := by
  apply ContinuousOn.sub
  · apply ContinuousOn.div continuousOn_const
      (continuous_const.mul (continuous_pow 2)).continuousOn
    intro T hT; exact (mul_pos hR (pow_pos hT 2)).ne'
  · exact (arrhenius_continuousOn_Ioi hν hR).div_const β

/-- A positive peak temperature exists, by the intermediate value theorem on the slope factor. -/
theorem peak_exists {E ν β R : ℝ} (hE : 0 < E) (hν : 0 < ν) (hβ : 0 < β) (hR : 0 < R) :
    ∃ Tp, 0 < Tp ∧ IsPeak E ν β R Tp := by
  set c := E * β / (R * ν) with hcdef
  have hc : 0 < c := by rw [hcdef]; positivity
  set Ta := Real.sqrt c with hTadef
  set Tb := 2 * E / R + Real.sqrt (2 * c) with hTbdef
  have hTa0 : 0 < Ta := Real.sqrt_pos.mpr hc
  have hs2 : 0 < Real.sqrt (2 * c) := Real.sqrt_pos.mpr (by linarith)
  have hE0 : (0 : ℝ) ≤ 2 * E / R := by positivity
  have hTb0 : 0 < Tb := by rw [hTbdef]; positivity
  have hTaTb : Ta ≤ Tb := by
    rw [hTadef, hTbdef]
    have hmono : Real.sqrt c ≤ Real.sqrt (2 * c) := Real.sqrt_le_sqrt (by linarith)
    linarith
  have hTa2 : Ta ^ 2 = c := Real.sq_sqrt hc.le
  have hRνc : R * ν * c = E * β := by rw [hcdef]; field_simp
  have hEa : E / (R * Ta ^ 2) = ν / β := by rw [hTa2, hcdef]; field_simp
  have hφa : 0 ≤ peakSlopeFactor E ν β R Ta := by
    rw [peakSlopeFactor, hEa]
    have hle : arrhenius ν E R Ta / β ≤ ν / β := by
      have := mul_le_mul_of_nonneg_right (arrhenius_lt_preExp hν hE hR hTa0).le
        (inv_pos.mpr hβ).le
      simpa [div_eq_mul_inv] using this
    linarith
  have hTbge : 2 * E / R ≤ Tb := by rw [hTbdef]; linarith [hs2.le]
  have harg : E / (R * Tb) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h := mul_le_mul_of_nonneg_left hTbge hR.le
    have he : R * (2 * E / R) = 2 * E := by field_simp
    nlinarith [h, he]
  have hexp : (1 : ℝ) / 2 ≤ Real.exp (-(E / (R * Tb))) := by
    have h1 := Real.add_one_le_exp (-(E / (R * Tb)))
    linarith [harg]
  have hTb2 : 2 * c ≤ Tb ^ 2 := by
    have hge : Real.sqrt (2 * c) ≤ Tb := by rw [hTbdef]; linarith
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * c by linarith)
    nlinarith [hge, hs2.le, hsq, mul_nonneg (by linarith [hge] : (0:ℝ) ≤ Tb - Real.sqrt (2*c))
      (by linarith [hs2.le, hge] : (0:ℝ) ≤ Tb + Real.sqrt (2*c))]
  have hEb : E / (R * Tb ^ 2) ≤ ν / (2 * β) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hm := mul_le_mul_of_nonneg_left hTb2 (mul_pos hR hν).le
    nlinarith [hm, hRνc]
  have hφb : peakSlopeFactor E ν β R Tb ≤ 0 := by
    rw [peakSlopeFactor]
    have harrb : ν / 2 ≤ arrhenius ν E R Tb := by
      rw [show arrhenius ν E R Tb = ν * Real.exp (-(E / (R * Tb))) from rfl]
      linarith [mul_le_mul_of_nonneg_left hexp hν.le]
    have hb2 : ν / (2 * β) ≤ arrhenius ν E R Tb / β := by
      rw [show ν / (2 * β) = (ν / 2) / β from by rw [div_div]]
      have := mul_le_mul_of_nonneg_right harrb (inv_pos.mpr hβ).le
      simpa [div_eq_mul_inv] using this
    linarith
  have hcontIcc : ContinuousOn (peakSlopeFactor E ν β R) (Set.Icc Ta Tb) :=
    (peakSlopeFactor_continuousOn hν hR).mono (fun x hx => lt_of_lt_of_le hTa0 hx.1)
  obtain ⟨Tp, hTpmem, hTproot⟩ :=
    intermediate_value_Icc' hTaTb hcontIcc (Set.mem_Icc.mpr ⟨hφb, hφa⟩)
  exact ⟨Tp, lt_of_lt_of_le hTa0 hTpmem.1, isPeak_iff_slope_zero.mpr hTproot⟩

/-- Existence and uniqueness of the positive peak temperature. -/
theorem peak_exists_unique {E ν β R : ℝ} (hE : 0 < E) (hν : 0 < ν) (hβ : 0 < β) (hR : 0 < R) :
    ∃! Tp, 0 < Tp ∧ IsPeak E ν β R Tp := by
  obtain ⟨Tp, hTp0, hTp⟩ := peak_exists hE hν hβ hR
  refine ⟨Tp, ⟨hTp0, hTp⟩, ?_⟩
  rintro T' ⟨hT'0, hT'⟩
  exact (peakSlopeFactor_strictAntiOn hE hν hβ hR).injOn hT'0 hTp0
    ((isPeak_iff_slope_zero.mp hT').trans (isPeak_iff_slope_zero.mp hTp).symm)

/-- Monotone reduction of the peak condition isolating the `θ₀`- and (through `ν/β`)
parameter-free shape `peakFn`. -/
theorem isPeak_iff_peakFn {E ν β R T : ℝ} :
    IsPeak E ν β R T ↔ peakFn E R T = ν / β := by
  have hq : Real.exp (E / (R * T)) ≠ 0 := (Real.exp_pos _).ne'
  rw [IsPeak, peakFn, show arrhenius ν E R T = ν * Real.exp (-(E / (R * T))) from rfl,
    Real.exp_neg]
  constructor
  · intro h
    rw [h, div_mul_eq_mul_div, mul_assoc, inv_mul_cancel₀ hq, mul_one]
  · intro h
    rw [show ν * (Real.exp (E / (R * T)))⁻¹ / β = ν / β * (Real.exp (E / (R * T)))⁻¹ from by ring,
      ← h, mul_assoc, mul_inv_cancel₀ hq, mul_one]

/-- `peakFn` is strictly decreasing in temperature. -/
theorem peakFn_strictAntiOn {E R : ℝ} (hE : 0 < E) (hR : 0 < R) :
    StrictAntiOn (peakFn E R) (Ioi 0) := by
  intro a ha b hb hab
  have ha0 : 0 < a := ha
  simp only [peakFn]
  have h1 : E / (R * b ^ 2) ≤ E / (R * a ^ 2) :=
    (div_lt_div_of_pos_left hE (mul_pos hR (pow_pos ha0 2))
      (mul_lt_mul_of_pos_left (by nlinarith [ha0, hab] : a ^ 2 < b ^ 2) hR)).le
  have h2 : Real.exp (E / (R * b)) < Real.exp (E / (R * a)) :=
    Real.exp_lt_exp.mpr (div_lt_div_of_pos_left hE (mul_pos hR ha0)
      (mul_lt_mul_of_pos_left hab hR))
  exact mul_lt_mul' h1 h2 (Real.exp_pos _).le (div_pos hE (mul_pos hR (pow_pos ha0 2)))

/-- `peakFn` is strictly increasing in the desorption energy. -/
theorem peakFn_strictMonoOn_energy {R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    StrictMonoOn (fun E => peakFn E R T) (Ioi 0) := by
  intro E₁ hE₁ E₂ _ h12
  have hE₁0 : 0 < E₁ := hE₁
  simp only [peakFn]
  have f1 : E₁ / (R * T ^ 2) < E₂ / (R * T ^ 2) := by
    have := mul_lt_mul_of_pos_right h12 (inv_pos.mpr (by positivity : (0:ℝ) < R * T ^ 2))
    simpa [div_eq_mul_inv] using this
  have f2 : Real.exp (E₁ / (R * T)) < Real.exp (E₂ / (R * T)) := by
    apply Real.exp_lt_exp.mpr
    have := mul_lt_mul_of_pos_right h12 (inv_pos.mpr (by positivity : (0:ℝ) < R * T))
    simpa [div_eq_mul_inv] using this
  exact mul_lt_mul f1 f2.le (Real.exp_pos _) (div_nonneg (hE₁0.trans h12).le (by positivity))

/-- **stage2_catalog_fix (KT3):** the peak temperature is strictly *increasing* in the
heating rate `β`, not decreasing as the catalog states. -/
theorem peakTemp_strictMono_heatingRate {E ν R β₁ β₂ T₁ T₂ : ℝ} (hE : 0 < E) (hR : 0 < R)
    (hβ₁ : 0 < β₁) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (h₁ : IsPeak E ν β₁ R T₁) (h₂ : IsPeak E ν β₂ R T₂) (hν : 0 < ν) (hβ : β₁ < β₂) : T₁ < T₂ := by
  rw [isPeak_iff_peakFn] at h₁
  rw [isPeak_iff_peakFn] at h₂
  have hlt : peakFn E R T₂ < peakFn E R T₁ := by
    rw [h₁, h₂]; exact div_lt_div_of_pos_left hν hβ₁ hβ
  exact lt_of_not_ge fun h => hlt.not_ge ((peakFn_strictAntiOn hE hR).antitoneOn hT₂ hT₁ h)

/-- The peak temperature is strictly increasing in the desorption energy. -/
theorem peakTemp_strictMono_energy {ν β R E₁ E₂ T₁ T₂ : ℝ}
    (hR : 0 < R) (hE₁ : 0 < E₁) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (h₁ : IsPeak E₁ ν β R T₁) (h₂ : IsPeak E₂ ν β R T₂) (hE : E₁ < E₂) : T₁ < T₂ := by
  rw [isPeak_iff_peakFn] at h₁ h₂
  by_contra hle
  push Not at hle
  have hmono : peakFn E₁ R T₁ < peakFn E₂ R T₁ :=
    peakFn_strictMonoOn_energy hR hT₁ hE₁ (hE₁.trans hE) hE
  have hanti : peakFn E₂ R T₁ ≤ peakFn E₂ R T₂ :=
    (peakFn_strictAntiOn (hE₁.trans hE) hR).antitoneOn hT₂ hT₁ hle
  linarith [hmono, hanti, h₁, h₂]

/-- The peak temperature is strictly decreasing in the pre-exponential factor `ν`. -/
theorem peakTemp_strictAnti_preExp {E β R ν₁ ν₂ T₁ T₂ : ℝ} (hE : 0 < E) (hβ : 0 < β)
    (hR : 0 < R) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (h₁ : IsPeak E ν₁ β R T₁) (h₂ : IsPeak E ν₂ β R T₂) (hν : ν₁ < ν₂) : T₂ < T₁ := by
  rw [isPeak_iff_peakFn] at h₁ h₂
  have hlt : peakFn E R T₁ < peakFn E R T₂ := by
    rw [h₁, h₂]
    have := mul_lt_mul_of_pos_right hν (inv_pos.mpr hβ)
    simpa [div_eq_mul_inv] using this
  exact lt_of_not_ge fun h => hlt.not_ge ((peakFn_strictAntiOn hE hR).antitoneOn hT₁ hT₂ h)

private theorem bell_of_slopes {v : ℝ → ℝ} {u : ℝ} (hu : 0 < u)
    (hc : ContinuousOn v (Ioi 0))
    (hl : ∀ T, 0 < T → T < u → 0 < deriv v T)
    (hr : ∀ T, u < T → deriv v T < 0) : BellShapedAt v u := by
  have up : StrictMonoOn v (Ioc 0 u) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc ..) (hc.mono fun _ h => h.1)
    rw [interior_Ioc]; exact fun T h => hl T h.1 h.2
  have down : StrictAntiOn v (Ici u) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) (hc.mono fun _ h => hu.trans_le h)
    rw [interior_Ici]; exact fun T h => hr T h
  refine ⟨up, down, hu, fun T hT hne => ?_⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact up ⟨hT, h.le⟩ ⟨hu, le_rfl⟩ h
  · exact down (Set.mem_Ici.mpr le_rfl) h.le h

/-- The desorption rate rises then falls: strict global maximum at the peak temperature. -/
theorem desorptionRate_bellShaped {θ₀ E ν β R T₀ Tp : ℝ} (hθ₀ : 0 < θ₀) (hE : 0 < E)
    (hν : 0 < ν) (hβ : 0 < β) (hR : 0 < R) (hT₀ : 0 < T₀) (hTp : 0 < Tp)
    (hpeak : IsPeak E ν β R Tp) :
    BellShapedAt (desorptionRate θ₀ E ν β R T₀) Tp := by
  have hslope0 : peakSlopeFactor E ν β R Tp = 0 := isPeak_iff_slope_zero.mp hpeak
  apply bell_of_slopes hTp
  · exact fun T hT => (desorptionRate_hasDerivAt hν hR hT₀ hT).continuousAt.continuousWithinAt
  · intro T hT hlt
    rw [(desorptionRate_hasDerivAt hν hR hT₀ hT).deriv]
    have hsp := peakSlopeFactor_strictAntiOn hE hν hβ hR hT hTp hlt
    exact mul_pos (desorptionRate_pos hθ₀ hν) (by linarith [hslope0])
  · intro T hlt
    have hT : 0 < T := hTp.trans hlt
    rw [(desorptionRate_hasDerivAt hν hR hT₀ hT).deriv]
    have hsp := peakSlopeFactor_strictAntiOn hE hν hβ hR hTp hT hlt
    exact mul_neg_of_pos_of_neg (desorptionRate_pos hθ₀ hν) (by linarith [hslope0])

/-- The peak temperature is the strict global maximizer of the desorption rate. -/
theorem peak_isStrictMax {θ₀ E ν β R T₀ Tp : ℝ} (hθ₀ : 0 < θ₀) (hE : 0 < E)
    (hν : 0 < ν) (hβ : 0 < β) (hR : 0 < R) (hT₀ : 0 < T₀) (hTp : 0 < Tp)
    (hpeak : IsPeak E ν β R Tp) :
    ∀ T, 0 < T → T ≠ Tp →
      desorptionRate θ₀ E ν β R T₀ T < desorptionRate θ₀ E ν β R T₀ Tp :=
  (desorptionRate_bellShaped hθ₀ hE hν hβ hR hT₀ hTp hpeak).2.2.2

/-- The measured first-order coverage has zero time curvature precisely at the Redhead root. -/
theorem firstOrder_inflection_iff {c E ν β R T₀ t : ℝ} (hc : 0 < c) (hν : 0 < ν)
    (hβ : 0 < β) (hR : 0 < R) (hT₀ : 0 < T₀) (ht : 0 < t) :
    deriv (deriv (fun s => coverage c E ν β R T₀ (T₀ + β * s))) t = 0 ↔
      IsPeak E ν β R (T₀ + β * t) := by
  have hlin : HasDerivAt (fun s => T₀ + β * s) β t := by
    simpa using ((hasDerivAt_id t).const_mul β).const_add T₀
  have hT : 0 < T₀ + β * t := by positivity
  have heq : deriv (fun s => coverage c E ν β R T₀ (T₀ + β * s)) =ᶠ[𝓝 t]
      fun s => -desorptionRate c E ν β R T₀ (T₀ + β * s) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    simpa [desorptionRate] using (tpd_ode (θ₀ := c) (E := E) hν hβ hR hT₀ hs.le).deriv
  have hd := ((desorptionRate_hasDerivAt (θ₀ := c) (E := E) (β := β)
    hν hR hT₀ hT).comp t hlin).neg
  rw [heq.deriv_eq]
  rw [show deriv (fun s => -desorptionRate c E ν β R T₀ (T₀ + β*s)) t = _ from hd.deriv, neg_eq_zero, mul_eq_zero, mul_eq_zero,
    isPeak_iff_slope_zero]
  simp [(desorptionRate_pos (E := E) (β := β) (R := R) (T₀ := T₀) (T := T₀ + β*t)
    hc hν).ne', hβ.ne']

/-- Exact Kissinger line in reciprocal temperature, with intercept log(ν R/E). -/
theorem kissinger_line {E ν β R T : ℝ} (hE : 0 < E) (hν : 0 < ν) (hβ : 0 < β)
    (hR : 0 < R) (hT : 0 < T) (hp : IsPeak E ν β R T) :
    Real.log (β / T ^ 2) = Real.log (ν * R / E) - (E / R) * (1 / T) := by
  have hh : β / T ^ 2 = (R / E) * arrhenius ν E R T := by
    unfold IsPeak at hp
    field_simp at hp ⊢
    linear_combination hp
  have hline := ChemPaperLib.SurfaceAndCatalysis.ArrheniusLaw.logRate_affine_inverseTemperature
    (Ea := E) (R := R) (x := 1/T) hν
  simp only [one_div, inv_inv] at hline
  rw [hh, Real.log_mul (div_pos hR hE).ne' (arrhenius_pos hν).ne',
    hline, Real.log_div hR.ne' hE.ne',
    Real.log_div (mul_pos hν hR).ne' hE.ne', Real.log_mul hν.ne' hR.ne']
  ring

/-- On the dimensionless window [25,40] the 3.64 inversion errs by at most 2% in energy. -/
theorem redhead_error_bound {E ν β R T : ℝ} (hE : 0 < E)
    (hR : 0 < R) (hT : 0 < T) (hp : IsPeak E ν β R T)
    (hlo : 25 ≤ E / (R*T)) (hhi : E / (R*T) ≤ 40) :
    |R*T * (Real.log (ν*T/β) - 3.64) - E| / E ≤ 0.02 := by
  set x := E / (R*T) with hx
  have hxpos : 0 < x := by linarith
  have hrel : ν*T/β = x * Real.exp x := by
    have h := isPeak_iff_peakFn.mp hp
    unfold peakFn at h
    rw [← div_mul_eq_mul_div, ← h]
    dsimp [x]
    field_simp
  have hlog := congrArg Real.log hrel
  rw [Real.log_mul hxpos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 25) hlo
  have hu := Real.log_le_log hxpos hhi
  rw [show (25:ℝ) = 5^2 by norm_num, Real.log_pow] at hl
  rw [show (40:ℝ) = 2^3*5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow] at hu
  norm_num at hl hu
  have herr : |Real.log x - 3.64| ≤ 0.02 * x := abs_le.mpr
    ⟨by linarith [Real.log_five_gt_d9], by linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]⟩
  have hEx : R*T*x = E := by rw [hx]; field_simp
  rw [hlog, show R*T*(Real.log x + x - 3.64) - E = R*T*(Real.log x - 3.64) by
    linear_combination hEx, abs_mul, abs_of_pos (mul_pos hR hT), div_le_iff₀ hE]
  linarith [mul_le_mul_of_nonneg_left herr (mul_pos hR hT).le,
    show R*T*(0.02*x) = 0.02*E by rw [← hEx]; ring]

/-- Reciprocal coverage from the integrated second-order law. -/
def reciprocalCoverage (c E ν β R T₀ T : ℝ) : ℝ :=
  1 / c + desorptionIntegral E ν R T₀ T / β

/-- Coverage for second-order recombinative desorption. -/
def secondCoverage (c E ν β R T₀ T : ℝ) : ℝ :=
  (reciprocalCoverage c E ν β R T₀ T)⁻¹

/-- Second-order rate per surface site in coverage units. -/
def secondRate (c E ν β R T₀ T : ℝ) : ℝ :=
  arrhenius ν E R T * secondCoverage c E ν β R T₀ T ^ 2

theorem secondCoverage_initial (c E ν β R T₀ : ℝ) :
    secondCoverage c E ν β R T₀ T₀ = c := by
  simp [secondCoverage, reciprocalCoverage, desorptionIntegral]

private theorem reciprocal_pos {c E ν β R T₀ T : ℝ} (hc : 0 < c) (hν : 0 < ν)
    (hβ : 0 < β) (hT : T₀ ≤ T) : 0 < reciprocalCoverage c E ν β R T₀ T := by
  apply add_pos_of_pos_of_nonneg (one_div_pos.mpr hc)
  exact div_nonneg (intervalIntegral.integral_nonneg hT fun _ _ => (arrhenius_pos hν).le) hβ.le

private theorem secondCoverage_derivative {c E ν β R T₀ T : ℝ} (hc : 0 < c) (hν : 0 < ν)
    (hβ : 0 < β) (hR : 0 < R) (hT₀ : 0 < T₀) (hT : T₀ ≤ T) :
    HasDerivAt (secondCoverage c E ν β R T₀)
      (-(arrhenius ν E R T) / β * secondCoverage c E ν β R T₀ T ^ 2) T := by
  have hd := ((desorptionIntegral_hasDerivAt (E := E) hν hR hT₀ (hT₀.trans_le hT)).div_const β
    ).const_add (1/c)
  apply (hd.inv (reciprocal_pos (E := E) (R := R) hc hν hβ hT).ne').congr_deriv
  simp [secondCoverage, reciprocalCoverage, div_eq_mul_inv]

/-- Second-order Polanyi–Wigner equation on the linear ramp. -/
theorem secondOrder_tpd_ode {c E ν β R T₀ t : ℝ} (hc : 0 < c) (hν : 0 < ν)
    (hβ : 0 < β) (hR : 0 < R) (hT₀ : 0 < T₀) (ht : 0 ≤ t) :
    HasDerivAt (fun s => secondCoverage c E ν β R T₀ (T₀ + β*s))
      (-secondRate c E ν β R T₀ (T₀ + β*t)) t := by
  have hlin : HasDerivAt (fun s => T₀ + β*s) β t := by
    simpa using ((hasDerivAt_id t).const_mul β).const_add T₀
  apply ((secondCoverage_derivative (E := E) hc hν hβ hR hT₀
    (le_add_of_nonneg_right (mul_nonneg hβ.le ht))).comp t hlin).congr_deriv
  unfold secondRate
  field_simp

private theorem secondRate_derivative {c E ν β R T₀ T : ℝ} (hc : 0 < c) (hν : 0 < ν)
    (hβ : 0 < β) (hR : 0 < R) (hT₀ : 0 < T₀) (hT : T₀ ≤ T) :
    HasDerivAt (secondRate c E ν β R T₀)
      (secondRate c E ν β R T₀ T *
        (E/(R*T^2) - 2 * arrhenius ν E R T * secondCoverage c E ν β R T₀ T / β)) T := by
  apply ((arrhenius_hasDerivAt (Ea := E) hν hR (hT₀.trans_le hT)).mul
    ((secondCoverage_derivative (E := E) hc hν hβ hR hT₀ hT).pow 2)).congr_deriv
  dsimp [secondRate]
  ring

/-- The stationary second-order rate contains the instantaneous coverage at the peak. -/
theorem secondOrder_peak_condition {c E ν β R T₀ T : ℝ} (hc : 0 < c) (hν : 0 < ν)
    (hβ : 0 < β) (hR : 0 < R) (hT₀ : 0 < T₀) (hT : T₀ ≤ T) :
    deriv (secondRate c E ν β R T₀) T = 0 ↔
      E/(R*T^2) = (2 * ν * secondCoverage c E ν β R T₀ T / β) * Real.exp (-(E/(R*T))) := by
  have hθ : 0 < secondCoverage c E ν β R T₀ T := inv_pos.mpr (reciprocal_pos hc hν hβ hT)
  have hr : 0 < secondRate c E ν β R T₀ T := mul_pos (arrhenius_pos hν) (sq_pos_of_pos hθ)
  rw [(secondRate_derivative hc hν hβ hR hT₀ hT).deriv, mul_eq_zero]
  simp only [hr.ne', false_or, sub_eq_zero, arrhenius]
  ring_nf


/-- Eliminating instantaneous coverage from the second-order peak equation gives
`secondPeakBalance T = β/c`, where `c` is the initial coverage. -/
def secondPeakBalance (E ν R T₀ T : ℝ) : ℝ :=
  2 * R / E * (arrhenius ν E R T * T^2) - desorptionIntegral E ν R T₀ T

private theorem balance_derivative {E ν R T₀ T : ℝ} (hE : 0 < E) (hν : 0 < ν)
    (hR : 0 < R) (hT₀ : 0 < T₀) (hT : 0 < T) :
    HasDerivAt (secondPeakBalance E ν R T₀)
      (arrhenius ν E R T * (1 + 4*R*T/E)) T := by
  have hd := ((arrhenius_hasDerivAt (Ea := E) hν hR hT).mul (hasDerivAt_pow 2 T)).const_mul (2*R/E)
  apply (hd.sub (desorptionIntegral_hasDerivAt hν hR hT₀ hT)).congr_deriv
  dsimp
  field_simp
  ring

private theorem balance_increasing {E ν R T₀ : ℝ} (hE : 0 < E) (hν : 0 < ν)
    (hR : 0 < R) (hT₀ : 0 < T₀) : StrictMonoOn (secondPeakBalance E ν R T₀) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun _ h => (balance_derivative hE hν hR hT₀ h).continuousAt.continuousWithinAt)
  rw [interior_Ioi]
  intro T (hT : 0 < T)
  rw [(balance_derivative hE hν hR hT₀ hT).deriv]
  exact mul_pos (arrhenius_pos hν) (by positivity)

private theorem secondRate_slope {c E ν β R T₀ T : ℝ} (hc : 0 < c) (hE : 0 < E)
    (hν : 0 < ν) (hβ : 0 < β) (hR : 0 < R) (hT₀ : 0 < T₀) (hT : T₀ ≤ T) :
    ∃ a > 0, deriv (secondRate c E ν β R T₀) T = a * (β/c - secondPeakBalance E ν R T₀ T) := by
  have ht := hT₀.trans_le hT
  have hd : 0 < reciprocalCoverage c E ν β R T₀ T := reciprocal_pos hc hν hβ hT
  have hs : 0 < secondCoverage c E ν β R T₀ T := inv_pos.mpr hd
  have hr : 0 < secondRate c E ν β R T₀ T := mul_pos (arrhenius_pos hν) (sq_pos_of_pos hs)
  refine ⟨secondRate c E ν β R T₀ T * (E/(R*T^2)) * secondCoverage c E ν β R T₀ T / β,
    by positivity, ?_⟩
  rw [(secondRate_derivative hc hν hβ hR hT₀ hT).deriv]
  unfold secondPeakBalance secondCoverage
  field_simp [hd.ne']
  unfold reciprocalCoverage
  field_simp
  ring

private theorem second_stationary_iff {c E ν β R T₀ T : ℝ} (hc : 0 < c) (hE : 0 < E)
    (hν : 0 < ν) (hβ : 0 < β) (hR : 0 < R) (hT₀ : 0 < T₀) (hT : T₀ ≤ T) :
    deriv (secondRate c E ν β R T₀) T = 0 ↔ secondPeakBalance E ν R T₀ T = β/c := by
  obtain ⟨a, ha, h⟩ := secondRate_slope hc hE hν hβ hR hT₀ hT
  rw [h, mul_eq_zero]
  simp only [ha.ne', false_or, sub_eq_zero]
  exact eq_comm

/-- Increasing initial coverage strictly lowers the stationary peak at fixed ramp parameters. -/
theorem secondOrder_peak_strictAnti_initialCoverage {c₁ c₂ E ν β R T₀ T₁ T₂ : ℝ}
    (hc : 0 < c₁) (hc12 : c₁ < c₂) (hE : 0 < E) (hν : 0 < ν) (hβ : 0 < β)
    (hR : 0 < R) (hT₀ : 0 < T₀) (hT₁ : T₀ ≤ T₁) (hT₂ : T₀ ≤ T₂)
    (hp₁ : deriv (secondRate c₁ E ν β R T₀) T₁ = 0)
    (hp₂ : deriv (secondRate c₂ E ν β R T₀) T₂ = 0) : T₂ < T₁ := by
  rw [second_stationary_iff hc hE hν hβ hR hT₀ hT₁] at hp₁
  rw [second_stationary_iff (hc.trans hc12) hE hν hβ hR hT₀ hT₂] at hp₂
  apply lt_of_not_ge
  intro h
  have hm := (balance_increasing hE hν hR hT₀).monotoneOn (hT₀.trans_le hT₁) (hT₀.trans_le hT₂) h
  rw [hp₁, hp₂] at hm
  exact (div_lt_div_of_pos_left hβ hc hc12).not_ge hm

/-- A stationary second-order peak is the unique strict maximum on the forward ramp. -/
theorem secondOrder_peak_strictMax {c E ν β R T₀ P : ℝ} (hc : 0 < c) (hE : 0 < E)
    (hν : 0 < ν) (hβ : 0 < β) (hR : 0 < R) (hT₀ : 0 < T₀) (hP : T₀ ≤ P)
    (hp : deriv (secondRate c E ν β R T₀) P = 0) :
    ∀ T ≥ T₀, T ≠ P → secondRate c E ν β R T₀ T < secondRate c E ν β R T₀ P := by
  rw [second_stationary_iff hc hE hν hβ hR hT₀ hP] at hp
  have hm := balance_increasing hE hν hR hT₀
  have hd := fun T (h : T₀ ≤ T) => secondRate_derivative (E := E) hc hν hβ hR hT₀ h
  have up : StrictMonoOn (secondRate c E ν β R T₀) (Icc T₀ P) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (fun T h => (hd T h.1).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro T hT
    obtain ⟨a, ha, h⟩ := secondRate_slope hc hE hν hβ hR hT₀ hT.1.le
    rw [h, ← hp]
    exact mul_pos ha (sub_pos.mpr (hm (hT₀.trans hT.1) (hT₀.trans_le hP) hT.2))
  have down : StrictAntiOn (secondRate c E ν β R T₀) (Ici P) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) (fun T h => (hd T (hP.trans h)).continuousAt.continuousWithinAt)
    rw [interior_Ici]
    intro T (hT : P < T)
    obtain ⟨a, ha, h⟩ := secondRate_slope hc hE hν hβ hR hT₀ (hP.trans hT.le)
    rw [h, ← hp]
    exact mul_neg_of_pos_of_neg ha (sub_neg.mpr (hm (hT₀.trans_le hP) ((hT₀.trans_le hP).trans hT) hT))
  intro T hT hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact up ⟨hT, h.le⟩ ⟨hP, le_rfl⟩ h
  · exact down (mem_Ici.mpr le_rfl) h.le h


/-- A positive initial rate slope ensures a unique interior second-order peak. -/
theorem secondOrder_peak_exists_unique {c E ν β R T₀ : ℝ} (hc : 0 < c) (hE : 0 < E)
    (hν : 0 < ν) (hβ : 0 < β) (hR : 0 < R) (hT₀ : 0 < T₀)
    (hstart : 0 < deriv (secondRate c E ν β R T₀) T₀) :
    ∃! P, T₀ < P ∧ deriv (secondRate c E ν β R T₀) P = 0 := by
  let B := secondPeakBalance E ν R T₀
  let k := arrhenius ν E R T₀
  have hk : 0 < k := arrhenius_pos hν
  obtain ⟨a, ha, heq⟩ := secondRate_slope hc hE hν hβ hR hT₀ (le_refl T₀)
  rw [heq, mul_pos_iff_of_pos_left ha, sub_pos] at hstart
  have hlow : B T₀ < β/c := hstart
  let U := T₀ + (β/c - B T₀)/k
  have hU : T₀ < U := lt_add_of_pos_right _ (div_pos (sub_pos.mpr hlow) hk)
  have hd := fun T (h : T₀ ≤ T) => balance_derivative hE hν hR hT₀ (hT₀.trans_le h)
  have hcont : ContinuousOn B (Ici T₀) := fun T h => (hd T h).continuousAt.continuousWithinAt
  have hgrowth := (convex_Ici T₀).mul_sub_le_image_sub_of_le_deriv hcont
    (fun T h => (hd T (interior_subset h)).differentiableAt.differentiableWithinAt)
    (C := k) (by
      rw [interior_Ici]
      intro T (hT : T₀ < T)
      change k ≤ deriv (secondPeakBalance E ν R T₀) T
      rw [(hd T hT.le).deriv]
      have hm : k ≤ arrhenius ν E R T :=
        (arrhenius_strictMonoOn_of_pos hν hE hR hT₀ (hT₀.trans hT) hT).le
      exact hm.trans (le_mul_of_one_le_right (arrhenius_pos hν).le
        (le_add_of_nonneg_right (div_nonneg (by have := hT₀.trans hT; positivity) hE.le))))
    T₀ (mem_Ici.mpr le_rfl) U hU.le hU.le
  have hupper : β/c ≤ B U := by
    have hstep : k*(U-T₀) = β/c - B T₀ := by dsimp [U]; field_simp; ring
    linarith
  obtain ⟨P, hPI, hPeq⟩ := intermediate_value_Icc hU.le
    (hcont.mono (Icc_subset_Ici_self : Icc T₀ U ⊆ Ici T₀)) (mem_Icc.mpr ⟨hlow.le, hupper⟩)
  have hP : T₀ < P := lt_of_le_of_ne hPI.1 (fun h => by subst P; exact hlow.ne hPeq)
  refine ⟨P, ⟨hP, (second_stationary_iff hc hE hν hβ hR hT₀ hP.le).mpr hPeq⟩, ?_⟩
  rintro Q ⟨hQ, hstat⟩
  exact (balance_increasing hE hν hR hT₀).injOn (hT₀.trans hQ) (hT₀.trans hP)
    (((second_stationary_iff hc hE hν hβ hR hT₀ hQ.le).mp hstat).trans hPeq.symm)

/-- The exact peak, its first-order rate maximum, and its Kissinger ordinate for
one run with physical parameters. -/
theorem modelAssumptions_bridge (m : ModelAssumptions) :
    ∃ T > 0, IsPeak m.energy m.prefactor m.heatingRate m.gasConstant T ∧
      BellShapedAt (desorptionRate m.initialCoverage m.energy m.prefactor m.heatingRate
        m.gasConstant m.initialTemp) T ∧
      Real.log (m.heatingRate / T^2) = Real.log (m.prefactor * m.gasConstant / m.energy) -
        (m.energy / m.gasConstant) * (1/T) := by
  obtain ⟨T, hT, hp⟩ := peak_exists m.energy_pos m.prefactor_pos m.heatingRate_pos m.gasConstant_pos
  exact ⟨T, hT, hp, desorptionRate_bellShaped m.initialCoverage_mem.1 m.energy_pos m.prefactor_pos
    m.heatingRate_pos m.gasConstant_pos m.initialTemp_pos hT hp,
    kissinger_line m.energy_pos m.prefactor_pos m.heatingRate_pos m.gasConstant_pos hT hp⟩

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions := by
  exact ⟨{
    energy := 1
    prefactor := 1
    heatingRate := 1
    gasConstant := 1
    initialTemp := 1
    initialCoverage := 1 / 2
    energy_pos := one_pos
    prefactor_pos := one_pos
    heatingRate_pos := one_pos
    gasConstant_pos := one_pos
    initialTemp_pos := one_pos
    initialCoverage_mem := by norm_num [Set.mem_Ioc] }⟩

end
end ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption
