import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic
import ChemPaperLib.StatisticalMechanics.Equipartition
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Arrhenius rate law

For a single elementary step, the pre-exponential factor and activation energy are
independent of temperature. The logarithmic rate law then gives an exact two-temperature
formula for the activation energy. On the positive temperature axis, the sign of the
activation energy determines monotonicity, and positive activation energy gives a
change in curvature at `Ea / (2 * R)`. Curved Arrhenius plots arising from
temperature-dependent pre-exponential factors or quantum tunneling lie outside
the scope of these exact statements.
-/

namespace ChemPaperLib.Kinetics.ArrheniusLaw

noncomputable section
open Filter Topology

section
attribute [local instance 2100] PolynormableSpace.continuousSMul

/-- Parameters for a positive activation energy at a positive absolute temperature. -/
structure ModelAssumptions where
  A : ℝ
  A_pos : 0 < A
  Ea : ℝ
  Ea_pos : 0 < Ea
  R : ℝ
  R_pos : 0 < R
  T : ℝ
  T_pos : 0 < T

/-- The rate constant for a temperature-independent pre-exponential factor `A`. -/
noncomputable def arrhenius (A Ea R T : ℝ) : ℝ := A * Real.exp (-(Ea / (R * T)))

/-- Temperature at which the curvature changes sign for positive `Ea` and `R`. -/
noncomputable def inflectionTemperature (Ea R : ℝ) : ℝ := Ea / (2 * R)

theorem arrhenius_pos {A Ea R T : ℝ} (hA : 0 < A) : 0 < arrhenius A Ea R T :=
  mul_pos hA (Real.exp_pos _)

theorem arrhenius_eq_preExp_mul_exp {A Ea R T : ℝ} :
    arrhenius A Ea R T = A * Real.exp (-(Ea / R) * (1 / T)) := by
  rw [arrhenius, div_mul_eq_div_div, one_div, neg_mul, ← div_eq_mul_inv]

theorem log_arrhenius {A Ea R T : ℝ} (hA : 0 < A) :
    Real.log (arrhenius A Ea R T) = Real.log A - Ea / (R * T) := by
  rw [arrhenius, Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp, sub_eq_add_neg]

private theorem arrhenius_eq_exp_log {A Ea R T : ℝ} (hA : 0 < A) :
    arrhenius A Ea R T = Real.exp (Real.log A - Ea / (R * T)) := by
  rw [← log_arrhenius hA, Real.exp_log (arrhenius_pos hA)]

theorem arrhenius_hasDerivAt {A Ea R : ℝ} (hA : 0 < A) (hR : 0 < R) {T : ℝ} (hT : 0 < T) :
    HasDerivAt (arrhenius A Ea R) (arrhenius A Ea R T * (Ea / (R * T ^ 2))) T := by
  have hden := (hasDerivAt_id T).const_mul R
  have hexponent : HasDerivAt (fun s => -(Ea / (R * s))) (Ea / (R * T ^ 2)) T := by
    apply ((hasDerivAt_const T Ea).fun_div hden (mul_pos hR hT).ne').fun_neg.congr_deriv
    dsimp
    field_simp
    ring
  change HasDerivAt (fun s => arrhenius A Ea R s) _ T
  simp only [arrhenius_eq_exp_log hA, sub_eq_add_neg]
  exact (hexponent.const_add (Real.log A)).exp

theorem arrhenius_deriv_hasDerivAt {A Ea R : ℝ} (hA : 0 < A) (hR : 0 < R) {T : ℝ}
    (hT : 0 < T) :
    HasDerivAt (fun s => arrhenius A Ea R s * (Ea / (R * s ^ 2)))
      (arrhenius A Ea R T * (Ea / (R * T ^ 2)) * (Ea / (R * T ^ 2) - 2 / T)) T := by
  have hden := ((hasDerivAt_id T).pow 2).const_mul R
  have hfactor := (hasDerivAt_const T Ea).div hden (mul_pos hR (sq_pos_of_pos hT)).ne'
  apply ((arrhenius_hasDerivAt (Ea := Ea) hA hR hT).fun_mul hfactor).congr_deriv
  dsimp
  field_simp
  ring

theorem arrhenius_deriv_pos {A Ea R : ℝ} (hA : 0 < A) (hEa : 0 < Ea) (hR : 0 < R) {T : ℝ}
    (hT : 0 < T) : 0 < deriv (arrhenius A Ea R) T := by
  rw [(arrhenius_hasDerivAt hA hR hT).deriv]
  exact mul_pos (arrhenius_pos hA) (div_pos hEa (mul_pos hR (sq_pos_of_pos hT)))

theorem arrhenius_strictMonoOn_of_pos {A Ea R : ℝ} (hA : 0 < A) (hEa : 0 < Ea) (hR : 0 < R) :
    StrictMonoOn (arrhenius A Ea R) (Set.Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact fun T hT => (arrhenius_hasDerivAt hA hR hT).continuousAt.continuousWithinAt
  · exact fun T hT => arrhenius_deriv_pos hA hEa hR (interior_subset hT)

theorem arrhenius_strictAntiOn_of_neg {A Ea R : ℝ} (hA : 0 < A) (hEa : Ea < 0) (hR : 0 < R) :
    StrictAntiOn (arrhenius A Ea R) (Set.Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · exact fun T hT => (arrhenius_hasDerivAt hA hR hT).continuousAt.continuousWithinAt
  · intro T hT
    have hpos : 0 < T := interior_subset hT
    rw [(arrhenius_hasDerivAt hA hR hpos).deriv]
    exact mul_neg_of_pos_of_neg (arrhenius_pos hA)
      (div_neg_of_neg_of_pos hEa (mul_pos hR (sq_pos_of_pos hpos)))

theorem arrhenius_lt_preExp {A Ea R T : ℝ} (hA : 0 < A) (hEa : 0 < Ea) (hR : 0 < R)
    (hT : 0 < T) : arrhenius A Ea R T < A := by
  apply mul_lt_of_lt_one_right hA
  exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hEa (mul_pos hR hT)))

theorem arrhenius_two_temperatures {A Ea R T₁ T₂ : ℝ} (hA : 0 < A) (hR : 0 < R)
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) :
    Real.log (arrhenius A Ea R T₂ / arrhenius A Ea R T₁) =
      -(Ea / R) * (1 / T₂ - 1 / T₁) := by
  rw [Real.log_div (arrhenius_pos hA).ne' (arrhenius_pos hA).ne',
    log_arrhenius hA, log_arrhenius hA]
  field_simp
  ring

theorem activationEnergy_recovered {A Ea R T₁ T₂ : ℝ} (hA : 0 < A) (hR : 0 < R)
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hne : T₁ ≠ T₂) :
    Ea = R * Real.log (arrhenius A Ea R T₁ / arrhenius A Ea R T₂) / (1 / T₂ - 1 / T₁) := by
  have hdiff : 1 / T₂ - 1 / T₁ ≠ 0 := by
    simpa [sub_ne_zero, one_div] using hne.symm
  rw [arrhenius_two_temperatures hA hR hT₂ hT₁, eq_div_iff hdiff]
  field_simp
  ring

private theorem arrhenius_deriv2 {A Ea R T : ℝ} (hA : 0 < A) (hR : 0 < R) (hT : 0 < T) :
    deriv (deriv (arrhenius A Ea R)) T =
      deriv (arrhenius A Ea R) T * ((Ea - T * (2 * R)) / (R * T ^ 2)) := by
  have heq : deriv (arrhenius A Ea R) =ᶠ[𝓝 T] fun s => arrhenius A Ea R s * (Ea / (R * s ^ 2)) := by
    filter_upwards [lt_mem_nhds hT] with s hs
    exact (arrhenius_hasDerivAt hA hR hs).deriv
  rw [((arrhenius_deriv_hasDerivAt hA hR hT).congr_of_eventuallyEq heq).deriv,
    (arrhenius_hasDerivAt hA hR hT).deriv]
  congr 1
  field_simp

theorem arrhenius_strictConvexOn_below_inflection {A Ea R : ℝ} (hA : 0 < A) (hEa : 0 < Ea)
    (hR : 0 < R) : StrictConvexOn ℝ (Set.Ioo 0 (inflectionTemperature Ea R)) (arrhenius A Ea R) := by
  apply strictConvexOn_of_deriv2_pos' (convex_Ioo ..)
  · exact fun T hT => (arrhenius_hasDerivAt hA hR hT.1).continuousAt.continuousWithinAt
  · intro T hT
    change 0 < deriv (deriv _) T
    rw [arrhenius_deriv2 hA hR hT.1]
    exact mul_pos (arrhenius_deriv_pos hA hEa hR hT.1)
      (div_pos (sub_pos.mpr ((lt_div_iff₀ (by positivity : 0 < 2 * R)).mp hT.2))
        (mul_pos hR (sq_pos_of_pos hT.1)))

theorem arrhenius_strictConcaveOn_above_inflection {A Ea R : ℝ} (hA : 0 < A) (hEa : 0 < Ea)
    (hR : 0 < R) : StrictConcaveOn ℝ (Set.Ioi (inflectionTemperature Ea R)) (arrhenius A Ea R) := by
  have hthreshold : 0 < inflectionTemperature Ea R := div_pos hEa (by positivity)
  apply strictConcaveOn_of_deriv2_neg' (convex_Ioi _)
  · intro T hT
    exact (arrhenius_hasDerivAt hA hR (hthreshold.trans hT)).continuousAt.continuousWithinAt
  · intro T hT
    have hpos := hthreshold.trans hT
    change deriv (deriv _) T < 0
    rw [arrhenius_deriv2 hA hR hpos]
    exact mul_neg_of_pos_of_neg (arrhenius_deriv_pos hA hEa hR hpos)
      (div_neg_of_neg_of_pos (sub_neg.mpr ((div_lt_iff₀ (by positivity : 0 < 2 * R)).mp hT))
        (mul_pos hR (sq_pos_of_pos hpos)))

theorem arrhenius_tendsto_atTop {A Ea R : ℝ} (hA : 0 < A) (hEa : 0 < Ea) (hR : 0 < R) :
    Tendsto (arrhenius A Ea R) atTop (nhds A) := by
  have hscaled := tendsto_id.const_mul_atTop (div_pos hR hEa)
  have henergy : Tendsto (fun T => Ea / (R * T)) atTop (𝓝 0) := by
    simpa [Function.comp_def, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      tendsto_inv_atTop_zero.comp hscaled
  change Tendsto (fun T => arrhenius A Ea R T) _ _
  simp only [arrhenius_eq_exp_log hA]
  simpa [Function.comp_def, Real.exp_log hA] using
    Real.continuous_exp.continuousAt.tendsto.comp (henergy.const_sub (Real.log A))

theorem arrhenius_tendsto_zero {A Ea R : ℝ} (hA : 0 < A) (hEa : 0 < Ea) (hR : 0 < R) :
    Tendsto (arrhenius A Ea R) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have henergy : Tendsto (fun T => Ea / (R * T)) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      tendsto_inv_nhdsGT_zero.const_mul_atTop (div_pos hEa hR)
  have hlog := tendsto_atBot_add_const_left _ (Real.log A) (tendsto_neg_atTop_atBot.comp henergy)
  change Tendsto (fun T => arrhenius A Ea R T) _ _
  simpa [arrhenius_eq_exp_log hA, sub_eq_add_neg, Function.comp_def] using
    Real.tendsto_exp_atBot.comp hlog

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    0 < arrhenius M.A M.Ea M.R M.T ∧
      arrhenius M.A M.Ea M.R M.T < M.A ∧
      Real.log (arrhenius M.A M.Ea M.R M.T) = Real.log M.A - M.Ea / (M.R * M.T) ∧
      0 < inflectionTemperature M.Ea M.R :=
  ⟨arrhenius_pos M.A_pos, arrhenius_lt_preExp M.A_pos M.Ea_pos M.R_pos M.T_pos,
    log_arrhenius M.A_pos, div_pos M.Ea_pos (mul_pos (by norm_num) M.R_pos)⟩

end

open MeasureTheory
open ChemPaperLib.StatisticalMechanics.Equipartition (boltzWeight gaussZ gaussZ_eq gaussZ_pos)

/-- Energy density for one exponential reactive mode, extended by zero below its support. -/
def boltzmannEnergyDensity (R T E : ℝ) : ℝ :=
  if 0 ≤ E then (1 / (R * T)) * Real.exp (-(E / (R * T))) else 0

/-- Probability that the energy of the reactive mode exceeds the threshold. -/
def thresholdExceedance (R T Ea : ℝ) : ℝ :=
  ∫ E in Set.Ioi Ea, boltzmannEnergyDensity R T E

/-- Constant one-dimensional overdamped drift–diffusion flux at a point. -/
def HasSmoluchowskiFlux (D β J : ℝ) (U ρ : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ dρ, HasDerivAt ρ dρ x ∧ -D * (dρ + β * deriv U x * ρ x) = J

/-- Equilibrium population in a harmonic reactant well at fugacity C₀. -/
def harmonicWellPopulation (C₀ β ω₀ : ℝ) : ℝ :=
  ∫ x : ℝ, C₀ * Real.exp (-(β * ω₀ ^ 2 * x ^ 2 / 2))

private theorem thresholdExceedance_eq {R T Ea : ℝ} (hR : 0 < R) (hT : 0 < T)
    (hEa : 0 ≤ Ea) : thresholdExceedance R T Ea = Real.exp (-(Ea / (R * T))) := by
  have ht := mul_pos hR hT
  calc
    _ = ∫ E in Set.Ioi Ea, (1 / (R * T)) * Real.exp (-(R * T)⁻¹ * E) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro E hE
      simp [boltzmannEnergyDensity, hEa.trans (Set.mem_Ioi.mp hE).le, div_eq_mul_inv, mul_comm]
    _ = _ := by
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr ht))]
      simp [div_eq_mul_inv, mul_comm, mul_assoc]
      field_simp

theorem boltzmannEnergyDensity_normalized {R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    thresholdExceedance R T 0 = 1 := by
  simp [thresholdExceedance_eq hR hT le_rfl]

theorem arrhenius_of_boltzmann_threshold_integral {A Ea R T : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hEa : 0 ≤ Ea) :
    thresholdExceedance R T Ea ∈ Set.Ioc 0 1 ∧
    A * thresholdExceedance R T Ea = arrhenius A Ea R T := by
  rw [thresholdExceedance_eq hR hT hEa]
  exact ⟨⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩, rfl⟩

private theorem barrierExponent_hasDerivAt {Ea R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    HasDerivAt (fun t => Ea / (R * t)) (-(Ea / (R * T ^ 2))) T := by
  apply ((hasDerivAt_const T Ea).fun_div ((hasDerivAt_id T).const_mul R)
    (mul_pos hR hT).ne').congr_deriv
  dsimp
  field_simp
  ring

/-- The activation differential law determines the rate from a single reference temperature. -/
theorem arrhenius_unique_of_differential_law {k : ℝ → ℝ} {Ea R T0 : ℝ}
    (hR : 0 < R) (hT0 : 0 < T0)
    (hode : ∀ T > 0, HasDerivAt k (k T * (Ea / (R * T ^ 2))) T) {T : ℝ} (hT : 0 < T) :
    k T = arrhenius (k T0 * Real.exp (Ea / (R * T0))) Ea R T := by
  let g t := k t * Real.exp (Ea / (R * t))
  have hg (t : ℝ) (ht : 0 < t) : HasDerivAt g 0 t := by
    apply ((hode t ht).mul (barrierExponent_hasDerivAt hR ht).exp).congr_deriv
    ring
  have h := (isOpen_Ioi (a := (0 : ℝ))).is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun t ht => (hg t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hg t ht).deriv) hT hT0
  change g T = g T0 at h
  change k T = g T0 * Real.exp (-(Ea / (R * T)))
  rw [← h, Real.exp_neg]
  simp [g]

/-- A high-temperature limiting rate fixes the integration constant. -/
theorem arrhenius_of_differential_law_of_tendsto {k : ℝ → ℝ} {A Ea R T : ℝ}
    (hR : 0 < R) (hT : 0 < T)
    (hode : ∀ t > 0, HasDerivAt k (k t * (Ea / (R * t ^ 2))) t)
    (hlim : Tendsto k atTop (𝓝 A)) : k T = arrhenius A Ea R T := by
  let C := k T * Real.exp (Ea / (R * T))
  have heq : k =ᶠ[atTop] arrhenius C Ea R := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact arrhenius_unique_of_differential_law hR hT hode ht
  have he : Tendsto (fun t : ℝ => -(Ea / (R * t))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
      (tendsto_inv_atTop_zero.const_mul (Ea / R)).neg
  have hc : Tendsto (arrhenius C Ea R) atTop (𝓝 C) := by
    change Tendsto (fun t => C * Real.exp (-(Ea / (R * t)))) _ _
    simpa [Function.comp_def] using ((Real.continuous_exp.tendsto 0).comp he).const_mul C
  have hC := tendsto_nhds_unique (hlim.congr' heq) hc
  rw [hC]
  exact arrhenius_unique_of_differential_law hR hT hode hT

/-- The integrating factor turns the steady drift–diffusion law into a flux balance. -/
private theorem flux_integratingFactor {D β J x : ℝ} {U ρ : ℝ → ℝ}
    (hU : HasDerivAt U (deriv U x) x) (hflux : HasSmoluchowskiFlux D β J U ρ x) :
    HasDerivAt (fun y => D * (ρ y * Real.exp (β * U y))) (-J * Real.exp (β * U x)) x := by
  obtain ⟨dρ, hρ, hJ⟩ := hflux
  apply ((hρ.mul (hU.const_mul β).exp).const_mul D).congr_deriv
  rw [← hJ]
  ring

theorem kramers_steady_flux_integral {D β J x0 x1 Nwell Zwell : ℝ} {U ρ : ℝ → ℝ}
    (hx : x0 ≤ x1) (hUcont : ContinuousOn U (Set.Icc x0 x1))
    (hUderiv : ∀ x ∈ Set.Icc x0 x1, HasDerivAt U (deriv U x) x)
    (hflux : ∀ x ∈ Set.Icc x0 x1, HasSmoluchowskiFlux D β J U ρ x)
    (hsink : ρ x1 = 0)
    (hNwell : Nwell = ρ x0 * Real.exp (β * U x0) * Zwell)
    (hρ0 : 0 < ρ x0) (hZ : 0 < Zwell)
    (hRpos : 0 < ∫ x in x0..x1, Real.exp (β * U x)) :
    J * (∫ x in x0..x1, Real.exp (β * U x)) = D * ρ x0 * Real.exp (β * U x0) ∧
    J / Nwell = D / (Zwell * ∫ x in x0..x1, Real.exp (β * U x)) := by
  rw [← Set.uIcc_of_le hx] at hUcont hUderiv hflux
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => flux_integratingFactor (hUderiv x hx) (hflux x hx))
    ((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hUcont))).intervalIntegrable)
  rw [intervalIntegral.integral_const_mul] at h
  simp only [hsink, zero_mul, mul_zero, zero_sub,
    neg_mul, neg_inj] at h
  refine ⟨by simpa only [mul_assoc] using h, ?_⟩
  rw [hNwell]
  field_simp [hρ0.ne', hZ.ne', hRpos.ne', (Real.exp_pos _).ne']
  linear_combination h

/-- A parabolic barrier separates its height from its Gaussian spatial profile. -/
private theorem barrierWeight_eq (β Ea ω x : ℝ) :
    Real.exp (β * (Ea - ω ^ 2 * x ^ 2 / 2)) =
      Real.exp (β * Ea) * boltzWeight (β * ω ^ 2 / 2) x := by
  rw [boltzWeight, ← Real.exp_add]
  congr 1
  ring

private theorem barrierWeight_integrable {β : ℝ} (hβ : 0 < β) (Ea : ℝ) {ω : ℝ} (hω : 0 < ω) :
    Integrable (fun x : ℝ => Real.exp (β * (Ea - ω ^ 2 * x ^ 2 / 2))) := by
  simp_rw [barrierWeight_eq]
  apply Integrable.const_mul
  unfold boltzWeight
  simpa only [neg_mul] using
    (integrable_exp_neg_mul_sq (by positivity : 0 < β * ω ^ 2 / 2))

private theorem barrierWeight_integral (β Ea ω : ℝ) :
    (∫ x : ℝ, Real.exp (β * (Ea - ω ^ 2 * x ^ 2 / 2))) =
      Real.exp (β * Ea) * gaussZ (β * ω ^ 2 / 2) := by
  simp_rw [barrierWeight_eq, integral_const_mul, gaussZ]

private theorem harmonicWellPopulation_eq (C₀ β ω : ℝ) :
    harmonicWellPopulation C₀ β ω = C₀ * gaussZ (β * ω ^ 2 / 2) := by
  have hexp (x : ℝ) : β * ω ^ 2 * x ^ 2 / 2 = β * ω ^ 2 / 2 * x ^ 2 := by ring
  simp only [harmonicWellPopulation, integral_const_mul, gaussZ, boltzWeight, hexp]

private theorem harmonicGaussZ_eq {θ ω : ℝ} (hθ : 0 < θ) (hω : 0 < ω) :
    gaussZ (1 / θ * ω ^ 2 / 2) = Real.sqrt (2 * Real.pi * θ) / ω := by
  rw [gaussZ_eq (by positivity), show Real.pi / (1 / θ * ω ^ 2 / 2) =
    (2 * Real.pi * θ) / ω ^ 2 by field_simp]
  rw [Real.sqrt_div (by positivity), Real.sqrt_sq hω.le]

/-- Whole-line flux balance for a parabolic barrier and a harmonic well at matched fugacity. -/
theorem kramers_harmonic_escape_eq_arrhenius {R T γ ω₀ ωb Ea C₀ J : ℝ} {ρ : ℝ → ℝ}
    (hR : 0 < R) (hT : 0 < T) (hγ : 0 < γ) (hω₀ : 0 < ω₀) (hωb : 0 < ωb) (hC₀ : 0 < C₀)
    (hflux : ∀ x : ℝ, HasSmoluchowskiFlux (R * T / γ) (1 / (R * T)) J
      (fun y => Ea - ωb ^ 2 * y ^ 2 / 2) ρ x)
    (hwell : Tendsto (fun x => ρ x * Real.exp ((1 / (R * T)) * (Ea - ωb ^ 2 * x ^ 2 / 2)))
      atBot (nhds C₀))
    (hsink : Tendsto (fun x => ρ x * Real.exp ((1 / (R * T)) * (Ea - ωb ^ 2 * x ^ 2 / 2)))
      atTop (nhds 0)) :
    J / harmonicWellPopulation C₀ (1 / (R * T)) ω₀ =
      arrhenius (ω₀ * ωb / (2 * Real.pi * γ)) Ea R T := by
  let θ := R * T
  let β := 1 / θ
  let D := θ / γ
  let U (x : ℝ) := Ea - ωb ^ 2 * x ^ 2 / 2
  have hθ : 0 < θ := mul_pos hR hT
  have hβ : 0 < β := one_div_pos.mpr hθ
  have hU : Differentiable ℝ U := by dsimp [U]; fun_prop
  have hf := barrierWeight_integrable hβ Ea hωb
  have balance := integral_of_hasDerivAt_of_tendsto
    (fun x => flux_integratingFactor ((hU x).hasDerivAt) (hflux x))
    (hf.const_mul (-J)) (hwell.const_mul D) (hsink.const_mul D)
  change (∫ x, -J * Real.exp (β * (Ea - ωb ^ 2 * x ^ 2 / 2))) = D * 0 - D * C₀ at balance
  rw [integral_const_mul, barrierWeight_integral, mul_zero, zero_sub, neg_mul, neg_inj] at balance
  change J / harmonicWellPopulation C₀ β ω₀ = _
  rw [harmonicWellPopulation_eq, harmonicGaussZ_eq hθ hω₀]
  rw [harmonicGaussZ_eq hθ hωb] at balance
  have hwidth : 0 < Real.sqrt (2 * Real.pi * θ) := by positivity
  have hwidthSq := Real.sq_sqrt (le_of_lt (by positivity : 0 < 2 * Real.pi * θ))
  change J * (Real.exp (β * Ea) * (Real.sqrt (2 * Real.pi * θ) / ωb)) = D * C₀ at balance
  rw [arrhenius, Real.exp_neg, show Ea / (R * T) = β * Ea by dsimp [β, θ]; ring]
  field_simp [hωb.ne'] at balance
  dsimp [D] at balance
  field_simp [hγ.ne'] at balance
  field_simp [hC₀.ne', hω₀.ne', hwidth.ne', hγ.ne', Real.pi_ne_zero, (Real.exp_pos _).ne']
  apply mul_left_cancel₀ hwidth.ne'
  linear_combination 2 * Real.pi * balance - ωb * C₀ * hwidthSq

/-- The logarithmic temperature slope of the steady escape rate recovers the barrier height. -/
theorem kramers_barrier_activation_energy {R T γ ω₀ ωb Ea C₀ : ℝ}
    {J : ℝ → ℝ} {ρ : ℝ → ℝ → ℝ}
    (hR : 0 < R) (hT : 0 < T) (hγ : 0 < γ) (hω₀ : 0 < ω₀) (hωb : 0 < ωb) (hC₀ : 0 < C₀)
    (hflux : ∀ t > 0, ∀ x : ℝ, HasSmoluchowskiFlux (R * t / γ) (1 / (R * t)) (J t)
      (fun y => Ea - ωb ^ 2 * y ^ 2 / 2) (ρ t) x)
    (hwell : ∀ t > 0, Tendsto (fun x => ρ t x * Real.exp ((1 / (R * t)) * (Ea - ωb ^ 2 * x ^ 2 / 2)))
      atBot (nhds C₀))
    (hsink : ∀ t > 0, Tendsto (fun x => ρ t x * Real.exp ((1 / (R * t)) * (Ea - ωb ^ 2 * x ^ 2 / 2)))
      atTop (nhds 0)) :
    R * T ^ 2 * deriv (fun t => Real.log (J t / harmonicWellPopulation C₀ (1 / (R * t)) ω₀)) T = Ea := by
  let A := ω₀ * ωb / (2 * Real.pi * γ)
  have hA : 0 < A := by dsimp [A]; positivity
  have heq : (fun t => Real.log (J t / harmonicWellPopulation C₀ (1 / (R * t)) ω₀))
      =ᶠ[𝓝 T] fun t => Real.log A - Ea / (R * t) := by
    filter_upwards [lt_mem_nhds hT] with t ht
    rw [kramers_harmonic_escape_eq_arrhenius hR ht hγ hω₀ hωb hC₀
      (hflux t ht) (hwell t ht) (hsink t ht), log_arrhenius hA]
  rw [heq.deriv_eq, ((barrierExponent_hasDerivAt (Ea := Ea) hR hT).const_sub (Real.log A)).deriv]
  field_simp

/-- Moving the lower endpoint of an integrable continuous tail differentiates to minus its density. -/
private theorem tail_hasDerivAt {f : ℝ → ℝ} (hf : Integrable f) (hc : Continuous f) (x : ℝ) :
    HasDerivAt (fun z => ∫ y in Set.Ioi z, f y) (-f x) x := by
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  apply (hd.const_sub (∫ y in Set.Ioi 0, f y)).congr_of_eventuallyEq
  filter_upwards with z
  have h := intervalIntegral.integral_interval_add_Ioi
    (hf.integrableOn (s := Set.Ioi 0)) (hf.integrableOn (s := Set.Ioi z))
  linarith

/-- A Gaussian tail supplies a steady density for the inverted parabolic barrier.
The constant barrier on the unit interval and the Boltzmann tail give the same rate. -/
theorem firstPrinciples_arrhenius_witness :
    (∃ (J : ℝ) (ρ : ℝ → ℝ), 0 < J ∧
      (∀ x, HasSmoluchowskiFlux 1 1 J (fun y => 3 - Real.pi ^ 2 * y ^ 2 / 2) ρ x) ∧
      Tendsto (fun x => ρ x * Real.exp (3 - Real.pi ^ 2 * x ^ 2 / 2)) atBot (𝓝 1) ∧
      Tendsto (fun x => ρ x * Real.exp (3 - Real.pi ^ 2 * x ^ 2 / 2)) atTop (𝓝 0) ∧
      J / harmonicWellPopulation 1 1 2 = arrhenius 1 3 1 1) ∧
    (∃ J : ℝ, (∀ x ∈ Set.Icc (0 : ℝ) 1, HasSmoluchowskiFlux 1 1 J (fun _ => 3)
      (fun y => Real.exp (-3) * (1 - y)) x) ∧
      J / 1 = 1 / (1 * ∫ _ : ℝ in 0..1, Real.exp 3) ∧ J / 1 = Real.exp (-3)) ∧
    thresholdExceedance 1 1 3 ∈ Set.Ioc 0 1 ∧
    1 * thresholdExceedance 1 1 3 = arrhenius 1 3 1 1 ∧ arrhenius 1 3 1 1 = Real.exp (-3) := by
  have ht := arrhenius_of_boltzmann_threshold_integral (A := 1) (Ea := 3)
    (R := 1) (T := 1) zero_lt_one zero_lt_one (by norm_num)
  refine ⟨?_, ?_, ht.1, ht.2, by norm_num [arrhenius]⟩
  · let U (x : ℝ) := 3 - Real.pi ^ 2 * x ^ 2 / 2
    let f x := Real.exp (U x)
    let B := ∫ x : ℝ, f x
    let tail x := ∫ y in Set.Ioi x, f y
    let J := 1 / B
    let ρ x := J * tail x / f x
    have hU : Differentiable ℝ U := by dsimp [U]; fun_prop
    have hc : Continuous f := Real.continuous_exp.comp hU.continuous
    have hf : Integrable f := by
      simpa only [one_mul] using barrierWeight_integrable zero_lt_one 3 Real.pi_pos
    have hB : 0 < B := by
      have h := barrierWeight_integral 1 3 Real.pi
      simp only [one_mul] at h
      change 0 < ∫ x : ℝ, Real.exp (3 - Real.pi ^ 2 * x ^ 2 / 2)
      rw [h]
      exact mul_pos (Real.exp_pos _) (gaussZ_pos (by positivity))
    have hfpos (x : ℝ) : 0 < f x := Real.exp_pos _
    have hflux (x : ℝ) : HasSmoluchowskiFlux 1 1 J U ρ x := by
      have hd : HasDerivAt f (f x * deriv U x) x := (hU x).hasDerivAt.exp
      have hdρ := ((tail_hasDerivAt hf hc x).const_mul J).fun_div hd (hfpos x).ne'
      refine ⟨_, hdρ, ?_⟩
      change -1 * ((J * (-f x) * f x - (J * tail x) * (f x * deriv U x)) / f x ^ 2 +
        1 * deriv U x * (J * tail x / f x)) = J
      field_simp [(hfpos x).ne']
      ring
    have hweighted (x : ℝ) : ρ x * f x = J * tail x := div_mul_cancel₀ _ (hfpos x).ne'
    have htail (x : ℝ) : tail x = B - ∫ y in Set.Iic x, f y := by
      have h := intervalIntegral.integral_Iic_add_Ioi
        (hf.integrableOn (s := Set.Iic x)) (hf.integrableOn (s := Set.Ioi x))
      dsimp [tail, B]
      linarith
    have hleft : Tendsto (fun x => ρ x * f x) atBot (𝓝 1) := by
      simp_rw [hweighted, htail]
      have h := ((tendsto_integral_Iic_zero (f := f) (μ := volume) tendsto_id).const_sub B).const_mul J
      simpa [J, hB.ne'] using h
    have hright : Tendsto (fun x => ρ x * f x) atTop (𝓝 0) := by
      simp_rw [hweighted]
      simpa [tail] using (tendsto_integral_Ioi_zero (f := f) (μ := volume) tendsto_id).const_mul J
    refine ⟨J, ρ, one_div_pos.mpr hB, hflux, hleft, hright, ?_⟩
    have rate := kramers_harmonic_escape_eq_arrhenius
      (R := 1) (T := 1) (γ := 1) (ω₀ := 2) (ωb := Real.pi) (Ea := 3) (C₀ := 1)
      zero_lt_one zero_lt_one zero_lt_one two_pos Real.pi_pos zero_lt_one
      (by simpa using hflux) (by simpa [f, U] using hleft) (by simpa [f, U] using hright)
    simpa [Real.pi_ne_zero] using rate
  · let ρ (x : ℝ) := Real.exp (-3) * (1 - x)
    have hflux (x : ℝ) : HasSmoluchowskiFlux 1 1 (Real.exp (-3)) (fun _ => 3) ρ x := by
      refine ⟨_, (((hasDerivAt_id x).const_sub 1).const_mul (Real.exp (-3))), ?_⟩
      simp
    have hN : (1 : ℝ) = ρ 0 * Real.exp (1 * 3) * 1 := by
      simp [ρ, Real.exp_neg]
    have h := kramers_steady_flux_integral (x0 := 0) (x1 := 1) zero_le_one continuousOn_const
      (fun x _ => by simpa using hasDerivAt_const x (3 : ℝ))
      (fun x _ => hflux x) (by simp [ρ]) hN (by simp [ρ, Real.exp_pos]) zero_lt_one
      (by simp [Real.exp_pos])
    exact ⟨Real.exp (-3), fun x _ => hflux x, by simpa using h.2, div_one _⟩

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨1, zero_lt_one, 3, by norm_num, 1, zero_lt_one, 1, zero_lt_one⟩⟩

end
end ChemPaperLib.Kinetics.ArrheniusLaw
