import ChemPaperLib.ChemicalEngineering.Reactors
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Probability.Moments.Variance

/-!
# Residence time distributions of ideal reactors

At steady volumetric flow and constant density, a non-reacting, non-adsorbing
tracer leaves a perfectly mixed vessel at the bulk concentration. A unit pulse
sets the initial tracer inventory to one. Plug flow transports each inlet
arrival by a fixed delay. A series of mixed tanks convolves their individual
exit-time densities on nonnegative elapsed times.

Reference: P. V. Danckwerts, Continuous flow systems: distribution of
residence times, Chemical Engineering Science 2 (1953), 1-13.
-/

namespace ChemPaperLib.ChemicalEngineering.ResidenceTimeDistribution

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology

noncomputable section

/-- Density with respect to elapsed time on the positive half-line. -/
def residenceMeasure (density : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun t => ENNReal.ofReal (density t))

/-- The single-tank density on nonnegative elapsed times. -/
def cstrDensity (τ t : ℝ) : ℝ := Real.exp (-t / τ) / τ

/-- A unit initial inventory and the post-injection tracer material balance. -/
structure ModelAssumptions where
  volume : ℝ
  flow : ℝ
  volume_pos : 0 < volume
  flow_pos : 0 < flow
  concentration : ℝ → ℝ
  slope : ℝ → ℝ
  initial : volume * concentration 0 = 1
  derivative : ∀ t ∈ Ici 0, HasDerivWithinAt concentration (slope t) (Ici 0) t
  balance : ∀ t ∈ Ici 0, volume * slope t = -(flow * concentration t)

/-- The integrating factor turns the material balance into conservation of
weighted inventory. The measured exit flux therefore has exponential density. -/
theorem cstr_from_balance {V v : ℝ} {C D : ℝ → ℝ} (hV : 0 < V) (hv : 0 < v)
    (hinit : V * C 0 = 1)
    (hd : ∀ t ∈ Ici 0, HasDerivWithinAt C (D t) (Ici 0) t)
    (hbal : ∀ t ∈ Ici 0, V * D t = -(v * C t)) {t : ℝ} (ht : 0 ≤ t) :
    v * C t = cstrDensity (V / v) t := by
  let r := v / V
  have hfactor (x : ℝ) (hx : 0 ≤ x) :
      HasDerivWithinAt (fun s => C s * Real.exp (s * r)) 0 (Ici 0) x := by
    apply ((hd x hx).mul (((hasDerivAt_id x).mul_const r).exp.hasDerivWithinAt)).congr_deriv
    dsimp
    have h : D x + C x * r = 0 := by
      dsimp [r]
      field_simp
      linarith [hbal x hx]
    linear_combination Real.exp (x * r) * h
  have hc : ContinuousOn (fun s => C s * Real.exp (s * r)) (Icc 0 t) :=
    fun x hx => (hfactor x hx.1).continuousWithinAt.mono Icc_subset_Ici_self
  have h := constant_of_has_deriv_right_zero hc
    (fun x hx => (hfactor x hx.1).mono (Ici_subset_Ici.mpr hx.1)) t (right_mem_Icc.mpr ht)
  simp only [zero_mul, Real.exp_zero, mul_one] at h
  have hex : -t / (V / v) = -(t * r) := by dsimp [r]; field_simp
  rw [cstrDensity, hex, Real.exp_neg]
  field_simp [Real.exp_ne_zero] at ⊢
  linear_combination V * h + hinit

theorem cstr_cumulative {τ : ℝ} {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, cstrDensity τ s) = 1 - Real.exp (-t / τ) := by
  have hd (x : ℝ) : HasDerivAt (fun s : ℝ => -Real.exp (-s / τ)) (cstrDensity τ x) x := by
    apply (((hasDerivAt_id x).neg.div_const τ).exp.neg).congr_deriv
    simp [cstrDensity, div_eq_mul_inv]
  simpa [sub_eq_add_neg, add_comm] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (f := fun s : ℝ => -Real.exp (-s / τ)) (by fun_prop) (fun x _ => hd x)
    ((show Continuous (cstrDensity τ) by unfold cstrDensity; fun_prop).intervalIntegrable 0 t)

/-- Transport of the unit inlet pulse and response to an arbitrary inlet history. -/
theorem pfr_delay (τ : ℝ) (inlet : ℝ → ℝ) (t : ℝ) :
    (Measure.dirac (0 : ℝ)).map (fun s => s + τ) = Measure.dirac τ ∧
      (∫ s, inlet (t - s) ∂Measure.dirac τ) = inlet (t - τ) := by
  simp [Measure.map_dirac]

theorem pfr_mean (τ : ℝ) : (∫ t, t ∂Measure.dirac τ) = τ := integral_dirac _ _

theorem pfr_variance (τ : ℝ) : variance id (Measure.dirac τ) = 0 := by
  simp [variance_eq_integral (X := (id : ℝ → ℝ)) measurable_id.aemeasurable]

/-- With a fixed per-stage rate, index zero is the first tank. The next tank
adds one causal convolution. Only values at nonnegative times enter the law. -/
def tankConvolution (r : ℝ) : ℕ → ℝ → ℝ
  | 0, t => r * Real.exp (-(r * t))
  | k + 1, t => ∫ s in (0 : ℝ)..t,
      tankConvolution r k s * (r * Real.exp (-(r * (t - s))))

/-- A cascade with fixed total space time. The physical domain is n >= 1. -/
def seriesDensity (τ : ℝ) (n : ℕ) := tankConvolution (n / τ) (n - 1)

private theorem convolution_formula (r : ℝ) (k : ℕ) (t : ℝ) :
    tankConvolution r k t =
      (r ^ (k + 1) / k.factorial) * t ^ k * Real.exp (-(r * t)) := by
  induction k generalizing t with
  | zero => simp [tankConvolution]
  | succ k ih =>
    let a := r ^ (k + 1) / k.factorial * r * Real.exp (-(r * t))
    have hf (s : ℝ) : tankConvolution r k s * (r * Real.exp (-(r * (t - s)))) =
        a * s ^ k := by
      rw [ih]
      dsimp [a]
      rw [show -(r * t) = -(r * s) + -(r * (t - s)) by ring, Real.exp_add]
      ring
    simp only [tankConvolution, hf, intervalIntegral.integral_const_mul, integral_pow,
      zero_pow (Nat.succ_ne_zero k), sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    dsimp [a]
    rw [pow_succ r (k + 1)]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

theorem series_erlang {n : ℕ} (hn : 1 ≤ n) (τ t : ℝ) :
    seriesDensity τ n t =
      (n / τ) ^ n * t ^ (n - 1) * Real.exp (-(n * t) / τ) / (n - 1).factorial := by
  unfold seriesDensity
  rw [convolution_formula, Nat.sub_add_cancel hn, show -((n / τ) * t) = -(n * t) / τ by ring]
  ring

theorem series_one_eq_cstr (τ : ℝ) : seriesDensity τ 1 = cstrDensity τ := by
  funext t
  rw [series_erlang (by decide)]
  simp [cstrDensity, div_eq_mul_inv, mul_comm]

private theorem gamma_monomial {r : ℝ} (hr : 0 < r) (k : ℕ) :
    (∫ t : ℝ in Ioi 0, t ^ k * Real.exp (-(r * t))) =
      (1 / r) ^ (k + 1) * k.factorial := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (by positivity) hr
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, ← Nat.cast_succ] at h
  simpa only [Real.rpow_natCast] using h

private theorem convolution_moment {r : ℝ} (hr : 0 < r) (k j : ℕ) :
    (∫ t, t ^ j ∂residenceMeasure (tankConvolution r k)) =
      ((k + j).factorial : ℝ) / k.factorial / r ^ j := by
  have hm : Measurable (tankConvolution r k) := by
    simp_rw [show tankConvolution r k = _ from funext (convolution_formula r k)]
    fun_prop
  unfold residenceMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ t : ℝ in Ioi 0, (r ^ (k + 1) / k.factorial) *
          (t ^ (k + j) * Real.exp (-(r * t))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [convolution_formula, ENNReal.toReal_ofReal (by have := ht.out; positivity), smul_eq_mul,
        pow_add]
      ring
    _ = _ := by
      rw [integral_const_mul, gamma_monomial hr, one_div, inv_pow,
        show k + j + 1 = (k + 1) + j by omega, pow_add]
      field_simp
      ring

private theorem integral_density (d : ℝ → ℝ) (hm : Measurable d)
    (hp : ∀ t ∈ Ioi 0, 0 ≤ d t) :
    (∫ _, (1 : ℝ) ∂residenceMeasure d) = ∫ t in Ioi 0, d t := by
  unfold residenceMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by simp [hp t ht]

theorem series_normalization {τ : ℝ} (hτ : 0 < τ) {n : ℕ} (hn : 1 ≤ n) :
    (∫ t in Ioi 0, seriesDensity τ n t) = 1 ∧
      IsProbabilityMeasure (residenceMeasure (seriesDensity τ n)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h : (∫ _, (1 : ℝ) ∂residenceMeasure (seriesDensity τ n)) = 1 := by
    simpa [seriesDensity, Nat.factorial_ne_zero] using convolution_moment (div_pos hn' hτ) (n - 1) 0
  have hm : Measurable (seriesDensity τ n) := by
    rw [show seriesDensity τ n = _ from funext (series_erlang hn τ)]
    fun_prop
  have hp (t : ℝ) (ht : t ∈ Ioi 0) : 0 ≤ seriesDensity τ n t := by
    rw [series_erlang hn]
    have := ht.out
    positivity
  refine ⟨(integral_density _ hm hp).symm.trans h, isProbabilityMeasure_iff_real.mpr ?_⟩
  simpa [integral_const] using h

private theorem series_moment {τ : ℝ} (hτ : 0 < τ) (k j : ℕ) :
    (∫ t, t ^ j ∂residenceMeasure (seriesDensity τ (k + 1))) =
      ((k + j).factorial : ℝ) / k.factorial / (((k : ℝ) + 1) / τ) ^ j := by
  simpa only [seriesDensity, Nat.add_sub_cancel, Nat.cast_succ] using
    convolution_moment (r := ((k : ℝ) + 1) / τ) (by positivity) k j

theorem series_mean {τ : ℝ} (hτ : 0 < τ) {n : ℕ} (hn : 1 ≤ n) :
    (∫ t, t ∂residenceMeasure (seriesDensity τ n)) = τ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h := series_moment hτ k 1
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ] at h
  simp only [pow_one] at h
  rw [h]
  field_simp

private theorem variance_from_moments {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b : ℝ} (h1 : (∫ t, t ∂μ) = a) (h2 : (∫ t, t ^ 2 ∂μ) = b) (hb : 0 < b) :
    variance id μ = b - a ^ 2 := by
  have hi : Integrable (fun t : ℝ => t ^ 2) μ := .of_integral_ne_zero (h2.trans_gt hb).ne'
  have hmem := (memLp_two_iff_integrable_sq (f := (id : ℝ → ℝ))
    measurable_id.aestronglyMeasurable).2 hi
  rw [variance_eq_sub hmem]
  change (∫ t, t ^ 2 ∂μ) - (∫ t, t ∂μ) ^ 2 = _
  rw [h1, h2]

theorem series_variance {τ : ℝ} (hτ : 0 < τ) {n : ℕ} (hn : 1 ≤ n) :
    variance id (residenceMeasure (seriesDensity τ n)) = τ ^ 2 / n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have : IsProbabilityMeasure (residenceMeasure (seriesDensity τ (k + 1))) :=
    (series_normalization hτ hn).2
  rw [variance_from_moments (series_mean hτ hn) (series_moment hτ k 2) (by positivity),
    Nat.factorial_succ (k + 1), Nat.factorial_succ k]
  push_cast
  field_simp
  ring

theorem cstr_normalization {τ : ℝ} (hτ : 0 < τ) :
    (∫ t in Ioi 0, cstrDensity τ t) = 1 ∧ IsProbabilityMeasure (residenceMeasure (cstrDensity τ)) := by
  simpa only [series_one_eq_cstr] using series_normalization hτ (n := 1) le_rfl

theorem cstr_mean {τ : ℝ} (hτ : 0 < τ) :
    (∫ t, t ∂residenceMeasure (cstrDensity τ)) = τ := by
  simpa only [series_one_eq_cstr] using series_mean hτ (n := 1) le_rfl

theorem cstr_variance {τ : ℝ} (hτ : 0 < τ) :
    variance id (residenceMeasure (cstrDensity τ)) = τ ^ 2 := by
  simpa [series_one_eq_cstr] using series_variance hτ (n := 1) le_rfl

theorem series_variance_strictAnti {τ : ℝ} (hτ : 0 < τ) :
    StrictAntiOn (fun n : ℕ => variance id (residenceMeasure (seriesDensity τ n))) (Ici 1) := by
  intro m hm n hn hmn
  dsimp
  rw [series_variance hτ hm, series_variance hτ hn]
  exact div_lt_div_of_pos_left (by positivity) (by exact_mod_cast hm.out) (by exact_mod_cast hmn)

theorem series_variance_tendsto {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n : ℕ => variance id (residenceMeasure (seriesDensity τ n))) atTop (𝓝 0) := by
  apply (tendsto_const_div_atTop_nhds_zero_nat (τ ^ 2)).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn using (series_variance hτ hn).symm

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    (∀ t ∈ Ici 0, M.flow * M.concentration t = cstrDensity (M.volume / M.flow) t) ∧
      (∫ t, t ∂residenceMeasure (cstrDensity (M.volume / M.flow))) = M.volume / M.flow ∧
      variance id (residenceMeasure (cstrDensity (M.volume / M.flow))) = (M.volume / M.flow) ^ 2 :=
  ⟨fun _ ht => cstr_from_balance M.volume_pos M.flow_pos M.initial M.derivative M.balance ht,
    cstr_mean (div_pos M.volume_pos M.flow_pos), cstr_variance (div_pos M.volume_pos M.flow_pos)⟩

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions := by
  refine ⟨{ volume := 1, flow := 1
            volume_pos := zero_lt_one, flow_pos := zero_lt_one
            concentration := fun t => Real.exp (-t)
            slope := fun t => -Real.exp (-t)
            initial := by simp
            derivative := ?_, balance := fun _ _ => by simp }⟩
  intro t _
  simpa using (hasDerivAt_id t).neg.exp.hasDerivWithinAt

end ChemPaperLib.ChemicalEngineering.ResidenceTimeDistribution
