import ChemPaperLib.NuclearAndRadiochemistry.DecayChains
import Mathlib.Probability.Distributions.Exponential

/-!
# Narrow-beam photon attenuation

At a single photon energy, a homogeneous absorber removes uncollided photons
at a constant rate per unit path length. Scattered photons do not re-enter
the beam. The initial-value problem is imposed only at nonnegative depths.
For mixtures the component interaction areas add and the density is shared.

Reference: Knoll, Radiation Detection and Measurement, 4th ed., Ch. 2.
-/

namespace ChemPaperLib.NuclearAndRadiochemistry.RadiationAttenuation

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

noncomputable section

/-- Local balance of uncollided photons at physical depths. -/
def Attenuates (mu : ℝ) (beam : ℝ → ℝ) : Prop :=
  ∀ x, 0 ≤ x → HasDerivAt beam (-mu * beam x) x

/-- A homogeneous absorber with positive attenuation and incident intensity. -/
structure ModelAssumptions where
  mu : ℝ
  beam : ℝ → ℝ
  mu_pos : 0 < mu
  incident_pos : 0 < beam 0
  balance : Attenuates mu beam

/-- The exponential profile realizes the balance law and entrance condition. -/
theorem exponential_solves_balance {mu : ℝ} (hmu : 0 < mu) (incident : ℝ) :
    let beam := fun x => incident * Real.exp (-(mu * x))
    beam 0 = incident ∧ Attenuates mu beam := by
  have profile : (fun x => incident * Real.exp (-(mu * x))) =
      DecayChains.batemanN1 mu incident := by
    funext x
    simp [DecayChains.batemanN1, neg_mul]
  refine ⟨by simp, ?_⟩
  rw [profile]
  exact fun x _ => DecayChains.hasDerivAt_batemanN1 hmu incident x

/-- The integrating factor is constant, fixing every solution by its entrance value. -/
theorem intensity_eq_exponential {mu : ℝ} {beam : ℝ → ℝ} (h : Attenuates mu beam)
    {x : ℝ} (hx : 0 ≤ x) : beam x = beam 0 * Real.exp (-(mu * x)) := by
  let weighted := fun t => beam t * Real.exp (mu * t)
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt weighted 0 t := by
    have he : HasDerivAt (fun s : ℝ => Real.exp (mu * s)) (Real.exp (mu * t) * mu) t := by
      simpa using ((hasDerivAt_id t).const_mul mu).exp
    convert (h t ht).mul he using 1
    ring
  have hc : weighted x = weighted 0 :=
    constant_of_has_deriv_right_zero (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt)
      (fun t ht => (hd t ht.1).hasDerivWithinAt) x (right_mem_Icc.mpr hx)
  simp only [weighted, mul_zero, Real.exp_zero, mul_one] at hc
  rw [Real.exp_neg, ← div_eq_mul_inv, eq_div_iff (Real.exp_pos _).ne']
  exact hc

theorem intensity_strictAntiOn {mu : ℝ} {beam : ℝ → ℝ} (h : Attenuates mu beam)
    (hmu : 0 < mu) (h0 : 0 < beam 0) : StrictAntiOn beam (Ici 0) := by
  intro x hx y hy hxy
  rw [intensity_eq_exponential h hy, intensity_eq_exponential h hx]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_left hxy hmu))) h0

/-- Inverting a measured reduction factor determines its unique depth. -/
theorem reduction_depth_iff {mu factor x : ℝ} {beam : ℝ → ℝ} (h : Attenuates mu beam)
    (hmu : 0 < mu) (h0 : 0 < beam 0) (hf : 0 < factor) (hx : 0 ≤ x) :
    beam x = beam 0 / factor ↔ x = Real.log factor / mu := by
  rw [intensity_eq_exponential h hx, div_eq_mul_inv, Real.exp_neg,
    mul_right_inj' h0.ne', inv_inj, ← Real.exp_log hf, Real.exp_eq_exp, Real.log_exp,
    eq_div_iff hmu.ne', mul_comm mu]

theorem half_value_layer_iff {mu x : ℝ} {beam : ℝ → ℝ} (h : Attenuates mu beam)
    (hmu : 0 < mu) (h0 : 0 < beam 0) (hx : 0 ≤ x) :
    beam x = beam 0 / 2 ↔ x = Real.log 2 / mu :=
  reduction_depth_iff h hmu h0 (by norm_num) hx

theorem tenth_value_layer_iff {mu x : ℝ} {beam : ℝ → ℝ} (h : Attenuates mu beam)
    (hmu : 0 < mu) (h0 : 0 < beam 0) (hx : 0 ≤ x) :
    beam x = beam 0 / 10 ↔ x = Real.log 10 / mu :=
  reduction_depth_iff h hmu h0 (by norm_num) hx

/-- The CDF is the probability of a first interaction by the given depth. -/
theorem interaction_probability {mu x : ℝ} (hmu : 0 < mu) (hx : 0 ≤ x) :
    cdf (expMeasure mu) x = 1 - Real.exp (-(mu * x)) := by
  simp [cdf_expMeasure_eq hmu, hx]

theorem interaction_probability_eq_loss {mu x : ℝ} {beam : ℝ → ℝ} (h : Attenuates mu beam)
    (hmu : 0 < mu) (h0 : 0 < beam 0) (hx : 0 ≤ x) :
    cdf (expMeasure mu) x = 1 - beam x / beam 0 := by
  rw [interaction_probability hmu hx, intensity_eq_exponential h hx]
  field_simp

/-- The rate of loss of normalized intensity is the free-path density. -/
theorem loss_hasDerivAt_density {mu x : ℝ} {beam : ℝ → ℝ} (h : Attenuates mu beam)
    (h0 : 0 < beam 0) (hx : 0 ≤ x) :
    HasDerivAt (fun t => 1 - beam t / beam 0) (exponentialPDFReal mu x) x := by
  convert (((h x hx).div_const (beam 0)).const_sub 1) using 1
  simp [exponentialPDFReal, gammaPDFReal, hx, intensity_eq_exponential h hx]
  field_simp

/-- The first moment of the path density is a scaled Gamma integral of shape two. -/
theorem free_path_density_first_moment {mu : ℝ} (hmu : 0 < mu) :
    (∫ x : ℝ in Ioi 0, x * (mu * Real.exp (-(mu * x)))) = 1 / mu := by
  have hg := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hmu
  have hg2 : Real.Gamma 2 = 1 := by simp
  rw [hg2, mul_one] at hg
  norm_num at hg
  simp_rw [show ∀ x : ℝ, x * (mu * Real.exp (-(mu * x))) =
    mu * (x * Real.exp (-(mu * x))) from fun x => by ring]
  rw [integral_const_mul, hg]
  field_simp

/-- Expected distance to first interaction under the exponential probability law. -/
theorem mean_free_path {mu : ℝ} (hmu : 0 < mu) :
    (∫ x : ℝ, x ∂expMeasure mu) = 1 / mu := by
  change (∫ x : ℝ, x ∂volume.withDensity (exponentialPDF mu)) = _
  have hm : Measurable (exponentialPDF mu) :=
    ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal mu)
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ici 0) (fun x hx => by
    simp [exponentialPDF_of_neg (lt_of_not_ge hx)]), integral_Ici_eq_integral_Ioi]
  refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_))
    (free_path_density_first_moment hmu)
  rw [exponentialPDF_of_nonneg hx.le, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm]

/-- Component interaction areas add. At common density, dividing area by
sample volume gives the mass-weighted mean of the pure linear coefficients. -/
theorem mixture_coefficient_mass_weighted {n : ℕ} (mass : Fin n → ℝ≥0)
    (massCoeff linear : Fin n → ℝ) {vol rho mix : ℝ} (hv : 0 < vol) (hr : 0 < rho)
    (hmass : ∑ i, (mass i : ℝ) = rho * vol)
    (hpure : ∀ i, linear i = rho * massCoeff i)
    (harea : mix * vol = ∑ i, (mass i : ℝ) * massCoeff i) :
    mix = ∑ i, ((mass i : ℝ) / (∑ j, (mass j : ℝ))) * linear i := by
  rw [hmass, ← mul_left_inj' hv.ne', Finset.sum_mul, harea]
  apply Finset.sum_congr rfl
  intro i _
  rw [hpure]
  field_simp

theorem homogeneous_layers {mu x y : ℝ} {beam : ℝ → ℝ} (h : Attenuates mu beam)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    beam (x + y) = beam x * Real.exp (-(mu * y)) := by
  rw [intensity_eq_exponential h (add_nonneg hx hy), intensity_eq_exponential h hx,
    mul_add, neg_add, Real.exp_add, mul_assoc]

/-- Each exit intensity supplies the next layer's entrance condition. -/
theorem two_layer_intensity {mu nu x y : ℝ} {first second : ℝ → ℝ}
    (hf : Attenuates mu first) (hs : Attenuates nu second) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (join : second 0 = first x) :
    second y = first 0 * Real.exp (-(mu * x + nu * y)) := by
  rw [intensity_eq_exponential hs hy, join, intensity_eq_exponential hf hx,
    neg_add, Real.exp_add, mul_assoc]

/-- For any finite stack, the optical depths of successive layers add. -/
theorem multilayer_optical_depth (mu width : ℕ → ℝ) (beam : ℕ → ℝ → ℝ) (n : ℕ)
    (h : ∀ i < n, Attenuates (mu i) (beam i)) (hw : ∀ i < n, 0 ≤ width i)
    (join : ∀ i < n, beam (i + 1) 0 = beam i (width i)) :
    beam n 0 = beam 0 0 * Real.exp (-(∑ i ∈ Finset.range n, mu i * width i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
      (fun i hi => hw i (Nat.lt_succ_of_lt hi)) (fun i hi => join i (Nat.lt_succ_of_lt hi))
    rw [join n (Nat.lt_succ_self n), intensity_eq_exponential (h n (Nat.lt_succ_self n))
      (hw n (Nat.lt_succ_self n)), prev, Finset.sum_range_succ, neg_add, Real.exp_add, mul_assoc]

theorem modelAssumptions_bridge (m : ModelAssumptions) :
    StrictAntiOn m.beam (Ici 0) ∧
    (∀ x, 0 ≤ x → cdf (expMeasure m.mu) x = 1 - m.beam x / m.beam 0) ∧
    (∫ x : ℝ, x ∂expMeasure m.mu) = 1 / m.mu :=
  ⟨intensity_strictAntiOn m.balance m.mu_pos m.incident_pos,
   fun _ hx => interaction_probability_eq_loss m.balance m.mu_pos m.incident_pos hx,
   mean_free_path m.mu_pos⟩

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨{
    mu := 1
    beam := fun x => 1 * Real.exp (-(1 * x))
    mu_pos := zero_lt_one
    incident_pos := by simp
    balance := (exponential_solves_balance zero_lt_one 1).2 }⟩

end ChemPaperLib.NuclearAndRadiochemistry.RadiationAttenuation
