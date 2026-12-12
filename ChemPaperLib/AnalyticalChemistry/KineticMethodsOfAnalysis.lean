import ChemPaperLib.NuclearAndRadiochemistry.RadiocarbonDating
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Kinetic methods of analysis

A homogeneous analyte at constant temperature reacts with excess reagent. The
effective rate constant stays positive and independent of the initial loading.
The differential law applies from the start, without an induction period or
nonlinear enzyme kinetics. One unit of consumed analyte yields one unit of
product. Detector readings are baseline-corrected and linear in product.

At fixed time the calibration in initial concentration is exact at every
conversion. The small-conversion approximation concerns the use of an average
rate in place of the initial tangent. For a mixture, two readings at t and 2t
resolve two independent components with different rate constants.
-/

namespace ChemPaperLib.AnalyticalChemistry.KineticMethodsOfAnalysis

noncomputable section

open Filter Set
open scoped Topology

/-- The trajectory satisfies a constant-coefficient depletion law. Time zero is
the initial sample, and reported measurements use nonnegative times. -/
structure ModelAssumptions where
  k : ℝ
  c : ℝ → ℝ
  k_pos : 0 < k
  initial_nonneg : 0 ≤ c 0
  ode : ∀ t, HasDerivAt c (-k * c t) t

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions := by
  refine ⟨⟨1, fun t => Real.exp (-t), zero_lt_one, (Real.exp_pos _).le, fun t => ?_⟩⟩
  simpa using (hasDerivAt_id t).neg.exp

/-- Product concentration measured from the initial baseline. -/
def change (m : ModelAssumptions) (t : ℝ) : ℝ := m.c 0 - m.c t

private theorem integratingFactor (m : ModelAssumptions) (t : ℝ) :
    m.c t * Real.exp (m.k * t) = m.c 0 := by
  have hd (s : ℝ) : HasDerivAt (fun u => m.c u * Real.exp (m.k * u)) 0 s := by
    have he : HasDerivAt (fun u => Real.exp (m.k * u)) (Real.exp (m.k * s) * m.k) s := by
      simpa using ((hasDerivAt_id s).const_mul m.k).exp
    convert (m.ode s).mul he using 1
    ring
  simpa using is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0

/-- The integrating factor solves the initial-value problem for any trajectory. -/
theorem concentration_eq_exp (m : ModelAssumptions) (t : ℝ) :
    m.c t = m.c 0 * Real.exp (-(m.k * t)) := by
  rw [Real.exp_neg, ← div_eq_mul_inv, eq_div_iff (Real.exp_pos _).ne']
  exact integratingFactor m t

private theorem change_hasDerivAt (m : ModelAssumptions) (t : ℝ) :
    HasDerivAt (change m) (m.k * m.c t) t := by
  unfold change
  simpa using (m.ode t).const_sub (m.c 0)

/-- The initial tangent has the same positive calibration coefficient k for all loadings. -/
theorem initialRate_eq (m : ModelAssumptions) : deriv (change m) 0 = m.k * m.c 0 :=
  (change_hasDerivAt m 0).deriv

/-- The fraction converted at a given rate and time. -/
def conversion (k t : ℝ) : ℝ := 1 - Real.exp (-(k * t))

/-- Fixed-time product concentration is exactly proportional to the initial loading. -/
theorem fixedTime_change (m : ModelAssumptions) (t : ℝ) :
    change m t = m.c 0 * conversion m.k t := by
  unfold change conversion
  rw [concentration_eq_exp m t]
  ring

theorem fixedTime_slope_bounds {k t : ℝ} (hk : 0 < k) (ht : 0 < t) :
    0 < conversion k t ∧ conversion k t < 1 := by
  exact ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hk ht))),
    sub_lt_self _ (Real.exp_pos _)⟩

/-- A detector with positive sensitivity has a positive fixed-time calibration slope. -/
theorem fixedTime_detector (m : ModelAssumptions) {gain t : ℝ} (hg : 0 < gain) (ht : 0 < t) :
    gain * change m t = (gain * conversion m.k t) * m.c 0 ∧ 0 < gain * conversion m.k t := by
  exact ⟨by rw [fixedTime_change]; ring, mul_pos hg (fixedTime_slope_bounds m.k_pos ht).1⟩

/-- The difference between the initial tangent and the measured secant rate. -/
def rateBias (m : ModelAssumptions) (t : ℝ) : ℝ := deriv (change m) 0 - change m t / t

theorem fixedTime_underestimates_initialRate (m : ModelAssumptions) (hc : 0 < m.c 0)
    {t : ℝ} (ht : 0 < t) : 0 < rateBias m t := by
  rw [rateBias, sub_pos, div_lt_iff₀ ht, initialRate_eq, fixedTime_change]
  unfold conversion
  have h := Real.one_sub_lt_exp_neg (mul_pos m.k_pos ht).ne'
  nlinarith only [mul_pos hc (sub_pos.mpr h)]

private theorem rateBias_hasDerivAt (m : ModelAssumptions) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (rateBias m) ((change m t - m.k * m.c t * t) / t ^ 2) t := by
  unfold rateBias
  convert (((change_hasDerivAt m t).div (hasDerivAt_id t) ht).const_sub
    (deriv (change m) 0)) using 1
  · rfl
  · simp only [id_eq, mul_one]
    ring

/-- The rate bias grows strictly with conversion in a nonblank sample. -/
theorem rateBias_lt_of_change_lt (m : ModelAssumptions) (hc : 0 < m.c 0)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : change m s < change m t) :
    rateBias m s < rateBias m t := by
  have hst : s < t := by
    contrapose! h
    rw [fixedTime_change, fixedTime_change]
    unfold conversion
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h m.k_pos.le))) _) hc.le
  apply strictMonoOn_of_deriv_pos (D := Ioi 0) (convex_Ioi 0)
    (fun x hx => (rateBias_hasDerivAt m (ne_of_gt hx)).continuousAt.continuousWithinAt) ?_ hs ht hst
  intro x hx
  have hx' : 0 < x := interior_subset hx
  rw [(rateBias_hasDerivAt m hx'.ne').deriv]
  apply div_pos _ (sq_pos_of_pos hx')
  have hcx : 0 < m.c x := by rw [concentration_eq_exp]; positivity
  have hgap := mul_lt_mul_of_pos_left (Real.add_one_lt_exp (mul_pos m.k_pos hx').ne') hcx
  rw [integratingFactor] at hgap
  unfold change
  linarith only [show m.c x * (m.k * x + 1) = m.k * m.c x * x + m.c x by ring, hgap]

theorem rateBias_tendsto_zero (m : ModelAssumptions) :
    Tendsto (rateBias m) (𝓝[>] 0) (𝓝 0) := by
  have h := (change_hasDerivAt m 0).tendsto_slope_zero_right
  have hs : Tendsto (fun t => change m t / t) (𝓝[>] 0) (𝓝 (m.k * m.c 0)) := by
    simpa [change, smul_eq_mul, div_eq_inv_mul] using h
  unfold rateBias
  simpa [initialRate_eq] using
    (tendsto_const_nhds (x := m.k * m.c 0) (f := 𝓝[>] (0 : ℝ))).sub hs

/-- A product threshold between zero and the initial loading has one positive hitting time. -/
theorem variableTime_threshold (m : ModelAssumptions) {p : ℝ} (hp : 0 < p) (hp0 : p < m.c 0) :
    let T := Real.log (m.c 0 / (m.c 0 - p)) / m.k
    0 < T ∧ ∀ t, change m t = p ↔ t = T := by
  dsimp only
  have hr := sub_pos.mpr hp0
  have hc := hp.trans hp0
  have hratio := div_pos hc hr
  constructor
  · exact div_pos (Real.log_pos ((one_lt_div hr).mpr (sub_lt_self _ hp))) m.k_pos
  intro t
  constructor
  · intro hit
    have rem : m.c 0 - p = m.c 0 * Real.exp (-(m.k * t)) := by
      rw [← concentration_eq_exp, ← hit, change]
      ring
    rw [rem]
    exact (ChemPaperLib.NuclearAndRadiochemistry.RadiocarbonDating.age_activity hc m.k_pos).symm
  · rintro rfl
    rw [change, concentration_eq_exp m (Real.log (m.c 0 / (m.c 0 - p)) / m.k)]
    rw [show m.k * (Real.log (m.c 0 / (m.c 0 - p)) / m.k) = Real.log (m.c 0 / (m.c 0 - p)) by
      field_simp [m.k_pos.ne'], Real.exp_neg, Real.exp_log hratio]
    field_simp
    ring

theorem variableTime_recover_initial (m : ModelAssumptions) {t p : ℝ} (ht : 0 < t)
    (hit : change m t = p) : m.c 0 = p / conversion m.k t := by
  rw [eq_div_iff (fixedTime_slope_bounds m.k_pos ht).1.ne', ← fixedTime_change, hit]

/-- Additive product reading in concentration units for two independent analytes. -/
def mixture (a b : ModelAssumptions) (t : ℝ) : ℝ := change a t + change b t

theorem mixture_initialRate (a b : ModelAssumptions) :
    deriv (mixture a b) 0 = a.k * a.c 0 + b.k * b.c 0 :=
  ((change_hasDerivAt a 0).add (change_hasDerivAt b 0)).deriv

theorem mixture_fixedTime (a b : ModelAssumptions) (t : ℝ) :
    mixture a b t = conversion a.k t * a.c 0 + conversion b.k t * b.c 0 := by
  rw [mixture, fixedTime_change, fixedTime_change]
  ring

/-- Determinant of the two calibration rows at t and 2t. -/
def calibrationDet (ka kb t : ℝ) : ℝ :=
  conversion ka t * conversion kb (2 * t) - conversion kb t * conversion ka (2 * t)

private theorem conversion_double (k t : ℝ) :
    conversion k (2 * t) = conversion k t * (1 + Real.exp (-(k * t))) := by
  unfold conversion
  rw [show -(k * (2 * t)) = -(k * t) + -(k * t) by ring, Real.exp_add]
  ring

theorem mixture_determinant_ne_zero {ka kb t : ℝ} (ha : 0 < ka) (hb : 0 < kb)
    (hk : ka ≠ kb) (ht : 0 < t) : calibrationDet ka kb t ≠ 0 := by
  have he : Real.exp (-(kb * t)) ≠ Real.exp (-(ka * t)) := by
    intro h
    exact hk ((mul_right_cancel₀ ht.ne' (neg_inj.mp (Real.exp_injective h))).symm)
  have fac : calibrationDet ka kb t =
      conversion ka t * conversion kb t * (Real.exp (-(kb * t)) - Real.exp (-(ka * t))) := by
    rw [calibrationDet, conversion_double, conversion_double]
    ring
  rw [fac]
  exact mul_ne_zero (mul_ne_zero (fixedTime_slope_bounds ha ht).1.ne'
    (fixedTime_slope_bounds hb ht).1.ne') (sub_ne_zero.mpr he)

/-- Two timed measurements determine both initial concentrations by elimination. -/
theorem mixture_recover_both (a b : ModelAssumptions) (hk : a.k ≠ b.k) {t : ℝ} (ht : 0 < t) :
    a.c 0 = (mixture a b t * conversion b.k (2 * t) - mixture a b (2 * t) * conversion b.k t) /
      calibrationDet a.k b.k t ∧
    b.c 0 = (conversion a.k t * mixture a b (2 * t) - conversion a.k (2 * t) * mixture a b t) /
      calibrationDet a.k b.k t := by
  have hn := mixture_determinant_ne_zero a.k_pos b.k_pos hk ht
  constructor <;> apply (eq_div_iff hn).mpr <;> simp only [mixture_fixedTime, calibrationDet] <;> ring

/-- Equal-rate components with the same total loading give identical timed readings. -/
theorem mixture_equalRates (a b u v : ModelAssumptions) (hb : b.k = a.k)
    (hu : u.k = a.k) (hv : v.k = a.k) (hs : a.c 0 + b.c 0 = u.c 0 + v.c 0) :
    mixture a b = mixture u v := by
  funext t
  simp only [mixture_fixedTime, hb, hu, hv, ← mul_add, hs]

/-- Physical admissibility of both residual and converted concentrations after time zero. -/
theorem modelAssumptions_bridge (m : ModelAssumptions) {t : ℝ} (ht : 0 < t) :
    0 ≤ m.c t ∧ 0 ≤ change m t ∧ m.c t + change m t = m.c 0 := by
  have hc := m.initial_nonneg
  exact ⟨by rw [concentration_eq_exp]; positivity,
    by rw [fixedTime_change]; exact mul_nonneg hc (fixedTime_slope_bounds m.k_pos ht).1.le,
    by unfold change; ring⟩

end

end ChemPaperLib.AnalyticalChemistry.KineticMethodsOfAnalysis
