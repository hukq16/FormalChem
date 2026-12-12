import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Coulometric analysis and Faraday's law

Currents and charges use the sign of the analyte reaction. For exhaustive
electrolysis, Faraday's law relates the analyte charge to the initial amount.
The ideal measurement neglects charging and side-reaction currents. An added
current in the same direction can give positive bias.

Reference: Bard and Faulkner, Electrochemical Methods: Fundamentals and
Applications, 2nd ed. (2001), Ch. 1.
-/

namespace ChemPaperLib.AnalyticalChemistry.CoulometricAnalysis

noncomputable section

open Filter MeasureTheory
open scoped Topology

/-- Charge passed from the start of electrolysis to time T. -/
def charge (current : ℝ → ℝ) (T : ℝ) : ℝ := ∫ t in 0..T, current t

/-- Charge in coulombs for n moles undergoing a z-electron reaction. -/
def faradayCharge (z : ℕ) (F n : ℝ) : ℝ := (z : ℝ) * F * n

/-- Amount inferred by attributing all measured charge to the analyte. -/
def apparentAmount (z : ℕ) (F Q : ℝ) : ℝ := Q / ((z : ℝ) * F)

/-- Electron number inferred when the amount is independently known. -/
def apparentElectronNumber (F n Q : ℝ) : ℝ := Q / (F * n)

/-- Fraction of the total charge consumed by the analyte. -/
def currentEfficiency (analyteCharge totalCharge : ℝ) : ℝ := analyteCharge / totalCharge

def potentiostaticCurrent (initial rate t : ℝ) : ℝ := initial * Real.exp (-rate * t)

variable {z : ℕ} {F n Q I T initial rate : ℝ}

theorem faraday_amount_iff (hz : 0 < z) (hF : 0 < F) :
    apparentAmount z F Q = n ↔ Q = faradayCharge z F n := by
  unfold apparentAmount faradayCharge
  rw [div_eq_iff (by positivity : (z : ℝ) * F ≠ 0), mul_comm n]

theorem charge_constant (I T : ℝ) : charge (fun _ => I) T = I * T := by
  simp [charge, mul_comm]

theorem constantCurrent_completion_iff (hI : 0 < I) :
    charge (fun _ => I) T = faradayCharge z F n ↔ T = faradayCharge z F n / I := by
  rw [charge_constant, eq_div_iff hI.ne', mul_comm I]

theorem completionTime_strictAnti (hz : 0 < z) (hF : 0 < F) (hn : 0 < n) :
    StrictAntiOn (fun i : ℝ => faradayCharge z F n / i) (Set.Ioi 0) := by
  intro i hi j _ hij
  exact div_lt_div_of_pos_left (by unfold faradayCharge; positivity) hi hij

theorem potentiostatic_charge (initial T : ℝ) (hp : 0 < rate) :
    charge (potentiostaticCurrent initial rate) T =
      (initial / rate) * (1 - Real.exp (-rate * T)) := by
  unfold charge potentiostaticCurrent
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hp.ne'), integral_exp]
  simp only [mul_zero, Real.exp_zero, smul_eq_mul, inv_neg]
  ring

theorem potentiostatic_charge_limit (initial : ℝ) (hp : 0 < rate) :
    Tendsto (charge (potentiostaticCurrent initial rate)) atTop (𝓝 (initial / rate)) := by
  have decay : Tendsto (fun t : ℝ => Real.exp (-rate * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hp))
  have formula : charge (potentiostaticCurrent initial rate) =
      fun t => (initial / rate) * (1 - Real.exp (-rate * t)) :=
    funext (fun t => potentiostatic_charge initial t hp)
  rw [formula]
  simpa using (tendsto_const_nhds (x := initial / rate)).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub decay)

theorem potentiostatic_amount_limit (z : ℕ) (F initial : ℝ) (hp : 0 < rate) :
    Tendsto (fun t => apparentAmount z F (charge (potentiostaticCurrent initial rate) t))
      atTop (𝓝 ((initial / rate) / ((z : ℝ) * F))) :=
  (potentiostatic_charge_limit initial hp).div_const _

variable {analyte background : ℝ → ℝ}

theorem charge_add (ha : IntervalIntegrable analyte volume 0 T)
    (hb : IntervalIntegrable background volume 0 T) :
    charge (fun t => analyte t + background t) T = charge analyte T + charge background T :=
  intervalIntegral.integral_add ha hb

theorem currentEfficiency_eq_one_iff {target : ℝ} (hQ : 0 < Q) :
    currentEfficiency target Q = 1 ↔ target = Q := by
  simp [currentEfficiency, div_eq_iff hQ.ne']

theorem absolute_amount_iff_unitEfficiency (hz : 0 < z) (hF : 0 < F) (hQ : 0 < Q) :
    apparentAmount z F Q = n ↔ currentEfficiency (faradayCharge z F n) Q = 1 := by
  rw [faraday_amount_iff hz hF, currentEfficiency_eq_one_iff hQ, eq_comm]

theorem apparentElectronNumber_eq_div_efficiency (hz : 0 < z) (hF : 0 < F) (hn : 0 < n) :
    apparentElectronNumber F n Q = (z : ℝ) / currentEfficiency (faradayCharge z F n) Q := by
  unfold apparentElectronNumber currentEfficiency faradayCharge
  rw [div_div_eq_mul_div]
  field_simp [(Nat.cast_pos.mpr hz : 0 < (z : ℝ)).ne', hF.ne', hn.ne']

theorem apparentElectronNumber_gt_of_efficiency_lt_one (hF : 0 < F) (hn : 0 < n)
    (hQ : 0 < Q) (he : currentEfficiency (faradayCharge z F n) Q < 1) :
    (z : ℝ) < apparentElectronNumber F n Q := by
  have h := (div_lt_one hQ).mp he
  apply (lt_div_iff₀ (mul_pos hF hn)).2
  simpa [faradayCharge, mul_assoc] using h

theorem apparentAmount_gt_of_efficiency_lt_one (hz : 0 < z) (hF : 0 < F)
    (hQ : 0 < Q) (he : currentEfficiency (faradayCharge z F n) Q < 1) :
    n < apparentAmount z F Q := by
  apply (lt_div_iff₀ (show 0 < (z : ℝ) * F by positivity)).2
  simpa [faradayCharge, mul_comm n] using (div_lt_one hQ).mp he

theorem amount_bias_eq_background (hz : 0 < z) (hF : 0 < F)
    (ha : IntervalIntegrable analyte volume 0 T) (hb : IntervalIntegrable background volume 0 T)
    (hfar : charge analyte T = faradayCharge z F n) :
    apparentAmount z F (charge (fun t => analyte t + background t) T) - n =
      charge background T / ((z : ℝ) * F) := by
  rw [charge_add ha hb, apparentAmount, add_div, ← apparentAmount,
    (faraday_amount_iff hz hF).2 hfar]
  ring

theorem positive_background_bias (hz : 0 < z) (hF : 0 < F) (hT : 0 < T)
    (ha : IntervalIntegrable analyte volume 0 T) (hb : ContinuousOn background (Set.Icc 0 T))
    (hnonneg : ∀ t ∈ Set.Ioc 0 T, 0 ≤ background t)
    (hpos : ∃ t ∈ Set.Icc 0 T, 0 < background t)
    (hfar : charge analyte T = faradayCharge z F n) :
    n < apparentAmount z F (charge (fun t => analyte t + background t) T) := by
  have hbi : IntervalIntegrable background volume 0 T := hb.intervalIntegrable_of_Icc hT.le
  apply sub_pos.mp
  rw [amount_bias_eq_background hz hF ha hbi hfar]
  exact div_pos (intervalIntegral.integral_pos hT hb hnonneg hpos) (by positivity)

/-- In an exhaustive ideal run the analyte accounts for the full amount, and
the integrated contribution of charging and side reactions vanishes. -/
structure ModelAssumptions (z : ℕ) (F n T : ℝ) (analyte background : ℝ → ℝ) : Prop where
  electrons_pos : 0 < z
  faraday_pos : 0 < F
  amount_pos : 0 < n
  analyte_integrable : IntervalIntegrable analyte volume 0 T
  background_integrable : IntervalIntegrable background volume 0 T
  exhaustive : charge analyte T = faradayCharge z F n
  background_zero : charge background T = 0

theorem modelAssumptions_nonempty :
    Nonempty (ModelAssumptions 1 1 1 1 (fun _ => 1) (fun _ => 0)) := by
  refine ⟨⟨by decide, zero_lt_one, zero_lt_one, intervalIntegrable_const,
    intervalIntegrable_const, ?_, ?_⟩⟩ <;> simp [charge_constant, faradayCharge]

theorem modelAssumptions_bridge (h : ModelAssumptions z F n T analyte background) :
    let measured := charge (fun t => analyte t + background t) T
    currentEfficiency (charge analyte T) measured = 1 ∧ apparentAmount z F measured = n ∧
      apparentElectronNumber F n measured = z := by
  dsimp only
  rw [charge_add h.analyte_integrable h.background_integrable, h.background_zero, add_zero,
    h.exhaustive]
  have hQ : 0 < faradayCharge z F n :=
    mul_pos (mul_pos (Nat.cast_pos.mpr h.electrons_pos) h.faraday_pos) h.amount_pos
  refine ⟨(currentEfficiency_eq_one_iff hQ).2 rfl,
    (faraday_amount_iff h.electrons_pos h.faraday_pos).2 rfl, ?_⟩
  apply (div_eq_iff (mul_pos h.faraday_pos h.amount_pos).ne').2
  exact mul_assoc _ _ _

end

end ChemPaperLib.AnalyticalChemistry.CoulometricAnalysis
