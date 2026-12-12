import ChemPaperLib.Electrochemistry.NernstEquation

/-!
# Electrical efficiencies of a steady-state cell

Voltages are positive magnitudes oriented along the chosen reaction. Electrolysis
requires the reversible voltage plus polarization losses. Discharge delivers the
reversible voltage minus those losses. All currents and powers are per unit area.
The useful electrolytic output is the reversible work stored in the target product.
The side current represents parallel electrode reactions. The model omits crossover,
ageing, heat integration, and auxiliary loads.

Reference: A. J. Bard and L. R. Faulkner, Electrochemical Methods, 2nd ed., Ch. 1.
-/

namespace ChemPaperLib.Electrochemistry.CellEfficiency

noncomputable section

/-- A steady electrolyzer at fixed temperature and pressure, with measured total current. -/
structure ModelAssumptions where
  reversible : ℝ
  target : ℝ
  side : ℝ
  current : ℝ
  activation : ℝ
  ohmic : ℝ
  concentration : ℝ
  reversible_pos : 0 < reversible
  target_nonneg : 0 ≤ target
  side_nonneg : 0 ≤ side
  current_pos : 0 < current
  current_balance : current = target + side
  activation_nonneg : 0 ≤ activation
  ohmic_nonneg : 0 ≤ ohmic
  concentration_nonneg : 0 ≤ concentration

/-- Sum of the three voltage losses in the operating direction. -/
def overpotential (activation ohmic concentration : ℝ) : ℝ :=
  activation + ohmic + concentration

/-- Voltage required at the electrolyzer terminals. -/
def drivenVoltage (reversible loss : ℝ) : ℝ := reversible + loss

/-- Voltage available at the discharge terminals. -/
def dischargeVoltage (reversible loss : ℝ) : ℝ := reversible - loss

/-- Ratio of useful voltage to supplied voltage, in the chosen operating direction. -/
def voltageEfficiency (useful supplied : ℝ) : ℝ := useful / supplied

/-- Fraction of the measured current that forms the target product. -/
def faradaicEfficiency (target current : ℝ) : ℝ := target / current

/-- Electrical power density, or reversible work rate density at a reversible voltage. -/
def power (voltage current : ℝ) : ℝ := voltage * current

/-- Useful chemical work rate divided by the electrical power drawn at the terminals. -/
def energyEfficiency (reversible terminal target current : ℝ) : ℝ :=
  power reversible target / power terminal current

/-- Delivered power density for a discharging cell with area-specific resistance. -/
def ohmicPower (reversible resistance current : ℝ) : ℝ :=
  power (dischargeVoltage reversible (resistance * current)) current

/-- At the operating composition the reversible term is the Gibbs work per charge. -/
theorem drivenVoltage_nernst_eq_gibbs_add_loss {dG0 R T n F Q loss : ℝ} :
    drivenVoltage (NernstEquation.nernst (-(dG0 / (n * F))) R T n F Q) loss =
      NernstEquation.cellPotentialOfGibbs (dG0 + R * T * Real.log Q) n F + loss := by
  rw [drivenVoltage, NernstEquation.nernst_eq_gibbs]

theorem faradaicEfficiency_mem_unitInterval {target side current : ℝ}
    (ht : 0 ≤ target) (hs : 0 ≤ side) (hi : 0 < current) (hb : current = target + side) :
    faradaicEfficiency target current ∈ Set.Icc 0 1 := by
  exact ⟨div_nonneg ht hi.le, (div_le_one hi).2 (by linarith)⟩

theorem faradaicEfficiency_eq_one_iff {target side current : ℝ}
    (hi : 0 < current) (hb : current = target + side) :
    faradaicEfficiency target current = 1 ↔ side = 0 := by
  rw [faradaicEfficiency, div_eq_iff hi.ne', one_mul]
  constructor <;> intro h <;> linarith

theorem driven_voltageEfficiency_mem_unitInterval {reversible loss : ℝ}
    (he : 0 < reversible) (hl : 0 ≤ loss) :
    voltageEfficiency reversible (drivenVoltage reversible loss) ∈ Set.Icc 0 1 := by
  have hv := add_pos_of_pos_of_nonneg he hl
  exact ⟨(div_pos he hv).le, (div_le_one hv).2 (le_add_of_nonneg_right hl)⟩

/-- Factoring the independently defined ratio of powers separates the two losses. -/
theorem energyEfficiency_eq_voltage_mul_faradaic (reversible terminal target current : ℝ) :
    energyEfficiency reversible terminal target current =
      voltageEfficiency reversible terminal * faradaicEfficiency target current := by
  exact (div_mul_div_comm reversible terminal target current).symm

theorem driven_energyEfficiency_mem_unitInterval {reversible loss target side current : ℝ}
    (he : 0 < reversible) (hl : 0 ≤ loss) (ht : 0 ≤ target) (hs : 0 ≤ side)
    (hi : 0 < current) (hb : current = target + side) :
    energyEfficiency reversible (drivenVoltage reversible loss) target current ∈ Set.Icc 0 1 := by
  rw [energyEfficiency_eq_voltage_mul_faradaic]
  have hv := driven_voltageEfficiency_mem_unitInterval he hl
  have hf := faradaicEfficiency_mem_unitInterval ht hs hi hb
  exact ⟨mul_nonneg hv.1 hf.1, (mul_le_mul_of_nonneg_right hv.2 hf.1).trans (by simpa only [one_mul] using hf.2)⟩

/-- Polarization dissipation compares the terminal and reversible powers at the same current. -/
theorem polarization_power_balance (reversible activation ohmic concentration current : ℝ) :
    power (drivenVoltage reversible (overpotential activation ohmic concentration)) current -
      power reversible current = current * (activation + ohmic + concentration) := by
  unfold power drivenVoltage overpotential
  ring

/-- The remaining input beyond useful product work includes both polarization and side current. -/
theorem input_sub_useful_power {reversible loss target side current : ℝ}
    (hb : current = target + side) :
    power (drivenVoltage reversible loss) current - power reversible target =
      current * loss + reversible * side := by
  rw [hb]
  unfold power drivenVoltage
  ring

theorem driven_energyEfficiency_eq_one_iff {reversible loss target side current : ℝ}
    (he : 0 < reversible) (hl : 0 ≤ loss) (hs : 0 ≤ side)
    (hi : 0 < current) (hb : current = target + side) :
    energyEfficiency reversible (drivenVoltage reversible loss) target current = 1 ↔
      loss = 0 ∧ side = 0 := by
  have hp : 0 < power (drivenVoltage reversible loss) current :=
    mul_pos (add_pos_of_pos_of_nonneg he hl) hi
  rw [energyEfficiency, div_eq_iff hp.ne', one_mul]
  have balance := input_sub_useful_power (reversible := reversible) (loss := loss) hb
  constructor
  · intro h
    have hz : current * loss + reversible * side = 0 := by linarith
    have hz' := (add_eq_zero_iff_of_nonneg (mul_nonneg hi.le hl) (mul_nonneg he.le hs)).1 hz
    exact ⟨(mul_eq_zero.mp hz'.1).resolve_left hi.ne',
      (mul_eq_zero.mp hz'.2).resolve_left he.ne'⟩
  · rintro ⟨rfl, rfl⟩
    linarith

theorem energyEfficiency_strictAntiOn_overpotential {reversible target current : ℝ}
    (he : 0 < reversible) (ht : 0 < target) (hi : 0 < current) :
    StrictAntiOn (fun loss => energyEfficiency reversible (drivenVoltage reversible loss)
      target current) (Set.Ici 0) := by
  intro a ha b _ hab
  change 0 ≤ a at ha
  exact div_lt_div_of_pos_left (mul_pos he ht)
    (mul_pos (add_pos_of_pos_of_nonneg he ha) hi)
    (mul_lt_mul_of_pos_right (by change reversible + a < reversible + b; linarith) hi)

theorem energyEfficiency_strictMonoOn_reversibleVoltage {loss target current : ℝ}
    (hl : 0 < loss) (ht : 0 < target) (hi : 0 < current) :
    StrictMonoOn (fun reversible => energyEfficiency reversible (drivenVoltage reversible loss)
      target current) (Set.Ioi 0) := by
  intro a ha b hb hab
  change 0 < a at ha
  change 0 < b at hb
  simp only [energyEfficiency_eq_voltage_mul_faradaic, voltageEfficiency, drivenVoltage]
  apply mul_lt_mul_of_pos_right _ (div_pos ht hi)
  apply (div_lt_div_iff₀ (add_pos ha hl) (add_pos hb hl)).2
  nlinarith [mul_pos (sub_pos.mpr hab) hl]

theorem discharge_voltageEfficiency_mem_unitInterval {reversible loss : ℝ}
    (he : 0 < reversible) (hl : 0 ≤ loss) (hload : loss ≤ reversible) :
    voltageEfficiency (dischargeVoltage reversible loss) reversible ∈ Set.Icc 0 1 := by
  exact ⟨div_nonneg (sub_nonneg.mpr hload) he.le, (div_le_one he).2 (sub_le_self _ hl)⟩

/-- The deficit from peak load power is a square for a positive internal resistance. -/
theorem ohmicPower_peak_gap {resistance : ℝ} (hr : 0 < resistance) (reversible current : ℝ) :
    reversible ^ 2 / (4 * resistance) - ohmicPower reversible resistance current =
      resistance * (current - reversible / (2 * resistance)) ^ 2 := by
  unfold ohmicPower power dischargeVoltage
  field_simp [hr.ne']
  ring

theorem ohmicPower_le_peak {resistance : ℝ} (hr : 0 < resistance) (reversible current : ℝ) :
    ohmicPower reversible resistance current ≤ reversible ^ 2 / (4 * resistance) := by
  exact sub_nonneg.mp ((ohmicPower_peak_gap hr reversible current).symm ▸
    mul_nonneg hr.le (sq_nonneg _))

/-- The maximizing current is feasible and is the only one attaining the bound. -/
theorem ohmicPower_eq_peak_iff {reversible resistance : ℝ}
    (he : 0 < reversible) (hr : 0 < resistance) (current : ℝ) :
    0 < reversible / (2 * resistance) ∧
      0 < dischargeVoltage reversible (resistance * (reversible / (2 * resistance))) ∧
      (ohmicPower reversible resistance current = reversible ^ 2 / (4 * resistance) ↔
        current = reversible / (2 * resistance)) := by
  refine ⟨div_pos he (by positivity), ?_, ?_⟩
  · unfold dischargeVoltage
    field_simp [hr.ne']
    nlinarith [mul_pos he hr]
  · rw [eq_comm, ← sub_eq_zero, ohmicPower_peak_gap hr, mul_eq_zero,
      or_iff_right hr.ne', sq_eq_zero_iff, sub_eq_zero]

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    let loss := overpotential M.activation M.ohmic M.concentration
    energyEfficiency M.reversible (drivenVoltage M.reversible loss) M.target M.current ∈
      Set.Icc 0 1 ∧
    0 ≤ power (drivenVoltage M.reversible loss) M.current - power M.reversible M.current := by
  dsimp only
  have hl : 0 ≤ overpotential M.activation M.ohmic M.concentration :=
    add_nonneg (add_nonneg M.activation_nonneg M.ohmic_nonneg) M.concentration_nonneg
  refine ⟨driven_energyEfficiency_mem_unitInterval M.reversible_pos hl M.target_nonneg
    M.side_nonneg M.current_pos M.current_balance, ?_⟩
  rw [polarization_power_balance]
  exact mul_nonneg M.current_pos.le hl

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions := by
  exact ⟨{
    reversible := 4
    target := 2
    side := 1
    current := 3
    activation := 1
    ohmic := 1
    concentration := 1
    reversible_pos := by norm_num
    target_nonneg := by norm_num
    side_nonneg := zero_le_one
    current_pos := by norm_num
    current_balance := by norm_num
    activation_nonneg := zero_le_one
    ohmic_nonneg := zero_le_one
    concentration_nonneg := zero_le_one }⟩

end
end ChemPaperLib.Electrochemistry.CellEfficiency
