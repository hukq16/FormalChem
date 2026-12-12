import ChemPaperLib.Foundations.Stoichiometry
import ChemPaperLib.Foundations.Units
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# Faraday's laws of electrolysis

Normalize the electrode reaction to one mole of deposit. Its stoichiometric
column records product formation and electron depletion. The current, positive
in the deposition direction, counts these electrons at their elementary charge.
Integrated rates and masses are signed net changes. The single-pathway model
neglects side reactions and capacitive charging and uses the total cell current.
Faradaic efficiency is the ratio of reaction charge to positive total charge.

Reference: M. Faraday, Experimental Researches in Electricity, Seventh Series
(1834), Taylor, London.
-/

namespace ChemPaperLib.Electrochemistry.FaradayLaws

open ChemPaperLib.Foundations.Stoichiometry ChemPaperLib.Foundations.Units
open MeasureTheory Set Matrix

noncomputable section

/-- Rows represent deposit and electrons, in that order. -/
def electrodeColumn (z : ℕ) : StoichMatrix (Fin 2) (Fin 1) := !![1; -(z : ℤ)]

/-- Charge recorded by integrating the current over an oriented time interval. -/
def passedCharge (I : ℝ → ℝ) (a b : ℝ) : ℝ := ∫ t in a..b, I t

/-- The normalized reaction extent is the time integral of the molar product rate. -/
def extent (rate : ℝ → ℝ) (a b : ℝ) : ℝ := ∫ t in a..b, rate t

/-- Molar mass converts the net amount of product to deposited mass. -/
def depositedMass (M : ℝ) (rate : ℝ → ℝ) (a b : ℝ) : ℝ := M * extent rate a b

/-- Both charges use the deposition sign convention. -/
def faradaicEfficiency (reaction total : ℝ) (_ : 0 < total) : ℝ := reaction / total

/-- The measured current counts the electrons consumed by the sole reaction. -/
structure ModelAssumptions (z : ℕ) (M : ℝ) (I : ℝ → ℝ) (a b : ℝ) where
  electronNumber_pos : 0 < z
  molarMass_pos : 0 < M
  productRate : ℝ → ℝ
  electronRate : ℝ → ℝ
  rate_integrable : IntervalIntegrable productRate volume a b
  stoich_balance : ∀ t ∈ uIcc a b, ![productRate t, -electronRate t] ∈
    stoichSubspace (castReal (electrodeColumn z))
  current_balance : ∀ t ∈ uIcc a b, I t =
    elementaryCharge.value * (avogadroConstant.value * electronRate t)

variable {z w : ℕ} {M N a b c d : ℝ} {I J : ℝ → ℝ}

/-- The conserved row (z, 1) annihilates the single reaction column. -/
theorem electronRate_eq_stoich {product electrons : ℝ}
    (h : ![product, -electrons] ∈ stoichSubspace (castReal (electrodeColumn z))) :
    electrons = z * product := by
  have hrow : ![(z : ℝ), 1] ∈ conservationSubspace (castReal (electrodeColumn z)) := by
    apply mem_conservationSubspace_iff.mpr
    intro j
    fin_cases j
    simp [dotProduct, Fin.sum_univ_two, Matrix.col, castReal, electrodeColumn]
  have heq := dotProduct_eq_zero_of_mem_conservationSubspace hrow h
  simp [dotProduct, Fin.sum_univ_two] at heq
  linarith

theorem passedCharge_add_adjacent (hab : IntervalIntegrable I volume a b)
    (hbc : IntervalIntegrable I volume b c) :
    passedCharge I a b + passedCharge I b c = passedCharge I a c :=
  intervalIntegral.integral_add_adjacent_intervals hab hbc

theorem passedCharge_constant (current a b : ℝ) :
    passedCharge (fun _ => current) a b = (b - a) * current := by
  simp [passedCharge, intervalIntegral.integral_const, smul_eq_mul]

theorem current_eq_faraday_mul_rate (run : ModelAssumptions z M I a b) :
    EqOn I (fun t => (z * faradayConstant.value) * run.productRate t) (uIcc a b) := by
  intro t ht
  rw [run.current_balance t ht, electronRate_eq_stoich (run.stoich_balance t ht)]
  change _ = (z * faradayConstant.value) * run.productRate t
  rw [faradayConstant_value_eq]
  ring

theorem charge_eq_faraday_mul_extent (run : ModelAssumptions z M I a b) :
    passedCharge I a b = (z * faradayConstant.value) * extent run.productRate a b := by
  unfold passedCharge extent
  rw [intervalIntegral.integral_congr (current_eq_faraday_mul_rate run),
    intervalIntegral.integral_const_mul]

private theorem chargePerMole_pos (run : ModelAssumptions z M I a b) :
    0 < (z : ℝ) * faradayConstant.value :=
  mul_pos (by exact_mod_cast run.electronNumber_pos) faradayConstant_pos

/-- Faraday's first law, with mass and charge obtained from independent observations
of product formation and current. -/
theorem faradayFirstLaw (run : ModelAssumptions z M I a b) :
    depositedMass M run.productRate a b =
      M * passedCharge I a b / (z * faradayConstant.value) := by
  rw [charge_eq_faraday_mul_extent run]
  exact (eq_div_iff (chargePerMole_pos run).ne').mpr (by unfold depositedMass; ring)

private theorem mass_eq_slope_mul (run : ModelAssumptions z M I a b) :
    depositedMass M run.productRate a b =
      (M / (z * faradayConstant.value)) * passedCharge I a b := by
  rw [faradayFirstLaw run]
  ring

theorem depositedMass_scales_with_charge (first : ModelAssumptions z M I a b)
    (second : ModelAssumptions z M J c d) {k : ℝ}
    (h : passedCharge J c d = k * passedCharge I a b) :
    depositedMass M second.productRate c d = k * depositedMass M first.productRate a b := by
  rw [mass_eq_slope_mul first, mass_eq_slope_mul second, h, mul_left_comm]

theorem depositedMass_lt_of_charge_lt (first : ModelAssumptions z M I a b)
    (second : ModelAssumptions z M J c d) (h : passedCharge I a b < passedCharge J c d) :
    depositedMass M first.productRate a b < depositedMass M second.productRate c d := by
  rw [mass_eq_slope_mul first, mass_eq_slope_mul second]
  exact mul_lt_mul_of_pos_left h (div_pos first.molarMass_pos (chargePerMole_pos first))

private theorem mass_eq_equivalent_mul (run : ModelAssumptions z M I a b) :
    depositedMass M run.productRate a b =
      (M / z) * (passedCharge I a b / faradayConstant.value) := by
  rw [faradayFirstLaw run]
  ring

/-- Cross multiplication also covers a pair of runs with zero net charge. -/
theorem equalCharge_mass_cross_mul (first : ModelAssumptions z M I a b)
    (second : ModelAssumptions w N J c d) (h : passedCharge I a b = passedCharge J c d) :
    depositedMass M first.productRate a b * (N / w) =
      depositedMass N second.productRate c d * (M / z) := by
  rw [mass_eq_equivalent_mul first, mass_eq_equivalent_mul second, h]
  ring

/-- Faraday's second law: equal positive charges give the ratio of equivalent masses. -/
theorem faradaySecondLaw (first : ModelAssumptions z M I a b)
    (second : ModelAssumptions w N J c d) (h : passedCharge I a b = passedCharge J c d)
    (hpos : 0 < passedCharge J c d) :
    depositedMass M first.productRate a b / depositedMass N second.productRate c d =
      (M / z) / (N / w) := by
  have hw : 0 < (w : ℝ) := by exact_mod_cast second.electronNumber_pos
  have hmass : 0 < depositedMass N second.productRate c d := by
    rw [mass_eq_equivalent_mul second]
    exact mul_pos (div_pos second.molarMass_pos hw) (div_pos hpos faradayConstant_pos)
  exact (div_eq_div_iff hmass.ne' (div_pos second.molarMass_pos hw).ne').mpr
    (by simpa only [mul_comm (M / (z : ℝ))] using equalCharge_mass_cross_mul first second h)

/-- Current continuity at a series connection gives equal integrated charges. -/
theorem series_charge_eq (hseries : EqOn I J (uIcc a b)) :
    passedCharge I a b = passedCharge J a b :=
  intervalIntegral.integral_congr hseries

theorem series_electron_amount_eq (first : ModelAssumptions z M I a b)
    (second : ModelAssumptions w N J a b) (hseries : EqOn I J (uIcc a b)) :
    z * extent first.productRate a b = w * extent second.productRate a b := by
  have h := series_charge_eq hseries
  rw [charge_eq_faraday_mul_extent first, charge_eq_faraday_mul_extent second] at h
  apply mul_right_cancel₀ faradayConstant_pos.ne'
  linear_combination h

theorem efficiency_mem_unitInterval {reaction total : ℝ} (ht : 0 < total)
    (hr : 0 ≤ reaction) (hle : reaction ≤ total) :
    faradaicEfficiency reaction total ht ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg hr ht.le, (div_le_one ht).mpr hle⟩

theorem efficiency_eq_one_iff {reaction total : ℝ} (ht : 0 < total) :
    faradaicEfficiency reaction total ht = 1 ↔ reaction = total :=
  div_eq_one_iff_eq ht.ne'

theorem efficiency_singlePathway (run : ModelAssumptions z M I a b)
    (ht : 0 < passedCharge I a b) :
    faradaicEfficiency ((z * faradayConstant.value) * extent run.productRate a b)
      (passedCharge I a b) ht = 1 :=
  (efficiency_eq_one_iff ht).mpr (charge_eq_faraday_mul_extent run).symm

/-- The measured current is integrable and the deposited mass has a positive
proportionality coefficient on the same interval. -/
theorem modelAssumptions_bridge (run : ModelAssumptions z M I a b) :
    IntervalIntegrable I volume a b ∧
    0 < M / (z * faradayConstant.value) ∧
    depositedMass M run.productRate a b =
      (M / (z * faradayConstant.value)) * passedCharge I a b := by
  refine ⟨?_, div_pos run.molarMass_pos (chargePerMole_pos run), mass_eq_slope_mul run⟩
  exact (run.rate_integrable.const_mul _).congr
    ((current_eq_faraday_mul_rate run).symm.mono uIoc_subset_uIcc)

theorem modelAssumptions_nonempty :
    Nonempty (ModelAssumptions 1 1 (fun _ => faradayConstant.value) 0 1) := by
  refine ⟨{
    electronNumber_pos := by decide
    molarMass_pos := one_pos
    productRate := fun _ => 1
    electronRate := fun _ => 1
    rate_integrable := intervalIntegrable_const
    stoich_balance := ?_
    current_balance := fun _ _ => by simp [faradayConstant_value_eq, mul_comm] }⟩
  intro _ _
  rw [stoichSubspace_eq_span_cols]
  apply Submodule.subset_span
  refine ⟨0, ?_⟩
  ext i
  fin_cases i <;> norm_num [Matrix.col, electrodeColumn]

end
end ChemPaperLib.Electrochemistry.FaradayLaws
