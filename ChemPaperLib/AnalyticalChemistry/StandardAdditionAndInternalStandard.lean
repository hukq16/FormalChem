import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Standard addition and internal standardization

Amounts are expressed on a common final-volume basis. Within the linear
working range an equilibrated spike has the same sensitivity as native
analyte. The fitted line is extrapolated in the added amount. For internal
standardization the two blank-corrected channels share the same run factor
but may have different intrinsic responses.

Reference: Harris, Quantitative Chemical Analysis (8th ed., 2010), Ch. 5.
-/

namespace ChemPaperLib.AnalyticalChemistry.StandardAdditionAndInternalStandard

noncomputable section

/-- Signal with matrix factor alpha, intrinsic sensitivity k and blank b. -/
def additionSignal (α k b native added : ℝ) : ℝ :=
  α * k * (native + added) + b

/-- The slope reconstructed from one unspiked and one spiked reading. -/
def spikeSlope (spike unspiked spiked : ℝ) : ℝ :=
  (spiked - unspiked) / spike

/-- Abscissa intercept reconstructed from the two readings. -/
def xIntercept (spike unspiked spiked : ℝ) : ℝ :=
  -unspiked / spikeSlope spike unspiked spiked

/-- A blank-corrected channel in a run with common multiplicative gain. -/
def channelSignal (gain response amount : ℝ) : ℝ := gain * (response * amount)

variable (α k b native spike : ℝ)

theorem signal_increment :
    additionSignal α k b native spike - additionSignal α k b native 0 = α * k * spike := by
  unfold additionSignal
  ring

theorem spikeSlope_eq (hs : spike ≠ 0) :
    spikeSlope spike (additionSignal α k b native 0) (additionSignal α k b native spike) =
      α * k := by
  simp [spikeSlope, signal_increment, hs]

theorem xIntercept_eq (hs : spike ≠ 0) (hm : α * k ≠ 0) :
    xIntercept spike (additionSignal α k b native 0) (additionSignal α k b native spike) =
      -(native + b / (α * k)) := by
  rw [xIntercept, spikeSlope_eq α k b native spike hs]
  simp only [additionSignal, add_zero]
  generalize α * k = m at hm ⊢
  field_simp

theorem signal_zero_iff (hm : α * k ≠ 0) (x : ℝ) :
    additionSignal α k b native x = 0 ↔ x = -(native + b / (α * k)) := by
  unfold additionSignal
  generalize α * k = m at hm ⊢
  rw [mul_comm m, add_eq_zero_iff_eq_neg, ← eq_div_iff hm, neg_div, neg_add]
  constructor <;> intro h <;> linear_combination h

theorem blank_free_xIntercept (hs : spike ≠ 0) (hm : α * k ≠ 0) :
    xIntercept spike (additionSignal α k 0 native 0) (additionSignal α k 0 native spike) =
      -native := by
  simp [xIntercept_eq, hs, hm]

theorem matrix_factor_invariance (β : ℝ) (hs : spike ≠ 0)
    (ha : α * k ≠ 0) (hb : β * k ≠ 0) :
    xIntercept spike (additionSignal α k 0 native 0) (additionSignal α k 0 native spike) =
      xIntercept spike (additionSignal β k 0 native 0) (additionSignal β k 0 native spike) := by
  simp [blank_free_xIntercept, hs, ha, hb]

theorem amount_bias (hs : spike ≠ 0) (hm : α * k ≠ 0) :
    -xIntercept spike (additionSignal α k b native 0) (additionSignal α k b native spike) -
      native = b / (α * k) := by
  rw [xIntercept_eq α k b native spike hs hm]
  ring

theorem nonzero_blank_bias (hs : spike ≠ 0) (hm : α * k ≠ 0) (hb : b ≠ 0) :
    -xIntercept spike (additionSignal α k b native 0) (additionSignal α k b native spike) ≠
      native := by
  apply sub_ne_zero.mp
  rw [amount_bias α k b native spike hs hm]
  exact div_ne_zero hb hm

theorem blank_subtraction_recovers_amount (hs : spike ≠ 0) (hm : α * k ≠ 0) :
    -xIntercept spike (additionSignal α k b native 0 - b)
      (additionSignal α k b native spike - b) = native := by
  simpa [additionSignal] using congrArg Neg.neg (blank_free_xIntercept α k native spike hs hm)

variable (g rA rIS a s : ℝ)

theorem channel_gain_scaling (t : ℝ) :
    channelSignal (t * g) rA a = t * channelSignal g rA a := by
  simp [channelSignal, mul_assoc]

theorem signal_ratio_cancel (hg : g ≠ 0) :
    channelSignal g rA a / channelSignal g rIS s = (rA * a) / (rIS * s) := by
  exact mul_div_mul_left _ _ hg

theorem signal_ratio_gain_invariant (g' : ℝ) (hg : g ≠ 0) (hg' : g' ≠ 0) :
    channelSignal g rA a / channelSignal g rIS s =
      channelSignal g' rA a / channelSignal g' rIS s := by
  simp [signal_ratio_cancel, hg, hg']

theorem signal_ratio_response_factor (hg : g ≠ 0) :
    channelSignal g rA a / channelSignal g rIS s = (rA / rIS) * (a / s) := by
  rw [signal_ratio_cancel g rA rIS a s hg, div_mul_div_comm]

theorem signal_ratio_linear (hg : g ≠ 0) (t : ℝ) :
    channelSignal g rA (t * a) / channelSignal g rIS s =
      t * (channelSignal g rA a / channelSignal g rIS s) := by
  simp only [signal_ratio_response_factor g rA rIS _ s hg, div_eq_mul_inv]
  ring

theorem ratio_recovers_amount (hg : g ≠ 0) (ha : rA ≠ 0) (hi : rIS ≠ 0) (hs : s ≠ 0) :
    (channelSignal g rA a / channelSignal g rIS s) * s / (rA / rIS) = a := by
  rw [signal_ratio_response_factor g rA rIS a s hg]
  field_simp

/-- Nondegeneracy conditions for recovering the amount by both calibrations. -/
structure ModelAssumptions (α k spike g rA rIS s : ℝ) : Prop where
  sensitivity_ne_zero : α * k ≠ 0
  spike_ne_zero : spike ≠ 0
  gain_ne_zero : g ≠ 0
  analyte_response_ne_zero : rA ≠ 0
  standard_response_ne_zero : rIS ≠ 0
  standard_amount_ne_zero : s ≠ 0

theorem modelAssumptions_nonempty :
    Nonempty (ModelAssumptions 1 1 1 1 1 1 1) := by
  exact ⟨by constructor <;> simp⟩

theorem modelAssumptions_bridge (h : ModelAssumptions α k spike g rA rIS s) :
    -xIntercept spike (additionSignal α k b native 0 - b)
      (additionSignal α k b native spike - b) = native ∧
    (channelSignal g rA native / channelSignal g rIS s) * s / (rA / rIS) = native :=
  ⟨blank_subtraction_recovers_amount α k b native spike h.spike_ne_zero h.sensitivity_ne_zero,
   ratio_recovers_amount g rA rIS native s h.gain_ne_zero h.analyte_response_ne_zero
     h.standard_response_ne_zero h.standard_amount_ne_zero⟩

end

end ChemPaperLib.AnalyticalChemistry.StandardAdditionAndInternalStandard
