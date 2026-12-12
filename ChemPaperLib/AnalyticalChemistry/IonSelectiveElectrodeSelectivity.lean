import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Ion-selective membrane electrodes at steady state

Skoog, Holler and Crouch, Principles of Instrumental Analysis, 6th ed. (2007),
Ch. 23. Activities are dimensionless. A fixed internal activity and reference
potential are absorbed into the intercept. The empirical Nikolsky-Eisenman
mixing rule supplies an effective activity to the Nernst membrane balance.
The background detection limit is the intersection of extrapolated calibration
branches (IUPAC Recommendations 1994, term 4); it is distinct from a chosen
error tolerance. Drift, response time and microscopic mixed-solution theory
are outside this steady-state model.
-/

namespace ChemPaperLib.AnalyticalChemistry.IonSelectiveElectrodeSelectivity

noncomputable section

open Filter
open scoped Topology NNReal

/-- Electrical work balances the chemical potential change at effective activity x. -/
structure ModelAssumptions (potential : ℝ → ℝ) (E₀ R T F : ℝ) (z : ℤ) : Prop where
  gasConstant_pos : 0 < R
  temperature_pos : 0 < T
  faraday_pos : 0 < F
  charge_ne : z ≠ 0
  balance : ∀ x, 0 < x → (z : ℝ) * F * (potential x - E₀) = R * T * Real.log x

theorem modelAssumptions_nonempty :
    Nonempty (ModelAssumptions Real.log 0 1 1 1 1) := by
  exact ⟨⟨zero_lt_one, zero_lt_one, zero_lt_one, by norm_num, fun _ _ => by simp⟩⟩

/-- Signed thermal voltage for a primary ion of charge number z. -/
def nernstFactor (R T F : ℝ) (z : ℤ) : ℝ := R * T / ((z : ℝ) * F)

/-- Each interfering ion has the same charge sign as the primary ion. -/
structure Interferent (z : ℤ) where
  charge : ℤ
  sameSign : 0 < (z : ℝ) / charge
  activity : ℝ≥0
  coefficient : ℝ≥0

/-- Empirical activity contribution in primary-ion units. -/
def contribution {z : ℤ} (j : Interferent z) : ℝ :=
  (j.coefficient : ℝ) * (j.activity : ℝ) ^ ((z : ℝ) / j.charge)

variable {potential : ℝ → ℝ} {E₀ R T F : ℝ} {z : ℤ}

theorem modelAssumptions_bridge (h : ModelAssumptions potential E₀ R T F z) :
    nernstFactor R T F z ≠ 0 ∧
      ∀ x, 0 < x → potential x = E₀ + nernstFactor R T F z * Real.log x := by
  have hz : (z : ℝ) ≠ 0 := by exact_mod_cast h.charge_ne
  have hd := mul_ne_zero hz h.faraday_pos.ne'
  refine ⟨div_ne_zero (mul_pos h.gasConstant_pos h.temperature_pos).ne' hd, ?_⟩
  intro x hx
  have hb := h.balance x hx
  unfold nernstFactor
  field_simp [hd, hz, h.faraday_pos.ne']
  linear_combination hb

variable (h : ModelAssumptions potential E₀ R T F z)
include h

/-- The reference potential cancels between two equilibrium measurements. -/
theorem nernstPotentialDifference {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    potential x - potential y = nernstFactor R T F z * Real.log (x / y) := by
  obtain ⟨_, he⟩ := modelAssumptions_bridge h
  rw [he x hx, he y hy, Real.log_div hx.ne' hy.ne']
  ring

/-- Substituting the empirical mixing rule in the membrane balance gives the emf. -/
theorem nikolskyEisenman {ι : Type*} (ions : Finset ι) (j : ι → Interferent z)
    {a effective : ℝ} (ha : 0 < a)
    (mixing : effective = a + ∑ i ∈ ions, contribution (j i)) :
    potential effective = E₀ + nernstFactor R T F z *
      Real.log (a + ∑ i ∈ ions, ((j i).coefficient : ℝ) *
        ((j i).activity : ℝ) ^ ((z : ℝ) / (j i).charge)) := by
  subst effective
  have hb : 0 ≤ ∑ i ∈ ions, contribution (j i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (j i).coefficient.coe_nonneg
      (Real.rpow_nonneg (j i).activity.coe_nonneg _)
  exact (modelAssumptions_bridge h).2 _ (add_pos_of_pos_of_nonneg ha hb)

/-- Inverting the primary-only calibration gives the effective activity. -/
theorem apparentActivity_eq {apparent effective : ℝ} (hx : 0 < apparent) (hm : 0 < effective)
    (reading : potential apparent = potential effective) : apparent = effective := by
  obtain ⟨hs, he⟩ := modelAssumptions_bridge h
  rw [he _ hx, he _ hm] at reading
  exact Real.log_injOn_pos hx hm (mul_left_cancel₀ hs (add_left_cancel reading))

/-- Equal pure-solution readings identify the selectivity coefficient. -/
theorem selectivityCoefficient_equalPotential (j : Interferent z) {a : ℝ}
    (ha : 0 < a) (hb : 0 < j.activity) (hk : 0 < j.coefficient)
    (reading : potential a = potential (contribution j)) :
    (j.coefficient : ℝ) = a / (j.activity : ℝ) ^ ((z : ℝ) / j.charge) := by
  have hp := Real.rpow_pos_of_pos (show 0 < (j.activity : ℝ) from hb) ((z : ℝ) / j.charge)
  have hc : 0 < contribution j := mul_pos (show 0 < (j.coefficient : ℝ) from hk) hp
  exact (eq_div_iff hp.ne').2 (apparentActivity_eq h ha hc reading).symm

/-- Exact threshold for relative activity error on primary-only calibration. -/
theorem relativeActivityError_le_iff {apparent a B tolerance : ℝ} (ha : 0 < a)
    (hB : 0 ≤ B) (hx : 0 < apparent) (reading : potential apparent = potential (a + B)) :
    |(apparent - a) / a| ≤ tolerance ↔ B ≤ tolerance * a := by
  rw [apparentActivity_eq h hx (by linarith) reading, add_sub_cancel_left,
    abs_of_nonneg (div_nonneg hB ha.le), div_le_iff₀ ha]

/-- Signed potential bias from a fixed interfering background. -/
theorem interferencePotentialError {a B : ℝ} (ha : 0 < a) (hm : 0 < a + B) :
    potential (a + B) - potential a = nernstFactor R T F z * Real.log (1 + B / a) := by
  rw [nernstPotentialDifference h hm ha, add_div, div_self ha.ne']

/-- A voltage tolerance expressed in thermal-voltage units gives a relative activity cutoff. -/
theorem potentialError_le_iff {a B t : ℝ} (ha : 0 < a) (hB : 0 ≤ B) :
    |potential (a + B) - potential a| ≤ |nernstFactor R T F z| * t ↔
      B ≤ (Real.exp t - 1) * a := by
  have hq := div_nonneg hB ha.le
  have hp : 0 < 1 + B / a := by linarith
  rw [interferencePotentialError h ha (by linarith), abs_mul,
    abs_of_nonneg (Real.log_nonneg (by linarith)), mul_le_mul_iff_right₀
      (abs_pos.mpr (modelAssumptions_bridge h).1), Real.log_le_iff_le_exp hp,
    ← div_le_iff₀ ha]
  constructor <;> intro hh <;> linarith

/-- At vanishing primary activity the response tends to the background plateau. -/
theorem backgroundPlateau {B : ℝ} (hB : 0 < B) :
    Tendsto (fun a => potential (a + B)) (𝓝[>] 0) (𝓝 (potential B)) := by
  obtain ⟨_, he⟩ := modelAssumptions_bridge h
  rw [he B hB]
  have hc : ContinuousAt (fun a : ℝ => E₀ + nernstFactor R T F z * Real.log (a + B)) 0 := by
    fun_prop (disch := simpa using hB.ne')
  have ht := hc.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  simp only [zero_add] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (he _ (add_pos (show 0 < a from ha) hB)).symm

/-- At high primary activity the voltage approaches the primary-only calibration line. -/
theorem highActivityAsymptote {B : ℝ} (hB : 0 ≤ B) :
    Tendsto (fun a => potential (a + B) - potential a) atTop (𝓝 0) := by
  have hq : Tendsto (fun a : ℝ => B / a) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds (x := B) |>.mul
      (tendsto_inv_atTop_zero : Tendsto (fun a : ℝ => a⁻¹) atTop (𝓝 0))
  have hl := (tendsto_const_nhds (x := (1 : ℝ))).add hq
  have hg := (tendsto_const_nhds (x := nernstFactor R T F z)).mul (hl.log (by norm_num))
  apply (show Tendsto (fun a : ℝ => nernstFactor R T F z * Real.log (1 + B / a))
    atTop (𝓝 0) by simpa using hg).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  exact (interferencePotentialError h ha (by linarith)).symm

/-- The extrapolated line and plateau intersect exactly at the background activity. -/
theorem detectionLimit_iff {ι : Type*} (ions : Finset ι) (j : ι → Interferent z)
    {a : ℝ} (ha : 0 < a) (hB : 0 < ∑ i ∈ ions, contribution (j i)) :
    potential a = potential (∑ i ∈ ions, contribution (j i)) ↔
      a = ∑ i ∈ ions, contribution (j i) :=
  ⟨apparentActivity_eq h ha hB, congrArg potential⟩

/-- The change over one decade has the sign of the primary charge. -/
theorem decadeSlope {a : ℝ} (ha : 0 < a) :
    potential (10 * a) - potential a = nernstFactor R T F z * Real.log 10 := by
  rw [nernstPotentialDifference h (by positivity) ha, mul_div_cancel_right₀ _ ha.ne']

omit h in
/-- With SI constants at 298.15 K, the signed slope in mV/dec is within
0.005 / |z| of 59.16 / z. The quoted decimal is rounded. -/
theorem roomTemperatureSlope
    (model : ModelAssumptions potential E₀ 8.31446261815324 298.15 96485.3321233100184 z)
    {a : ℝ} (ha : 0 < a) :
    |1000 * (potential (10 * a) - potential a) - 59.16 / (z : ℝ)| < 0.005 / |(z : ℝ)| := by
  have hz : (z : ℝ) ≠ 0 := by exact_mod_cast model.charge_ne
  rw [decadeSlope model ha]
  let c : ℝ := 1000 * (8.31446261815324 * 298.15 / 96485.3321233100184)
  have he : 1000 * (nernstFactor 8.31446261815324 298.15 96485.3321233100184 z *
      Real.log 10) - 59.16 / (z : ℝ) = (c * Real.log 10 - 59.16) / (z : ℝ) := by
    dsimp [c, nernstFactor]
    ring
  rw [he, abs_div, div_lt_div_iff_of_pos_right (abs_pos.mpr hz), abs_lt, Real.log_ten_eq]
  norm_num [c]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_five_gt_d9, Real.log_five_lt_d9]

/-- A membrane transmitting a fraction of the ideal voltage change has a strictly
smaller decade-slope magnitude, for either sign of primary charge. -/
theorem subNernstianSlope {observed : ℝ → ℝ} {gain a : ℝ} (ha : 0 < a)
    (hg : 0 < gain) (hg' : gain < 1)
    (response : ∀ x, 0 < x → observed x - observed 1 = gain * (potential x - potential 1)) :
    observed (10 * a) - observed a = gain * (nernstFactor R T F z * Real.log 10) ∧
      |observed (10 * a) - observed a| < |potential (10 * a) - potential a| := by
  have eq : observed (10 * a) - observed a = gain * (potential (10 * a) - potential a) := by
    linear_combination response _ (show 0 < 10 * a by positivity) - response _ ha
  rw [eq, decadeSlope h ha, abs_mul gain, abs_of_pos hg]
  exact ⟨rfl, mul_lt_of_lt_one_left (abs_pos.mpr (mul_ne_zero
    (modelAssumptions_bridge h).1 (Real.log_pos (by norm_num)).ne')) hg'⟩

/-- Local slope per log10 activity unit at primary activity a and fixed background B. -/
theorem mixedDecadeSlope {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B) :
    HasDerivAt (fun u => potential (a * Real.exp (Real.log 10 * u) + B))
      ((nernstFactor R T F z * Real.log 10) * (a / (a + B))) 0 := by
  have hd := (((hasDerivAt_id (0 : ℝ)).const_mul (Real.log 10)).exp.const_mul a).add_const B
  have hp : 0 < a + B := by linarith
  have hlog := hd.log (by simpa using hp.ne')
  have hs := (hlog.const_mul (nernstFactor R T F z)).const_add E₀
  apply HasDerivAt.congr_of_eventuallyEq (hs.congr_deriv ?_)
  · filter_upwards with u
    rw [(modelAssumptions_bridge h).2 _ (add_pos_of_pos_of_nonneg (mul_pos ha (Real.exp_pos _)) hB)]
    rfl
  · simp
    ring

/-- The derivative in the relative interferent load at zero gives the first-order
voltage error coefficient. -/
theorem firstOrderInterference {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun q => potential (a + a * q) - potential a) (nernstFactor R T F z) 0 := by
  have hd := ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num)
  have hs := hd.const_mul (nernstFactor R T F z)
  apply (hs.congr_deriv (by simp)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with q hq
  rw [interferencePotentialError h ha (by nlinarith [mul_pos ha (show 0 < q + 1 by linarith)])]
  simp [mul_div_cancel_left₀ _ ha.ne', add_comm]

end

end ChemPaperLib.AnalyticalChemistry.IonSelectiveElectrodeSelectivity
