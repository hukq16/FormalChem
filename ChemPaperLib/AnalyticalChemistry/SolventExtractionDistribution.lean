import ChemPaperLib.AnalyticalChemistry.AcidBase
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Distributions.Binomial
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Solvent extraction and Craig countercurrent distribution

Ideal immiscible phases equilibrate and then separate completely. Only one
solute species partitions, with constant organic-to-aqueous concentration ratio K.
Each batch uses fresh organic solvent; the aqueous volume stays fixed. In the
Craig apparatus only the organic phase advances to the next tube at each transfer.

The weak-acid extension allows aqueous dissociation; only neutral acid partitions.
Reference: Skoog, West, Holler and Crouch, Fundamentals of Analytical Chemistry,
9th ed. (2014), Ch. 30.
-/

namespace ChemPaperLib.AnalyticalChemistry.SolventExtractionDistribution

open MeasureTheory ProbabilityTheory Filter
open scoped unitInterval ProbabilityTheory Real

noncomputable section

structure ModelAssumptions (K aq org : ℝ) : Prop where
  partition_pos : 0 < K
  aqueous_volume_pos : 0 < aq
  organic_volume_pos : 0 < org

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions 1 1 1) :=
  ⟨⟨zero_lt_one, zero_lt_one, zero_lt_one⟩⟩

/-- The two phase amounts sum to the initial loading. -/
def AtEquilibrium (K aq org load ca co : ℝ) : Prop :=
  co = K * ca ∧ aq * ca + org * co = load

def extractedFraction (K aq org : ℝ) : ℝ := K * org / (aq + K * org)

def remainingFraction (K aq org : ℝ) : ℝ := aq / (aq + K * org)

theorem modelAssumptions_bridge {K aq org : ℝ} (h : ModelAssumptions K aq org) :
    0 < aq ∧ 0 < K * org ∧ 0 < aq + K * org := by
  have ht := mul_pos h.partition_pos h.organic_volume_pos
  exact ⟨h.aqueous_volume_pos, ht, add_pos h.aqueous_volume_pos ht⟩

theorem aqueous_concentration {K aq org load ca co : ℝ} (h : ModelAssumptions K aq org)
    (eqm : AtEquilibrium K aq org load ca co) : ca = load / (aq + K * org) := by
  apply (eq_div_iff (modelAssumptions_bridge h).2.2.ne').2
  obtain ⟨rfl, bal⟩ := eqm
  linarith only [bal]

/-- Every positive loading gives the same observed organic-to-aqueous concentration ratio. -/
theorem distribution_ratio_independent_of_loading {K aq org load ca co : ℝ}
    (h : ModelAssumptions K aq org) (hl : 0 < load) (eqm : AtEquilibrium K aq org load ca co) :
    co / ca = K := by
  have hc : 0 < ca := aqueous_concentration h eqm ▸ div_pos hl (modelAssumptions_bridge h).2.2
  exact (div_eq_iff hc.ne').2 eqm.1

theorem single_extracted_fraction {K aq org load ca co : ℝ} (h : ModelAssumptions K aq org)
    (hl : 0 < load) (eqm : AtEquilibrium K aq org load ca co) :
    org * co / load = extractedFraction K aq org := by
  rw [eqm.1, aqueous_concentration h eqm, extractedFraction]
  field_simp [hl.ne', (modelAssumptions_bridge h).2.2.ne']

theorem single_remaining_fraction {K aq org load ca co : ℝ} (h : ModelAssumptions K aq org)
    (hl : 0 < load) (eqm : AtEquilibrium K aq org load ca co) :
    aq * ca / load = remainingFraction K aq org := by
  rw [aqueous_concentration h eqm, remainingFraction]
  field_simp [hl.ne', (modelAssumptions_bridge h).2.2.ne']

theorem fractions_sum_to_one {K aq org : ℝ} (h : ModelAssumptions K aq org) :
    remainingFraction K aq org + extractedFraction K aq org = 1 := by
  rw [remainingFraction, extractedFraction, ← add_div, div_self (modelAssumptions_bridge h).2.2.ne']

theorem extracted_fraction_bounds {K aq org : ℝ} (h : ModelAssumptions K aq org) :
    0 < extractedFraction K aq org ∧ extractedFraction K aq org < 1 := by
  obtain ⟨ha, ht, hd⟩ := modelAssumptions_bridge h
  exact ⟨div_pos ht hd, (div_lt_one hd).2 (by linarith)⟩

/-- The input loading of each stage is the aqueous amount from the preceding stage. -/
theorem successive_extractions {K aq org : ℝ} (h : ModelAssumptions K aq org)
    (load ca co : ℕ → ℝ) (eqm : ∀ i, AtEquilibrium K aq org (load i) (ca i) (co i))
    (separate : ∀ i, load (i + 1) = aq * ca i) (n : ℕ) :
    load n = load 0 * remainingFraction K aq org ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [separate, aqueous_concentration h (eqm n), ih, pow_succ, remainingFraction]
    ring

/-- Strict Bernoulli inequality after normalizing the organic capacity by the aqueous volume. -/
theorem successive_extractions_strict {K aq org : ℝ} (h : ModelAssumptions K aq org)
    {n : ℕ} (hn : 2 ≤ n) :
    remainingFraction K aq org ^ n < remainingFraction K aq (n * org) := by
  obtain ⟨ha, ht, _⟩ := modelAssumptions_bridge h
  let x := K * org / aq
  have hx : 0 < x := div_pos ht ha
  have form (v : ℝ) : remainingFraction K aq v = (1 + K * v / aq)⁻¹ := by
    rw [remainingFraction, ← div_self ha.ne', ← add_div, inv_div]
  rw [form org, form (n * org), inv_pow]
  have scale : K * (n * org) / aq = n * x := by dsimp [x]; ring
  rw [scale]
  change ((1 + x) ^ n)⁻¹ < (1 + n * x)⁻¹
  apply (inv_lt_inv₀ (by positivity) (by positivity)).2
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have weak := one_add_mul_le_pow (show -2 ≤ x by linarith) m
  rw [pow_succ, Nat.cast_succ]
  nlinarith [mul_le_mul_of_nonneg_right weak (show 0 ≤ 1 + x by positivity),
    mul_pos (mul_pos hm hx) hx]

def acidDistributionRatio (K Ka p : ℝ) : ℝ := K * AcidBase.alpha0 Ka (AcidBase.hOfPH p)

/-- Mass action is h * anion = Ka * neutral; the aqueous analytical concentration
is neutral + anion and the organic solute is all neutral. -/
theorem acid_distribution_from_equilibrium {K Ka p neutral anion co : ℝ}
    (hKa : 0 < Ka) (hTotal : 0 < neutral + anion)
    (massAction : AcidBase.hOfPH p * anion = Ka * neutral) (partition : co = K * neutral) :
    co / (neutral + anion) = acidDistributionRatio K Ka p := by
  rw [partition, acidDistributionRatio, AcidBase.alpha0]
  field_simp [hTotal.ne', (add_pos (AcidBase.hOfPH_pos p) hKa).ne']
  linear_combination -K * massAction

theorem acid_distribution_pH_formula {K Ka : ℝ} (hKa : 0 < Ka) (p : ℝ) :
    acidDistributionRatio K Ka p = K / (1 + (10 : ℝ) ^ (p - AcidBase.pKa Ka)) := by
  have hexp : (10 : ℝ) ^ (p - AcidBase.pKa Ka) = Ka / AcidBase.hOfPH p := by
    rw [show p - AcidBase.pKa Ka = -AcidBase.pKa Ka - (-p) by ring,
      Real.rpow_sub (by norm_num)]
    exact congrArg (· / AcidBase.hOfPH p) (AcidBase.hOfPH_pH hKa)
  rw [hexp, acidDistributionRatio, AcidBase.alpha0]
  have hh := AcidBase.hOfPH_pos p
  field_simp [(add_pos hh hKa).ne', hh.ne']

theorem strictAnti_acid_distribution {K Ka : ℝ} (hK : 0 < K) (hKa : 0 < Ka) :
    StrictAnti (acidDistributionRatio K Ka) := by
  intro p q hpq
  rw [acid_distribution_pH_formula hKa, acid_distribution_pH_formula hKa]
  apply div_lt_div_of_pos_left hK (by positivity)
  exact add_lt_add_right (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 10) (sub_lt_sub_right hpq _)) _

/-- The first tube starts full. Fraction p advances and fraction 1-p stays. -/
def craigTubeFraction (p : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | r + 1, 0 => (1 - p) * craigTubeFraction p r 0
  | r + 1, k + 1 => (1 - p) * craigTubeFraction p r (k + 1) + p * craigTubeFraction p r k

theorem craig_binomial_formula (p : ℝ) (r k : ℕ) :
    craigTubeFraction p r k = r.choose k * p ^ k * (1 - p) ^ (r - k) := by
  induction r generalizing k with
  | zero => cases k <;> simp [craigTubeFraction]
  | succ r ih =>
    cases k with
    | zero => simp [craigTubeFraction, ih, pow_succ, mul_comm]
    | succ k =>
      rw [craigTubeFraction, ih, ih, Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ]
      by_cases hk : k < r
      · rw [show r - k = r - (k + 1) + 1 by omega, pow_succ (1 - p), pow_succ p]
        ring
      · simp only [Nat.choose_eq_zero_of_lt (show r < k + 1 by omega), Nat.cast_zero, zero_mul,
          add_zero, pow_succ]
        ring

theorem craig_tube_probability (p : I) (r k : ℕ) :
    (binomial r p).real {k} = craigTubeFraction p r k := by
  rw [craig_binomial_formula, binomial_real_singleton]

theorem craig_mass_conserved (p : ℝ) (r : ℕ) :
    ∑ k ∈ Finset.range (r + 1), craigTubeFraction p r k = 1 := by
  simp_rw [craig_binomial_formula]
  convert (add_pow p (1 - p) r).symm using 1
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · simp

/-- The probability of moving one tube is the equilibrium organic amount fraction. -/
def transferProbability {K aq org : ℝ} (h : ModelAssumptions K aq org) : I :=
  ⟨extractedFraction K aq org, (extracted_fraction_bounds h).1.le,
    (extracted_fraction_bounds h).2.le⟩

/-- For the same binomial law whose masses are the Craig tube fractions, centering
the tube index at r*p and dividing by sqrt(r)*sqrt(p*(1-p)) gives a standard
normal limit. The totalized expression at r = 0 does not affect convergence. -/
theorem craig_gaussian_limit {K aq org : ℝ} (h : ModelAssumptions K aq org) :
    let p := transferProbability h
    TendstoInDistribution
      (fun (r k : ℕ) => (√(r : ℝ))⁻¹ * (((k : ℝ) - r * p) / √((p : ℝ) * (1 - p))))
      atTop id (fun r => binomial r p) (gaussianReal 0 1) := by
  let p := transferProbability h
  let s := √((p : ℝ) * (1 - p))
  let B := bernoulliMeasure ((1 - p) / s) (-p / s) p
  have hv : 0 < (p : ℝ) * (1 - p) := mul_pos (extracted_fraction_bounds h).1
    (sub_pos.mpr (extracted_fraction_bounds h).2)
  have hs : 0 < s := Real.sqrt_pos.2 hv
  have hs2 : s ^ 2 = p * (1 - (p : ℝ)) := Real.sq_sqrt hv.le
  have mean : ∫ z : ℝ, id z ∂B = 0 := by
    rw [integral_bernoulliMeasure]
    simp only [id_eq, smul_eq_mul]
    ring
  have moment : ∫ z : ℝ, (id z) ^ 2 ∂B = 1 := by
    rw [integral_bernoulliMeasure]
    simp only [id_eq, smul_eq_mul, div_pow]
    field_simp [hs.ne']
    nlinarith only [hs2]
  -- The binomial expansion factors the tube characteristic function into r transfers.
  have transferCharFun (t : ℝ) (r : ℕ) :
      charFun ((binomial r p).map (fun k : ℕ => ((k : ℝ) - r * p) / s)) t =
        charFun (bernoulliMeasure ((1 - p) / s) (-p / s) p) t ^ r := by
    rw [charFun_apply_real, integral_map (.of_discrete : Measurable _).aemeasurable (by fun_prop),
      integral_binomial, charFun_apply_real, integral_bernoulliMeasure, add_pow,
      ← Nat.range_succ_eq_Iic]
    apply Finset.sum_congr rfl
    intro k hk
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_neg, mul_pow]
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Nat.cast_sub hkr]
    have phase :
        (t : ℂ) * ((k - (r : ℂ) * (p : ℝ)) / s) * Complex.I =
          k * ((t : ℂ) * ((1 - (p : ℝ)) / s) * Complex.I) +
            ((r : ℂ) - k) * ((t : ℂ) * (-(p : ℝ) / s) * Complex.I) := by ring
    rw [phase, Complex.exp_add]
    ring
  apply TendstoInDistribution.of_tendsto_charFun (fun _ => Measurable.of_discrete.aemeasurable)
    aemeasurable_id
  intro t
  have limit := tendsto_charFun_inv_sqrt_mul_pow (X := id) (P := B) aemeasurable_id mean moment t
  change Tendsto (fun r : ℕ => charFun ((binomial r p).map
    (fun k : ℕ => (√(r : ℝ))⁻¹ * (((k : ℝ) - r * p) / s))) t) atTop _
  simpa only [charFun_map_mul_comp Measurable.of_discrete.aemeasurable, transferCharFun,
    Measure.map_id, charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul,
    NNReal.coe_one, Complex.ofReal_one, one_mul, zero_sub, neg_div, B] using limit

end
end ChemPaperLib.AnalyticalChemistry.SolventExtractionDistribution
