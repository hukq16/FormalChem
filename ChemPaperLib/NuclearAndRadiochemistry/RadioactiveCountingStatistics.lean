import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Radioactive counting statistics

The incident count is modeled by the limit of independent Bernoulli time slots.
A slot has probability proportional to its duration once the partition is fine
enough. This describes a constant Poisson source with no background. The law
and moments below apply to incident counts, before detector losses.

An extending detector accepts an arrival if the preceding dead-time window is
empty. Independent Poisson increments give the same empty-window probability
at an incoming event. In a non-extending detector only accepted arrivals start
dead intervals, so these intervals are disjoint. The two stationary counting
rules below express these respective live fractions.
-/

namespace ChemPaperLib.NuclearAndRadiochemistry.RadioactiveCountingStatistics

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

noncomputable section

/-- Probability of one hit per slot in a finite partition. -/
def slotProbability (exposure : ℝ≥0) (n : ℕ) : unitInterval :=
  ⟨min 1 ((exposure : ℝ) / n), le_min zero_le_one (by positivity), min_le_left _ _⟩

/-- Refinement of independent Bernoulli slots recovers the incident count law. -/
def HasSlotLimit (counts : Measure ℕ) (rate time : ℝ≥0) : Prop :=
  ∀ k, Tendsto (fun n => (binomial n (slotProbability (rate * time) n)).real {k})
    atTop (𝓝 (counts.real {k}))

private theorem slot_intensity (x : ℝ≥0) :
    Tendsto (fun n : ℕ => (n : ℝ) * slotProbability x n) atTop (𝓝 (x : ℝ)) := by
  apply tendsto_const_nhds.congr'
  obtain ⟨N, hN⟩ := exists_nat_ge (x : ℝ)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hxn : (x : ℝ) ≤ n := hN.trans (by exact_mod_cast (show N ≤ n by omega))
  change (x : ℝ) = (n : ℝ) * min 1 ((x : ℝ) / n)
  rw [min_eq_right ((div_le_one hn').mpr hxn)]
  field_simp

theorem binomialSlotLimit (rate time : ℝ≥0) :
    HasSlotLimit (poissonMeasure (rate * time)) rate time := by
  let x := rate * time
  intro k
  simpa only [x, binomial_real_singleton, poissonMeasure_real_singleton, mul_div_assoc] using
    tendsto_choose_mul_pow_of_tendsto_mul_atTop k (slot_intensity x)

theorem intervalCountLaw {counts : Measure ℕ} [IsFiniteMeasure counts] {rate time : ℝ≥0}
    (h : HasSlotLimit counts rate time) : counts = poissonMeasure (rate * time) := by
  exact Measure.ext_of_measureReal_singleton fun k =>
    tendsto_nhds_unique (h k) (binomialSlotLimit rate time k)

private abbrev mass (x : ℝ≥0) (n : ℕ) : ℝ :=
  Real.exp (-(x : ℝ)) * (x : ℝ) ^ n / n.factorial

private theorem mass_step (x : ℝ≥0) (n : ℕ) :
    mass x (n + 1) * ((n : ℝ) + 1) = (x : ℝ) * mass x n := by
  unfold mass
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hf : (0 : ℝ) < n.factorial := by positivity
  field_simp

private theorem first_sum (x : ℝ≥0) :
    HasSum (fun n : ℕ => mass x n * (n : ℝ)) (x : ℝ) := by
  rw [← hasSum_nat_add_iff' 1]
  simpa [Nat.cast_add, mass_step] using (hasSum_one_poissonMeasure x).mul_left (x : ℝ)

private theorem square_sum (x : ℝ≥0) :
    HasSum (fun n : ℕ => mass x n * (n : ℝ) ^ 2) ((x : ℝ) * (x + 1)) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, sub_zero]
  convert ((first_sum x).add (hasSum_one_poissonMeasure x)).mul_left (x : ℝ) using 1
  funext n
  push_cast
  rw [pow_two, ← mul_assoc, mass_step]
  unfold mass
  ring

theorem intervalCountMean {counts : Measure ℕ} [IsFiniteMeasure counts] {rate time : ℝ≥0}
    (h : HasSlotLimit counts rate time) : (∫ n : ℕ, (n : ℝ) ∂counts) = rate * (time : ℝ) := by
  rw [intervalCountLaw h, integral_poissonMeasure]
  exact (first_sum (rate * time)).tsum_eq

theorem intervalCountVariance {counts : Measure ℕ} [IsFiniteMeasure counts] {rate time : ℝ≥0}
    (h : HasSlotLimit counts rate time) :
    variance (fun n : ℕ => (n : ℝ)) counts = rate * (time : ℝ) := by
  let x := rate * time
  rw [variance_eq_integral (by fun_prop), intervalCountMean h, intervalCountLaw h,
    integral_poissonMeasure]
  have hs := ((square_sum x).sub ((first_sum x).mul_left (2 * (x : ℝ)))).add
    ((hasSum_one_poissonMeasure x).mul_left ((x : ℝ) ^ 2))
  apply HasSum.tsum_eq
  convert hs using 1
  · funext n
    change mass x n * ((n : ℝ) - x) ^ 2 = _
    change _ = mass x n * (n : ℝ) ^ 2 - 2 * (x : ℝ) * (mass x n * n) + (x : ℝ) ^ 2 * mass x n
    ring
  · change (x : ℝ) = _
    ring

theorem emptyWindowProbability {counts : Measure ℕ} [IsFiniteMeasure counts] {rate time : ℝ≥0}
    (h : HasSlotLimit counts rate time) :
    counts.real {0} = Real.exp (-(rate * (time : ℝ))) := by
  simp [intervalCountLaw h, poissonMeasure_real_singleton]

/-- In a unit acquisition interval, each of n slots contributes a count when
it contains a hit and its independent preceding window is empty. -/
def ExtendingReading (rate : ℝ≥0) (observed : ℝ) (window : Measure ℕ) : Prop :=
  Tendsto (fun n : ℕ => (n : ℝ) * (slotProbability rate n * window.real {0}))
    atTop (𝓝 observed)

/-- The live fraction and the fraction covered by disjoint busy intervals sum to one. -/
def NonextendingReading (rate dead observed : ℝ) : Prop :=
  ∃ live ∈ Icc (0 : ℝ) 1, live + dead * observed = 1 ∧ observed = rate * live

private theorem extending_limit (r : ℝ≥0) (window : Measure ℕ) :
    ExtendingReading r ((r : ℝ) * window.real {0}) window := by
  simpa only [ExtendingReading, mul_assoc] using (slot_intensity r).mul_const (window.real {0})

theorem paralysableRate {window : Measure ℕ} [IsFiniteMeasure window] {rate dead : ℝ≥0}
    {observed : ℝ} (hw : HasSlotLimit window rate dead)
    (h : ExtendingReading rate observed window) :
    observed = rate * Real.exp (-(rate * (dead : ℝ))) := by
  rw [← emptyWindowProbability hw]
  exact tendsto_nhds_unique h (extending_limit rate window)

theorem nonparalysableRate {r d m : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d) :
    NonextendingReading r d m ↔ m = r / (1 + r * d) := by
  have hden : 0 < 1 + r * d := by positivity
  constructor
  · rintro ⟨l, _, hl, hm⟩
    apply (eq_div_iff hden.ne').mpr
    linear_combination r * hl + hm
  · rintro rfl
    refine ⟨1 / (1 + r * d), ⟨by positivity, (div_le_one hden).mpr (by nlinarith)⟩, ?_, ?_⟩
    · field_simp
    · ring

theorem nonparalysableStrictMono {d : ℝ} (hd : 0 ≤ d) :
    StrictMonoOn (fun r : ℝ => r / (1 + r * d)) (Ici 0) := by
  intro a ha b hb hab
  change 0 ≤ a at ha
  change 0 ≤ b at hb
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

/-- On its physical domain the inverse follows from the live-time balance. -/
theorem nonparalysableCorrection {r d m : ℝ} (hr : 0 ≤ r) (hd : 0 < d) (hm : m < 1 / d) :
    NonextendingReading r d m ↔ r = m / (1 - m * d) := by
  rw [nonparalysableRate hr hd.le, eq_div_iff (by positivity : 1 + r * d ≠ 0),
    eq_div_iff (sub_pos.mpr ((lt_div_iff₀ hd).mp hm)).ne']
  constructor <;> intro h <;> linarith only [h]

/-- The reciprocal dead time is the excluded upper endpoint of observed rates. -/
theorem nonparalysableRange {d m : ℝ} (hd : 0 < d) :
    (∃ r ≥ 0, NonextendingReading r d m) ↔ m ∈ Ico 0 (1 / d) := by
  constructor
  · rintro ⟨r, hr, h⟩
    rw [(nonparalysableRate hr hd.le).mp h]
    refine ⟨by positivity, (div_lt_div_iff₀ (by positivity) hd).mpr ?_⟩
    linarith
  · rintro ⟨hm, hmd⟩
    have hp := sub_pos.mpr ((lt_div_iff₀ hd).mp hmd)
    have hr := div_nonneg hm hp.le
    exact ⟨_, hr, (nonparalysableCorrection hr hd hmd).mpr rfl⟩

theorem nonparalysableCorrectionStrictMono {d : ℝ} (hd : 0 < d) :
    StrictMonoOn (fun m : ℝ => m / (1 - m * d)) (Ico 0 (1 / d)) := by
  intro a ha b hb hab
  apply (div_lt_div_iff₀ (sub_pos.mpr ((lt_div_iff₀ hd).mp ha.2))
    (sub_pos.mpr ((lt_div_iff₀ hd).mp hb.2))).mpr
  nlinarith

private theorem extending_deriv (d r : ℝ) :
    deriv (fun x : ℝ => x * Real.exp (-(x * d))) r = Real.exp (-(r * d)) * (1 - r * d) := by
  have h := (hasDerivAt_id r).mul (((hasDerivAt_id r).mul_const d).neg.exp)
  change HasDerivAt (fun x : ℝ => x * Real.exp (-(x * d)))
    (1 * Real.exp (-(r * d)) + r * (Real.exp (-(r * d)) * -(1 * d))) r at h
  rw [h.deriv]
  ring

theorem paralysableIncreasing {d : ℝ} (hd : 0 < d) :
    StrictMonoOn (fun r : ℝ => r * Real.exp (-(r * d))) (Icc 0 (1 / d)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) (by fun_prop)
  intro x hx
  rw [interior_Icc] at hx
  rw [extending_deriv]
  exact mul_pos (Real.exp_pos _) (sub_pos.mpr ((lt_div_iff₀ hd).mp hx.2))

theorem paralysableDecreasing {d : ℝ} (hd : 0 < d) :
    StrictAntiOn (fun r : ℝ => r * Real.exp (-(r * d))) (Ici (1 / d)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) (by fun_prop)
  intro x hx
  rw [interior_Ici] at hx
  rw [extending_deriv]
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (sub_neg.mpr ((div_lt_iff₀ hd).mp hx))

private theorem peak_value {d : ℝ} (hd : 0 < d) :
    1 / d * Real.exp (-(1 / d * d)) = Real.exp (-1) / d := by
  rw [div_mul_cancel₀ _ hd.ne']
  ring

theorem paralysableUniquePeak {d : ℝ} (hd : 0 < d) :
    1 / d * Real.exp (-(1 / d * d)) = Real.exp (-1) / d ∧
      ∀ r ≥ 0, r ≠ 1 / d → r * Real.exp (-(r * d)) < Real.exp (-1) / d := by
  refine ⟨peak_value hd, ?_⟩
  intro r hr hne
  rw [← peak_value hd]
  rcases lt_or_gt_of_ne hne with h | h
  · exact paralysableIncreasing hd ⟨hr, h.le⟩ ⟨by positivity, le_rfl⟩ h
  · exact paralysableDecreasing hd (show (1 / d : ℝ) ∈ Ici (1 / d) by simp) (show r ∈ Ici (1 / d) from h.le) h

theorem paralysableTwoRates {d m : ℝ} (hd : 0 < d) (hm : 0 < m)
    (hlt : m < Real.exp (-1) / d) :
    ∃ a ∈ Ioo 0 (1 / d), ∃ b ∈ Ioi (1 / d),
      a * Real.exp (-(a * d)) = m ∧ b * Real.exp (-(b * d)) = m ∧
      ∀ r ≥ 0, r * Real.exp (-(r * d)) = m → r = a ∨ r = b := by
  let f := fun x : ℝ => x * Real.exp (-(x * d))
  have hc : Continuous f := by
    dsimp [f]
    fun_prop
  have hpeak : m < f (1 / d) := by simpa only [f, peak_value hd] using hlt
  have hzero : f 0 < m := by simpa [f] using hm
  have ht : Tendsto f atTop (𝓝 0) := by
    have he := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.atTop_mul_const hd)
    have he' := he.div_const d
    convert he' using 1
    · funext x
      simp [f, hd.ne', mul_assoc, mul_comm]
    · simp
  obtain ⟨b, hb, hb'⟩ := ((eventually_gt_atTop (1 / d)).and
    (ht.eventually (Iio_mem_nhds hm))).exists
  obtain ⟨x, hx, hxm⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ 1 / d)
    hc.continuousOn (show m ∈ Icc (f 0) (f (1 / d)) from ⟨hzero.le, hpeak.le⟩)
  obtain ⟨y, hy, hym⟩ := intermediate_value_Icc' hb.le hc.continuousOn
    (show m ∈ Icc (f b) (f (1 / d)) from ⟨le_of_lt hb', hpeak.le⟩)
  refine ⟨x, ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩,
    y, lt_of_le_of_ne hy.1 ?_, hxm, hym, ?_⟩
  · rintro rfl
    exact hzero.ne hxm
  · rintro rfl
    exact hpeak.ne' hxm
  · rintro rfl
    exact hpeak.ne' hym
  · intro r hr he
    rcases le_or_gt r (1 / d) with hlo | hhi
    · exact Or.inl ((paralysableIncreasing hd).injOn ⟨hr, hlo⟩ hx (he.trans hxm.symm))
    · exact Or.inr ((paralysableDecreasing hd).injOn hhi.le hy.1 (he.trans hym.symm))

/-- Source and detector data with operational assumptions on counting and live time. -/
structure ModelAssumptions where
  rate : ℝ≥0
  time : ℝ≥0
  dead : ℝ≥0
  counts : ℝ≥0 → ProbabilityMeasure ℕ
  slots : ∀ t, HasSlotLimit (counts t) rate t
  extending : ℝ
  nonextending : ℝ
  accepts : ExtendingReading rate extending (counts dead)
  liveBalance : NonextendingReading rate dead nonextending

private theorem modelAssumptions_realizable (r t d : ℝ≥0) :
    ∃ M : ModelAssumptions, M.rate = r ∧ M.time = t ∧ M.dead = d := by
  let counts (s : ℝ≥0) : ProbabilityMeasure ℕ := ⟨poissonMeasure (r * s), inferInstance⟩
  exact ⟨⟨r, t, d, counts, binomialSlotLimit r, _, _, extending_limit r _,
    (nonparalysableRate r.coe_nonneg d.coe_nonneg).mpr rfl⟩, rfl, rfl, rfl⟩

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    (M.counts M.time : Measure ℕ) = poissonMeasure (M.rate * M.time) ∧
    (∫ n : ℕ, (n : ℝ) ∂(M.counts M.time : Measure ℕ)) = M.rate * (M.time : ℝ) ∧
    variance (fun n : ℕ => (n : ℝ)) (M.counts M.time : Measure ℕ) = M.rate * (M.time : ℝ) ∧
    M.extending = M.rate * Real.exp (-(M.rate * (M.dead : ℝ))) ∧
    M.nonextending = M.rate / (1 + M.rate * (M.dead : ℝ)) :=
  ⟨intervalCountLaw (M.slots _), intervalCountMean (M.slots _), intervalCountVariance (M.slots _),
    paralysableRate (M.slots _) M.accepts,
    (nonparalysableRate M.rate.coe_nonneg M.dead.coe_nonneg).mp M.liveBalance⟩

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions := by
  obtain ⟨M, _⟩ := modelAssumptions_realizable 1 1 1
  exact ⟨M⟩

end ChemPaperLib.NuclearAndRadiochemistry.RadioactiveCountingStatistics
