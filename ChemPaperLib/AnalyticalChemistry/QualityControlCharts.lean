import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Statistical control charts for analytical measurements

Replicate measurements within a subgroup are independent Gaussians with a known target
and variance. Chart points used in a runs rule are also independent. A run refers to a
specified side and a specified window. The geometric waiting time applies to independent
alarm trials with constant signal probability, for example nonoverlapping windows.

The three-sigma false-alarm probability is rounded to four decimal places. The numerical
enclosure below uses rational bounds on the integral of the standard Gaussian density.
The CUSUM is the signed sum about the target. A signal alone cannot identify its cause.
-/

namespace ChemPaperLib.AnalyticalChemistry.QualityControlCharts

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}

/-- Arithmetic mean of a subgroup of replicates. -/
def subgroupMean (X : Fin n → Ω → ℝ) : Ω → ℝ := (n : ℝ)⁻¹ • ∑ i, X i

/-- Independent Gaussian replicates around the analytical target. -/
structure ModelAssumptions (P : Measure Ω) (n : ℕ) where
  target : ℝ
  v : ℝ≥0
  size_pos : 0 < n
  variance_pos : 0 < v
  reading : Fin n → Ω → ℝ
  law : ∀ i, HasLaw (reading i) (gaussianReal target v) P
  independent : iIndepFun reading P

theorem modelAssumptions_nonempty :
    Nonempty (ModelAssumptions (Measure.pi fun _ : Fin 2 => gaussianReal 0 1) 2) := by
  refine ⟨⟨0, 1, by decide, zero_lt_one, fun i w => w i, fun i => ?_, ?_⟩⟩
  · exact (measurePreserving_eval (fun _ : Fin 2 => gaussianReal 0 1) i).hasLaw
  · exact iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)

theorem subgroupMean_expectation (M : ModelAssumptions P n) :
    ∫ ω, subgroupMean M.reading ω ∂P = M.target := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr M.size_pos.ne'
  simp only [subgroupMean, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, integral_const_mul,
    integral_finsetSum _ (fun i _ => (M.law i).hasGaussianLaw.integrable),
    (M.law _).integral_eq, integral_id_gaussianReal, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem subgroupMean_variance (M : ModelAssumptions P n) :
    variance (subgroupMean M.reading) P = (M.v : ℝ) / n := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr M.size_pos.ne'
  have hv (i : Fin n) : variance (M.reading i) P = M.v := by
    rw [← variance_id_map (M.law i).aemeasurable, (M.law i).map_eq, variance_id_gaussianReal]
  rw [subgroupMean, variance_smul, IndepFun.variance_sum
    (fun i _ => (M.law i).hasGaussianLaw.memLp_two)
    (fun _ _ _ _ hij => M.independent.indepFun hij)]
  simp [hv]
  field_simp

theorem subgroupMean_gaussian (M : ModelAssumptions P n) :
    HasLaw (subgroupMean M.reading) (gaussianReal M.target ((M.v : ℝ) / n).toNNReal) P := by
  have h := (iIndepFun.hasGaussianLaw_sum (fun i => (M.law i).hasGaussianLaw)
    M.independent).smul (n : ℝ)⁻¹
  change HasGaussianLaw (subgroupMean M.reading) P at h
  exact ⟨h.aemeasurable, by rw [h.map_eq_gaussianReal, subgroupMean_expectation M,
    subgroupMean_variance M]⟩

/-- The band is expressed in measurement units on the left and standard errors on the right. -/
theorem shewhart_control_limits (M : ModelAssumptions P n) (k x : ℝ) :
    x ∈ Icc (M.target - k * (Real.sqrt M.v / Real.sqrt n))
      (M.target + k * (Real.sqrt M.v / Real.sqrt n)) ↔
    |(x - M.target) / Real.sqrt (variance (subgroupMean M.reading) P)| ≤ k := by
  rw [subgroupMean_variance M, Real.sqrt_div M.v.coe_nonneg, abs_div,
    abs_of_pos (div_pos (Real.sqrt_pos.2 (by exact_mod_cast M.variance_pos))
      (Real.sqrt_pos.2 (by exact_mod_cast M.size_pos)))]
  rw [div_le_iff₀ (by positivity [M.variance_pos, M.size_pos]), abs_le]
  change _ ≤ _ ∧ _ ≤ _ ↔ _
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- The in-control law in standard-error units. -/
abbrev standardNormal : Measure ℝ := gaussianReal 0 1

private theorem reflect_tail (c : ℝ) : standardNormal.real (Iio (-c)) = standardNormal.real (Ioi c) := by
  have h : HasLaw (fun x : ℝ => -x) standardNormal standardNormal :=
    ⟨by fun_prop, by simp [gaussianReal_map_neg]⟩
  have he : Iio (-c) = {x : ℝ | c < -x} := by
    ext x
    change x < -c ↔ c < -x
    constructor <;> intro hlt <;> linarith
  rw [he]
  exact h.measureReal_eq (p := fun x => c < x) measurableSet_Ioi

theorem shewhart_two_sided_rate {c : ℝ} (hc : 0 ≤ c) :
    standardNormal.real {x | c < |x|} = 2 * standardNormal.real (Ioi c) := by
  have he : {x : ℝ | c < |x|} = Iio (-c) ∪ Ioi c := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, lt_abs]
    grind
  rw [he, measureReal_union (Set.disjoint_left.mpr (fun x hl hr => by
    change x < -c at hl
    change c < x at hr
    linarith)) measurableSet_Ioi, reflect_tail]
  ring

private def kernel (x : ℝ) := Real.exp (-(1 / 2) * x ^ 2)

private theorem kernel_deriv (x : ℝ) : HasDerivAt kernel (-x * kernel x) x := by
  convert (((hasDerivAt_id x).pow 2).const_mul (-(1 / 2) : ℝ)).exp using 1
  · rfl
  · simp [kernel]
    ring

private theorem kernel_decay : Tendsto kernel atTop (𝓝 0) :=
  (exp_neg_mul_sq_isLittleO_exp_neg (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_zero_of_tendsto
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)

private theorem weighted_decay (r : ℝ → ℝ) (hr : ∀ x ≥ 3, 0 ≤ r x ∧ r x ≤ 1) :
    Tendsto (fun x => -(r x * kernel x)) atTop (𝓝 0) := by
  suffices h : Tendsto (fun x => r x * kernel x) atTop (𝓝 0) by simpa using h.neg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds kernel_decay
  · filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
    exact mul_nonneg (hr x hx).1 (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
    exact mul_le_of_le_one_left (Real.exp_pos _).le (hr x hx).2

/-- Integrating the derivatives of two rational multiples of the Gaussian kernel bounds
its tail. These are the second and third convergents of the Mills ratio. -/
private theorem kernel_tail_bounds :
    3 / 10 * kernel 3 ≤ ∫ x in Ioi 3, kernel x ∧
    (∫ x in Ioi 3, kernel x) ≤ 11 / 36 * kernel 3 := by
  let r (x : ℝ) := x / (x ^ 2 + 1)
  let s (x : ℝ) := (x ^ 2 + 2) / (x ^ 3 + 3 * x)
  let f (x : ℝ) := (1 - 2 / (x ^ 2 + 1) ^ 2) * kernel x
  let g (x : ℝ) := (1 + 6 / (x ^ 3 + 3 * x) ^ 2) * kernel x
  have hf (x : ℝ) (_ : x ∈ Ici 3) :
      HasDerivAt (fun t => -(r t * kernel t)) (f x) x := by
    have hd : x ^ 2 + 1 ≠ 0 := by positivity
    convert (((hasDerivAt_id x).div (((hasDerivAt_id x).pow 2).add_const 1) hd).mul
      (kernel_deriv x)).neg using 1
    · rfl
    · dsimp [f]
      field_simp
      ring
  have hg (x : ℝ) (hx : x ∈ Ici 3) :
      HasDerivAt (fun t => -(s t * kernel t)) (g x) x := by
    have hx' : 0 < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) hx
    have hd : x ^ 3 + 3 * x ≠ 0 := by positivity
    convert (((((hasDerivAt_id x).pow 2).add_const 2).div
      (((hasDerivAt_id x).pow 3).add ((hasDerivAt_id x).const_mul 3)) hd).mul
      (kernel_deriv x)).neg using 1
    · rfl
    · dsimp [g]
      field_simp
      ring
  have hfpos (x : ℝ) (hx : x ∈ Ioi 3) : 0 ≤ f x := by
    apply mul_nonneg _ (Real.exp_pos _).le
    change 3 < x at hx
    have hx2 : 1 ≤ x ^ 2 := by nlinarith
    have hden : 2 ≤ (x ^ 2 + 1) ^ 2 := by nlinarith [sq_nonneg (x ^ 2)]
    exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr hden)
  have hgpos (x : ℝ) (_ : x ∈ Ioi 3) : 0 ≤ g x := by
    dsimp [g, kernel]
    positivity
  have hr := weighted_decay r (by
    intro x hx
    dsimp [r]
    constructor
    · exact div_nonneg (by linarith) (by positivity)
    · apply (div_le_one (by positivity)).2
      nlinarith [sq_nonneg (x - 1)])
  have hs := weighted_decay s (by
    intro x hx
    have hx' : 0 < x := by linarith
    dsimp [s]
    constructor
    · positivity
    · apply (div_le_one (by positivity)).2
      nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ x - 1 by linarith)])
  have hki : IntegrableOn kernel (Ioi 3) :=
    (integrable_exp_neg_mul_sq (by norm_num : 0 < (1 / 2 : ℝ))).integrableOn
  have hlo := setIntegral_mono_on (integrableOn_Ioi_deriv_of_nonneg' hf hfpos hr) hki
    measurableSet_Ioi (fun x _ => mul_le_of_le_one_left (Real.exp_pos _).le
      (show 1 - 2 / (x ^ 2 + 1) ^ 2 ≤ 1 by exact sub_le_self _ (by positivity)))
  have hhi := setIntegral_mono_on hki (integrableOn_Ioi_deriv_of_nonneg' hg hgpos hs)
    measurableSet_Ioi (fun x _ => le_mul_of_one_le_left (Real.exp_pos _).le
      (show 1 ≤ 1 + 6 / (x ^ 3 + 3 * x) ^ 2 by exact le_add_of_nonneg_right (by positivity)))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hf hfpos hr] at hlo
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hg hgpos hs] at hhi
  norm_num [r, s] at hlo hhi ⊢
  exact ⟨hlo, hhi⟩

private theorem kernel_three_bounds : 0.01110 < kernel 3 ∧ kernel 3 < 0.01112 := by
  have he : kernel 3 ^ 2 = Real.exp (-1) ^ 9 := by
    simp only [kernel, sq, ← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    norm_num
  have hlo := pow_lt_pow_left₀ Real.exp_neg_one_gt_d9 (by norm_num) (by decide : 9 ≠ 0)
  have hhi := pow_lt_pow_left₀ Real.exp_neg_one_lt_d9 (Real.exp_pos _).le (by decide : 9 ≠ 0)
  rw [← he] at hlo hhi
  norm_num at hlo hhi
  constructor <;> nlinarith [show 0 < kernel 3 from Real.exp_pos _]

theorem three_sigma_false_alarm :
    0.00265 < standardNormal.real {x | 3 < |x|} ∧ standardNormal.real {x | 3 < |x|} < 0.00275 := by
  rw [shewhart_two_sided_rate (by norm_num)]
  have ht : standardNormal.real (Ioi 3) = (∫ x in Ioi 3, kernel x) / Real.sqrt (2 * Real.pi) := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi
        (fun x _ => gaussianPDFReal_nonneg _ _ _))]
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    simp_rw [show ∀ x : ℝ, -x ^ 2 / 2 = -(1 / 2) * x ^ 2 by intro x; ring]
    rw [integral_const_mul]
    change _ * (∫ x in Ioi 3, kernel x) = _
    rw [div_eq_inv_mul]
  rw [ht]
  have hs := Real.sq_sqrt (show 0 ≤ 2 * Real.pi by positivity)
  have hlow : 2.50 < Real.sqrt (2 * Real.pi) := by
    nlinarith [Real.pi_gt_d2, Real.sqrt_nonneg (2 * Real.pi)]
  have hhigh : Real.sqrt (2 * Real.pi) < 2.51 := by nlinarith [Real.pi_lt_d2]
  obtain ⟨hl, hu⟩ := kernel_tail_bounds
  obtain ⟨hel, heu⟩ := kernel_three_bounds
  rw [← mul_div_assoc]
  constructor
  · apply (lt_div_iff₀ (by positivity)).2
    linarith
  · apply (div_lt_iff₀ (by positivity)).2
    linarith

theorem standardized_subgroup_law (M : ModelAssumptions P n) :
    HasLaw (fun ω => (subgroupMean M.reading ω - M.target) /
      Real.sqrt ((M.v : ℝ) / n)) standardNormal P := by
  let w := (M.v : ℝ) / n
  have hw : 0 < w := div_pos (by exact_mod_cast M.variance_pos) (by exact_mod_cast M.size_pos)
  have h := gaussianReal_div_const (gaussianReal_sub_const (subgroupMean_gaussian M) M.target)
    (Real.sqrt w)
  have hv : w.toNNReal / NNReal.mk (Real.sqrt w ^ 2) (sq_nonneg _) = (1 : ℝ≥0) := by
    ext
    simp [Real.sq_sqrt hw.le, Real.toNNReal_of_nonneg hw.le, hw.ne']
  change HasLaw _ (gaussianReal ((M.target - M.target) / Real.sqrt w)
    (w.toNNReal / NNReal.mk (Real.sqrt w ^ 2) (sq_nonneg _))) P at h
  simpa only [sub_self, zero_div, hv] using h

private theorem half_above_target : standardNormal.real (Ioi 0) = 1 / 2 := by
  let := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h := probReal_compl_eq_one_sub (μ := standardNormal) (s := Iio 0) measurableSet_Iio
  rw [compl_Iio, ← measureReal_congr Ioi_ae_eq_Ici] at h
  have hs := reflect_tail 0
  rw [neg_zero] at hs
  linarith

private theorem window_probability {X : Fin n → Ω → ℝ} {ν : Measure ℝ}
    (hi : iIndepFun X P) (hl : ∀ i, HasLaw (X i) ν P) {s : Set ℝ} (hs : MeasurableSet s) :
    P.real (⋂ i, X i ⁻¹' s) = ν.real s ^ n := by
  have h := hi.measure_inter_preimage_eq_mul Finset.univ (sets := fun _ => s) (fun _ _ => hs)
  have hi' (i : Fin n) : P (X i ⁻¹' s) = ν s := (hl i).measure_eq (p := fun x => x ∈ s) hs
  simpa [measureReal_def, hi'] using congrArg ENNReal.toReal h

theorem fixed_side_run_probability {X : Fin n → Ω → ℝ} (hi : iIndepFun X P)
    (hl : ∀ i, HasLaw (X i) standardNormal P) :
    P.real (⋂ i, X i ⁻¹' Ioi 0) = (1 / 2 : ℝ) ^ n := by
  rw [window_probability hi hl measurableSet_Ioi, half_above_target]

private theorem normal_interval_pos {a b : ℝ} (h : a < b) : 0 < standardNormal.real (Ioo a b) := by
  let : standardNormal.IsOpenPosMeasure := (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  exact ENNReal.toReal_pos ((Measure.measure_Ioo_pos standardNormal).mpr h).ne' (by finiteness)

/-- A persistent upward shift strictly increases the chance of an upper-side run. -/
theorem shifted_run_power {X : Fin n → Ω → ℝ} (hi : iIndepFun X P)
    (hl : ∀ i, HasLaw (X i) standardNormal P) (hn : n ≠ 0) {d : ℝ} (hd : 0 < d) :
    (1 / 2 : ℝ) ^ n < P.real (⋂ i, {ω | 0 < X i ω + d}) := by
  have he (i : Fin n) : {ω | 0 < X i ω + d} = X i ⁻¹' Ioi (-d) := by
    ext ω
    change 0 < X i ω + d ↔ -d < X i ω
    constructor <;> intro hlt <;> linarith
  simp_rw [he]
  rw [window_probability hi hl measurableSet_Ioi]
  apply pow_lt_pow_left₀ _ (by norm_num) hn
  have hsub : Ioi 0 ∪ Ioo (-d) 0 ⊆ Ioi (-d) := by
    intro x hx
    rcases hx with hx | hx
    · exact lt_trans (neg_lt_zero.mpr hd) hx
    · exact hx.1
  have hm := measureReal_mono (μ := standardNormal) hsub
  have hdj : Disjoint (Ioi (0 : ℝ)) (Ioo (-d) 0) :=
    Set.disjoint_left.mpr fun _ ha hb => (not_lt_of_gt ha) hb.2
  rw [measureReal_union hdj measurableSet_Ioo, half_above_target] at hm
  linarith [normal_interval_pos (neg_lt_zero.mpr hd)]

/-- On the same window, adding an upper-side run to a point alarm strictly raises the
in-control rate. Windows entirely inside the upper half of the band supply extra alarms. -/
theorem combined_rule_false_alarm {X : Fin n → Ω → ℝ} (hi : iIndepFun X P)
    (hl : ∀ i, HasLaw (X i) standardNormal P) (j : Fin n) {c : ℝ} (hc : 0 < c) :
    P.real {ω | c < |X j ω|} <
      P.real ({ω | c < |X j ω|} ∪ ⋂ i, X i ⁻¹' Ioi 0) := by
  let := (hl j).hasGaussianLaw.isProbabilityMeasure
  let A := {ω | c < |X j ω|}
  let B := ⋂ i, X i ⁻¹' Ioo 0 c
  have hd : Disjoint B A := by
    apply Set.disjoint_left.mpr
    intro ω hb ha
    have h : 0 < X j ω ∧ X j ω < c := mem_iInter.mp hb j
    change c < |X j ω| at ha
    rw [abs_of_pos h.1] at ha
    exact ha.not_gt h.2
  have hm : NullMeasurableSet A P := (hl j).aemeasurable.nullMeasurableSet_preimage
    (s := {x | c < |x|}) (measurableSet_lt measurable_const continuous_abs.measurable)
  have hb : 0 < P.real B := by
    dsimp [B]
    rw [window_probability hi hl measurableSet_Ioo]
    exact pow_pos (normal_interval_pos hc) _
  have hsub : B ∪ A ⊆ A ∪ ⋂ i, X i ⁻¹' Ioi 0 := by
    rintro ω (h | h)
    · exact Or.inr (mem_iInter.mpr fun i => (mem_iInter.mp h i).1)
    · exact Or.inl h
  have hle := measureReal_mono (μ := P) hsub
  rw [measureReal_union₀ hm hd.aedisjoint] at hle
  change P.real A < _
  linarith

/-- Signed cumulative deviation through the first n chart points. -/
def cusum (target : ℝ) (x : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, (x i - target)

theorem cusum_sustained_shift {target d : ℝ} {x : ℕ → ℝ}
    (h : ∀ i < n, x i = target + d) : cusum target x n = n * d := by
  unfold cusum
  calc
    _ = ∑ _i ∈ Finset.range n, d := Finset.sum_congr rfl fun i hi => by
      rw [h i (Finset.mem_range.mp hi)]
      ring
    _ = _ := by simp

/-- Positive constant shifts cross a strict upper decision interval at exactly these times. -/
theorem cusum_detection_time {target d interval : ℝ} (hd : 0 < d) {x : ℕ → ℝ}
    (h : ∀ i < n, x i = target + d) :
    interval < cusum target x n ↔ interval / d < n := by
  rw [cusum_sustained_shift h, div_lt_iff₀ hd]

/-- A shift in the expectation gives linear expected drift even with noisy observations. -/
theorem cusum_expected_drift [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {target d : ℝ}
    (hint : ∀ i < n, Integrable (X i) P) (hmean : ∀ i < n, ∫ ω, X i ω ∂P = target + d) :
    (∫ ω, cusum target (fun i => X i ω) n ∂P) = n * d := by
  unfold cusum
  rw [integral_finsetSum (f := fun i ω => X i ω - target) _
    (fun i hi => (hint i (Finset.mem_range.mp hi)).sub (integrable_const _))]
  calc
    _ = ∑ _i ∈ Finset.range n, d := Finset.sum_congr rfl fun i hi => by
      rw [integral_sub (hint i (Finset.mem_range.mp hi)) (integrable_const _),
        hmean i (Finset.mem_range.mp hi), integral_const]
      simp
    _ = _ := by simp

/-- Count the signaling trial as well as all preceding failures. -/
def averageRunLength (p : unitInterval) (_hp : 0 < (p : ℝ)) : ℝ := ∫ k : ℕ, ((k : ℝ) + 1) ∂geometricMeasure p

theorem geometric_average_run_length {p : unitInterval} (hp : 0 < (p : ℝ)) :
    averageRunLength p hp = 1 / (p : ℝ) := by
  have hp' : p ≠ 0 := fun h => by simp [h] at hp
  have hq : ‖1 - (p : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr p.2.2)]
    linarith
  have hs := ((hasSum_coe_mul_geometric_of_norm_lt_one hq).add
    (hasSum_geometric_of_norm_lt_one hq)).mul_right (p : ℝ)
  rw [averageRunLength, integral_geometricMeasure hp']
  calc
    _ = _ := (hs.congr_fun (fun k => by dsimp; ring)).tsum_eq
    _ = _ := by
      simp only [sub_sub_cancel]
      field_simp [hp.ne']
      ring

theorem average_run_length_antitone {p q : unitInterval} (hp : 0 < (p : ℝ)) (hpq : p ≤ q) :
    averageRunLength q (hp.trans_le hpq) ≤ averageRunLength p hp := by
  rw [geometric_average_run_length (hp.trans_le hpq), geometric_average_run_length hp]
  exact one_div_le_one_div_of_le hp hpq

theorem modelAssumptions_bridge (M : ModelAssumptions P n) :
    let band := Icc (M.target - 3 * (Real.sqrt M.v / Real.sqrt n))
      (M.target + 3 * (Real.sqrt M.v / Real.sqrt n))
    0.00265 < P.real {ω | subgroupMean M.reading ω ∉ band} ∧
      P.real {ω | subgroupMean M.reading ω ∉ band} < 0.00275 := by
  dsimp only
  have h := (standardized_subgroup_law M).measureReal_eq
    (p := fun z => 3 < |z|) (measurableSet_lt measurable_const continuous_abs.measurable)
  simp_rw [shewhart_control_limits M, subgroupMean_variance M, not_le]
  rw [h]
  exact three_sigma_false_alarm

end
end ChemPaperLib.AnalyticalChemistry.QualityControlCharts
