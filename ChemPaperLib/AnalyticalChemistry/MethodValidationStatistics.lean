import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic

/-!
# Statistical comparison of analytical methods

Miller and Miller, Statistics and Chemometrics for Analytical Chemistry,
6th edition (2010), chapters 3-4. The certified concentration is exact.
Normal samples are location-scale transforms of independent standard normal
observations. Orthogonal invariance separates the sample mean from the
residual coordinates. Critical values are supplied by the test tables.
Dixon's gap/range rule concerns one suspect endpoint of an ordered sample;
its tabulation presumes an otherwise normal sample.
-/

namespace ChemPaperLib.AnalyticalChemistry.MethodValidationStatistics

open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

noncomputable section

abbrev Sample (n : ℕ) := Fin n → ℝ

def sampleMean {n : ℕ} (x : Sample n) : ℝ := (∑ i, x i) / n

def residualSS {n : ℕ} (x : Sample n) : ℝ := ∑ i, (x i - sampleMean x) ^ 2

/-- A sample of size k + 1 has k residual degrees of freedom. -/
def sampleVariance {k : ℕ} (x : Sample (k + 1)) : ℝ := residualSS x / k

theorem residualSS_eq {n : ℕ} (hn : 0 < n) (x : Sample n) :
    residualSS x = ∑ i, x i ^ 2 - n * sampleMean x ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h : (∑ i, x i) = n * sampleMean x := by unfold sampleMean; field_simp
  unfold residualSS
  simp_rw [show ∀ i, (x i - sampleMean x) ^ 2 =
    x i ^ 2 - x i * (2 * sampleMean x) + sampleMean x ^ 2 by intro i; ring]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem mse_eq_bias_sq_add_variance {X : Ω → ℝ} (hX : MemLp X 2 P) (c : ℝ) :
    (∫ w, (X w - c) ^ 2 ∂P) = (P[X] - c) ^ 2 + Var[X; P] := by
  have h := variance_eq_sub (hX.sub (memLp_const c))
  change Var[fun w => X w - c; P] =
    (∫ w, (X w - c) ^ 2 ∂P) - (∫ w, X w - c ∂P) ^ 2 at h
  rw [variance_sub_const hX.aestronglyMeasurable,
    integral_sub (hX.integrable (by norm_num)) (integrable_const _), integral_const] at h
  simpa using (eq_add_of_sub_eq h.symm).trans (add_comm _ _)

theorem mse_eq_variance_iff_unbiased {X : Ω → ℝ} (hX : MemLp X 2 P) (c : ℝ) :
    (∫ w, (X w - c) ^ 2 ∂P) = Var[X; P] ↔ P[X] = c := by
  rw [mse_eq_bias_sq_add_variance hX, add_eq_right, sq_eq_zero_iff, sub_eq_zero]

omit [IsProbabilityMeasure P] in
theorem variance_sampleMean {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} {v : ℝ}
    (hX : ∀ i, MemLp (X i) 2 P) (hind : Pairwise fun i j => X i ⟂ᵢ[P] X j)
    (hv : ∀ i, Var[X i; P] = v) :
    Var[fun w => sampleMean (fun i => X i w); P] = v / n := by
  have hs := IndepFun.variance_sum (s := Finset.univ) (fun i _ => hX i)
    (fun _ _ _ _ h => hind h)
  simp only [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hn' : (n : ℝ) ≠ 0 := by positivity
  change variance (fun w => (∑ i, X i w) / n) P = _
  simp_rw [div_eq_mul_inv, mul_comm _ (n : ℝ)⁻¹]
  rw [variance_const_mul]
  have hh : (fun w => ∑ i, X i w) = ∑ i, X i := by ext; simp
  rw [hh, hs]
  field_simp

theorem sampleVariance_unbiased {k : ℕ} (hk : 0 < k) {X : Fin (k + 1) → Ω → ℝ} {m v : ℝ}
    (hX : ∀ i, MemLp (X i) 2 P) (hind : Pairwise fun i j => X i ⟂ᵢ[P] X j)
    (hm : ∀ i, P[X i] = m) (hv : ∀ i, Var[X i; P] = v) :
    (∫ w, sampleVariance (fun i => X i w) ∂P) = v := by
  let M := fun w => sampleMean (fun i => X i w)
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have hn : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hM : MemLp M 2 P := by
    simpa [M, sampleMean, div_eq_mul_inv] using
      (memLp_finsetSum' Finset.univ (fun i _ => hX i)).mul_const (((k + 1 : ℕ) : ℝ)⁻¹)
  have hmean : P[M] = m := by
    simp [M, sampleMean, integral_div, integral_finsetSum _ (fun i _ =>
      (hX i).integrable (by norm_num)), hm]
    field_simp
  have hsecond (i) : (∫ w, X i w ^ 2 ∂P) = v + m ^ 2 := by
    have h := variance_eq_sub (hX i)
    change Var[X i; P] = (∫ w, X i w ^ 2 ∂P) - P[X i] ^ 2 at h
    rw [hm, hv] at h
    linarith
  have hsecondM := variance_eq_sub hM
  rw [hmean, variance_sampleMean (Nat.succ_pos k) hX hind hv] at hsecondM
  simp_rw [sampleVariance, residualSS_eq (Nat.succ_pos k)]
  change (∫ w, ((∑ i, X i w ^ 2) - (k + 1 : ℕ) * M w ^ 2) / k ∂P) = v
  rw [integral_div, integral_sub (integrable_finsetSum _ (fun i _ => (hX i).integrable_sq))
    (hM.integrable_sq.const_mul _), integral_const_mul,
    integral_finsetSum _ (fun i _ => (hX i).integrable_sq)]
  simp only [hsecond, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change v / ((k + 1 : ℕ) : ℝ) = (∫ w, M w ^ 2 ∂P) - m ^ 2 at hsecondM
  rw [div_eq_iff hn] at hsecondM
  rw [div_eq_iff hk']
  push_cast at *
  linarith only [hsecondM]

omit [IsProbabilityMeasure P] in
theorem totalVariance_repeatability_betweenLabs {R L : Ω → ℝ}
    (hR : MemLp R 2 P) (hL : MemLp L 2 P) (h : R ⟂ᵢ[P] L) :
    Var[fun w => R w + L w; P] = Var[R; P] + Var[L; P] :=
  h.variance_fun_add hR hL

/-- Paired measurements cancel a common offset; the recovery is in percent. -/
theorem spikeRecovery_affine (offset gain base spike : ℝ) (hs : 0 < spike) :
    100 * ((offset + gain * (base + spike)) - (offset + gain * base)) / spike =
      100 * gain := by field_simp; ring

/-- The joint law of independent standard normal coordinates. -/
abbrev normalCoordinates (n : ℕ) : Measure (Sample n) := Measure.pi fun _ => gaussianReal 0 1

def normalEnergy {k : ℕ} (z : Sample k) : ℝ := (∑ i, z i ^ 2) / k

/-- The chi-square law divided by its degrees of freedom. -/
def scaledChiSquare (k : ℕ) := (normalCoordinates k).map normalEnergy

/-- A standard normal divided by an independent root mean square of k normals. -/
def studentT (k : ℕ) := ((gaussianReal 0 1).prod (normalCoordinates k)).map
  (fun p => p.1 / Real.sqrt (normalEnergy p.2))

/-- The ratio of two independent, degree-normalized chi-squares. -/
def fisherF (k l : ℕ) := ((scaledChiSquare k).prod (scaledChiSquare l)).map
  (fun p => p.1 / p.2)

def tStatistic {k : ℕ} (c : ℝ) (x : Sample (k + 1)) : ℝ :=
  ((sampleMean x - c) * Real.sqrt (k + 1)) / Real.sqrt (sampleVariance x)

/-- Independent measurements with normal marginals of mean m and variance s^2. -/
def NormalSample {n : ℕ} (X : Ω → Sample n) (m s : ℝ) (P : Measure Ω) : Prop :=
  iIndepFun (fun i w => X w i) P ∧
    ∀ i, HasLaw (fun w => X w i) (gaussianReal m ⟨s ^ 2, sq_nonneg _⟩) P

omit [IsProbabilityMeasure P] in
private theorem standardize_law {n : ℕ} {X : Ω → Sample n} {m s : ℝ}
    (hs : 0 < s) (hX : NormalSample X m s P) :
    HasLaw (fun w i => (X w i - m) / s) (normalCoordinates n) P := by
  apply (hX.1.comp (fun _ t => (t - m) / s) (by fun_prop)).hasLaw_pi
  intro i
  have h := gaussianReal_div_const (gaussianReal_sub_const (hX.2 i) m) s
  let v : NNReal := ⟨s ^ 2, sq_nonneg s⟩
  have hv : v ≠ 0 := by
    intro he
    have := congrArg NNReal.toReal he
    change s ^ 2 = 0 at this
    nlinarith
  change HasLaw (fun w => (X w i - m) / s)
    (gaussianReal ((m - m) / s) (v / v)) P at h
  rw [sub_self, zero_div, div_self hv] at h
  exact h

private abbrev Vec (k : ℕ) := EuclideanSpace ℝ (Fin (k + 1))

private def meanAxis (k : ℕ) : Vec k := WithLp.toLp 2 fun _ => (Real.sqrt (k + 1))⁻¹

private def coordAxis (k : ℕ) : Vec k := EuclideanSpace.single 0 1

private def rotation (k : ℕ) : Vec k ≃ₗᵢ[ℝ] Vec k :=
  (ℝ ∙ (meanAxis k - coordAxis k))ᗮ.reflection

private theorem rotation_axis (k : ℕ) : rotation k (meanAxis k) = coordAxis k := by
  apply Submodule.reflection_sub
  have h : ‖meanAxis k‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [meanAxis, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ (k : ℝ) + 1),
      mul_inv_cancel₀ (by positivity : (k : ℝ) + 1 ≠ 0)]
  have h' : ‖coordAxis k‖ = 1 := by simp [coordAxis]
  nlinarith [norm_nonneg (meanAxis k)]

private def rotateSample {k : ℕ} (x : Sample (k + 1)) : Sample (k + 1) :=
  WithLp.ofLp (rotation k (WithLp.toLp 2 x))

private def splitSample {k : ℕ} (x : Sample (k + 1)) : ℝ × Sample k :=
  (rotateSample x 0, fun i => rotateSample x i.succ)

private theorem split_law (k : ℕ) : MeasurePreserving (@splitSample k)
    (normalCoordinates (k + 1)) ((gaussianReal 0 1).prod (normalCoordinates k)) := by
  have hin : MeasurePreserving (WithLp.toLp 2) (normalCoordinates (k + 1))
      (stdGaussian (Vec k)) := ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have hout : MeasurePreserving WithLp.ofLp (stdGaussian (Vec k))
      (normalCoordinates (k + 1)) := by
    refine ⟨by fun_prop, ?_⟩
    rw [← hin.map_eq, Measure.map_map (by fun_prop) hin.measurable]
    exact Measure.map_id
  have hr : MeasurePreserving (rotation k) (stdGaussian (Vec k)) (stdGaussian (Vec k)) :=
    ⟨(rotation k).continuous.measurable, stdGaussian_map _⟩
  have hd := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => gaussianReal 0 1) 0
  convert hd.comp (hout.comp (hr.comp hin)) using 1
  ext x <;> simp [splitSample, rotateSample, Function.comp_def,
    MeasurableEquiv.piFinSuccAbove, Fin.tail]

private theorem split_components {k : ℕ} (x : Sample (k + 1)) :
    (splitSample x).1 = sampleMean x * Real.sqrt (k + 1) ∧
    normalEnergy (splitSample x).2 = sampleVariance x := by
  let z : Vec k := WithLp.toLp 2 x
  have hs : Real.sqrt (k + 1) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hp : 0 < Real.sqrt (k + 1) := by positivity
  have h : (splitSample x).1 = (∑ i, x i) / Real.sqrt (k + 1) := by
    calc
      _ = ⟪coordAxis k, rotation k z⟫ := by simp [splitSample, rotateSample, coordAxis,
        EuclideanSpace.inner_single_left, z]
      _ = ⟪meanAxis k, z⟫ := by rw [← rotation_axis, LinearIsometryEquiv.inner_map_map]
      _ = _ := by simp [meanAxis, PiLp.inner_apply, z, div_eq_mul_inv, Finset.sum_mul]
  have hfirst : (splitSample x).1 = sampleMean x * Real.sqrt (k + 1) := by
    rw [h, sampleMean, Nat.cast_add_one]
    field_simp
    linear_combination -(∑ i, x i) * hs
  refine ⟨hfirst, ?_⟩
  have hh := congrArg (fun a : ℝ => a ^ 2) ((rotation k).norm_map z)
  change ‖rotation k z‖ ^ 2 = ‖z‖ ^ 2 at hh
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ] at hh
  change (splitSample x).1 ^ 2 + (∑ i, (splitSample x).2 i ^ 2) = ∑ i, x i ^ 2 at hh
  rw [hfirst, mul_pow, hs] at hh
  unfold sampleVariance normalEnergy
  rw [residualSS_eq (Nat.succ_pos k), Nat.cast_add_one]
  congr 1
  linarith

private theorem standardized_sample {k : ℕ} (x : Sample (k + 1)) (m : ℝ) {s : ℝ} (hs : 0 < s) :
    let z := fun i => (x i - m) / s
    sampleMean z = (sampleMean x - m) / s ∧
    sampleVariance z = sampleVariance x / s ^ 2 := by
  dsimp only
  have hm : sampleMean (fun i => (x i - m) / s) = (sampleMean x - m) / s := by
    unfold sampleMean
    rw [← Finset.sum_div, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  refine ⟨hm, ?_⟩
  unfold sampleVariance residualSS
  rw [hm]
  simp_rw [← sub_div, sub_sub_sub_cancel_right, div_pow, ← Finset.sum_div]
  ring

private theorem normalEnergy_measurable (k : ℕ) : Measurable (@normalEnergy k) := by
  unfold normalEnergy
  fun_prop

omit [IsProbabilityMeasure P] in
theorem sampleVariance_scaled_law {k : ℕ} (_hk : 0 < k) {X : Ω → Sample (k + 1)}
    {m s : ℝ} (hs : 0 < s) (hX : NormalSample X m s P) :
    HasLaw (fun w => sampleVariance (X w) / s ^ 2) (scaledChiSquare k) P := by
  let Z := fun w i => (X w i - m) / s
  have h := (split_law k).fun_comp_hasLaw (standardize_law hs hX)
  have htail := (measurePreserving_snd (μ := gaussianReal 0 1)
    (ν := normalCoordinates k)).fun_comp_hasLaw h
  apply ((hasLaw_map (normalEnergy_measurable k).aemeasurable).fun_comp htail).congr
  exact Filter.Eventually.of_forall fun w =>
    (standardized_sample (X w) m hs).2.symm.trans (split_components (Z w)).2.symm

omit [IsProbabilityMeasure P] in
theorem tStatistic_hasLaw {k : ℕ} (_hk : 0 < k) {X : Ω → Sample (k + 1)}
    {c s : ℝ} (hs : 0 < s) (hX : NormalSample X c s P) :
    HasLaw (fun w => tStatistic c (X w)) (studentT k) P := by
  let Z := fun w i => (X w i - c) / s
  have hm : Measurable (fun p : ℝ × Sample k => p.1 / Real.sqrt (normalEnergy p.2)) :=
    measurable_fst.div (Real.continuous_sqrt.measurable.comp ((normalEnergy_measurable k).comp measurable_snd))
  apply ((hasLaw_map hm.aemeasurable).fun_comp ((split_law k).fun_comp_hasLaw (standardize_law hs hX))).congr
  apply Filter.Eventually.of_forall
  intro w
  change tStatistic c (X w) = (splitSample (Z w)).1 / Real.sqrt (normalEnergy (splitSample (Z w)).2)
  have hv : 0 ≤ sampleVariance (X w) :=
    div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
  rw [(split_components _).1, (split_components _).2,
    (standardized_sample (X w) c hs).1, (standardized_sample (X w) c hs).2,
    Real.sqrt_div hv,
    Real.sqrt_sq hs.le]
  unfold tStatistic
  field_simp

/-- For nonzero observed spread the two-sided t rule is equivalent to a
threshold in the original concentration units. -/
theorem t_reject_iff {k : ℕ} (x : Sample (k + 1)) (c q : ℝ) (hv : 0 < sampleVariance x) :
    q < |tStatistic c x| ↔
      q * Real.sqrt (sampleVariance x) / Real.sqrt (k + 1) < |sampleMean x - c| := by
  have hs : 0 < Real.sqrt (sampleVariance x) := Real.sqrt_pos.2 hv
  have hn : 0 < Real.sqrt ((k : ℝ) + 1) := by positivity
  rw [tStatistic, abs_div, abs_mul, abs_of_pos hs, abs_of_pos hn,
    lt_div_iff₀ hs, div_lt_iff₀ hn]

omit [IsProbabilityMeasure P] in
private theorem sampleVariance_pos_ae {k : ℕ} (hk : 0 < k) {X : Ω → Sample (k + 1)}
    {c s : ℝ} (hs : 0 < s) (hX : NormalSample X c s P) :
    ∀ᵐ w ∂P, 0 < sampleVariance (X w) := by
  let i : Fin k := ⟨0, hk⟩
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hi := (measurePreserving_eval (fun _ : Fin k => gaussianReal 0 1) i).hasLaw
  have hz : ∀ᵐ z ∂normalCoordinates k, z i ≠ 0 :=
    (hi.ae_iff (p := fun a => a ≠ 0) (by fun_prop)).2 ((gaussianReal 0 1).ae_ne 0)
  have henergy : ∀ᵐ z ∂normalCoordinates k, 0 < normalEnergy z := by
    filter_upwards [hz] with z hz
    apply div_pos _ (by exact_mod_cast hk)
    exact Finset.sum_pos' (fun j _ => sq_nonneg (z j)) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hz⟩
  have hchi := (hasLaw_map (P := normalCoordinates k) (normalEnergy_measurable k).aemeasurable)
  have hpos := (hchi.ae_iff (p := fun a => 0 < a) (by fun_prop)).1 henergy
  have hratio := ((sampleVariance_scaled_law hk hs hX).ae_iff (p := fun a => 0 < a)
    (by fun_prop)).2 hpos
  filter_upwards [hratio] with w hw
  exact (div_pos_iff_of_pos_right (sq_pos_of_pos hs)).1 hw

private theorem studentT_neg (k : ℕ) : MeasurePreserving (fun t : ℝ => -t)
    (studentT k) (studentT k) := by
  let f := fun p : ℝ × Sample k => p.1 / Real.sqrt (normalEnergy p.2)
  have hf : Measurable f := measurable_fst.div
    (Real.continuous_sqrt.measurable.comp ((normalEnergy_measurable k).comp measurable_snd))
  have hneg : MeasurePreserving (fun z : ℝ => -z) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg, by simp [gaussianReal_map_neg]⟩
  have hp := hneg.prod (MeasurePreserving.id (normalCoordinates k))
  refine ⟨measurable_neg, ?_⟩
  change (((gaussianReal 0 1).prod (normalCoordinates k)).map f).map _ = _
  rw [Measure.map_map measurable_neg hf]
  have he : (fun z : ℝ => -z) ∘ f = f ∘ Prod.map (fun z : ℝ => -z) id := by
    funext p
    simp [f, neg_div]
  rw [he, ← Measure.map_map hf hp.measurable, hp.map_eq]
  rfl

omit [IsProbabilityMeasure P] in
/-- An upper-tail table entry with mass alpha/2 yields total rejection
probability alpha under the certified-mean null. -/
theorem t_test_size {k : ℕ} (hk : 0 < k) {X : Ω → Sample (k + 1)} {c s q : ℝ}
    {alpha : ENNReal} (hs : 0 < s) (hX : NormalSample X c s P) (hq : 0 ≤ q)
    (htable : studentT k (Set.Ioi q) = alpha / 2) :
    P {w | q * Real.sqrt (sampleVariance (X w)) / Real.sqrt (k + 1) <
      |sampleMean (X w) - c|} = alpha := by
  have hevent : P {w | q * Real.sqrt (sampleVariance (X w)) / Real.sqrt (k + 1) <
      |sampleMean (X w) - c|} = P {w | q < |tStatistic c (X w)|} := by
    apply measure_congr
    filter_upwards [sampleVariance_pos_ae hk hs hX] with w hw
    exact (t_reject_iff (X w) c q hw).symm
  rw [hevent]
  let T := fun w => tStatistic c (X w)
  have ht := tStatistic_hasLaw hk hs hX
  have hneg := (studentT_neg k).fun_comp_hasLaw ht
  have he : {w | q < |T w|} = {w | q < T w} ∪ {w | q < -T w} := by
    ext w
    simp [lt_abs]
  have hd : Disjoint {w | q < T w} {w | q < -T w} := by
    apply Set.disjoint_left.2
    intro w ha hb
    change q < T w at ha
    change q < -T w at hb
    linarith
  change P {w | q < |T w|} = alpha
  have hmeas : NullMeasurableSet {w | q < -T w} P :=
    hneg.aemeasurable.nullMeasurable measurableSet_Ioi
  rw [he, measure_union₀ hmeas hd.aedisjoint,
    ht.measure_eq (p := fun t => q < t) measurableSet_Ioi,
    hneg.measure_eq (p := fun t => q < t) measurableSet_Ioi]
  change studentT k (Set.Ioi q) + studentT k (Set.Ioi q) = alpha
  rw [htable, ENNReal.add_halves]

/-- Under the equal-precision null the common variance cancels. Each mean
may differ. Independence is needed only for the two variance estimates. -/
theorem varianceRatio_hasLaw {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    {X : Ω → Sample (k + 1)} {Y : Ω → Sample (l + 1)} {m₁ m₂ s : ℝ} (hs : 0 < s)
    (hX : NormalSample X m₁ s P) (hY : NormalSample Y m₂ s P)
    (hind : (fun w => sampleVariance (X w)) ⟂ᵢ[P] (fun w => sampleVariance (Y w))) :
    HasLaw (fun w => sampleVariance (X w) / sampleVariance (Y w)) (fisherF k l) P := by
  have hind' := hind.comp (φ := fun a : ℝ => a / s ^ 2) (ψ := fun b : ℝ => b / s ^ 2)
    (by fun_prop) (by fun_prop)
  have hp := hind'.hasLaw_prod (sampleVariance_scaled_law hk hs hX)
    (sampleVariance_scaled_law hl hs hY)
  have hm : Measurable (fun p : ℝ × ℝ => p.1 / p.2) := measurable_fst.div measurable_snd
  apply ((hasLaw_map hm.aemeasurable).fun_comp hp).congr
  apply Filter.Eventually.of_forall
  intro w
  change _ = (sampleVariance (X w) / s ^ 2) / (sampleVariance (Y w) / s ^ 2)
  field_simp

/-- F critical regions include upper-tail and two-sided precision tests. -/
theorem f_test_size {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    {X : Ω → Sample (k + 1)} {Y : Ω → Sample (l + 1)} {m₁ m₂ s : ℝ} (hs : 0 < s)
    (hX : NormalSample X m₁ s P) (hY : NormalSample Y m₂ s P)
    (hind : (fun w => sampleVariance (X w)) ⟂ᵢ[P] (fun w => sampleVariance (Y w)))
    {region : Set ℝ} (hr : MeasurableSet region) {alpha : ENNReal}
    (hcrit : fisherF k l region = alpha) :
    P {w | sampleVariance (X w) / sampleVariance (Y w) ∈ region} = alpha :=
  ((varianceRatio_hasLaw hk hl hs hX hY hind).measure_eq hr).trans hcrit

inductive SuspectEnd | lower | upper

/-- The input is sorted in increasing order and has at least three entries. -/
def extremeGap {k : ℕ} (side : SuspectEnd) (x : Sample (k + 3)) : ℝ :=
  match side with
  | .lower => x (0 : Fin (k + 2)).succ - x 0
  | .upper => x (Fin.last (k + 2)) - x (Fin.last (k + 1)).castSucc

def sampleRange {k : ℕ} (x : Sample (k + 3)) := x (Fin.last (k + 2)) - x 0

def dixonQ {k : ℕ} (side : SuspectEnd) (x : Sample (k + 3)) :=
  extremeGap side x / sampleRange x

theorem dixonQ_mem_unitInterval {k : ℕ} (side : SuspectEnd) (x : Sample (k + 3))
    (hx : Monotone x) (hr : 0 < sampleRange x) : dixonQ side x ∈ Set.Icc 0 1 := by
  have gap : 0 ≤ extremeGap side x ∧ extremeGap side x ≤ sampleRange x := by
    cases side <;> simp only [extremeGap, sampleRange, sub_nonneg, sub_le_sub_iff_right,
      sub_le_sub_iff_left]
    · exact ⟨hx (Fin.zero_le _), hx (Fin.le_last _)⟩
    · exact ⟨hx (Fin.le_last _), hx (Fin.zero_le _)⟩
  exact ⟨div_nonneg gap.1 hr.le, (div_le_one hr).2 gap.2⟩

/-- Strict exceedance retains an endpoint exactly at the table cutoff. -/
theorem dixon_reject_iff {k : ℕ} (side : SuspectEnd) (x : Sample (k + 3))
    (q : ℝ) (hr : 0 < sampleRange x) :
    q < dixonQ side x ↔ q * sampleRange x < extremeGap side x := lt_div_iff₀ hr

/-- Two independent variance estimates from normal methods of equal precision. -/
structure ModelAssumptions (P : Measure Ω) where
  k : ℕ
  l : ℕ
  first_df_pos : 0 < k
  second_df_pos : 0 < l
  first : Ω → Sample (k + 1)
  second : Ω → Sample (l + 1)
  certified : ℝ
  secondMean : ℝ
  commonSD : ℝ
  sd_pos : 0 < commonSD
  first_normal : NormalSample first certified commonSD P
  second_normal : NormalSample second secondMean commonSD P
  independent_variances :
    (fun w => sampleVariance (first w)) ⟂ᵢ[P] (fun w => sampleVariance (second w))

theorem modelAssumptions_nonempty :
    Nonempty (ModelAssumptions ((normalCoordinates 2).prod (normalCoordinates 2))) := by
  let ν := normalCoordinates 2
  have normal (X : Sample 2 × Sample 2 → Sample 2) (hX : HasLaw X ν (ν.prod ν)) :
      NormalSample X 0 1 (ν.prod ν) := by
    have law (i : Fin 2) : HasLaw (fun w => X w i) (gaussianReal 0 1) (ν.prod ν) :=
      (measurePreserving_eval _ i).fun_comp_hasLaw hX
    refine ⟨(iIndepFun_iff_hasLaw_pi_pi law).2 hX, fun i => ?_⟩
    have hv : (⟨(1 : ℝ) ^ 2, sq_nonneg _⟩ : NNReal) = 1 := by ext; norm_num
    rw [hv]
    exact law i
  have measurableVariance : Measurable (@sampleVariance 1) := by
    unfold sampleVariance residualSS sampleMean
    fun_prop
  exact ⟨⟨1, 1, by decide, by decide, Prod.fst, Prod.snd, 0, 0, 1, zero_lt_one,
    normal _ measurePreserving_fst.hasLaw, normal _ measurePreserving_snd.hasLaw,
    indepFun_prod measurableVariance measurableVariance⟩⟩

theorem modelAssumptions_bridge (a : ModelAssumptions P) :
    HasLaw (fun w => tStatistic a.certified (a.first w)) (studentT a.k) P ∧
    HasLaw (fun w => sampleVariance (a.first w) / sampleVariance (a.second w))
      (fisherF a.k a.l) P :=
  ⟨tStatistic_hasLaw a.first_df_pos a.sd_pos a.first_normal,
   varianceRatio_hasLaw a.first_df_pos a.second_df_pos a.sd_pos a.first_normal
     a.second_normal a.independent_variances⟩

end
end ChemPaperLib.AnalyticalChemistry.MethodValidationStatistics
