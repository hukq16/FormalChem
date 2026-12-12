import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-!
# Weighted linear calibration

For a fixed full-rank concentration design, the normal equations determine a unique
weighted line. Pairwise independent responses with affine means and variances inversely
proportional to the weights give exact first and second moments for every linear contrast.
Inverse calibration uses first-order propagation at a nonzero slope. The response of the
unknown sample is measured independently of the calibration. See Miller and Miller,
Statistics and Chemometrics for Analytical Chemistry, 6th ed., chapter 5.
-/

namespace ChemPaperLib.AnalyticalChemistry.WeightedCalibrationRegression

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {n : Nat}

def dot (c y : Fin n → ℝ) : ℝ := ∑ i, c i * y i

def mass (w : Fin n → ℝ) : ℝ := ∑ i, w i

def first (w x : Fin n → ℝ) : ℝ := dot w x

def second (w x : Fin n → ℝ) : ℝ := ∑ i, w i * x i ^ 2

def determinant (w x : Fin n → ℝ) : ℝ := mass w * second w x - first w x ^ 2

structure Regular (w x : Fin n → ℝ) : Prop where
  positive : ∀ i, 0 < w i
  mass_pos : 0 < mass w
  det_pos : 0 < determinant w x

def cross (w x y : Fin n → ℝ) : ℝ := ∑ i, w i * x i * y i

def residualSumSquares (w x y : Fin n → ℝ) (a b : ℝ) : ℝ :=
  ∑ i, w i * (y i - a - b * x i) ^ 2

/-- Components of the inverse normal matrix applied to (u,v). -/
def interceptComponent (w x : Fin n → ℝ) (u v : ℝ) : ℝ :=
  (second w x * u - first w x * v) / determinant w x

def slopeComponent (w x : Fin n → ℝ) (u v : ℝ) : ℝ :=
  (mass w * v - first w x * u) / determinant w x

def intercept (w x y : Fin n → ℝ) : ℝ := interceptComponent w x (dot w y) (cross w x y)

def slope (w x y : Fin n → ℝ) : ℝ := slopeComponent w x (dot w y) (cross w x y)

/-- Weights on observations for estimating u times intercept plus v times slope. -/
def coefficients (w x : Fin n → ℝ) (u v : ℝ) (i : Fin n) : ℝ :=
  w i * (interceptComponent w x u v + slopeComponent w x u v * x i)

def UnbiasedWeights (c x : Fin n → ℝ) (u v : ℝ) : Prop :=
  mass c = u ∧ dot c x = v

def varianceFactor (w c : Fin n → ℝ) : ℝ := ∑ i, c i ^ 2 / w i

variable {w x : Fin n → ℝ}

private lemma component_equations (h : Regular w x) (u v : ℝ) :
    mass w * interceptComponent w x u v + first w x * slopeComponent w x u v = u ∧
    first w x * interceptComponent w x u v + second w x * slopeComponent w x u v = v := by
  unfold interceptComponent slopeComponent
  constructor <;> field_simp [h.det_pos.ne'] <;> unfold determinant <;> ring

private lemma expand_rss (y : Fin n → ℝ) (a b : ℝ) :
    residualSumSquares w x y a b =
      second w y - 2 * a * dot w y - 2 * b * cross w x y +
        a ^ 2 * mass w + (2 * a * b) * first w x + b ^ 2 * second w x := by
  unfold residualSumSquares second first mass dot cross
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The two weighted residual moments at the fitted line vanish. -/
theorem normalEquations (h : Regular w x) (y : Fin n → ℝ) :
    dot w (fun i => y i - intercept w x y - slope w x y * x i) = 0 ∧
    cross w x (fun i => y i - intercept w x y - slope w x y * x i) = 0 := by
  let a := intercept w x y
  let b := slope w x y
  obtain ⟨h₀, h₁⟩ := component_equations h (dot w y) (cross w x y)
  change mass w * a + first w x * b = _ at h₀
  change first w x * a + second w x * b = _ at h₁
  constructor
  · calc
      _ = dot w y - (mass w * a + first w x * b) := by
        unfold dot mass first
        simp only [dot, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by dsimp [a,b]; ring
      _ = 0 := by rw [h₀]; ring
  · calc
      _ = cross w x y - (first w x * a + second w x * b) := by
        unfold cross first second dot
        simp only [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by dsimp [a,b]; ring
      _ = 0 := by rw [h₁]; ring

/-- Completing the square gives the excess loss in two independent coordinates. -/
theorem residualSumSquares_decomposition (h : Regular w x) (y : Fin n → ℝ) (a b : ℝ) :
    residualSumSquares w x y a b - residualSumSquares w x y (intercept w x y) (slope w x y) =
      ((mass w * (a - intercept w x y) + first w x * (b - slope w x y)) ^ 2 +
        determinant w x * (b - slope w x y) ^ 2) / mass w := by
  obtain ⟨h₀, h₁⟩ := component_equations h (dot w y) (cross w x y)
  change mass w * intercept w x y + first w x * slope w x y = _ at h₀
  change first w x * intercept w x y + second w x * slope w x y = _ at h₁
  rw [eq_div_iff h.mass_pos.ne', expand_rss, expand_rss]
  unfold determinant
  linear_combination 2 * mass w * (a - intercept w x y) * h₀ +
    2 * mass w * (b - slope w x y) * h₁

theorem unique_global_minimizer (h : Regular w x) (y : Fin n → ℝ) (a b : ℝ) :
    (∀ a' b', residualSumSquares w x y a b ≤ residualSumSquares w x y a' b') ↔
      a = intercept w x y ∧ b = slope w x y := by
  have best (r s : ℝ) : residualSumSquares w x y (intercept w x y) (slope w x y) ≤
      residualSumSquares w x y r s := by
    apply sub_nonneg.mp
    rw [residualSumSquares_decomposition h]
    exact div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg h.det_pos.le (sq_nonneg _))) h.mass_pos.le
  constructor
  · intro hm
    have hz := sub_eq_zero.mpr (le_antisymm (hm _ _) (best a b))
    rw [residualSumSquares_decomposition h, div_eq_zero_iff] at hz
    have hs := hz.resolve_right h.mass_pos.ne'
    obtain ⟨ha, hb⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _)
      (mul_nonneg h.det_pos.le (sq_nonneg _))).mp hs
    have hb' := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hb).resolve_left h.det_pos.ne'))
    rw [hb'] at ha
    simp [h.mass_pos.ne'] at ha
    exact ⟨by linarith, hb'⟩
  · rintro ⟨rfl,rfl⟩
    exact best

private lemma dot_affine (c : Fin n → ℝ) (a b : ℝ) :
    dot c (fun i => a + b * x i) = a * mass c + b * dot c x := by
  unfold dot mass
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma dual_action (c : Fin n → ℝ) (u v : ℝ) :
    dot (coefficients w x u v) c =
      interceptComponent w x u v * dot w c + slopeComponent w x u v * cross w x c := by
  unfold dot coefficients cross
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem contrast_linear (y : Fin n → ℝ) (u v : ℝ) :
    u * intercept w x y + v * slope w x y = dot (coefficients w x u v) y := by
  rw [dual_action]
  unfold intercept slope interceptComponent slopeComponent
  ring

private lemma dual_unbiased (h : Regular w x) (u v : ℝ) :
    UnbiasedWeights (coefficients w x u v) x u v := by
  obtain ⟨h₀,h₁⟩ := component_equations h u v
  constructor
  · simpa [mass, first, dot, coefficients, mul_add, Finset.sum_add_distrib, mul_comm,
      mul_left_comm, mul_assoc, Finset.mul_sum, Finset.sum_mul] using h₀
  · calc
      _ = interceptComponent w x u v * first w x + slopeComponent w x u v * second w x := by
        unfold dot first second coefficients
        simp only [dot, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = v := by linarith

/-- These two moment constraints characterize unbiasedness for every affine mean. -/
theorem unbiasedWeights_iff (c : Fin n → ℝ) (u v : ℝ) :
    UnbiasedWeights c x u v ↔
      ∀ a b : ℝ, dot c (fun i => a + b * x i) = u * a + v * b := by
  simp_rw [dot_affine]
  constructor
  · rintro ⟨h₀,h₁⟩ a b
    rw [h₀,h₁]; ring
  · intro h
    exact ⟨by simpa using h 1 0, by simpa using h 0 1⟩

private lemma dual_pairing (h : Regular w x) (c : Fin n → ℝ) (u v : ℝ) :
    (∑ i, c i * coefficients w x u v i / w i) =
      interceptComponent w x u v * mass c + slopeComponent w x u v * dot c x := by
  rw [← dot_affine]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold coefficients
  field_simp [(h.positive i).ne']

theorem varianceFactor_exact (h : Regular w x) (u v : ℝ) :
    varianceFactor w (coefficients w x u v) =
      (second w x * u ^ 2 - 2 * first w x * u * v + mass w * v ^ 2) / determinant w x := by
  obtain ⟨hc₀,hc₁⟩ := dual_unbiased h u v
  rw [varianceFactor]
  simp only [pow_two, dual_pairing h, hc₀, hc₁]
  unfold interceptComponent slopeComponent
  ring

/-- The variance gap is a sum of squared coefficient differences. -/
theorem aitken_variance_gap (h : Regular w x) {c : Fin n → ℝ} {u v : ℝ}
    (hc : UnbiasedWeights c x u v) :
    varianceFactor w c - varianceFactor w (coefficients w x u v) =
      varianceFactor w (fun i => c i - coefficients w x u v i) := by
  let k := coefficients w x u v
  have hk := dual_unbiased h u v
  have he : (∑ i, c i * k i / w i) = ∑ i, k i * k i / w i := by
    dsimp [k]
    rw [dual_pairing h, dual_pairing h, hc.1, hc.2, hk.1, hk.2]
  calc
    _ = varianceFactor w (fun i => c i - k i) +
        2 * ((∑ i, c i * k i / w i) - ∑ i, k i * k i / w i) := by
      unfold varianceFactor
      simp only [mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by dsimp [k]; ring
    _ = _ := by rw [he]; ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {Y : Fin n → Ω → ℝ} {a b s : ℝ}

/-- Positive common noise scale, known relative precisions, and independent responses.
Independence is only needed pairwise for the second-moment calculations. -/
structure ModelAssumptions (μ : Measure Ω) (w x : Fin n → ℝ) (Y : Fin n → Ω → ℝ)
    (a b s : ℝ) : Prop where
  design : Regular w x
  scale_pos : 0 < s
  square_integrable : ∀ i, MemLp (Y i) 2 μ
  independent : Pairwise fun i j => IndepFun (Y i) (Y j) μ
  response_mean : ∀ i, (∫ t, Y i t ∂μ) = a + b * x i
  response_variance : ∀ i, variance (Y i) μ = s ^ 2 / w i

theorem modelAssumptions_nonempty :
    Nonempty (ModelAssumptions (Measure.pi fun i : Fin 2 =>
      gaussianReal (1 + i.val) (1 + i.val)) (fun i => (1 + (i.val : ℝ))⁻¹)
      (fun i => (i.val : ℝ)) (fun i w => w i) 1 1 1) := by
  have law (i : Fin 2) :=
    (measurePreserving_eval (fun j : Fin 2 => gaussianReal (1 + j.val) (1 + j.val)) i).hasLaw
  refine ⟨⟨⟨fun i => by positivity, ?_, ?_⟩, zero_lt_one,
    fun i => (law i).memLp (memLp_id_gaussianReal 2), ?_, fun i => ?_, fun i => ?_⟩⟩
  · norm_num [mass, Fin.sum_univ_two]
  · norm_num [determinant, mass, second, first, dot, Fin.sum_univ_two]
  · exact fun _ _ hij => (iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)).indepFun hij
  · simpa using (law i).integral_eq.trans integral_id_gaussianReal
  · simpa using (law i).variance_eq.trans variance_id_gaussianReal

def estimate (c : Fin n → ℝ) (Y : Fin n → Ω → ℝ) (t : Ω) : ℝ :=
  dot c (fun i => Y i t)

omit [IsProbabilityMeasure μ] in
private lemma estimate_L2 (M : ModelAssumptions μ w x Y a b s) (c : Fin n → ℝ) :
    MemLp (estimate c Y) 2 μ :=
  memLp_finsetSum Finset.univ fun i _ => (M.square_integrable i).const_mul (c i)

private lemma estimate_variance (M : ModelAssumptions μ w x Y a b s) (c : Fin n → ℝ) :
    variance (estimate c Y) μ = s ^ 2 * varianceFactor w c := by
  change variance (fun t => ∑ i, c i * Y i t) μ = _
  rw [variance_fun_sum (X := fun i t => c i * Y i t) (fun i => (M.square_integrable i).const_mul _)]
  unfold varianceFactor
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [covariance_const_mul_left, covariance_const_mul_right]
  rw [Finset.sum_eq_single i]
  · rw [covariance_self (M.square_integrable i).aemeasurable, M.response_variance]
    ring
  · intro j _ hji
    simp [(M.independent hji.symm).covariance_eq_zero (M.square_integrable i) (M.square_integrable j)]
  · simp

/-- Expectation refers to the actual random fitted coefficients for arbitrary affine means. -/
theorem contrast_unbiased (M : ModelAssumptions μ w x Y a b s) (u v : ℝ) :
    (∫ t, u * intercept w x (fun i => Y i t) + v * slope w x (fun i => Y i t) ∂μ) =
      u * a + v * b := by
  simp_rw [contrast_linear, dot]
  rw [integral_finsetSum _ (fun i _ => ((M.square_integrable i).integrable (by simp)).const_mul _)]
  simp only [integral_const_mul, M.response_mean]
  exact (unbiasedWeights_iff _ _ _).mp (dual_unbiased M.design u v) a b

/-- The diagonal cases give the intercept and slope variances; the mixed term gives covariance. -/
theorem contrast_variance (M : ModelAssumptions μ w x Y a b s) (u v : ℝ) :
    variance (fun t => u * intercept w x (fun i => Y i t) +
      v * slope w x (fun i => Y i t)) μ =
      s ^ 2 * ((second w x * u ^ 2 - 2 * first w x * u * v + mass w * v ^ 2) /
        determinant w x) := by
  simp_rw [contrast_linear]
  rw [← varianceFactor_exact M.design]
  exact estimate_variance M _

private lemma gap_nonneg (h : Regular w x) (c : Fin n → ℝ) :
    0 ≤ varianceFactor w c := Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (h.positive i).le

private lemma gap_zero (h : Regular w x) (c k : Fin n → ℝ) :
    varianceFactor w (fun i => c i - k i) = 0 ↔ c = k := by
  rw [varianceFactor, Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => div_nonneg (sq_nonneg _) (h.positive i).le)]
  simp [funext_iff, (h.positive _).ne', sub_eq_zero, div_eq_zero_iff]

/-- Aitken's theorem for every contrast, including its equality case. -/
theorem gaussMarkov (M : ModelAssumptions μ w x Y a b s) {c : Fin n → ℝ} {u v : ℝ}
    (hc : UnbiasedWeights c x u v) :
    variance (estimate (coefficients w x u v) Y) μ ≤ variance (estimate c Y) μ ∧
      (variance (estimate (coefficients w x u v) Y) μ = variance (estimate c Y) μ ↔
        c = coefficients w x u v) := by
  have gap := aitken_variance_gap M.design hc
  have nn := gap_nonneg M.design (fun i => c i - coefficients w x u v i)
  simp only [estimate_variance M]
  constructor
  · exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg s)
  · rw [mul_right_inj' (pow_ne_zero 2 M.scale_pos.ne'), ← gap_zero M.design c]
    constructor <;> intro he <;> linarith only [gap, he]

def unitWeights : Fin n → ℝ := fun _ => 1

/-- Strict improvement over OLS for a specified contrast has an exact criterion. -/
theorem strict_improvement_over_ols_iff (M : ModelAssumptions μ w x Y a b s)
    (ho : Regular unitWeights x) (u v : ℝ) :
    variance (estimate (coefficients w x u v) Y) μ <
      variance (estimate (coefficients unitWeights x u v) Y) μ ↔
      coefficients unitWeights x u v ≠ coefficients w x u v := by
  obtain ⟨hle,heq⟩ := gaussMarkov M (dual_unbiased ho u v)
  exact ⟨fun hlt h => hlt.ne (heq.mpr h), fun h => lt_of_le_of_ne hle (heq.not.mpr h)⟩

private lemma recover_weights (h : Regular w x) (i : Fin n) :
    mass w * coefficients w x 1 0 i + first w x * coefficients w x 0 1 i = w i ∧
    first w x * coefficients w x 1 0 i + second w x * coefficients w x 0 1 i = w i * x i := by
  unfold coefficients interceptComponent slopeComponent
  constructor <;> field_simp [h.det_pos.ne'] <;> unfold determinant <;> ring

private lemma three_levels {p q r A B C : ℝ} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp : A + B * p + C * p ^ 2 = 0) (hq : A + B * q + C * q ^ 2 = 0)
    (hr : A + B * r + C * r ^ 2 = 0) : C = 0 := by
  have product : (p-q)*(p-r)*(q-r)*C = 0 := by
    linear_combination (q-r)*hp + (r-p)*hq + (p-q)*hr
  exact (mul_eq_zero.mp product).resolve_left
    (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hpq) (sub_ne_zero.mpr hpr)) (sub_ne_zero.mpr hqr))

/-- Equality is equality of both estimator maps for every response vector. Three distinct
concentration levels rule out saturated designs where unequal weights can give the same fit. -/
theorem coincides_with_ols_iff_constant (h : Regular w x) (ho : Regular unitWeights x)
    {i j k : Fin n} (hij : x i ≠ x j) (hik : x i ≠ x k) (hjk : x j ≠ x k) :
    (∀ y, intercept w x y = intercept unitWeights x y ∧ slope w x y = slope unitWeights x y) ↔
      ∃ t : ℝ, ∀ l, w l = t := by
  constructor
  · intro same
    have eqc (u v : ℝ) (l : Fin n) : coefficients w x u v l = coefficients unitWeights x u v l := by
      let e (m : Fin n) : ℝ := if m = l then 1 else 0
      obtain ⟨ha,hb⟩ := same e
      have he : dot (coefficients w x u v) e = dot (coefficients unitWeights x u v) e := by
        rw [← contrast_linear, ← contrast_linear, ha, hb]
      simpa [dot, e] using he
    let A := fun u v : ℝ => interceptComponent unitWeights x u v
    let B := fun u v : ℝ => slopeComponent unitWeights x u v
    let p := mass w * A 1 0 + first w x * A 0 1
    let q := mass w * B 1 0 + first w x * B 0 1
    let r := first w x * A 1 0 + second w x * A 0 1
    let t := first w x * B 1 0 + second w x * B 0 1
    have forms (l : Fin n) : w l = p + q * x l ∧ w l * x l = r + t * x l := by
      obtain ⟨h₁,h₂⟩ := recover_weights h l
      rw [eqc 1 0 l, eqc 0 1 l] at h₁ h₂
      simp only [coefficients, unitWeights, one_mul] at h₁ h₂
      dsimp [p,q,r,t,A,B]
      constructor <;> linarith only [h₁,h₂]
    have poly (l : Fin n) : -r + (p - t) * x l + q * x l ^ 2 = 0 := by
      obtain ⟨ha,hb⟩ := forms l
      linear_combination hb - x l * ha
    have hq := three_levels hij hik hjk (poly i) (poly j) (poly k)
    exact ⟨p, fun l => by simpa [hq] using (forms l).1⟩
  · rintro ⟨t,hw⟩ y
    have scale (a b : ℝ) : residualSumSquares w x y a b =
        t * residualSumSquares unitWeights x y a b := by
      simp [residualSumSquares, unitWeights, hw, Finset.mul_sum]
    have best := (unique_global_minimizer ho y _ _).mpr ⟨rfl,rfl⟩
    have ht : 0 ≤ t := (hw i) ▸ (h.positive i).le
    have opt := (unique_global_minimizer h y _ _).mp (fun a b => by
      rw [scale, scale]; exact mul_le_mul_of_nonneg_left (best a b) ht)
    exact ⟨opt.1.symm,opt.2.symm⟩

/-- Differential of inverse calibration along arbitrary perturbations of the measured
response, fitted intercept and fitted slope. -/
theorem inverseCalibration_derivative (z a b dz da db : ℝ) (hb : b ≠ 0) :
    HasDerivAt (fun t : ℝ => ((z + t * dz) - (a + t * da)) / (b + t * db))
      ((dz - da - ((z-a)/b) * db) / b) 0 := by
  have line (c d : ℝ) : HasDerivAt (fun t : ℝ => c + t * d) d 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const d).const_add c)
  convert ((line z dz).fun_sub (line a da)).fun_div (line b db) (by simpa using hb) using 1
  simp only [zero_mul, add_zero]
  field_simp

/-- Relative variance of the independent unknown-sample mean is q (e.g. 1/m for
m equal-precision replicates). The final argument is squared response distance. -/
def interpolationSE (w x : Fin n → ℝ) (s b q distanceSq : ℝ) : ℝ :=
  s / |b| * Real.sqrt (q + 1 / mass w + mass w / determinant w x * distanceSq / b ^ 2)

/-- Plug-in standard error with the weighted residual standard deviation and fitted slope.
The residual scale estimate requires more than two observations. -/
def fittedInterpolationSE (w x y : Fin n → ℝ) (z q : ℝ) (_dof : 2 < n) : ℝ :=
  interpolationSE w x
    (Real.sqrt (residualSumSquares w x y (intercept w x y) (slope w x y) / (n - 2 : ℝ)))
    (slope w x y) q ((z - dot w y / mass w) ^ 2)

/-- Exact standard deviation of the first-order propagated concentration. Centering the
perturbations would only shift this linear combination by a deterministic constant. -/
theorem inverseCalibration_standardError (M : ModelAssumptions μ w x Y a b s) (hb : b ≠ 0)
    (z q : ℝ) (Z : Ω → ℝ) (hZ : MemLp Z 2 μ) (hv : variance Z μ = s ^ 2 * q)
    (hi : IndepFun Z (estimate (coefficients w x 1 ((z-a)/b)) Y) μ) :
    Real.sqrt (variance (fun t => (Z t - estimate (coefficients w x 1 ((z-a)/b)) Y t) / b) μ) =
      interpolationSE w x s b q ((z - (a + b * (first w x / mass w))) ^ 2) := by
  let v := (z-a)/b
  let k := coefficients w x 1 v
  change Real.sqrt (variance (fun t => (Z t - estimate k Y t) / b) μ) = _
  change IndepFun Z (estimate k Y) μ at hi
  have hk := estimate_L2 M k
  have hf : varianceFactor w k = 1 / mass w + mass w / determinant w x *
      ((z - (a + b * (first w x / mass w))) ^ 2) / b ^ 2 := by
    rw [varianceFactor_exact M.design]
    dsimp [v]
    field_simp [M.design.mass_pos.ne', M.design.det_pos.ne', hb]
    unfold determinant
    ring
  simp only [div_eq_mul_inv (Z _ - _), variance_mul_const, variance_fun_sub hZ hk,
    hi.covariance_eq_zero hZ hk, mul_zero, sub_zero, hv, estimate_variance M, hf]
  unfold interpolationSE
  rw [show (s ^ 2 * q + s ^ 2 * (1 / mass w + mass w / determinant w x *
        (z - (a + b * (first w x / mass w))) ^ 2 / b ^ 2)) * b⁻¹ ^ 2 =
      (s / b) ^ 2 * (q + 1 / mass w + mass w / determinant w x *
        (z - (a + b * (first w x / mass w))) ^ 2 / b ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _) _, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos M.scale_pos]

theorem interpolationSE_strictMono (h : Regular w x) (hs : 0 < s) (hb : b ≠ 0)
    {q : ℝ} (hq : 0 ≤ q) : StrictMonoOn (interpolationSE w x s b q) (Set.Ici 0) := by
  intro d hd e _ hde
  change 0 ≤ d at hd
  have hratio := div_pos h.mass_pos h.det_pos
  have hb₂ := sq_pos_of_ne_zero hb
  apply mul_lt_mul_of_pos_left _ (div_pos hs (abs_pos.mpr hb))
  apply Real.sqrt_lt_sqrt
  · exact add_nonneg (add_nonneg hq (one_div_nonneg.mpr h.mass_pos.le))
      (div_nonneg (mul_nonneg hratio.le hd) hb₂.le)
  · exact add_lt_add_right (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hde hratio) hb₂) _

/-- Consequences for both fitted parameters on the same probability space. Every
model field enters the least-squares or moment argument, including strict scale positivity
in the equality case of the variance comparison. -/
theorem modelAssumptions_bridge (M : ModelAssumptions μ w x Y a b s) :
    (∀ (y : Fin n → ℝ) (r t : ℝ),
      (∀ r' t', residualSumSquares w x y r t ≤ residualSumSquares w x y r' t') ↔
        r = intercept w x y ∧ t = slope w x y) ∧
    (∀ u v : ℝ, (∫ t, u * intercept w x (fun i => Y i t) +
      v * slope w x (fun i => Y i t) ∂μ) = u * a + v * b) ∧
    (∀ u v : ℝ, variance (fun t => u * intercept w x (fun i => Y i t) +
      v * slope w x (fun i => Y i t)) μ =
      s ^ 2 * ((second w x * u ^ 2 - 2 * first w x * u * v + mass w * v ^ 2) /
        determinant w x)) ∧
    (∀ (u v : ℝ) (c : Fin n → ℝ), UnbiasedWeights c x u v →
      variance (estimate (coefficients w x u v) Y) μ ≤ variance (estimate c Y) μ ∧
      (variance (estimate (coefficients w x u v) Y) μ = variance (estimate c Y) μ ↔
        c = coefficients w x u v)) :=
  ⟨unique_global_minimizer M.design, contrast_unbiased M, contrast_variance M,
    fun _ _ _ hc => gaussMarkov M hc⟩

end

end ChemPaperLib.AnalyticalChemistry.WeightedCalibrationRegression
