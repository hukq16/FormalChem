import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
# Propagation of uncertainty in derived analytical quantities

At a fixed operating point, the sensitivities of a derived quantity give its first-order
deviation as a linear combination of the input deviations. The variance of that combination
is the quadratic form of the sensitivity vector against the input covariance matrix.
The algebraic covariance expansion holds for arbitrary real weights. Its probabilistic
interpretation requires nonnegative, normalized weights: `∀ j, 0 ≤ p j` and `∑ j, p j = 1`.

Independent inputs yield a sum of squared sensitivity-weighted standard deviations.
For two correlated inputs, the off-diagonal terms give the covariance correction, and the
unit diagonal, symmetry and correlation bound ensure a nonnegative variance. The partial
derivatives of products and quotients give the corresponding relative variance formulas.
The propagation formulas describe the linearized response and exclude higher-order effects.
-/

namespace ChemPaperLib.AnalyticalChemistry.UncertaintyPropagation

noncomputable section

/-- First-order deviation of a derived quantity: the scalar product of sensitivities and input
deviations. -/
def linearizedDeviation {n : ℕ} (g delta : Fin n → ℝ) : ℝ := ∑ i, g i * delta i

/-- First-order variance for independent inputs, given by the sum of the squared contributions
from the individual standard deviations. -/
def propagatedVariance {n : ℕ} (g sigma : Fin n → ℝ) : ℝ := ∑ i, (g i * sigma i) ^ 2

/-- Covariance matrix built from standard deviations and a correlation matrix. -/
def covarianceMatrix {n : ℕ} (sigma : Fin n → ℝ) (rho : Fin n → Fin n → ℝ) :
    Fin n → Fin n → ℝ := fun i j => sigma i * sigma j * rho i j

/-- First-order variance with a correlation matrix replacing independence, the quadratic form of
the sensitivity vector against the covariance matrix. -/
def propagatedCovariance {n : ℕ} (g sigma : Fin n → ℝ) (rho : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, g i * g j * covarianceMatrix sigma rho i j

/-- Unit correlation matrix, the independence case. -/
def unitCorrelation {n : ℕ} (i j : Fin n) : ℝ := if i = j then 1 else 0

/-- Partial derivatives of the product `x1 * x2` with respect to both arguments. -/
def productSensitivity (x1 x2 : ℝ) : Fin 2 → ℝ := ![x2, x1]

/-- Partial derivatives of the quotient `x1 / x2` with respect to both arguments. -/
def quotientSensitivity (x1 x2 : ℝ) : Fin 2 → ℝ := ![1 / x2, -(x1 / x2 ^ 2)]

/-- Expectation of a random variable on a finite sample space with weights `p`. -/
def sampleExpectation {m : ℕ} (p : Fin m → ℝ) (X : Fin m → ℝ) : ℝ := ∑ j, p j * X j

/-- Variance of a random variable on a weighted finite sample space. -/
def sampleVariance {m : ℕ} (p : Fin m → ℝ) (X : Fin m → ℝ) : ℝ :=
  ∑ j, p j * (X j - sampleExpectation p X) ^ 2

/-- Covariance of two random variables on a weighted finite sample space. -/
def sampleCovariance {m : ℕ} (p : Fin m → ℝ) (X Y : Fin m → ℝ) : ℝ :=
  ∑ j, p j * (X j - sampleExpectation p X) * (Y j - sampleExpectation p Y)

/-- Data for a first-order propagation at a fixed operating point. -/
structure ModelAssumptions where
  n : ℕ
  g : Fin n → ℝ
  sigma : Fin n → ℝ
  sigma_nonneg : ∀ i, 0 ≤ sigma i
  x : Fin n → ℝ
  x_pos : ∀ i, 0 < x i

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨2, fun _ => 1, fun _ => 1, fun _ => zero_le_one, fun _ => 1, fun _ => zero_lt_one⟩⟩

theorem linearizedDeviation_sq_eq_double_sum {n : ℕ} (g delta : Fin n → ℝ) :
    linearizedDeviation g delta ^ 2 = ∑ i, ∑ j, (g i * delta i) * (g j * delta j) := by
  rw [linearizedDeviation, pow_two, Finset.sum_mul_sum]

theorem propagatedVariance_eq_sum_squares {n : ℕ} (g sigma : Fin n → ℝ) :
    propagatedVariance g sigma = ∑ i, g i ^ 2 * sigma i ^ 2 := by
  simp [propagatedVariance, mul_pow]

theorem propagatedVariance_nonneg {n : ℕ} (g sigma : Fin n → ℝ) :
    0 ≤ propagatedVariance g sigma := by
  exact Finset.sum_nonneg fun i _ => sq_nonneg (g i * sigma i)

theorem propagatedVariance_zero_iff {n : ℕ} {g sigma : Fin n → ℝ} (h : ∀ i, 0 ≤ sigma i) :
    propagatedVariance g sigma = 0 ↔ ∀ i, g i = 0 ∨ sigma i = 0 := by
  rw [propagatedVariance, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (g i * sigma i))]
  constructor
  · intro hz i
    rcases (h i).eq_or_lt with hs | hs
    · exact Or.inr hs.symm
    · exact Or.inl ((mul_eq_zero.mp (sq_eq_zero_iff.mp (hz i (Finset.mem_univ i)))).resolve_right
        hs.ne')
  · rintro hz i _
    rcases hz i with hg | hs <;> simp [*]

theorem propagatedVariance_mono_sigma {n : ℕ} {g sigma tau : Fin n → ℝ} (h : ∀ i, sigma i ≤ tau i)
    (h0 : ∀ i, 0 ≤ sigma i) :
    propagatedVariance g sigma ≤ propagatedVariance g tau := by
  rw [propagatedVariance_eq_sum_squares, propagatedVariance_eq_sum_squares]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h0 i) (h i) 2) (sq_nonneg _)

/-- On a weighted finite sample space whose weights sum to one, the variance of a linear
combination of perturbations is the quadratic form of the coefficients against their covariance
matrix. This is the exact finite-sample content of the first-order propagation formula. -/
theorem sampleVariance_linearCombination {n m : ℕ} {p : Fin m → ℝ} {g : Fin n → ℝ}
    {delta : Fin n → Fin m → ℝ} (hsum : ∑ j, p j = 1) :
    sampleVariance p (fun j => ∑ i, g i * delta i j) =
      ∑ i, ∑ k, g i * g k * sampleCovariance p (delta i) (delta k) := by
  have hmean : sampleExpectation p (fun j => ∑ i, g i * delta i j) =
      ∑ i, g i * sampleExpectation p (delta i) := by
    simp only [sampleExpectation, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  let centered (i : Fin n) (j : Fin m) := sampleExpectation p (fun s => delta i j - delta i s)
  have hcentered (i : Fin n) (j : Fin m) : centered i j = delta i j - sampleExpectation p (delta i) := by
    simp only [centered, sampleExpectation, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hsum, one_mul]
  have hcenter (j : Fin m) :
      (∑ i, g i * delta i j) - sampleExpectation p (fun s => ∑ i, g i * delta i s) =
        linearizedDeviation g (fun i => centered i j) := by
    simp only [hmean, linearizedDeviation, hcentered, mul_sub, Finset.sum_sub_distrib]
  unfold sampleVariance
  simp_rw [hcenter, linearizedDeviation_sq_eq_double_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sampleCovariance, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp only [hcentered]; ring

theorem propagatedCovariance_binary {g sigma : Fin 2 → ℝ} {rho : Fin 2 → Fin 2 → ℝ} :
    propagatedCovariance g sigma rho =
      (g 0 * sigma 0) ^ 2 * rho 0 0 + (g 1 * sigma 1) ^ 2 * rho 1 1 +
        g 0 * sigma 0 * g 1 * sigma 1 * (rho 0 1 + rho 1 0) := by
  simp only [propagatedCovariance, covarianceMatrix, Fin.sum_univ_two]
  ring

theorem propagatedCovariance_unit_correlation {n : ℕ} (g sigma : Fin n → ℝ) :
    propagatedCovariance g sigma (unitCorrelation (n := n)) = propagatedVariance g sigma := by
  unfold propagatedCovariance propagatedVariance
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [covarianceMatrix, unitCorrelation]
    ring
  · intro j _ hji
    simp [covarianceMatrix, unitCorrelation, Ne.symm hji]
  · simp

/-- Cauchy-Schwarz bound in two dimensions: a correlation matrix with unit diagonal and off-diagonal
entries of modulus at most one yields a nonnegative variance. -/
theorem propagatedCovariance_nonneg_of_correlation_bounds {g sigma : Fin 2 → ℝ}
    {rho : Fin 2 → Fin 2 → ℝ} (h00 : rho 0 0 = 1) (h11 : rho 1 1 = 1) (hsym : rho 0 1 = rho 1 0)
    (hbound : |rho 0 1| ≤ 1) :
    0 ≤ propagatedCovariance g sigma rho := by
  rw [propagatedCovariance_binary, h00, h11, ← hsym]
  let a := g 0 * sigma 0
  let b := g 1 * sigma 1
  let r := rho 0 1
  have hr : 0 ≤ (1 - r) * (1 + r) := by
    obtain ⟨hl, hu⟩ := abs_le.mp hbound
    exact mul_nonneg (sub_nonneg.mpr hu) (by dsimp [r]; linarith)
  calc
    0 ≤ (a + r * b) ^ 2 + (1 - r) * (1 + r) * b ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg hr (sq_nonneg _))
    _ = _ := by dsimp [a, b, r]; ring

/-- The first partial derivative of the product is the other factor. -/
theorem product_partial_deriv_first {x1 x2 : ℝ} :
    HasDerivAt (fun z => z * x2) x2 x1 := by
  simpa using (hasDerivAt_id x1).mul_const x2

/-- The second partial derivative of the product is the other factor. -/
theorem product_partial_deriv_second {x1 x2 : ℝ} :
    HasDerivAt (fun z => x1 * z) x1 x2 := by
  simpa using (hasDerivAt_id x2).const_mul x1

theorem quotient_partial_deriv_first {x1 x2 : ℝ} :
    HasDerivAt (fun z => z / x2) (1 / x2) x1 := by
  simpa using (hasDerivAt_id x1).div_const x2

theorem quotient_partial_deriv_second {x1 x2 : ℝ} (hx2 : x2 ≠ 0) :
    HasDerivAt (fun z => x1 / z) (-(x1 / x2 ^ 2)) x2 := by
  simpa [Pi.div_def, neg_div] using
    (hasDerivAt_const x2 x1).div (hasDerivAt_id x2) hx2

/-- Relative variance of a product: substituting the two partial derivatives of `x1 * x2` turns the
squared sensitivity sum into the product of the squared value with the sum of squared relative
standard deviations. -/
theorem propagatedVariance_product_eq_relative {x1 x2 s1 s2 : ℝ} (hx1 : x1 ≠ 0) (hx2 : x2 ≠ 0) :
    propagatedVariance (productSensitivity x1 x2) ![s1, s2] =
      (x1 * x2) ^ 2 * ((s1 / x1) ^ 2 + (s2 / x2) ^ 2) := by
  simp [propagatedVariance, productSensitivity, Fin.sum_univ_two]
  field_simp

theorem propagatedVariance_quotient_eq_relative {x1 x2 s1 s2 : ℝ} (hx1 : x1 ≠ 0) (hx2 : x2 ≠ 0) :
    propagatedVariance (quotientSensitivity x1 x2) ![s1, s2] =
      (x1 / x2) ^ 2 * ((s1 / x1) ^ 2 + (s2 / x2) ^ 2) := by
  simp [propagatedVariance, quotientSensitivity, Fin.sum_univ_two]
  field_simp

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    0 ≤ propagatedVariance M.g M.sigma ∧
      (∀ i, 0 ≤ M.sigma i / M.x i) ∧
      (∀ i, (M.sigma i / M.x i) ^ 2 = M.sigma i ^ 2 / M.x i ^ 2) := by
  exact ⟨propagatedVariance_nonneg M.g M.sigma,
    fun i => div_nonneg (M.sigma_nonneg i) (M.x_pos i).le,
    fun i => div_pow _ _ _⟩

end
end ChemPaperLib.AnalyticalChemistry.UncertaintyPropagation
