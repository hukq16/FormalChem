import ChemPaperLib.QuantumChemistry.SlaterDeterminant
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Gaussian product theorem and Boys integral evaluation

## ModelAssumptions

Each primitive has a positive real exponent, a real center and three natural angular indices.
The Boys bound assumes a nonnegative argument. Unnormalized primitives use Lebesgue measure. The Cartesian
coordinates carry product volume; squared distances use the Euclidean norm. Completing the
square and translating the polynomial to the product center leave only centered moments.
Integration by parts gives both the whole-line and finite-interval recurrences.

S. F. Boys, “Electronic wave functions I: a general method of calculation for the stationary
states of any molecular system”, Proceedings of the Royal Society A 200 (1950), 542–554.
-/

namespace ChemPaperLib.QuantumChemistry.GaussianIntegrals

noncomputable section

open MeasureTheory Real Finset
open scoped BigOperators

abbrev Cartesian := Fin 3 → ℝ

def g1D (a A : ℝ) (l : ℕ) (x : ℝ) : ℝ :=
  (x - A) ^ l * exp (-a * (x - A) ^ 2)

def g3D (a : ℝ) (A : Cartesian) (l : Fin 3 → ℕ) (r : Cartesian) : ℝ :=
  ∏ d, g1D a (A d) (l d) (r d)

def center (a b A B : ℝ) : ℝ := (a * A + b * B) / (a + b)

def reducedExponent (a b : ℝ) : ℝ := a * b / (a + b)

/-- Squared Euclidean distance in Cartesian coordinates. -/
def distanceSq (r A : Cartesian) : ℝ := ∑ d, (r d - A d) ^ 2

theorem distanceSq_eq_norm_sq (r A : Cartesian) :
    distanceSq r A = ‖WithLp.toLp 2 r - WithLp.toLp 2 A‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

private theorem complete_square {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A B x : ℝ) :
    -a * (x - A) ^ 2 + -b * (x - B) ^ 2 =
      -reducedExponent a b * (A - B) ^ 2 + -(a + b) * (x - center a b A B) ^ 2 := by
  unfold reducedExponent center
  field_simp [(add_pos ha hb).ne']
  ring

theorem gaussian_product_1D {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A B x : ℝ) :
    exp (-a * (x - A) ^ 2) * exp (-b * (x - B) ^ 2) =
      exp (-reducedExponent a b * (A - B) ^ 2) * exp (-(a + b) * (x - center a b A B) ^ 2) := by
  rw [← exp_add, ← exp_add, complete_square ha hb]

theorem gaussian_product_3D {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A B r : Cartesian) :
    exp (-a * distanceSq r A) * exp (-b * distanceSq r B) =
      exp (-reducedExponent a b * distanceSq A B) *
        exp (-(a + b) * distanceSq r (fun d => center a b (A d) (B d))) := by
  simp only [← exp_add, distanceSq, mul_sum, ← sum_add_distrib]
  exact congrArg exp (sum_congr rfl fun d _ => complete_square ha hb (A d) (B d) (r d))

def overlap1D (a b A B : ℝ) (l m : ℕ) : ℝ := ∫ x, g1D a A l x * g1D b B m x

def overlap3D (a b : ℝ) (A B : Cartesian) (l m : Fin 3 → ℕ) : ℝ :=
  ∫ r, g3D a A l r * g3D b B m r

theorem overlap_cartesian (a b : ℝ) (A B : Cartesian) (l m : Fin 3 → ℕ) :
    overlap3D a b A B l m = ∏ d, overlap1D a b (A d) (B d) (l d) (m d) := by
  simp only [overlap3D, g3D, overlap1D, ← prod_mul_distrib]
  exact integral_fintype_prod_volume_eq_prod (fun d x => g1D a (A d) (l d) x * g1D b (B d) (m d) x)

private def kernel (p : ℝ) (n : ℕ) (x : ℝ) := x ^ n * exp (-p * x ^ 2)

def moment (p : ℝ) (n : ℕ) : ℝ := ∫ x, kernel p n x

private theorem integrable_kernel {p : ℝ} (hp : 0 < p) (n : ℕ) : Integrable (kernel p n) := by
  change Integrable (fun x : ℝ => x ^ n * exp (-p * x ^ 2))
  simpa only [Real.rpow_natCast] using
    (integrable_rpow_mul_exp_neg_mul_sq hp (show -1 < (n : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) n]))

theorem moment_zero (p : ℝ) : moment p 0 = √(π / p) := by
  simpa [moment, kernel] using integral_gaussian p

theorem moment_odd (p : ℝ) (k : ℕ) : moment p (2 * k + 1) = 0 := by
  have h := integral_neg_eq_self (kernel p (2 * k + 1)) volume
  have heq (x : ℝ) : kernel p (2 * k + 1) (-x) = -kernel p (2 * k + 1) x := by
    simp [kernel, pow_succ, pow_mul]
  simp_rw [heq, integral_neg] at h
  unfold moment
  linarith

private theorem monomial_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ (n + 1)) (((n : ℝ) + 1) * x ^ n) x := by
  simpa using hasDerivAt_pow (n + 1) x

private theorem gaussian_deriv (p x : ℝ) :
    HasDerivAt (fun t : ℝ => exp (-p * t ^ 2)) ((-2 * p * x) * exp (-p * x ^ 2)) x := by
  convert (((hasDerivAt_pow 2 x).const_mul (-p)).exp) using 1
  simp
  ring

private theorem ibp_left (p : ℝ) (n : ℕ) :
    (fun x : ℝ => x ^ (n + 1) * ((-2 * p * x) * exp (-p * x ^ 2))) =
      fun x => (-2 * p) * kernel p (n + 2) x := by
  funext x
  simp only [kernel, pow_succ]
  ring

private theorem ibp_right (p : ℝ) (n : ℕ) :
    (fun x : ℝ => (((n : ℝ) + 1) * x ^ n) * exp (-p * x ^ 2)) =
      fun x => ((n : ℝ) + 1) * kernel p n x := by
  funext x
  simp [kernel, mul_assoc]

theorem moment_recurrence {p : ℝ} (hp : 0 < p) (n : ℕ) :
    moment p (n + 2) = ((n : ℝ) + 1) / (2 * p) * moment p n := by
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => monomial_deriv n x) (fun x _ => gaussian_deriv p x)
    (by simpa only [Pi.mul_def, ibp_left] using
          (integrable_kernel hp (n + 2)).const_mul (-2 * p))
    (by simpa only [Pi.mul_def, ibp_right] using
          (integrable_kernel hp n).const_mul ((n : ℝ) + 1))
    (integrable_kernel hp (n + 1))
  rw [ibp_left, ibp_right, integral_const_mul, integral_const_mul] at h
  unfold moment
  field_simp [hp.ne']
  linarith

theorem moment_even {p : ℝ} (hp : 0 < p) (k : ℕ) :
    moment p (2 * k) = (Nat.doubleFactorial (2 * k - 1) : ℝ) / (2 * p) ^ k * √(π / p) := by
  induction k with
  | zero => simpa [Nat.doubleFactorial] using moment_zero p
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, moment_recurrence hp, ih,
      show 2 * k + 2 - 1 = 2 * k + 1 by omega, Nat.doubleFactorial_add_one, pow_succ]
    push_cast
    field_simp

/-- Finite-interval Boys integral of order m. -/
def boys (m : ℕ) (T : ℝ) := ∫ t in (0 : ℝ)..1, kernel T (2 * m) t

theorem boys_recurrence (m : ℕ) (T : ℝ) :
    2 * T * boys (m + 1) T = (2 * m + 1) * boys m T - exp (-T) := by
  let n := 2 * m
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := 1) (by fun_prop) (by fun_prop)
    (fun x _ => monomial_deriv n x) (fun x _ => gaussian_deriv T x)
    (Continuous.intervalIntegrable (by fun_prop) ..) (Continuous.intervalIntegrable (by fun_prop) ..)
  rw [ibp_left, ibp_right, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  simp only [one_pow, mul_one, one_mul, zero_pow (Nat.succ_ne_zero n), zero_mul, sub_zero] at h
  unfold boys
  rw [show 2 * (m + 1) = n + 2 by dsimp [n]; omega]
  dsimp [n] at *
  push_cast at h
  linarith

theorem boys_zero (m : ℕ) : boys m 0 = 1 / (2 * m + 1) := by
  simp [boys, kernel, integral_pow]

theorem boys_pos (m : ℕ) (T : ℝ) : 0 < boys m T := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
    (Continuous.intervalIntegrable (by unfold kernel; fun_prop) ..) _ zero_lt_one
  intro x hx
  exact mul_pos (pow_pos hx.1 _) (exp_pos _)

theorem boys_le {T : ℝ} (hT : 0 ≤ T) (m : ℕ) : boys m T ≤ 1 / (2 * m + 1) := by
  rw [← boys_zero]
  unfold boys kernel
  apply intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) ..) (Continuous.intervalIntegrable (by fun_prop) ..)
  intro x hx
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hx.1 _)
  apply exp_le_exp.mpr
  nlinarith [mul_nonneg hT (sq_nonneg x)]

/-- Coefficient of degree i after translating a Cartesian monomial by s. -/
def binomialCoeff (n i : ℕ) (s : ℝ) : ℝ := n.choose i * s ^ (n - i)

private theorem translated_power (x s : ℝ) (n : ℕ) :
    (x + s) ^ n = ∑ i ∈ range (n + 1), binomialCoeff n i s * x ^ i := by
  rw [add_pow]
  apply sum_congr rfl
  intro i _
  unfold binomialCoeff
  ring

/-- The two finite sums combine the independently translated Cartesian monomials. -/
def momentSum (l m : ℕ) (s t : ℝ) (M : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (l + 1), ∑ j ∈ range (m + 1),
    (binomialCoeff l i s * binomialCoeff m j t) * M (i + j)

private theorem translated_kernel (p x s t : ℝ) (l m : ℕ) :
    (x + s) ^ l * (x + t) ^ m * exp (-p * x ^ 2) =
      momentSum l m s t (fun n => kernel p n x) := by
  rw [translated_power, translated_power]
  unfold momentSum
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [kernel, pow_add]
  ring

private theorem integrate_momentSum {p : ℝ} (hp : 0 < p) (l m : ℕ) (s t : ℝ) :
    (∫ x, momentSum l m s t (fun n => kernel p n x)) = momentSum l m s t (moment p) := by
  unfold momentSum moment
  have h (i j : ℕ) := (integrable_kernel hp (i + j)).const_mul
    (binomialCoeff l i s * binomialCoeff m j t)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => h i j))]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => h i j)]
  simp only [integral_const_mul]

theorem overlap_one_center {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A B : ℝ) (l m : ℕ) :
    overlap1D a b A B l m = exp (-reducedExponent a b * (A - B) ^ 2) *
      momentSum l m (center a b A B - A) (center a b A B - B) (moment (a + b)) := by
  let P := center a b A B
  have shifted (x : ℝ) : g1D a A l (x + P) * g1D b B m (x + P) =
      exp (-reducedExponent a b * (A - B) ^ 2) *
        momentSum l m (P - A) (P - B) (fun n => kernel (a + b) n x) := by
    unfold g1D
    rw [mul_mul_mul_comm, gaussian_product_1D ha hb, ← translated_kernel]
    rw [show x + P - center a b A B = x by change x + P - P = x; ring]
    rw [← add_sub_assoc, ← add_sub_assoc]
    ring
  unfold overlap1D
  rw [← integral_add_right_eq_self (fun x => g1D a A l x * g1D b B m x) P]
  simp only [shifted, integral_const_mul, integrate_momentSum (add_pos ha hb)]
  rfl

/-- Explicit moment of any order, including the convention (-1)!! = 1 at order zero. -/
def closedMoment (p : ℝ) (n : ℕ) : ℝ :=
  if n % 2 = 0 then (Nat.doubleFactorial (n - 1) : ℝ) / (2 * p) ^ (n / 2) * √(π / p)
  else 0

theorem moment_eq_closed {p : ℝ} (hp : 0 < p) (n : ℕ) : moment p n = closedMoment p n := by
  unfold closedMoment
  split_ifs with h
  · have hn : n = 2 * (n / 2) := by omega
    exact (congrArg (moment p) hn).trans (by simpa only [← hn] using moment_even hp (n / 2))
  · have hn : n = 2 * (n / 2) + 1 := by omega
    exact (congrArg (moment p) hn).trans (moment_odd p (n / 2))

def closedOverlap1D (a b A B : ℝ) (l m : ℕ) : ℝ :=
  exp (-reducedExponent a b * (A - B) ^ 2) *
    momentSum l m (center a b A B - A) (center a b A B - B) (closedMoment (a + b))

theorem overlap_closed_1D {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A B : ℝ) (l m : ℕ) :
    overlap1D a b A B l m = closedOverlap1D a b A B l m := by
  rw [overlap_one_center ha hb, closedOverlap1D, funext (moment_eq_closed (add_pos ha hb))]

theorem overlap_closed_3D {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A B : Cartesian)
    (l m : Fin 3 → ℕ) :
    overlap3D a b A B l m = ∏ d, closedOverlap1D a b (A d) (B d) (l d) (m d) := by
  simp only [overlap_cartesian, overlap_closed_1D ha hb]

/-- Radial s–s overlap in one dimension. -/
def ssFactor1D (a b A B : ℝ) : ℝ := √(π / (a + b)) * exp (-reducedExponent a b * (A - B) ^ 2)

theorem overlap_ss_1D {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A B : ℝ) :
    overlap1D a b A B 0 0 = ssFactor1D a b A B := by
  rw [overlap_closed_1D ha hb]
  simp [closedOverlap1D, momentSum, binomialCoeff, closedMoment, Nat.doubleFactorial,
    ssFactor1D, mul_comm]

theorem overlap_sp_1D {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A B : ℝ) :
    overlap1D a b A B 0 1 = (center a b A B - B) * ssFactor1D a b A B := by
  rw [overlap_closed_1D ha hb]
  norm_num [closedOverlap1D, momentSum, sum_range_succ, binomialCoeff, closedMoment,
    Nat.doubleFactorial, ssFactor1D]
  ring

theorem overlap_ps_1D {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A B : ℝ) :
    overlap1D a b A B 1 0 = (center a b A B - A) * ssFactor1D a b A B := by
  rw [overlap_closed_1D ha hb]
  norm_num [closedOverlap1D, momentSum, sum_range_succ, binomialCoeff, closedMoment,
    Nat.doubleFactorial, ssFactor1D]
  ring

theorem overlap_pp_1D {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A B : ℝ) :
    overlap1D a b A B 1 1 = ((center a b A B - A) * (center a b A B - B) + 1 / (2 * (a + b))) *
      ssFactor1D a b A B := by
  rw [overlap_closed_1D ha hb]
  norm_num [closedOverlap1D, momentSum, sum_range_succ, binomialCoeff, closedMoment,
    Nat.doubleFactorial, ssFactor1D]
  ring

/-- The common radial s–s factor in three dimensions. -/
def ssFactor3D (a b : ℝ) (A B : Cartesian) : ℝ :=
  (π / (a + b)) ^ (3 / 2 : ℝ) * exp (-reducedExponent a b * distanceSq A B)

private theorem prod_ssFactor {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A B : Cartesian) :
    ∏ d, ssFactor1D a b (A d) (B d) = ssFactor3D a b A B := by
  simp only [ssFactor1D, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← mul_sum, ssFactor3D, distanceSq]
  congr 1
  rw [sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

theorem overlap_ss_3D {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A B : Cartesian) :
    overlap3D a b A B 0 0 = ssFactor3D a b A B := by
  simp only [overlap_cartesian, Pi.zero_apply, overlap_ss_1D ha hb, prod_ssFactor ha hb]

/-- A single unit of Cartesian angular momentum along axis i. -/
def pIndex (i d : Fin 3) : ℕ := if d = i then 1 else 0

theorem overlap_sp_3D {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A B : Cartesian) (j : Fin 3) :
    overlap3D a b A B 0 (pIndex j) =
      (center a b (A j) (B j) - B j) * ssFactor3D a b A B := by
  rw [overlap_cartesian, ← prod_ssFactor ha hb]
  fin_cases j <;>
    simp [Fin.prod_univ_three, pIndex, overlap_ss_1D ha hb, overlap_sp_1D ha hb] <;> ring

theorem overlap_pp_3D {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A B : Cartesian) (i j : Fin 3) :
    overlap3D a b A B (pIndex i) (pIndex j) =
      ((center a b (A i) (B i) - A i) * (center a b (A j) (B j) - B j) +
        (if i = j then 1 / (2 * (a + b)) else 0)) * ssFactor3D a b A B := by
  rw [overlap_cartesian, ← prod_ssFactor ha hb]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.prod_univ_three, pIndex, overlap_ss_1D ha hb, overlap_sp_1D ha hb,
      overlap_ps_1D ha hb, overlap_pp_1D ha hb] <;> ring

/-- A positive-exponent primitive represents a one-particle state in real L². -/
theorem g3D_memLp {a : ℝ} (ha : 0 < a) (A : Cartesian) (l : Fin 3 → ℕ) :
    MemLp (g3D a A l) 2 volume := by
  apply (memLp_two_iff_integrable_sq (by unfold g3D g1D; fun_prop)).2
  have h (d : Fin 3) : Integrable (fun x => g1D a (A d) (l d) x ^ 2) := by
    convert ((integrable_kernel (show 0 < 2 * a by positivity) (l d * 2)).comp_sub_right (A d))
      using 1
    funext x
    simp only [g1D, kernel, mul_pow, ← pow_mul, ← Real.exp_nat_mul]
    push_cast
    ring_nf
  rw [volume_pi]
  simpa only [g3D, prod_pow] using (Integrable.fintype_prod (μ := fun _ => volume) h)

/-- Data of one unnormalized positive-exponent Cartesian primitive. -/
structure ModelAssumptions where
  exponent : ℝ
  exponent_pos : 0 < exponent
  position : Cartesian
  angular : Fin 3 → ℕ

/-- The square-integrable representative used by the Slater amplitude. -/
def orbital (G : ModelAssumptions) : Lp ℝ 2 (volume : Measure Cartesian) :=
  (g3D_memLp G.exponent_pos G.position G.angular).toLp _

private theorem orbital_inner (G H : ModelAssumptions) :
    inner ℝ (orbital G) (orbital H) =
      overlap3D G.exponent H.exponent G.position H.position G.angular H.angular := by
  rw [L2.inner_def, overlap3D]
  apply integral_congr_ae
  filter_upwards [(g3D_memLp G.exponent_pos G.position G.angular).coeFn_toLp,
    (g3D_memLp H.exponent_pos H.position H.angular).coeFn_toLp] with r hr hs
  unfold orbital
  rw [Real.inner_apply, hr, hs]

/-- The Slater amplitude is the determinant of the evaluated primitive overlaps.
Permuting the one-particle probes contributes the electron-permutation sign. -/
theorem slater_amplitude_closed {n : ℕ} (G H : Fin n → ModelAssumptions) (σ : Equiv.Perm (Fin n)) :
    SlaterDeterminant.amplitude ℝ ((orbital ∘ G) ∘ σ) (orbital ∘ H) =
      σ.sign • (Matrix.of fun i j => ∏ d, closedOverlap1D (G i).exponent (H j).exponent
        ((G i).position d) ((H j).position d) ((G i).angular d) ((H j).angular d)).det := by
  rw [SlaterDeterminant.electron_permutation]
  simp only [SlaterDeterminant.amplitude, Function.comp_apply, orbital_inner,
    overlap_closed_3D (G _).exponent_pos (H _).exponent_pos]

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨1, one_pos, 0, fun _ => 0⟩⟩

end ChemPaperLib.QuantumChemistry.GaussianIntegrals
