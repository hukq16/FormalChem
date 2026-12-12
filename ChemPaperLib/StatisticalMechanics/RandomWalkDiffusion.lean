import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Diffusion from independent symmetric lattice steps

A path records the signs of infinitely many fair coin tosses. Counting positive
steps gives the exact binomial law, while independence gives additive variance.
At fixed observation time, diffusive rescaling yields a Gaussian law by the
central limit theorem. Its density solves the one-dimensional heat equation.
Reference: S. Chandrasekhar, Rev. Mod. Phys. 15 (1943), 1-89.
-/

namespace ChemPaperLib.StatisticalMechanics.RandomWalkDiffusion

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ProbabilityTheory unitInterval

abbrev Path := ℕ → Prop

def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

abbrev pathMeasure : Measure Path :=
  Measure.infinitePi (fun _ : ℕ => bernoulliMeasure True False half)

open Classical in
def step (a : ℝ) (i : ℕ) (w : Path) : ℝ := if w i then a else -a

def displacement (a : ℝ) (n : ℕ) (w : Path) : ℝ :=
  ∑ i ∈ Finset.range n, step a i w

open Classical in
def rightCount (n : ℕ) (w : Path) : ℕ := ((Finset.range n).filter w).card

/-- Restricting the product measure to the first n tosses gives a binomial count. -/
theorem rightCount_hasLaw (n : ℕ) :
    HasLaw (rightCount n) (binomial n half) pathMeasure := by
  classical
  let mask (i : ℕ) (b : Prop) : Prop := i < n ∧ b
  have hm : ∀ i, Measurable (mask i) := fun _ => .of_discrete
  have hmask : HasLaw (fun (w : Path) i => mask i (w i))
      (Measure.infinitePi fun i : ℕ => bernoulliMeasure (i ∈ Set.Iio n) False half)
      pathMeasure := by
    refine ⟨(measurable_pi_iff.2 fun i => (hm i).comp (measurable_pi_apply i)).aemeasurable, ?_⟩
    rw [Measure.infinitePi_map_pi _ hm]
    simp [map_bernoulliMeasure, mask, Set.mem_Iio]
  have hs : HasLaw (fun (w : Path) => {i | mask i (w i)}) (setBernoulli (Set.Iio n) half)
      pathMeasure := by
    rw [setBernoulli_eq_map]
    exact (show HasLaw (fun p : Path => {i | p i}) _ _ from
      ⟨MeasurableEquiv.setOfPred.measurable.aemeasurable, rfl⟩).fun_comp hmask
  have hc := (show HasLaw (Set.ncard : Set ℕ → ℕ) (binomial n half)
      (setBernoulli (Set.Iio n) half) from ⟨by fun_prop, rfl⟩).fun_comp hs
  refine hc.congr (ae_of_all _ fun w => ?_)
  have he : {i | mask i (w i)} = (↑((Finset.range n).filter w) : Set ℕ) := by
    ext i
    simp [mask]
  change rightCount n w = {i | mask i (w i)}.ncard
  rw [he, Set.ncard_coe_finset]
  rfl

/-- The net step count is twice the number of right steps minus the path length. -/
theorem displacement_eq_count (a : ℝ) (n : ℕ) (w : Path) :
    displacement a n w = a * (2 * rightCount n w - n) := by
  classical
  induction n with
  | zero => simp [rightCount, displacement]
  | succ n ih =>
    simp only [displacement, Finset.sum_range_succ] at ih ⊢
    rw [ih]
    by_cases h : w n <;> simp [rightCount, Finset.range_add_one, Finset.filter_insert, h, step] <;> ring

/-- Exact endpoint mass, including zero mass for unattainable counts above n. -/
theorem displacement_probability {a : ℝ} (ha : a ≠ 0) (n k : ℕ) :
    pathMeasure.real {w | displacement a n w = a * (2 * k - n)} =
      (n.choose k : ℝ) / 2 ^ n := by
  have he : {w | displacement a n w = a * (2 * k - n)} = {w | rightCount n w = k} := by
    ext w
    simp [displacement_eq_count, ha]
  rw [he, (rightCount_hasLaw n).measureReal_eq (p := (· = k)) (by measurability)]
  change (binomial n half).real {k} = _
  rw [binomial_real_singleton]
  by_cases hk : k ≤ n
  · change (n.choose k : ℝ) * (1 / 2) ^ k * (1 - 1 / 2) ^ (n - k) = _
    rw [show 1 - 1 / 2 = (1 / 2 : ℝ) by norm_num, mul_assoc, ← pow_add, Nat.add_sub_of_le hk,
      div_pow, one_pow, mul_one_div]
  · simp [Nat.choose_eq_zero_of_lt (by omega : n < k)]

private theorem step_law (a : ℝ) (i : ℕ) :
    HasLaw (step a i) (bernoulliMeasure a (-a) half) pathMeasure := by
  classical
  let f (p : Prop) : ℝ := if p then a else -a
  have hf : HasLaw f (bernoulliMeasure a (-a) half) (bernoulliMeasure True False half) :=
    ⟨Measurable.of_discrete.aemeasurable, by simp [map_bernoulliMeasure, f]⟩
  exact hf.fun_comp (measurePreserving_eval_infinitePi (fun _ : ℕ => bernoulliMeasure True False half) i).hasLaw

private theorem step_independent (a : ℝ) : iIndepFun (step a) pathMeasure := by
  classical
  exact iIndepFun_infinitePi (X := fun (_ : ℕ) (b : Prop) => if b then a else -a)
    (fun _ => .of_discrete)

private theorem step_memLp (a : ℝ) (i : ℕ) : MemLp (step a i) 2 pathMeasure :=
  (step_law a i).memLp ((memLp_two_iff_integrable_sq (by fun_prop)).2
    (integrable_bernoulliMeasure _ _ _ _))

theorem step_mean (a : ℝ) (i : ℕ) : ∫ w, step a i w ∂pathMeasure = 0 := by
  rw [(step_law a i).integral_eq, integral_bernoulliMeasure]
  simp [half, smul_eq_mul]
  ring

theorem step_variance (a : ℝ) (i : ℕ) : variance (step a i) pathMeasure = a ^ 2 := by
  rw [variance_eq_integral (step_law a i).aemeasurable, step_mean]
  simp [step]

theorem displacement_mean (a : ℝ) (n : ℕ) : ∫ w, displacement a n w ∂pathMeasure = 0 := by
  unfold displacement
  rw [integral_finsetSum _ fun i _ => (step_memLp a i).integrable (by norm_num)]
  simp [step_mean]

theorem displacement_variance (a : ℝ) (n : ℕ) :
    variance (displacement a n) pathMeasure = n * a ^ 2 := by
  have he : displacement a n = ∑ i ∈ Finset.range n, step a i := by
    ext w
    simp [displacement]
  rw [he, IndepFun.variance_sum (fun i _ => step_memLp a i)
    (fun _ _ _ _ h => (step_independent a).indepFun h)]
  simp [step_variance]

theorem meanSquareDisplacement (a : ℝ) (n : ℕ) :
    ∫ w, displacement a n w ^ 2 ∂pathMeasure = n * a ^ 2 := by
  have hm : AEMeasurable (displacement a n) pathMeasure :=
    Finset.aemeasurable_fun_sum _ fun i _ => (step_law a i).aemeasurable
  simpa [variance_eq_integral hm, displacement_mean] using displacement_variance a n

/-- Half the mean square of a single step per unit time. -/
def diffusivity (a tau : ℝ) : ℝ := (∫ w, step a 0 w ^ 2 ∂pathMeasure) / (2 * tau)

theorem diffusivity_eq (a tau : ℝ) : diffusivity a tau = a ^ 2 / (2 * tau) := by
  simpa [diffusivity, displacement] using congrArg (fun v : ℝ => v / (2 * tau))
    (meanSquareDisplacement a 1)

theorem meanSquareDisplacement_time (a : ℝ) {tau : ℝ} (htau : 0 < tau) (n : ℕ) :
    ∫ w, displacement a n w ^ 2 ∂pathMeasure = 2 * diffusivity a tau * (n * tau) := by
  rw [meanSquareDisplacement, diffusivity_eq]
  field_simp

/-- At fixed t, n steps of length a * sqrt(t/tau) / sqrt(n) have a Gaussian limit. -/
theorem diffusionLimit (a : ℝ) {tau t : ℝ} (htau : 0 < tau) (ht : 0 ≤ t) :
    TendstoInDistribution
      (fun (n : ℕ) w => (Real.sqrt n)⁻¹ * displacement (a * Real.sqrt (t / tau)) n w)
      atTop id (fun _ => pathMeasure) (gaussianReal 0 (2 * diffusivity a tau * t).toNNReal) := by
  let b := a * Real.sqrt (t / tau)
  have hv : variance (step b 0) pathMeasure = 2 * diffusivity a tau * t := by
    rw [step_variance, diffusivity_eq]
    dsimp [b]
    rw [mul_pow, Real.sq_sqrt (div_nonneg ht htau.le)]
    field_simp
  have hy : HasLaw id (gaussianReal 0 (variance (step b 0) pathMeasure).toNNReal)
      (gaussianReal 0 (2 * diffusivity a tau * t).toNNReal) := by
    rw [hv]
    exact HasLaw.id
  simpa [step_mean, displacement, b] using tendstoInDistribution_inv_sqrt_mul_sum_sub hy
    (step_memLp b 0) (step_independent b) (fun i => (step_law b i).identDistrib (step_law b 0))

/-- The centered Gaussian kernel, with the time-dependent factors explicit. -/
def heatKernel (D t x : ℝ) : ℝ :=
  (Real.sqrt (4 * Real.pi * D))⁻¹ * (Real.sqrt t)⁻¹ *
    Real.exp (-(x ^ 2) / (4 * D * t))

theorem heatKernel_eq_gaussianPDF {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    heatKernel D t x = gaussianPDFReal 0 (2 * D * t).toNNReal x := by
  rw [gaussianPDFReal, Real.coe_toNNReal _ (by positivity), sub_zero, heatKernel,
    show 2 * Real.pi * (2 * D * t) = (4 * Real.pi * D) * t by ring,
    Real.sqrt_mul (x := 4 * Real.pi * D) (by positivity), mul_inv_rev]
  ring_nf

theorem heatKernel_integral {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    ∫ x, heatKernel D t x = 1 := by
  simp_rw [heatKernel_eq_gaussianPDF hD ht]
  exact integral_gaussianPDFReal_eq_one _ (by positivity)

/-- The derivative in space is the Gaussian times its logarithmic slope. -/
theorem heatKernel_spaceDerivative (D t x : ℝ) :
    HasDerivAt (heatKernel D t) (heatKernel D t x * (-(2 * x) / (4 * D * t))) x := by
  unfold heatKernel
  convert (((((hasDerivAt_id x).pow 2).neg.div_const (4 * D * t)).exp).const_mul
    ((Real.sqrt (4 * Real.pi * D))⁻¹ * (Real.sqrt t)⁻¹)) using 1 <;> simp
  ring

/-- The limiting density obeys the classical heat equation at every positive time. -/
theorem heatKernel_diffusionEquation {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    deriv (fun s => heatKernel D s x) t =
      D * deriv (fun y => deriv (heatKernel D t) y) x := by
  have hs := (Real.hasDerivAt_sqrt ht.ne').inv (Real.sqrt_pos.2 ht).ne'
  have he := ((hasDerivAt_const t (-(x ^ 2))).div
    ((hasDerivAt_id t).const_mul (4 * D)) (by dsimp; positivity)).exp
  have htime := ((hs.const_mul (Real.sqrt (4 * Real.pi * D))⁻¹).mul he).deriv
  have hspace := ((heatKernel_spaceDerivative D t x).mul
    (((hasDerivAt_id x).const_mul 2).neg.div_const (4 * D * t))).deriv
  simp_rw [(heatKernel_spaceDerivative D t _).deriv]
  rw [show deriv (fun s => heatKernel D s x) t = _ from htime,
    show deriv (fun y => heatKernel D t y * (-(2 * y) / (4 * D * t))) x = _ from hspace]
  dsimp
  unfold heatKernel
  field_simp [ht.ne', hD.ne', (Real.sqrt_pos.2 ht).ne']
  ring_nf
  simp [Real.sq_sqrt ht.le]
  ring

/-- Physical length and duration of one microscopic step. -/
structure ModelAssumptions where
  stepLength : ℝ
  stepTime : ℝ
  length_pos : 0 < stepLength
  time_pos : 0 < stepTime

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨1, 1, one_pos, one_pos⟩⟩

theorem modelAssumptions_bridge (m : ModelAssumptions) (n : ℕ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    let D := diffusivity m.stepLength m.stepTime
    0 < D ∧
      (∫ w, displacement m.stepLength n w ^ 2 ∂pathMeasure) = 2 * D * (n * m.stepTime) ∧
      deriv (fun s => heatKernel D s x) t = D * deriv (fun y => deriv (heatKernel D t) y) x := by
  dsimp only
  have hd : 0 < diffusivity m.stepLength m.stepTime := by
    rw [diffusivity_eq]
    exact div_pos (sq_pos_of_pos m.length_pos) (mul_pos (by norm_num) m.time_pos)
  exact ⟨hd, meanSquareDisplacement_time _ m.time_pos n, heatKernel_diffusionEquation hd ht x⟩

end
end ChemPaperLib.StatisticalMechanics.RandomWalkDiffusion
