import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Signal averaging, linear smoothing and matched filtering

Reference: Ingle and Crouch, Spectrochemical Analysis (1988), Ch. 4.

## ModelAssumptions

A nonempty finite window contains a fixed real signal plus additive, pairwise
independent, centered square-integrable noise of known common positive standard
deviation. This gives a flat noise spectrum at second order. Linear filters act
on each window with fixed real coefficients. Replicate scans at one spectral
coordinate have the same signal. Drift, impulses and nonlinear filters are
outside the model.

The variance calculation uses sampled windows. For a continuous Lorentzian
line the rectangular window is an interval average. Its full width at half
maximum sets the width-based resolution scale.
-/

namespace ChemPaperLib.AnalyticalChemistry.SignalAveragingAndFiltering

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {e : Fin n → Ω → ℝ} {σ : ℝ}

/-- Noise assumptions on the samples or replicate scans in one window. -/
structure ModelAssumptions (μ : Measure Ω) (e : Fin n → Ω → ℝ) (σ : ℝ) : Prop where
  count_pos : 0 < n
  sigma_pos : 0 < σ
  square_integrable : ∀ i, MemLp (e i) 2 μ
  centered : ∀ i, ∫ ω, e i ω ∂μ = 0
  independent : Pairwise fun i j => IndepFun (e i) (e j) μ
  common_variance : ∀ i, variance (e i) μ = σ ^ 2

theorem modelAssumptions_nonempty :
    Nonempty (ModelAssumptions (Measure.pi fun _ : Fin 2 => gaussianReal 0 1)
      (fun i w => w i) 1) := by
  have law (i : Fin 2) := (measurePreserving_eval (fun _ : Fin 2 => gaussianReal 0 1) i).hasLaw
  refine ⟨⟨by decide, zero_lt_one, fun i => (law i).memLp (memLp_id_gaussianReal 2),
    fun i => (law i).integral_eq.trans integral_id_gaussianReal, ?_, fun i => ?_⟩⟩
  · exact fun _ _ hij => (iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)).indepFun hij
  · simpa using (law i).variance_eq.trans variance_id_gaussianReal

/-- Output on one window of noisy signal samples. -/
def filtered (w s : Fin n → ℝ) (e : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i, w i * (s i + e i ω)

/-- Energy of a finite real waveform or weight vector. -/
def energy (v : Fin n → ℝ) : ℝ := ∑ i, v i ^ 2

/-- Equal weights for the arithmetic moving or replicate average. -/
def boxcar (n : ℕ) (_ : Fin n) : ℝ := 1 / n

/-- Amplitude signal-to-noise ratio for a random output. -/
def snr (μ : Measure Ω) (y : Ω → ℝ) : ℝ := |∫ ω, y ω ∂μ| / Real.sqrt (variance y μ)

theorem filtered_expectation (h : ModelAssumptions μ e σ) (w s : Fin n → ℝ) :
    ∫ ω, filtered w s e ω ∂μ = ∑ i, w i * s i := by
  have hi (i : Fin n) : Integrable (e i) μ := (h.square_integrable i).integrable (by norm_num)
  unfold filtered
  rw [integral_finsetSum (f := fun i ω => w i * (s i + e i ω)) Finset.univ
    (fun i _ => ((integrable_const (s i)).add (hi i)).const_mul (w i))]
  simp [integral_const_mul, integral_add (integrable_const _) (hi _), h.centered]

theorem filtered_variance (h : ModelAssumptions μ e σ) (w s : Fin n → ℝ) :
    variance (filtered w s e) μ = σ ^ 2 * energy w := by
  let X (i : Fin n) (ω : Ω) := w i * e i ω
  have hX (i : Fin n) : MemLp (X i) 2 μ := (h.square_integrable i).const_mul _
  have heq : filtered w s e = fun ω => (∑ i, w i * s i) + (∑ i, X i) ω := by
    funext ω
    simp [filtered, X, mul_add, Finset.sum_add_distrib]
  rw [heq, variance_const_add (memLp_finsetSum' _ (fun i _ => hX i)).aestronglyMeasurable,
    IndepFun.variance_sum (fun i _ => hX i)]
  · simp only [X, variance_const_mul, h.common_variance, energy, ← Finset.sum_mul]
    exact mul_comm _ _
  · intro i _ j _ hij
    exact (h.independent hij).comp (measurable_const.mul measurable_id)
      (measurable_const.mul measurable_id)

theorem normalized_filter_preserves_dc (h : ModelAssumptions μ e σ) (w : Fin n → ℝ)
    (hw : ∑ i, w i = 1) (c : ℝ) :
    ∫ ω, filtered w (fun _ => c) e ω ∂μ = c := by
  rw [filtered_expectation h, ← Finset.sum_mul, hw, one_mul]

private lemma boxcar_normalized (hn : 0 < n) : ∑ i, boxcar n i = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp [boxcar, hn']

theorem ensemble_mean (h : ModelAssumptions μ e σ) (c : ℝ) :
    ∫ ω, filtered (boxcar n) (fun _ => c) e ω ∂μ = c :=
  normalized_filter_preserves_dc h _ (boxcar_normalized h.count_pos) c

theorem boxcar_variance (h : ModelAssumptions μ e σ) (s : Fin n → ℝ) :
    variance (filtered (boxcar n) s e) μ = σ ^ 2 / n := by
  rw [filtered_variance h]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.count_pos.ne'
  simp [energy, boxcar, div_eq_mul_inv, pow_two, hn]

theorem ensemble_standard_deviation (h : ModelAssumptions μ e σ) (c : ℝ) :
    Real.sqrt (variance (filtered (boxcar n) (fun _ => c) e) μ) = σ / Real.sqrt n := by
  rw [boxcar_variance h, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq h.sigma_pos.le]

theorem ensemble_snr_gain (h : ModelAssumptions μ e σ) (c : ℝ) :
    snr μ (filtered (boxcar n) (fun _ => c) e) = Real.sqrt n * (|c| / σ) := by
  rw [snr, ensemble_mean h, ensemble_standard_deviation h, div_div_eq_mul_div]
  ring

/-- Cauchy-Schwarz with the constant vector bounds the normalized weight energy. -/
theorem normalized_energy_lower_bound (hn : 0 < n) (w : Fin n → ℝ) (hw : ∑ i, w i = 1) :
    1 / (n : ℝ) ≤ energy w := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr hn)).2
  simpa [energy, hw] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (fun _ => (1 : ℝ))

theorem boxcar_minimizes_variance (h : ModelAssumptions μ e σ) (w s : Fin n → ℝ)
    (hw : ∑ i, w i = 1) :
    variance (filtered (boxcar n) s e) μ ≤ variance (filtered w s e) μ := by
  rw [boxcar_variance h, filtered_variance h, ← mul_one_div]
  exact mul_le_mul_of_nonneg_left (normalized_energy_lower_bound h.count_pos w hw) (sq_nonneg _)

/-- Savitzky-Golay reproduction: matching the moments through degree d
preserves the value of every polynomial of that degree at the target t. -/
theorem polynomial_filter_unbiased (h : ModelAssumptions μ e σ) (w x : Fin n → ℝ)
    (d : ℕ) (t : ℝ) (a : Fin (d + 1) → ℝ)
    (hm : ∀ k : Fin (d + 1), ∑ i, w i * x i ^ (k : ℕ) = t ^ (k : ℕ)) :
    ∫ ω, filtered w (fun i => ∑ k, a k * x i ^ (k : ℕ)) e ω ∂μ =
      ∑ k, a k * t ^ (k : ℕ) := by
  rw [filtered_expectation h]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← hm k, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The convolution sample at delay n-1 uses the kernel in reverse order. -/
def convolutionSample (k s : Fin n → ℝ) (e : Fin n → Ω → ℝ) : Ω → ℝ :=
  filtered (fun i => k i.rev) s e

/-- The finite matched impulse response is the time reversal of the signal. -/
def matchedKernel (s : Fin n → ℝ) (i : Fin n) : ℝ := s i.rev

theorem matched_filter_snr (h : ModelAssumptions μ e σ) (s : Fin n → ℝ) :
    snr μ (convolutionSample (matchedKernel s) s e) = Real.sqrt (energy s) / σ := by
  simp only [convolutionSample, matchedKernel, Fin.rev_rev, snr, filtered_expectation h,
    filtered_variance h, ← sq]
  change |energy s| / Real.sqrt (σ ^ 2 * energy s) = _
  have hE : 0 ≤ energy s := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [abs_of_nonneg hE, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h.sigma_pos.le]
  by_cases hz : energy s = 0
  · simp [hz]
  · have hp := Real.sqrt_pos.2 (lt_of_le_of_ne hE (Ne.symm hz))
    field_simp [hp.ne', h.sigma_pos.ne']
    nlinarith [Real.sq_sqrt hE]

theorem matched_filter_optimal (h : ModelAssumptions μ e σ) (k s : Fin n → ℝ) :
    snr μ (convolutionSample k s e) ≤ snr μ (convolutionSample (matchedKernel s) s e) := by
  rw [matched_filter_snr h, convolutionSample, snr, filtered_expectation h, filtered_variance h,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h.sigma_pos.le]
  let w (i : Fin n) := k i.rev
  change |∑ i, w i * s i| / (σ * Real.sqrt (energy w)) ≤ Real.sqrt (energy s) / σ
  have hw : 0 ≤ energy w := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases hw.eq_or_lt with hz | hp
  · rw [← hz]
    simp [div_nonneg (Real.sqrt_nonneg _) h.sigma_pos.le]
  · have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w s
    have hs : 0 ≤ energy s := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hb : |∑ i, w i * s i| ≤ Real.sqrt (energy w * energy s) := by
      apply (Real.le_sqrt (abs_nonneg _) (mul_nonneg hw hs)).2
      simpa only [sq_abs, energy] using hcs
    rw [Real.sqrt_mul hw] at hb
    apply (div_le_iff₀ (mul_pos h.sigma_pos (Real.sqrt_pos.2 hp))).2
    convert hb using 1
    field_simp [h.sigma_pos.ne']

/-- Lorentzian profile, up to a constant intensity scale, with half-width g. -/
def lorentzian (g x : ℝ) : ℝ := (g ^ 2 + x ^ 2)⁻¹

/-- Continuous rectangular average with window half-width a. -/
def smoothedLine (g a x : ℝ) : ℝ :=
  (∫ t in (x - a)..(x + a), lorentzian g t) / (2 * a)

private lemma smoothedLine_formula {g : ℝ} (hg : 0 < g) (a x : ℝ) :
    smoothedLine g a x =
      g⁻¹ * (Real.arctan ((x + a) / g) - Real.arctan ((x - a) / g)) / (2 * a) := by
  unfold smoothedLine lorentzian
  rw [integral_inv_sq_add_sq hg.ne']

private lemma primitive_derivative {g : ℝ} (hg : 0 < g) (x : ℝ) :
    HasDerivAt (fun t => g⁻¹ * Real.arctan (t / g)) (lorentzian g x) x := by
  apply (((hasDerivAt_id x).div_const g).arctan.const_mul g⁻¹).congr_deriv
  change g⁻¹ * (1 / (1 + (x / g) ^ 2) * (1 / g)) = (g ^ 2 + x ^ 2)⁻¹
  field_simp

/-- Evenness and strict decrease away from zero identify the unique peak. -/
theorem smoothedLine_shape {g a : ℝ} (hg : 0 < g) (ha : 0 < a) :
    (∀ x, smoothedLine g a (-x) = smoothedLine g a x) ∧
      StrictAntiOn (smoothedLine g a) (Set.Ici 0) := by
  constructor
  · intro x
    simp only [smoothedLine_formula hg]
    rw [show -x + a = -(x - a) by ring, show -x - a = -(x + a) by ring]
    simp only [neg_div, Real.arctan_neg]
    ring
  · let F := fun t => g⁻¹ * Real.arctan (t / g)
    have eqF : smoothedLine g a = fun x => (F (x + a) - F (x - a)) / (2 * a) := by
      funext x
      rw [smoothedLine_formula hg]
      dsimp [F]
      ring
    rw [eqF]
    apply strictAntiOn_of_deriv_neg (convex_Ici _) (by dsimp [F]; fun_prop)
    intro x hx
    rw [interior_Ici] at hx
    have hx' : 0 < x := hx
    have hd := (((primitive_derivative hg (x + a)).comp x ((hasDerivAt_id x).add_const a)).sub
      ((primitive_derivative hg (x - a)).comp x ((hasDerivAt_id x).sub_const a))).div_const (2 * a)
    change deriv _ x < 0
    rw [show deriv (fun t => (F (t + a) - F (t - a)) / (2 * a)) x = _ from hd.deriv]
    apply div_neg_of_neg_of_pos _ (by positivity)
    simp only [mul_one]
    apply sub_neg.mpr
    unfold lorentzian
    apply (inv_lt_inv₀ (by positivity) (by positivity)).2
    nlinarith [mul_pos hx' ha]

/-- The two half-height crossings are at both signs of sqrt(g^2+a^2). -/
theorem smoothedLine_half_max {g a : ℝ} (hg : 0 < g) (ha : 0 < a) (x : ℝ) :
    smoothedLine g a x = smoothedLine g a 0 / 2 ↔ |x| = Real.sqrt (g ^ 2 + a ^ 2) := by
  let r := Real.sqrt (g ^ 2 + a ^ 2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = g ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
  have hp : ((r + a) / g) * (-((r - a) / g)) = -1 := by
    field_simp
    nlinarith
  have hat := Real.arctan_add (show ((r + a) / g) * (-((r - a) / g)) < 1 by linarith)
  rw [hp, Real.arctan_neg, show ((r + a) / g + -((r - a) / g)) / (1 - -1) = a / g by ring] at hat
  have hhalf : smoothedLine g a r = smoothedLine g a 0 / 2 := by
    simp only [smoothedLine_formula hg, zero_add, zero_sub, neg_div, Real.arctan_neg]
    rw [← sub_eq_add_neg] at hat
    rw [hat]
    ring
  obtain ⟨heven, hanti⟩ := smoothedLine_shape hg ha
  have habs : smoothedLine g a |x| = smoothedLine g a x := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, heven]
  rw [← hhalf, ← habs]
  exact ⟨fun h => hanti.injOn (abs_nonneg x) hr h, fun h => congrArg _ h⟩

/-- Relative to the original FWHM 2*g, the smoothed FWHM 2*r is larger.
At fixed line center the resolving power decreases by the reciprocal factor. -/
theorem lorentzian_resolution_loss {g a center : ℝ} (hg : 0 < g) (ha : 0 < a)
    (hc : 0 < center) :
    let r := Real.sqrt (g ^ 2 + a ^ 2)
    (∀ x, lorentzian g x = lorentzian g 0 / 2 ↔ |x| = g) ∧
    (∀ x, smoothedLine g a x = smoothedLine g a 0 / 2 ↔ |x| = r) ∧
    2 * g < 2 * r ∧
    center / (2 * r) = (g / r) * (center / (2 * g)) ∧
    center / (2 * r) < center / (2 * g) := by
  dsimp only
  have hr : g < Real.sqrt (g ^ 2 + a ^ 2) := (Real.lt_sqrt hg.le).2 (by nlinarith [sq_pos_of_pos ha])
  refine ⟨?_, smoothedLine_half_max hg ha, by linarith, ?_, ?_⟩
  · intro x
    simp only [lorentzian, zero_pow (by decide : 2 ≠ 0), add_zero]
    have hpos : 0 < g ^ 2 + x ^ 2 := by positivity
    constructor
    · intro h
      field_simp at h
      nlinarith [sq_abs x, abs_nonneg x, sq_nonneg (|x| - g)]
    · intro h
      have hs : x ^ 2 = g ^ 2 := by rw [← sq_abs x, h]
      rw [hs]
      field_simp
      ring
  · field_simp
  · exact div_lt_div_of_pos_left hc (by positivity) (by linarith)

/-- Consequences for a fixed replicate signal and any normalized linear filter. -/
theorem modelAssumptions_bridge (h : ModelAssumptions μ e σ) (c : ℝ) (w : Fin n → ℝ)
    (hw : ∑ i, w i = 1) :
    (∫ ω, filtered (boxcar n) (fun _ => c) e ω ∂μ) = c ∧
    (∀ i, snr μ (filtered (boxcar n) (fun _ => c) e) =
      Real.sqrt n * snr μ (fun ω => c + e i ω)) ∧
    variance (filtered (boxcar n) (fun _ => c) e) μ ≤ variance (filtered w (fun _ => c) e) μ := by
  refine ⟨ensemble_mean h c, ?_, boxcar_minimizes_variance h w _ hw⟩
  intro i
  rw [ensemble_snr_gain h, snr, variance_const_add (h.square_integrable i).aestronglyMeasurable,
    h.common_variance, Real.sqrt_sq h.sigma_pos.le,
    integral_add (integrable_const c) ((h.square_integrable i).integrable (by norm_num)), h.centered]
  simp

end

end ChemPaperLib.AnalyticalChemistry.SignalAveragingAndFiltering
