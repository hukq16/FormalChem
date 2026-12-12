import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-!
# Detection limits and figures of merit for a linear calibration

The response is the expected gross signal. Subtracting its value at zero
concentration removes the blank. The three- and ten-standard-deviation
criteria are specified one-sided cutoffs. Their blank false-positive
probabilities are standard normal upper tails when the blank is Gaussian.
They do not specify a detection power or an interval for an unknown sample.

The absolute noise is constant over the linear working range. Its upper end
is specified by a net signal ceiling. Matrix effects and multiplicative
noise are outside the model.

Reference: Ingle and Crouch, Spectrochemical Analysis (1988), Chapter 5.
-/

namespace ChemPaperLib.AnalyticalChemistry.DetectionLimitsFiguresOfMerit

open MeasureTheory ProbabilityTheory Set

noncomputable section

def signalToNoise (response : ℝ → ℝ) (s c : ℝ) : ℝ :=
  (response c - response 0) / s

/-- Lower endpoint of the concentrations meeting a signal-to-noise criterion. -/
def limitAt (response : ℝ → ℝ) (s k : ℝ) : ℝ :=
  sInf {c | k ≤ signalToNoise response s c}

/-- Slope of the noise-normalized calibration at the blank. -/
def analyticalSensitivity (response : ℝ → ℝ) (s : ℝ) : ℝ :=
  deriv (signalToNoise response s) 0

def relativeSignalSD (response : ℝ → ℝ) (s c : ℝ) : ℝ :=
  s / |response c - response 0|

/-- Quantifiable concentrations up to the last linear net signal. -/
def linearRange (response : ℝ → ℝ) (s ceiling : ℝ) : Set ℝ :=
  {c | 10 ≤ signalToNoise response s c ∧ response c - response 0 ≤ ceiling}

/-- Parameters of an affine calibration with positive gain and blank noise. -/
structure ModelAssumptions where
  response : ℝ → ℝ
  blank : ℝ
  slope : ℝ
  sd : ℝ
  affine : ∀ c, response c = blank + slope * c
  slope_pos : 0 < slope
  sd_pos : 0 < sd

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨fun c => 1 + c, 1, 1, 1, fun _ => by simp, zero_lt_one, zero_lt_one⟩⟩

variable {f : ℝ → ℝ} {b m s : ℝ}

private theorem netSignal_eq (hf : ∀ c, f c = b + m * c) (c : ℝ) :
    f c - f 0 = m * c := by simp [hf]

/-- The upper-tail probability at a raw blank cutoff equals the standard normal tail at k. -/
theorem gaussianBlank_upperTail (b s k : ℝ) (hs : 0 < s) :
    gaussianReal b (NNReal.mk (s ^ 2) (sq_nonneg s)) (Ioi (b + s * k)) =
      gaussianReal 0 1 (Ioi k) := by
  have hscale : (gaussianReal 0 1).map (s * ·) = gaussianReal 0 (NNReal.mk (s ^ 2) (sq_nonneg s)) := by
    simpa using (gaussianReal_map_const_mul (μ := 0) (v := 1) s)
  have hshift := gaussianReal_map_const_add (μ := 0) (v := (NNReal.mk (s ^ 2) (sq_nonneg s))) b
  rw [zero_add] at hshift
  rw [← hshift, Measure.map_apply (by fun_prop) measurableSet_Ioi, ← hscale,
    Measure.map_apply (by fun_prop) (measurableSet_Ioi.preimage (by fun_prop))]
  congr 1
  ext z
  change (b + s * k < b + s * z) ↔ k < z
  simp [hs]

theorem signalToNoise_linear (hf : ∀ c, f c = b + m * c) (c : ℝ) :
    signalToNoise f s c = (m / s) * c := by
  rw [signalToNoise, netSignal_eq hf]
  ring

theorem analyticalSensitivity_eq (hf : ∀ c, f c = b + m * c) :
    analyticalSensitivity f s = m / s := by
  rw [analyticalSensitivity, funext (signalToNoise_linear (s := s) hf)]
  simp

theorem criterion_iff (hf : ∀ c, f c = b + m * c) (hm : 0 < m) (hs : 0 < s) (k c : ℝ) :
    k ≤ signalToNoise f s c ↔ k * s / m ≤ c := by
  rw [signalToNoise, netSignal_eq hf, le_div_iff₀ hs, div_le_iff₀ hm, mul_comm c m]

private theorem limitAt_eq (hf : ∀ c, f c = b + m * c) (hm : 0 < m) (hs : 0 < s) (k : ℝ) :
    limitAt f s k = k * s / m := by
  simp only [limitAt, criterion_iff hf hm hs]
  exact csInf_Ici

theorem detectionLimit_eq (hf : ∀ c, f c = b + m * c) (hm : 0 < m) (hs : 0 < s) :
    limitAt f s 3 = 3 * s / m := limitAt_eq hf hm hs 3

theorem quantificationLimit_eq (hf : ∀ c, f c = b + m * c) (hm : 0 < m) (hs : 0 < s) :
    limitAt f s 10 = 10 * s / m := limitAt_eq hf hm hs 10

theorem quantificationLimit_proportional (hf : ∀ c, f c = b + m * c) (hm : 0 < m) (hs : 0 < s) :
    limitAt f s 10 = (10 / 3) * limitAt f s 3 := by
  rw [quantificationLimit_eq hf hm hs, detectionLimit_eq hf hm hs]
  ring

theorem limit_times_sensitivity (hf : ∀ c, f c = b + m * c) (hm : 0 < m) (hs : 0 < s) (k : ℝ) :
    limitAt f s k * analyticalSensitivity f s = k := by
  rw [limitAt_eq hf hm hs, analyticalSensitivity_eq hf]
  field_simp

private theorem relativeSD_at_limit (hf : ∀ c, f c = b + m * c) (hm : 0 < m)
    (hs : 0 < s) {k : ℝ} (hk : 0 < k) : relativeSignalSD f s (limitAt f s k) = 1 / k := by
  rw [relativeSignalSD, netSignal_eq hf, limitAt_eq hf hm hs,
    mul_div_cancel₀ _ hm.ne', abs_of_pos (mul_pos hk hs)]
  field_simp

theorem relativeSD_at_detectionLimit (hf : ∀ c, f c = b + m * c) (hm : 0 < m) (hs : 0 < s) :
    relativeSignalSD f s (limitAt f s 3) = 1 / 3 :=
  relativeSD_at_limit hf hm hs (by norm_num)

theorem relativeSD_at_quantificationLimit (hf : ∀ c, f c = b + m * c) (hm : 0 < m) (hs : 0 < s) :
    relativeSignalSD f s (limitAt f s 10) = 1 / 10 :=
  relativeSD_at_limit hf hm hs (by norm_num)

section Replicates

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {n : ℕ} {X : Fin n → Ω → ℝ}

def replicateMean (X : Fin n → Ω → ℝ) : Ω → ℝ :=
  fun ω => (n : ℝ)⁻¹ * (∑ i, X i) ω

theorem replicateMean_variance (hn : 0 < n) (hL : ∀ i, MemLp (X i) 2 P)
    (hi : Pairwise fun i j => IndepFun (X i) (X j) P) (hv : ∀ i, variance (X i) P = s ^ 2) :
    variance (replicateMean X) P = s ^ 2 / n := by
  unfold replicateMean
  rw [variance_const_mul,
    IndepFun.variance_sum (fun i _ => hL i) (fun _ _ _ _ hij => hi hij)]
  simp only [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

theorem replicateMean_sd (hn : 0 < n) (hs : 0 ≤ s) (hL : ∀ i, MemLp (X i) 2 P)
    (hi : Pairwise fun i j => IndepFun (X i) (X j) P) (hv : ∀ i, variance (X i) P = s ^ 2) :
    Real.sqrt (variance (replicateMean X) P) = s / Real.sqrt n := by
  rw [replicateMean_variance hn hL hi hv, Real.sqrt_div (sq_nonneg s), Real.sqrt_sq hs]

theorem detectionLimit_replicateMean (hf : ∀ c, f c = b + m * c) (hm : 0 < m) (hs : 0 < s)
    (hn : 0 < n) (hL : ∀ i, MemLp (X i) 2 P)
    (hi : Pairwise fun i j => IndepFun (X i) (X j) P) (hv : ∀ i, variance (X i) P = s ^ 2) :
    limitAt f (Real.sqrt (variance (replicateMean X) P)) 3 = limitAt f s 3 / Real.sqrt n := by
  rw [replicateMean_sd hn hs.le hL hi hv, detectionLimit_eq hf hm (by positivity),
    detectionLimit_eq hf hm hs]
  ring

end Replicates

theorem linearRange_eq_interval (hf : ∀ c, f c = b + m * c) (hm : 0 < m) (hs : 0 < s)
    (ceiling : ℝ) : linearRange f s ceiling = Icc (limitAt f s 10) (ceiling / m) := by
  ext c
  simp only [linearRange, mem_ofPred_eq, mem_Icc, criterion_iff hf hm hs, netSignal_eq hf,
    quantificationLimit_eq hf hm hs, le_div_iff₀ hm, mul_comm c m]

/-- Fold span of the nonempty quantifiable range, from the LOQ to its upper endpoint. -/
theorem linearRange_foldSpan (hf : ∀ c, f c = b + m * c) (hm : 0 < m) (hs : 0 < s)
    {ceiling : ℝ} (hc : 10 * s ≤ ceiling) :
    (linearRange f s ceiling).Nonempty ∧ (ceiling / m) / limitAt f s 10 = ceiling / (10 * s) := by
  rw [linearRange_eq_interval hf hm hs, nonempty_Icc, quantificationLimit_eq hf hm hs]
  exact ⟨(div_le_div_iff_of_pos_right hm).mpr hc, by field_simp⟩

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    (∀ c, 3 ≤ signalToNoise M.response M.sd c ↔ limitAt M.response M.sd 3 ≤ c) ∧
      analyticalSensitivity M.response M.sd = M.slope / M.sd ∧
      relativeSignalSD M.response M.sd (limitAt M.response M.sd 10) = 1 / 10 := by
  rw [detectionLimit_eq M.affine M.slope_pos M.sd_pos]
  exact ⟨criterion_iff M.affine M.slope_pos M.sd_pos 3, analyticalSensitivity_eq M.affine,
    relativeSD_at_quantificationLimit M.affine M.slope_pos M.sd_pos⟩

end

end ChemPaperLib.AnalyticalChemistry.DetectionLimitsFiguresOfMerit
