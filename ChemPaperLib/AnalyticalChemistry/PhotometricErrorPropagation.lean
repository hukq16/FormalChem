import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! # Photometric error propagation

Ideal single-wavelength Beer-Lambert measurements, excluding stray light,
source drift and spectral overlap. The uncertainty is propagated to first order.
Reference: Ingle and Crouch, Spectrochemical Analysis (1988), Ch. 2.
-/

namespace ChemPaperLib.AnalyticalChemistry.PhotometricErrorPropagation

open Real Set Filter
open scoped Topology

noncomputable section

def absorbance (T : ℝ) := -log T / log 10

def concentration (ε b T : ℝ) := absorbance T / (ε * b)

def relativeError (σ T : ℝ) := σ / (T * -log T)

/-- With optical depth x = -log T, noise proportional to T^(1-p)
gives this relative error per unit noise amplitude. -/
def depthCurve (p x : ℝ) := exp (p * x) / x

def errorCurve (p T : ℝ) := depthCurve p (-log T)

structure ModelAssumptions (ε b T : ℝ) : Prop where
  absorptivity_pos : 0 < ε
  path_pos : 0 < b
  trans_pos : 0 < T
  trans_lt_one : T < 1

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions 1 1 (1 / 2)) := by
  exact ⟨by constructor <;> norm_num⟩

variable {ε b T p x : ℝ}

theorem absorbance_hasDerivAt (h : 0 < T) :
    HasDerivAt absorbance (-T⁻¹ / log 10) T :=
  ((hasDerivAt_log h.ne').neg).div_const _

theorem beer_lambert (hε : 0 < ε) (hb : 0 < b) :
    ε * b * concentration ε b T = absorbance T := by
  unfold concentration
  field_simp

theorem concentration_hasDerivAt (h : 0 < T) :
    HasDerivAt (concentration ε b) (-T⁻¹ / log 10 / (ε * b)) T :=
  (absorbance_hasDerivAt h).div_const _

theorem differential_relative_error (h : ModelAssumptions ε b T) (dT : ℝ) :
    |deriv (concentration ε b) T * dT / concentration ε b T| = relativeError |dT| T := by
  obtain ⟨hε, hb, ht, h1⟩ := h
  have hl := log_neg ht h1
  have hten : 0 < log 10 := log_pos (by norm_num)
  rw [(concentration_hasDerivAt ht).deriv, concentration, absorbance, relativeError,
    abs_div, abs_mul, abs_div, abs_div, abs_neg, abs_inv, abs_of_pos ht,
    abs_div, abs_div, abs_neg, abs_of_neg hl, abs_of_pos hten, abs_of_pos (mul_pos hε hb)]
  field_simp

theorem additive_error (h : 0 < T) (σ : ℝ) :
    relativeError σ T = σ * errorCurve 1 T := by
  simp [relativeError, errorCurve, depthCurve, exp_neg, exp_log h, div_eq_mul_inv, mul_comm]

theorem shot_noise_error (h : 0 < T) (σ : ℝ) :
    relativeError (σ * √T) T = σ * errorCurve (1 / 2) T := by
  have he : exp (1 / 2 * -log T) = (√T)⁻¹ := by
    rw [show 1 / 2 * -log T = -(log T / 2) by ring, exp_neg, exp_half, exp_log h]
  unfold relativeError errorCurve depthCurve
  rw [he]
  by_cases hl : log T = 0
  · simp [hl]
  have hs := Real.sqrt_pos.2 h
  field_simp
  nlinarith [Real.sq_sqrt h.le, congrArg (fun y : ℝ => σ * y) (Real.sq_sqrt h.le)]

theorem depthCurve_hasDerivAt (hx : x ≠ 0) (p : ℝ) :
    HasDerivAt (depthCurve p) (exp (p*x) * (p*x-1) / x^2) x := by
  convert (((hasDerivAt_id x).const_mul p).exp.div (hasDerivAt_id x) hx) using 1
  · rfl
  · simp [id]
    ring

theorem errorCurve_hasDerivAt (ht : 0 < T) (h1 : T < 1) (p : ℝ) :
    HasDerivAt (errorCurve p)
      ((exp (p * -log T) * (p * -log T - 1) / (-log T)^2) * -T⁻¹) T :=
  (depthCurve_hasDerivAt (neg_pos.mpr (log_neg ht h1)).ne' p).comp T
    (hasDerivAt_log ht.ne').neg

private theorem depth_min (hp : 0 < p) (hx : 0 < x) (hne : x ≠ p⁻¹) :
    depthCurve p p⁻¹ < depthCurve p x := by
  have hi := inv_pos.mpr hp
  rcases lt_or_gt_of_ne hne with h | h
  · apply strictAntiOn_of_deriv_neg (convex_Ioc 0 p⁻¹) _ _ ⟨hx, h.le⟩ ⟨hi, le_rfl⟩ h
    · exact fun y hy => (depthCurve_hasDerivAt hy.1.ne' p).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ioc] at hy
      rw [(depthCurve_hasDerivAt hy.1.ne' p).deriv]
      have hh := mul_lt_mul_of_pos_left hy.2 hp
      rw [mul_inv_cancel₀ hp.ne'] at hh
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (exp_pos _) (sub_neg.mpr hh))
        (sq_pos_of_pos hy.1)
  · apply strictMonoOn_of_deriv_pos (f := depthCurve p) (convex_Ici p⁻¹) _ _ (show p⁻¹ ≤ p⁻¹ from le_rfl) (show x ∈ Ici p⁻¹ from h.le) h
    · exact fun y hy => (depthCurve_hasDerivAt (hi.trans_le hy).ne' p).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      have hh := mul_lt_mul_of_pos_left (show p⁻¹ < y from hy) hp
      rw [mul_inv_cancel₀ hp.ne'] at hh
      rw [(depthCurve_hasDerivAt (hi.trans hy).ne' p).deriv]
      exact div_pos (mul_pos (exp_pos _) (sub_pos.mpr hh)) (sq_pos_of_pos (hi.trans hy))

private theorem curve_min (hp : 0 < p) (ht : 0 < T) (h1 : T < 1)
    (hne : T ≠ exp (-p⁻¹)) : errorCurve p (exp (-p⁻¹)) < errorCurve p T := by
  simp only [errorCurve, log_exp, neg_neg]
  apply depth_min hp (neg_pos.mpr (log_neg ht h1))
  intro e
  apply hne
  rw [← e, neg_neg, exp_log ht]

theorem additive_unique_min (ht : 0 < T) (h1 : T < 1) (hne : T ≠ exp (-1)) :
    errorCurve 1 (exp (-1)) < errorCurve 1 T := by
  simpa only [inv_one] using curve_min (p := 1) zero_lt_one ht h1 (by simpa only [inv_one] using hne)

theorem shot_noise_unique_min (ht : 0 < T) (h1 : T < 1) (hne : T ≠ exp (-2)) :
    errorCurve (1/2) (exp (-2)) < errorCurve (1/2) T := by
  have hi : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
  simpa only [hi] using curve_min (p := 1/2) (by norm_num) ht h1 (by rwa [hi])

theorem optimum_absorbances :
    absorbance (exp (-1)) = 1 / log 10 ∧ absorbance (exp (-2)) = 2 / log 10 ∧
    |absorbance (exp (-1)) - 0.4343| < 0.00005 ∧
    |absorbance (exp (-2)) - 0.8686| < 0.00005 := by
  have ht : 0 < log 10 := log_pos (by norm_num)
  simp only [absorbance, log_exp, neg_neg, true_and, abs_lt]
  constructor <;> constructor
  all_goals first
    | rw [sub_lt_iff_lt_add, div_lt_iff₀ ht]
    | rw [lt_sub_iff_add_lt, lt_div_iff₀ ht]
  all_goals rw [log_ten_eq]
  all_goals linarith [log_two_gt_d9, log_two_lt_d9, log_five_gt_d9, log_five_lt_d9]

theorem errorCurve_at_zero (hp : 0 < p) : Tendsto (errorCurve p) (𝓝[>] 0) atTop := by
  have h := (tendsto_exp_mul_div_rpow_atTop 1 p hp).comp (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero)
  change Tendsto (fun t : ℝ => exp (p * -log t) / -log t) _ _
  simpa only [Function.comp_def, Real.rpow_one] using h

theorem errorCurve_at_one (p : ℝ) : Tendsto (errorCurve p) (𝓝[<] 1) atTop := by
  have hd : Tendsto (fun t : ℝ => -log t) (𝓝[<] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa [Pi.neg_def] using (continuousAt_log one_ne_zero).neg.tendsto.mono_left
        (show 𝓝[<] (1 : ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin, (lt_mem_nhds zero_lt_one : Ioi (0 : ℝ) ∈ 𝓝 1)
        |> mem_nhdsWithin_of_mem_nhds] with t ht hpos
      exact neg_pos.mpr (log_neg hpos ht)
  have hn : Tendsto (fun t : ℝ => exp (p * -log t)) (𝓝[<] 1) (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp ((tendsto_nhdsWithin_iff.mp hd).1.const_mul p)
  exact hn.pos_mul_atTop zero_lt_one (tendsto_inv_nhdsGT_zero.comp hd) |>.congr
    (fun t => by simp [errorCurve, depthCurve, div_eq_mul_inv])

theorem multiplicative_error (ht : 0 < T) (σ : ℝ) :
    relativeError (σ*T) T = σ / -log T := by
  unfold relativeError
  rw [mul_comm T, mul_div_mul_right _ _ ht.ne']

/-- Fractional transmittance noise favors smaller T and hence larger absorbance. -/
theorem multiplicative_strictMono (hσ : 0 < x) :
    StrictMonoOn (fun t => relativeError (x*t) t) (Ioo 0 1) := by
  intro a ha b hb hab
  dsimp only
  rw [multiplicative_error ha.1, multiplicative_error hb.1]
  exact div_lt_div_of_pos_left hσ (neg_pos.mpr (log_neg hb.1 hb.2))
    (neg_lt_neg (log_lt_log ha.1 hab))

theorem modelAssumptions_bridge (h : ModelAssumptions ε b T) (dT : ℝ) :
    ε * b * concentration ε b T = absorbance T ∧
      |deriv (concentration ε b) T * dT / concentration ε b T| =
        |dT| * errorCurve 1 T :=
  ⟨beer_lambert h.absorptivity_pos h.path_pos,
    (differential_relative_error h dT).trans (additive_error h.trans_pos _)⟩

end

end ChemPaperLib.AnalyticalChemistry.PhotometricErrorPropagation
