import ChemPaperLib.Electrochemistry.ButlerVolmer
import Mathlib.Tactic

/-!
# Tafel asymptotics of electrode kinetics

At large anodic overpotential the reverse branch of the Butler-Volmer current becomes negligible,
so the net current approaches the forward branch and the logarithm of the current measured against
a positive reference current is affine in the overpotential, with the logarithm of the exchange
current over the reference current as the intercept. The slope of the Tafel line is the
overpotential increment that multiplies the current by ten, and it is the only such increment: the
forward branch is multiplied by ten if and only if the increment equals that slope. The slope
equals the gas constant times temperature times the natural logarithm of ten divided by the
transfer coefficient and the Faraday constant; it decreases with the transfer coefficient and
increases with temperature. The exchange current is recovered from the intercept because that
intercept is the logarithm of the exchange current over the positive reference current, and the
reverse branch decreases strictly with the overpotential once the transfer coefficient is below
one. The relative error of the asymptotic branch is bounded by an explicit exponential at every
overpotential above a stated threshold. One-electron single-step kinetics with a constant transfer
coefficient and no mass transport is assumed; multistep mechanisms with a shifting
rate-determining step, porous electrodes and bubble coverage are excluded, and the current is
written in arbitrary units so that only dimensionless current ratios are used.
-/

namespace ChemPaperLib.Electrochemistry.TafelKinetics

noncomputable section
open Filter Topology

/-- Thermal potential factor `F / (R T)` multiplying the overpotential. -/
def thermalFactor (F R T : ℝ) : ℝ := F / (R * T)

/-- Logarithm of a current ratio against a positive reference current; the argument is
dimensionless, so no dimensionful current is ever passed to a logarithm. -/
noncomputable def tafelLog (i iRef : ℝ) : ℝ := Real.log (i / iRef)

/-- Tafel slope in volts per decade: the overpotential increment that multiplies the forward
branch by ten. -/
noncomputable def tafelSlope (alpha f : ℝ) : ℝ := Real.log 10 / (alpha * f)

/-- Net anodic current from the Butler-Volmer forward and reverse branches. -/
def netAnodicCurrent (k0 alpha f eta : ℝ) : ℝ :=
  ChemPaperLib.Electrochemistry.bvForward k0 alpha f eta -
    ChemPaperLib.Electrochemistry.bvReverse k0 alpha f eta

/-- Exchange current recovered from the intercept of the Tafel line at zero overpotential. -/
noncomputable def exchangeCurrentFromIntercept (iRef b : ℝ) : ℝ := iRef * Real.exp b

/-- Data for a one-electron single-step electrode reaction. -/
structure ModelAssumptions where
  i0 : ℝ
  i0_pos : 0 < i0
  alpha : ℝ
  alpha_pos : 0 < alpha
  alpha_lt_one : alpha < 1
  F : ℝ
  F_pos : 0 < F
  R : ℝ
  R_pos : 0 < R
  T : ℝ
  T_pos : 0 < T

private theorem reverse_eq_forward_mul_decay (k0 alpha f eta : ℝ) :
    bvReverse k0 alpha f eta = bvForward k0 alpha f eta * Real.exp (-(f * eta)) := by
  unfold bvReverse bvForward
  rw [mul_assoc k0, ← Real.exp_add]
  congr 2
  ring

private theorem decay_tendsto_zero {f : ℝ} (hf : 0 < f) :
    Tendsto (fun eta : ℝ => Real.exp (-(f * eta))) atTop (nhds 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hf)

theorem netAnodicCurrent_eq_forward_scaled {k0 alpha f eta : ℝ} :
    netAnodicCurrent k0 alpha f eta =
      ChemPaperLib.Electrochemistry.bvForward k0 alpha f eta * (1 - Real.exp (-(f * eta))) := by
  rw [netAnodicCurrent, reverse_eq_forward_mul_decay, mul_sub, mul_one]

theorem netAnodicCurrent_pos {k0 alpha f eta : ℝ} (hk0 : 0 < k0) (hf : 0 < f) (heta : 0 < eta) :
    0 < netAnodicCurrent k0 alpha f eta := by
  rw [netAnodicCurrent_eq_forward_scaled]
  exact mul_pos (bvForward_pos hk0 _ _ _)
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hf heta))))

private theorem net_div_forward {k0 alpha f eta : ℝ} (hk0 : 0 < k0) :
    netAnodicCurrent k0 alpha f eta / bvForward k0 alpha f eta = 1 - Real.exp (-(f * eta)) := by
  rw [netAnodicCurrent_eq_forward_scaled, mul_div_cancel_left₀ _ (bvForward_pos hk0 _ _ _).ne']

theorem netAnodicCurrent_ratio_tendsto_one {k0 alpha f : ℝ} (hk0 : 0 < k0) (hf : 0 < f) :
    Tendsto
      (fun eta => netAnodicCurrent k0 alpha f eta / ChemPaperLib.Electrochemistry.bvForward k0 alpha f eta)
      atTop (nhds 1) := by
  simp only [net_div_forward hk0]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (decay_tendsto_zero hf)

theorem reverse_branch_negligible {k0 alpha f : ℝ} (hf : 0 < f) :
    Tendsto
      (fun eta => ChemPaperLib.Electrochemistry.bvReverse k0 alpha f eta /
        ChemPaperLib.Electrochemistry.bvForward k0 alpha f eta) atTop (nhds 0) := by
  by_cases hk : k0 = 0
  · simp [hk, bvReverse, bvForward]
  · have hforward (eta : ℝ) : bvForward k0 alpha f eta ≠ 0 :=
      mul_ne_zero hk (Real.exp_ne_zero _)
    simp only [reverse_eq_forward_mul_decay, mul_div_cancel_left₀ _ (hforward _)]
    exact decay_tendsto_zero hf

/-- The reverse branch decreases strictly with the overpotential: the transfer coefficient below
one makes `1 - alpha` positive, which is exactly what turns the reverse-branch exponential into a
decreasing function of `eta`. -/
theorem reverse_branch_strictAnti_overpotential {k0 alpha f : ℝ} (hk0 : 0 < k0) (ha : alpha < 1)
    (hf : 0 < f) :
    StrictAnti (fun eta => ChemPaperLib.Electrochemistry.bvReverse k0 alpha f eta) := by
  intro x y hxy
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
    (mul_lt_mul_of_neg_left hxy (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sub_pos.mpr ha)) hf))) hk0

theorem branches_intersect_at_zero {k0 alpha f : ℝ} :
    ChemPaperLib.Electrochemistry.bvForward k0 alpha f 0 =
      ChemPaperLib.Electrochemistry.bvReverse k0 alpha f 0 := by
  simp [bvForward, bvReverse]

/-- The Tafel logarithm against an independent positive reference current is affine in the
overpotential, with the logarithm of the exchange current over the reference current as intercept.
-/
theorem tafelLog_eq_affine {k0 iRef alpha f eta : ℝ} (hk0 : 0 < k0) (hRef : 0 < iRef) :
    tafelLog (ChemPaperLib.Electrochemistry.bvForward k0 alpha f eta) iRef =
      Real.log (k0 / iRef) + alpha * f * eta := by
  unfold tafelLog bvForward
  rw [mul_div_right_comm, Real.log_mul (div_pos hk0 hRef).ne' (Real.exp_ne_zero _), Real.log_exp]

theorem tafelSlope_eq {alpha F R T : ℝ} (ha : 0 < alpha) (hF : 0 < F) (hR : 0 < R) (hT : 0 < T) :
    tafelSlope alpha (thermalFactor F R T) = Real.log 10 * R * T / (alpha * F) := by
  unfold tafelSlope thermalFactor
  field_simp

theorem tafelSlope_pos {alpha f : ℝ} (ha : 0 < alpha) (hf : 0 < f) :
    0 < tafelSlope alpha f := by
  exact div_pos (Real.log_pos (by norm_num)) (mul_pos ha hf)

theorem tafelSlope_strictAnti_transfer {f alpha1 alpha2 : ℝ} (hf : 0 < f) (h1 : 0 < alpha1)
    (h : alpha1 < alpha2) :
    tafelSlope alpha2 f < tafelSlope alpha1 f := by
  exact div_lt_div_of_pos_left (Real.log_pos (by norm_num)) (mul_pos h1 hf)
    (mul_lt_mul_of_pos_right h hf)

theorem tafelSlope_strictMono_temperature {alpha F R T1 T2 : ℝ} (ha : 0 < alpha) (hF : 0 < F)
    (hR : 0 < R) (hT1 : 0 < T1) (hT : T1 < T2) :
    tafelSlope alpha (thermalFactor F R T1) < tafelSlope alpha (thermalFactor F R T2) := by
  rw [tafelSlope_eq ha hF hR hT1, tafelSlope_eq ha hF hR (hT1.trans hT)]
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left hT (mul_pos (Real.log_pos (by norm_num)) hR)) (mul_pos ha hF)

/-- The forward branch is multiplied by ten after the overpotential increment equal to the Tafel
slope. The hypotheses `0 < alpha` and `0 < f` are the physical domain: with either coefficient
vanishing the slope degenerates and the ratio is one rather than ten. -/
theorem tafelLine_decade_shift {k0 alpha f eta : ℝ} (ha : 0 < alpha) (hf : 0 < f) :
    ChemPaperLib.Electrochemistry.bvForward k0 alpha f (eta + tafelSlope alpha f) =
      10 * ChemPaperLib.Electrochemistry.bvForward k0 alpha f eta := by
  unfold bvForward tafelSlope
  rw [mul_add, mul_div_cancel₀ _ (mul_pos ha hf).ne', Real.exp_add, Real.exp_log (by norm_num)]
  ring

/-- The decade shift is unique: for a nonzero exchange current the forward branch is multiplied by
ten if and only if the increment is the Tafel slope. -/
theorem tafelLine_decade_shift_iff {k0 alpha f eta b : ℝ} (hk0 : k0 ≠ 0) (ha : 0 < alpha)
    (hf : 0 < f) :
    (ChemPaperLib.Electrochemistry.bvForward k0 alpha f (eta + b) =
        10 * ChemPaperLib.Electrochemistry.bvForward k0 alpha f eta) ↔
      b = tafelSlope alpha f := by
  constructor
  · intro h
    unfold bvForward at h
    rw [mul_add, Real.exp_add, ← mul_assoc, mul_comm 10] at h
    have hb := mul_left_cancel₀ (mul_ne_zero hk0 (Real.exp_ne_zero _)) h
    have hlog := congrArg Real.log hb
    rw [Real.log_exp] at hlog
    exact (eq_div_iff (mul_pos ha hf).ne').mpr (by rwa [mul_comm])
  · rintro rfl
    exact tafelLine_decade_shift ha hf

/-- Intercept restoration with an independent positive reference current: the intercept is the
logarithm of the exchange current over the reference, so exponentiating and rescaling returns the
exchange current. Using the unknown `k0` itself as the reference would force a vanishing intercept
and prove nothing. -/
theorem exchangeCurrentFromIntercept_eq {k0 iRef alpha f : ℝ} (hk0 : 0 < k0) (hRef : 0 < iRef) :
    exchangeCurrentFromIntercept iRef
        (tafelLog (ChemPaperLib.Electrochemistry.bvForward k0 alpha f 0) iRef) = k0 := by
  rw [exchangeCurrentFromIntercept, tafelLog_eq_affine hk0 hRef, mul_zero, add_zero,
    Real.exp_log (div_pos hk0 hRef), mul_div_cancel₀ _ hRef.ne']

/-- Explicit truncation bound: above the overpotential where the reverse branch has decayed below
`eps`, the net current differs from the forward branch by at most a relative error `eps`. -/
theorem tafelRelativeError_le {k0 alpha f eta eps : ℝ} (hk0 : 0 < k0) (hf : 0 < f)
    (heps : 0 < eps) (heta : Real.log (1 / eps) ≤ f * eta) :
    |netAnodicCurrent k0 alpha f eta /
        ChemPaperLib.Electrochemistry.bvForward k0 alpha f eta - 1| ≤ eps := by
  rw [net_div_forward hk0, sub_sub_cancel_left, abs_neg, abs_of_pos (Real.exp_pos _)]
  have hthreshold : Real.log (1 / eps) / f ≤ eta :=
    (div_le_iff₀ hf).mpr (by simpa only [mul_comm eta] using heta)
  calc
    Real.exp (-(f * eta)) ≤ Real.exp (-(f * (Real.log (1 / eps) / f))) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hthreshold hf.le))
    _ = eps := by
      rw [mul_div_cancel₀ _ hf.ne', one_div, Real.log_inv, neg_neg, Real.exp_log heps]

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    0 < tafelSlope M.alpha (thermalFactor M.F M.R M.T) ∧
      tafelLog (ChemPaperLib.Electrochemistry.bvForward M.i0 M.alpha
          (thermalFactor M.F M.R M.T) 0) 1 = Real.log M.i0 ∧
      exchangeCurrentFromIntercept 1
          (tafelLog (ChemPaperLib.Electrochemistry.bvForward M.i0 M.alpha
            (thermalFactor M.F M.R M.T) 0) 1) = M.i0 ∧
      StrictAnti (fun eta =>
        ChemPaperLib.Electrochemistry.bvReverse M.i0 M.alpha
          (thermalFactor M.F M.R M.T) eta) := by
  have hf : 0 < thermalFactor M.F M.R M.T := div_pos M.F_pos (mul_pos M.R_pos M.T_pos)
  refine ⟨tafelSlope_pos M.alpha_pos hf, ?_, exchangeCurrentFromIntercept_eq M.i0_pos zero_lt_one,
    reverse_branch_strictAnti_overpotential M.i0_pos M.alpha_lt_one hf⟩
  rw [tafelLog_eq_affine M.i0_pos zero_lt_one, div_one, mul_zero, add_zero]

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions := by
  exact ⟨{
    i0 := 1
    alpha := 1 / 2
    F := 1
    R := 1
    T := 1
    i0_pos := one_pos
    alpha_pos := by norm_num
    alpha_lt_one := by norm_num
    F_pos := one_pos
    R_pos := one_pos
    T_pos := one_pos }⟩

end
end ChemPaperLib.Electrochemistry.TafelKinetics
