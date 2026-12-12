import ChemPaperLib.Thermodynamics.LegendreStability
import ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Temperature dependence of molecular adsorption

The standard enthalpy and entropy changes are constant over the temperature range
considered. Pressure is relative to its standard value. The Langmuir site balance
describes molecular adsorption on equivalent sites, without phase transitions.

Reference: I. Chorkendorff and J. W. Niemantsverdriet, Concepts of Modern Catalysis
and Kinetics (2003), chapter 2.
-/

namespace ChemPaperLib.SurfaceAndCatalysis.AdsorptionVanHoff

noncomputable section

open LangmuirIsotherm
open ChemPaperLib.Thermodynamics.LegendreStability (legendreStar)

structure ModelAssumptions where
  H : ℝ
  S : ℝ
  R : ℝ
  p : ℝ
  exothermic : H < 0
  gasConstant_pos : 0 < R
  pressure_pos : 0 < p

def standardFreeEnergy (H S T : ℝ) : ℝ := H - T * S

def equilibriumConstant (H S R T : ℝ) : ℝ :=
  Real.exp (-standardFreeEnergy H S T / (R * T))

def isobarCoverage (H S R p T : ℝ) : ℝ := coverage (equilibriumConstant H S R T) p

/-- The pressure obtained by dividing the occupied-to-vacant site ratio by K. -/
def isosterePressure (H S R theta T : ℝ) : ℝ :=
  (theta / (1 - theta)) / equilibriumConstant H S R T

def isostericHeat (H S R theta T : ℝ) : ℝ :=
  R * T ^ 2 * deriv (fun t => Real.log (isosterePressure H S R theta t)) T

/-- At fixed pressure, conjugating each fixed-entropy enthalpy state gives its
Gibbs potential. Their difference is the standard adsorption free energy. -/
theorem fixedState_gibbs_difference (Ha Hb Sa Sb T : ℝ) :
    -legendreStar (fun _ => Hb) {Sb} T - (-legendreStar (fun _ => Ha) {Sa} T) =
      standardFreeEnergy (Hb - Ha) (Sb - Sa) T := by
  simp [legendreStar, standardFreeEnergy]
  ring

/-- The zero reaction free energy determines the positive equilibrium constant. -/
theorem equilibriumConstant_of_freeEnergy_balance {H S R T K : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hK : 0 < K)
    (hbal : standardFreeEnergy H S T + R * T * Real.log K = 0) :
    K = equilibriumConstant H S R T := by
  have hlog : Real.log K = -standardFreeEnergy H S T / (R * T) := by
    apply (eq_div_iff (mul_pos hR hT).ne').2
    linarith only [hbal, mul_comm (R * T) (Real.log K)]
  rw [← Real.exp_log hK, hlog]
  rfl

theorem equilibriumConstant_eq_exp {H S R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    equilibriumConstant H S R T = Real.exp (-H / (R * T) + S / R) := by
  unfold equilibriumConstant standardFreeEnergy
  congr 1
  field_simp
  ring

private theorem equilibriumConstant_pos (H S R T : ℝ) : 0 < equilibriumConstant H S R T :=
  Real.exp_pos _

theorem logEquilibriumConstant_hasDerivAt {H S R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    HasDerivAt (fun t => Real.log (equilibriumConstant H S R t)) (H / (R * T ^ 2)) T := by
  have hG := (hasDerivAt_const T H).sub ((hasDerivAt_id T).mul_const S)
  have h := hG.neg.div ((hasDerivAt_id T).const_mul R) (mul_pos hR hT).ne'
  simp only [equilibriumConstant, Real.log_exp, standardFreeEnergy]
  convert h using 1
  · rfl
  · simp [id_eq]
    field_simp
    ring

/-- The oriented integral applies to heating and cooling between positive temperatures. -/
theorem vanTHoff_intervalIntegral {H S R a b : ℝ} (hR : 0 < R) (ha : 0 < a) (hb : 0 < b) :
    (∫ t in a..b, H / (R * t ^ 2)) =
      Real.log (equilibriumConstant H S R b) - Real.log (equilibriumConstant H S R a) := by
  have pos (t : ℝ) (ht : t ∈ Set.uIcc a b) : 0 < t := (lt_min ha hb).trans_le ht.1
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => logEquilibriumConstant_hasDerivAt hR (pos t ht))
  apply ContinuousOn.intervalIntegrable
  exact continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2))
    (fun t ht => (mul_pos hR (sq_pos_of_pos (pos t ht))).ne')

theorem vanTHoff_log_ratio {H S R a b : ℝ} (hR : 0 < R) (ha : 0 < a) (hb : 0 < b) :
    Real.log (equilibriumConstant H S R b / equilibriumConstant H S R a) =
      (H / R) * (1 / a - 1 / b) := by
  rw [Real.log_div (equilibriumConstant_pos ..).ne' (equilibriumConstant_pos ..).ne',
    equilibriumConstant_eq_exp hR hb, equilibriumConstant_eq_exp hR ha]
  simp only [Real.log_exp]
  ring

theorem equilibriumConstant_hasDerivAt {H S R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    HasDerivAt (equilibriumConstant H S R)
      (equilibriumConstant H S R T * (H / (R * T ^ 2))) T := by
  simpa only [Real.exp_log (equilibriumConstant_pos ..)] using
    (logEquilibriumConstant_hasDerivAt (H := H) (S := S) hR hT).exp

theorem equilibriumConstant_strictAntiOn {H S R : ℝ} (hR : 0 < R) (hH : H < 0) :
    StrictAntiOn (equilibriumConstant H S R) (Set.Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun _ ht => (equilibriumConstant_hasDerivAt hR ht).continuousAt.continuousWithinAt)
  intro t ht
  have hT : 0 < t := interior_subset ht
  rw [(equilibriumConstant_hasDerivAt hR hT).deriv]
  exact mul_neg_of_pos_of_neg (equilibriumConstant_pos ..)
    (div_neg_of_neg_of_pos hH (mul_pos hR (sq_pos_of_pos hT)))

theorem isobarCoverage_hasDerivAt {H S R p T : ℝ} (hR : 0 < R) (hp : 0 < p) (hT : 0 < T) :
    HasDerivAt (isobarCoverage H S R p)
      (p * equilibriumConstant H S R T * (H / (R * T ^ 2)) /
        (1 + equilibriumConstant H S R T * p) ^ 2) T := by
  have h := (equilibriumConstant_hasDerivAt (H := H) (S := S) hR hT).mul_const p
  have hd : 0 < 1 + equilibriumConstant H S R T * p :=
    by have := equilibriumConstant_pos H S R T; positivity
  convert h.div (h.const_add 1) hd.ne' using 1
  · rfl
  · ring

theorem isobarCoverage_strictAntiOn {H S R p : ℝ} (hR : 0 < R) (hH : H < 0) (hp : 0 < p) :
    StrictAntiOn (isobarCoverage H S R p) (Set.Ioi 0) := by
  intro a ha b hb hab
  have h := coverage_strictMonoOn hp (equilibriumConstant_pos H S R b)
    (equilibriumConstant_pos H S R a) (equilibriumConstant_strictAntiOn hR hH ha hb hab)
  change coverage p (equilibriumConstant H S R b) < coverage p (equilibriumConstant H S R a) at h
  simpa only [isobarCoverage, coverage, mul_comm p] using h

theorem isosterePressure_pos {H S R theta T : ℝ} (h0 : 0 < theta) (h1 : theta < 1) :
    0 < isosterePressure H S R theta T :=
  div_pos (div_pos h0 (sub_pos.mpr h1)) (equilibriumConstant_pos ..)

/-- Inverting the Langmuir site balance characterizes the whole constant-coverage curve. -/
theorem coverage_eq_iff_pressure_eq_isostere {H S R p theta T : ℝ}
    (hp : 0 < p) (h0 : 0 < theta) (h1 : theta < 1) :
    isobarCoverage H S R p T = theta ↔ p = isosterePressure H S R theta T := by
  have hK := equilibriumConstant_pos H S R T
  constructor
  · intro heq
    change coverage _ _ = theta at heq
    have h := coverage_over_vacancy hK hp
    rw [heq] at h
    exact (eq_div_iff hK.ne').2 (by rw [h, mul_comm])
  · rintro rfl
    unfold isobarCoverage coverage isosterePressure
    have hk : equilibriumConstant H S R T * ((theta / (1 - theta)) /
        equilibriumConstant H S R T) = theta / (1 - theta) := by field_simp
    rw [hk]
    apply (div_eq_iff (by positivity : 1 + theta / (1 - theta) ≠ 0)).2
    field_simp [ne_of_gt (sub_pos.mpr h1)]
    ring

theorem logIsosterePressure_hasDerivAt {H S R theta T : ℝ}
    (hR : 0 < R) (h0 : 0 < theta) (h1 : theta < 1) (hT : 0 < T) :
    HasDerivAt (fun t => Real.log (isosterePressure H S R theta t)) (-H / (R * T ^ 2)) T := by
  have hodds := (div_pos h0 (sub_pos.mpr h1)).ne'
  simpa only [isosterePressure, Real.log_div hodds (equilibriumConstant_pos ..).ne', neg_div]
    using (logEquilibriumConstant_hasDerivAt (H := H) (S := S) hR hT).const_sub
      (Real.log (theta / (1 - theta)))

theorem isostericHeat_eq_neg_enthalpy {H S R theta T : ℝ}
    (hR : 0 < R) (h0 : 0 < theta) (h1 : theta < 1) (hT : 0 < T) :
    isostericHeat H S R theta T = -H := by
  unfold isostericHeat
  rw [(logIsosterePressure_hasDerivAt hR h0 h1 hT).deriv]
  field_simp

theorem isostericHeat_independent_of_coverage {H S R theta phi T : ℝ}
    (hR : 0 < R) (htheta : theta ∈ Set.Ioo 0 1) (hphi : phi ∈ Set.Ioo 0 1) (hT : 0 < T) :
    isostericHeat H S R theta T = isostericHeat H S R phi T := by
  rw [isostericHeat_eq_neg_enthalpy hR htheta.1 htheta.2 hT,
    isostericHeat_eq_neg_enthalpy hR hphi.1 hphi.2 hT]

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    StrictAntiOn (equilibriumConstant M.H M.S M.R) (Set.Ioi 0) ∧
    StrictAntiOn (isobarCoverage M.H M.S M.R M.p) (Set.Ioi 0) ∧
    ∀ theta ∈ Set.Ioo (0 : ℝ) 1, ∀ T > 0, isostericHeat M.H M.S M.R theta T = -M.H :=
  ⟨equilibriumConstant_strictAntiOn M.gasConstant_pos M.exothermic,
    isobarCoverage_strictAntiOn M.gasConstant_pos M.exothermic M.pressure_pos,
    fun _ ht _ hT => isostericHeat_eq_neg_enthalpy M.gasConstant_pos ht.1 ht.2 hT⟩

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨-1, -1, 1, 1, by norm_num, one_pos, one_pos⟩⟩

end
end ChemPaperLib.SurfaceAndCatalysis.AdsorptionVanHoff
