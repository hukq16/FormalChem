import ChemPaperLib.Thermodynamics.LegendreStability
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Griffith fracture of an infinite plate

The elastic input is the classical plane-stress opening displacement of a
central traction-free slit under mode-I tension (the sharp elliptical crack
limit). The modulus is Young's modulus. The calculation is per unit thickness,
at fixed remote traction, with constant surface energy and no plastic work.
The coordinate u = x/a ranges from -1 to 1. Projected crack area is 2a;
the two exposed faces together have area 4a. Energies are changes from the
uncracked state. Signed loads give the algebraic continuation of this model;
the tensile threshold concerns nonnegative loads.
-/

namespace ChemPaperLib.MaterialsAndSolidState.GriffithFracture

noncomputable section

open Set

/-- Full normal displacement jump at the normalized coordinate u. -/
def opening (E stress a u : ℝ) : ℝ :=
  (4 * stress * a / E) * Real.sqrt (1 - u ^ 2)

/-- Crack opening volume, integrating the displacement jump with dx = a du. -/
def openingVolume (E stress a : ℝ) : ℝ :=
  a * ∫ u in (-1 : ℝ)..1, opening E stress a u

/-- Released potential energy as complementary work along the loading path. -/
def releasedEnergy (E stress a : ℝ) : ℝ :=
  ∫ load in (0 : ℝ)..stress, openingVolume E load a

/-- Release per increment of projected area, including both moving tips. -/
def energyReleaseRate (E stress a : ℝ) : ℝ :=
  deriv (fun area => releasedEnergy E stress (area / 2)) (2 * a)

/-- Energy of the two new faces less the elastic energy released. -/
def totalEnergy (E surface stress a : ℝ) : ℝ :=
  2 * (2 * a) * surface - releasedEnergy E stress a

/-- Lower endpoint of the tensile loads with nonpositive first variation. -/
def criticalStress (E surface a : ℝ) : ℝ :=
  sInf {stress : ℝ | 0 ≤ stress ∧ deriv (totalEnergy E surface stress) a ≤ 0}

theorem openingVolume_eq (E stress a : ℝ) :
    openingVolume E stress a = (2 * Real.pi * a ^ 2 / E) * stress := by
  unfold openingVolume opening
  rw [intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq]
  ring

theorem releasedEnergy_eq (E stress a : ℝ) :
    releasedEnergy E stress a = Real.pi * stress ^ 2 / E * a ^ 2 := by
  simp only [releasedEnergy, openingVolume_eq]
  rw [intervalIntegral.integral_const_mul _ (fun x : ℝ => x), integral_id]
  ring

private theorem releasedEnergy_hasDerivAt (E stress a : ℝ) :
    HasDerivAt (releasedEnergy E stress) (2 * (Real.pi * stress ^ 2 / E) * a) a := by
  simp_rw [funext (releasedEnergy_eq E stress)]
  apply (((hasDerivAt_id a).pow 2).const_mul _).congr_deriv
  simp
  ring

theorem energyReleaseRate_eq (E stress a : ℝ) :
    energyReleaseRate E stress a = Real.pi * stress ^ 2 * a / E := by
  have inner : HasDerivAt (fun area : ℝ => area / 2) (1 / 2) (2 * a) :=
    (hasDerivAt_id (2 * a)).div_const 2
  have h := (releasedEnergy_hasDerivAt E stress (2 * a / 2)).comp_of_eq (2 * a) inner rfl
  unfold energyReleaseRate
  rw [show deriv (fun area : ℝ => releasedEnergy E stress (area / 2)) (2 * a) = _ from h.deriv]
  ring

theorem totalEnergy_hasDerivAt (E surface stress a : ℝ) :
    HasDerivAt (totalEnergy E surface stress)
      (4 * surface - 2 * energyReleaseRate E stress a) a := by
  unfold totalEnergy
  apply ((((hasDerivAt_id a).const_mul 2).const_mul 2).mul_const surface
    |>.sub (releasedEnergy_hasDerivAt E stress a)).congr_deriv
  rw [energyReleaseRate_eq]
  ring

/-- Strictly favourable infinitesimal growth means negative first variation. -/
theorem favourable_iff_release_exceeds_surfaceCost (E surface stress a : ℝ) :
    deriv (totalEnergy E surface stress) a < 0 ↔
      2 * surface < energyReleaseRate E stress a := by
  rw [(totalEnergy_hasDerivAt E surface stress a).deriv]
  constructor <;> intro h <;> linarith

private theorem slope_factored {E a : ℝ} (hE : 0 < E) (ha : 0 < a) (surface stress : ℝ) :
    deriv (totalEnergy E surface stress) a =
      (2 * Real.pi * a / E) * (2 * E * surface / (Real.pi * a) - stress ^ 2) := by
  rw [(totalEnergy_hasDerivAt E surface stress a).deriv, energyReleaseRate_eq]
  field_simp [hE.ne', ha.ne', Real.pi_ne_zero]
  ring

theorem criticalStress_eq {E a : ℝ} (hE : 0 < E) (surface : ℝ) (ha : 0 < a) :
    criticalStress E surface a = Real.sqrt (2 * E * surface / (Real.pi * a)) := by
  have hk : 0 < 2 * Real.pi * a / E := by positivity
  have loads : {s : ℝ | 0 ≤ s ∧ deriv (totalEnergy E surface s) a ≤ 0} =
      Ici (Real.sqrt (2 * E * surface / (Real.pi * a))) := by
    ext s
    simp [slope_factored hE ha, Real.sqrt_le_iff, mul_nonpos_iff, hk.le, hk.not_ge]
  exact (congrArg sInf loads).trans csInf_Ici

theorem stationary_iff_criticalStress {E surface a : ℝ} (hE : 0 < E) (hg : 0 ≤ surface)
    (ha : 0 < a) (stress : ℝ) :
    deriv (totalEnergy E surface stress) a = 0 ↔ |stress| = criticalStress E surface a := by
  have hk : 0 < 2 * Real.pi * a / E := by positivity
  rw [slope_factored hE ha, criticalStress_eq hE surface ha, mul_eq_zero, or_iff_right hk.ne',
    sub_eq_zero, ← sq_eq_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _), sq_abs,
    Real.sq_sqrt (by positivity)]
  exact eq_comm

theorem favourable_iff_above_criticalStress {E surface a : ℝ} (hE : 0 < E) (hg : 0 ≤ surface)
    (ha : 0 < a) (stress : ℝ) :
    deriv (totalEnergy E surface stress) a < 0 ↔ criticalStress E surface a < |stress| := by
  have hk : 0 < 2 * Real.pi * a / E := by positivity
  rw [slope_factored hE ha, criticalStress_eq hE surface ha, Real.sqrt_lt (by positivity) (abs_nonneg _), sq_abs]
  simp [mul_neg_iff, hk, hk.not_gt]

theorem criticalStress_strictAntiOn_halfLength {E surface : ℝ} (hE : 0 < E) (hg : 0 < surface) :
    StrictAntiOn (criticalStress E surface) (Ioi 0) := by
  intro a ha b hb hab
  change 0 < a at ha
  change 0 < b at hb
  rw [criticalStress_eq hE surface hb, criticalStress_eq hE surface ha]
  apply Real.sqrt_lt_sqrt (by positivity)
  exact div_lt_div_of_pos_left (by positivity) (by positivity)
    (mul_lt_mul_of_pos_left hab Real.pi_pos)

theorem criticalStress_strictMonoOn_surfaceEnergy {E a : ℝ} (hE : 0 < E) (ha : 0 < a) :
    StrictMonoOn (fun surface => criticalStress E surface a) (Ici 0) := by
  intro g₁ h₁ g₂ h₂ hlt
  change 0 ≤ g₁ at h₁
  change 0 ≤ g₂ at h₂
  change criticalStress E g₁ a < criticalStress E g₂ a
  rw [criticalStress_eq hE g₁ ha, criticalStress_eq hE g₂ ha]
  apply Real.sqrt_lt_sqrt (by positivity)
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt (by positivity)) (by positivity)

/-- At fixed nonzero load there is exactly one stationary half-length. -/
theorem stationary_iff_criticalLength {E stress : ℝ} (hE : 0 < E) (hs : stress ≠ 0)
    (surface a : ℝ) :
    deriv (totalEnergy E surface stress) a = 0 ↔
      a = 2 * E * surface / (Real.pi * stress ^ 2) := by
  rw [(totalEnergy_hasDerivAt E surface stress a).deriv, energyReleaseRate_eq,
    eq_div_iff (mul_ne_zero Real.pi_ne_zero (pow_ne_zero _ hs))]
  constructor <;> intro h
  · field_simp [hE.ne'] at h
    linarith
  · field_simp [hE.ne']
    linarith

/-- Exact finite change, separating the first variation and the quadratic term. -/
theorem energy_increment (E surface stress a step : ℝ) :
    totalEnergy E surface stress (a + step) - totalEnergy E surface stress a =
      step * deriv (totalEnergy E surface stress) a - Real.pi * stress ^ 2 / E * step ^ 2 := by
  rw [(totalEnergy_hasDerivAt E surface stress a).deriv, energyReleaseRate_eq]
  simp only [totalEnergy, releasedEnergy_eq]
  ring

theorem stationary_strictGlobalMaximum {E surface stress a : ℝ} (hE : 0 < E)
    (hs : stress ≠ 0) (hstat : deriv (totalEnergy E surface stress) a = 0) {b : ℝ} (hb : b ≠ a) :
    totalEnergy E surface stress b < totalEnergy E surface stress a := by
  have h := energy_increment E surface stress a (b - a)
  rw [hstat, mul_zero, zero_sub, add_sub_cancel a b] at h
  have hp : 0 < Real.pi * stress ^ 2 / E * (b - a) ^ 2 :=
    mul_pos (div_pos (mul_pos Real.pi_pos (sq_pos_of_ne_zero hs)) hE)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hb))
  linarith

theorem totalEnergy_strictAntiOn_beyond_criticalLength {E stress : ℝ} (hE : 0 < E)
    (hs : stress ≠ 0) (surface : ℝ) :
    StrictAntiOn (totalEnergy E surface stress) (Ici (2 * E * surface / (Real.pi * stress ^ 2))) := by
  intro a ha b _ hab
  have hk : 0 < Real.pi * stress ^ 2 := mul_pos Real.pi_pos (sq_pos_of_ne_zero hs)
  have ha' := (div_le_iff₀ hk).mp ha
  have slope : deriv (totalEnergy E surface stress) a ≤ 0 := by
    rw [(totalEnergy_hasDerivAt E surface stress a).deriv, energyReleaseRate_eq]
    field_simp [hE]
    linarith
  have h := energy_increment E surface stress a (b - a)
  rw [add_sub_cancel a b] at h
  have hl := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab.le) slope
  have hq := mul_pos (div_pos hk hE) (sq_pos_of_ne_zero (sub_ne_zero.mpr hab.ne'))
  linarith

/-- A zero surface cost makes the tensile threshold identically zero in length.
Zero load then makes the energy flat, so stationarity alone gives no instability. -/
theorem zeroSurfaceEnergy_boundary {E : ℝ} (hE : 0 < E) :
    (∀ a > 0, criticalStress E 0 a = 0) ∧
      (∀ a : ℝ, totalEnergy E 0 0 a = 0 ∧ deriv (totalEnergy E 0 0) a = 0) := by
  constructor
  · intro a ha
    simp [criticalStress_eq hE 0 ha]
  · intro a
    simp [totalEnergy, releasedEnergy_eq, (totalEnergy_hasDerivAt E 0 0 a).deriv,
      energyReleaseRate_eq]

/-- Physical interior for an open crack under nonzero tensile load. -/
structure ModelAssumptions (E surface stress a : ℝ) : Prop where
  modulus_pos : 0 < E
  surface_pos : 0 < surface
  stress_pos : 0 < stress
  halfLength_pos : 0 < a

private theorem unit_model : ModelAssumptions 1 1 1 1 :=
  ⟨zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one⟩

theorem modelAssumptions_bridge {E surface stress a : ℝ} (h : ModelAssumptions E surface stress a) :
    0 < criticalStress E surface a ∧
      (deriv (totalEnergy E surface stress) a = 0 ↔ stress = criticalStress E surface a) ∧
      (deriv (totalEnergy E surface stress) a < 0 ↔ criticalStress E surface a < stress) ∧
      StrictAntiOn (totalEnergy E surface stress) (Ici (2 * E * surface / (Real.pi * stress ^ 2))) := by
  obtain ⟨hE, hg, hs, ha⟩ := h
  refine ⟨?_, ?_, ?_, totalEnergy_strictAntiOn_beyond_criticalLength hE hs.ne' surface⟩
  · rw [criticalStress_eq hE surface ha]
    positivity
  · simpa [abs_of_pos hs] using stationary_iff_criticalStress hE hg.le ha stress
  · simpa [abs_of_pos hs] using favourable_iff_above_criticalStress hE hg.le ha stress

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions 1 1 1 1) :=
  ⟨unit_model⟩

end ChemPaperLib.MaterialsAndSolidState.GriffithFracture
