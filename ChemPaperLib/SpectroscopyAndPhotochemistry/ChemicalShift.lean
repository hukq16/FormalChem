import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic

/-!
# Nuclear shielding, chemical shift and the field-independent ppm scale

## ModelAssumptions

A single isolated spin sits in a uniform applied field `B0`. Its nucleus carries an
isotropic shielding constant `sigma`, taken smaller than one, so that the local field
felt by the spin is `(one - sigma) * B0` and the Larmor frequency follows the resonance
condition `nu = (gamma / (two * pi)) * B_loc`. The gyromagnetic ratio is positive, the
applied field is positive, and the reference standard has its own shielding constant,
again smaller than one so that a frequency can be divided by the reference frequency.

The derived frequency-based shift divides the frequency difference from the reference by
the reference frequency and rescales by `ten ^ 6`. The derived shielding-based shift
divides the shielding gap by the shielded residual of the reference. A third reading
replaces the bare shielding constant by the Lamb diamagnetic response to an electron
density: the shielding is a positive-weight sum of the density over radial shells, so
raising the density shell by shell raises the shielding and lowers both the Larmor
frequency and the ppm shift.
Anisotropic shielding, spin-spin coupling and relaxation lie outside these identities:
the model carries no tensor structure, no coupling term and no decay rate.
-/

noncomputable section

namespace ChemPaperLib.SpectroscopyAndPhotochemistry.ChemicalShift

/-- The constant `two * pi` appearing in the Larmor resonance condition. -/
def twoPi : ℝ := 2 * Real.pi

private theorem twoPi_pos : 0 < twoPi := by
  unfold twoPi
  positivity

private theorem twoPi_ne_zero : twoPi ≠ 0 := twoPi_pos.ne'

/-- The local field at the nucleus, reduced by the shielding constant times the applied
field. -/
def localField (sigma B0 : ℝ) : ℝ := (1 - sigma) * B0

/-- The Larmor frequency from the resonance condition `nu = (gamma / (two * pi)) * B_loc`. -/
def larmorFreq (gamma sigma B0 : ℝ) : ℝ := gamma / twoPi * localField sigma B0

/-- The chemical shift in parts per million implied by the two Larmor frequencies. -/
def shiftPPM (gamma sigma B0 sigmaRef : ℝ) : ℝ :=
  (1e6 : ℝ) * (larmorFreq gamma sigma B0 - larmorFreq gamma sigmaRef B0) /
    larmorFreq gamma sigmaRef B0

/-- The chemical shift in parts per million written as a shielding gap over the shielded
residual of the reference. -/
def shiftPPMOfShielding (sigma sigmaRef : ℝ) : ℝ := (1e6 : ℝ) * (sigmaRef - sigma) / (1 - sigmaRef)

/-- The Lamb diamagnetic shielding of a spherically symmetric electron density. For a
radially symmetric cloud the diamagnetic term is proportional to the expectation of the
inverse radius, that is to the radial integral of the density weighted by `r`; sampling
the density on `n` radial shells of volume `w i` at radius `r i` turns this into the
positive-weight sum `c * sum i, w i * rho i / r i`. The Lamb constant `c` is positive and
each shell carries positive volume and positive radius. -/
def lambDiamagneticShielding {n : ℕ} (c : ℝ) (w r rho : Fin n → ℝ) : ℝ :=
  c * ∑ i, w i * rho i / r i

/-- The Larmor frequency of a spin whose shielding is the Lamb diamagnetic response to an
electron density sampled on radial shells. -/
def densityLarmorFreq {n : ℕ} (c : ℝ) (w r rho : Fin n → ℝ) (gamma B0 : ℝ) : ℝ :=
  larmorFreq gamma (lambDiamagneticShielding c w r rho) B0

/-- Standard parameters of an isolated shielded spin and its reference standard. -/
structure ModelAssumptions where
  gamma : ℝ
  gamma_pos : 0 < gamma
  B0 : ℝ
  B0_pos : 0 < B0
  sigma : ℝ
  sigma_lt_one : sigma < 1
  sigmaRef : ℝ
  sigmaRef_lt_one : sigmaRef < 1

/-- Shielding reduces the applied field without changing its sign, so the local field is
positive and smaller than the applied field. -/
theorem localField_pos_and_lt {sigma B0 : ℝ} (hsigma : 0 < sigma) (hsigma1 : sigma < 1)
    (hB0 : 0 < B0) : 0 < localField sigma B0 ∧ localField sigma B0 < B0 := by
  unfold localField
  constructor
  · exact mul_pos (by linarith) hB0
  · have hlt : 1 - sigma < 1 := by linarith
    nlinarith

/-- The Larmor frequency is affine in the shielding constant with slope `-gamma B0/(2 pi)`. -/
theorem larmorFreq_affine_in_shielding (gamma sigma B0 : ℝ) :
    larmorFreq gamma sigma B0 = gamma / twoPi * B0 - (gamma * B0 / twoPi) * sigma := by
  unfold larmorFreq localField twoPi
  field_simp

/-- With a positive gyromagnetic ratio and a positive applied field the Larmor frequency
turns over linearly with the shielding constant at the negative slope
`-gamma B0 / (2 pi)`. -/
theorem larmorFreq_hasDerivAt_shielding {gamma sigma B0 : ℝ} (hgamma : 0 < gamma)
    (hB0 : 0 < B0) :
    HasDerivAt (fun s => larmorFreq gamma s B0) (-(gamma * B0 / twoPi)) sigma ∧
      0 < gamma * B0 / twoPi := by
  have hpos : 0 < gamma * B0 / twoPi := div_pos (mul_pos hgamma hB0) twoPi_pos
  refine ⟨?_, hpos⟩
  have h : (fun s : ℝ => larmorFreq gamma s B0) =
      fun s => gamma / twoPi * B0 - (gamma * B0 / twoPi) * s := by
    funext s
    exact larmorFreq_affine_in_shielding gamma s B0
  rw [h]
  have hd : HasDerivAt (fun s : ℝ => (gamma * B0 / twoPi) * s) (gamma * B0 / twoPi) sigma := by
    simpa using HasDerivAt.const_mul (gamma * B0 / twoPi) (hasDerivAt_id sigma)
  have h2 : HasDerivAt (fun s : ℝ => gamma / twoPi * B0 - (gamma * B0 / twoPi) * s)
      (0 - gamma * B0 / twoPi) sigma :=
    HasDerivAt.sub (hasDerivAt_const sigma (gamma / twoPi * B0)) hd
  simpa using h2

/-- For a positive applied field, stronger shielding strictly lowers the Larmor
frequency. -/
theorem larmorFreq_strictAntiOn_shielding {gamma B0 : ℝ} (hgamma : 0 < gamma) (hB0 : 0 < B0) :
    StrictAntiOn (fun s => larmorFreq gamma s B0) (Set.Iic 1) := by
  have hpos : 0 < gamma * B0 / twoPi :=
    div_pos (mul_pos hgamma hB0) twoPi_pos
  intro x _ y _ hxy
  change larmorFreq gamma y B0 < larmorFreq gamma x B0
  rw [larmorFreq_affine_in_shielding, larmorFreq_affine_in_shielding]
  nlinarith [hpos]

/-- At fixed applied field and gyromagnetic ratio, the higher Larmor frequency belongs to
the more weakly shielded of two nuclei. -/
theorem larmorFreq_gt_iff_shielding_lt {gamma B0 sigma₁ sigma₂ : ℝ} (hgamma : 0 < gamma)
    (hB0 : 0 < B0) : larmorFreq gamma sigma₁ B0 > larmorFreq gamma sigma₂ B0 ↔ sigma₁ < sigma₂ := by
  rw [larmorFreq_affine_in_shielding, larmorFreq_affine_in_shielding, gt_iff_lt]
  have hpos : 0 < gamma * B0 / twoPi :=
    div_pos (mul_pos hgamma hB0) twoPi_pos
  constructor <;> intro h <;> nlinarith [h]

/-- The ratio of two Larmor frequencies at the same applied field is the ratio of the
shielded residuals of the two nuclei. -/
theorem larmorFreq_ratio_of_localField {gamma sigma₁ sigma₂ B0 : ℝ} (hgamma : gamma ≠ 0)
    (hB0 : B0 ≠ 0) (h1 : 1 - sigma₁ ≠ 0) (h2 : 1 - sigma₂ ≠ 0) :
    larmorFreq gamma sigma₁ B0 / larmorFreq gamma sigma₂ B0 = (1 - sigma₁) / (1 - sigma₂) := by
  unfold larmorFreq localField twoPi
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- The frequency difference from the reference, divided by the reference frequency and
rescaled by `ten ^ 6`, is the shielding gap over the shielded residual of the
reference. -/
theorem shiftPPM_eq_shielding {gamma sigma B0 sigmaRef : ℝ} (hgamma : gamma ≠ 0)
    (hB0 : B0 ≠ 0) (href : 1 - sigmaRef ≠ 0) :
    shiftPPM gamma sigma B0 sigmaRef = shiftPPMOfShielding sigma sigmaRef := by
  unfold shiftPPM shiftPPMOfShielding larmorFreq localField twoPi
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- The ppm scale is quoted in units of `ten ^ 6`: dividing the reported shift by
`ten ^ 6` leaves the dimensionless shift, the shielding gap over the shielded residual of
the reference. -/
theorem shiftPPM_scale_eq {gamma sigma B0 sigmaRef : ℝ} (hgamma : gamma ≠ 0)
    (hB0 : B0 ≠ 0) (href : 1 - sigmaRef ≠ 0) :
    shiftPPM gamma sigma B0 sigmaRef / (1e6 : ℝ) = (sigmaRef - sigma) / (1 - sigmaRef) := by
  rw [shiftPPM_eq_shielding hgamma hB0 href]
  unfold shiftPPMOfShielding
  field_simp

/-- The ppm value computed from frequencies does not depend on the applied field
strength. -/
theorem shiftPPM_fieldIndependent {gamma₁ gamma₂ sigma B0₁ B0₂ sigmaRef : ℝ}
    (hgamma₁ : gamma₁ ≠ 0) (hgamma₂ : gamma₂ ≠ 0) (hB0₁ : B0₁ ≠ 0) (hB0₂ : B0₂ ≠ 0)
    (href : 1 - sigmaRef ≠ 0) :
    shiftPPM gamma₁ sigma B0₁ sigmaRef = shiftPPM gamma₂ sigma B0₂ sigmaRef := by
  rw [shiftPPM_eq_shielding hgamma₁ hB0₁ href, shiftPPM_eq_shielding hgamma₂ hB0₂ href]

/-- The ppm value computed from frequencies does not depend on the gyromagnetic ratio
either, since both the sample and the reference frequency carry the same factor. -/
theorem shiftPPM_gyrMagneticIndependent {gamma₁ gamma₂ sigma B0 sigmaRef : ℝ}
    (hgamma₁ : gamma₁ ≠ 0) (hgamma₂ : gamma₂ ≠ 0) (hB0 : B0 ≠ 0) (href : 1 - sigmaRef ≠ 0) :
    shiftPPM gamma₁ sigma B0 sigmaRef = shiftPPM gamma₂ sigma B0 sigmaRef := by
  rw [shiftPPM_eq_shielding hgamma₁ hB0 href, shiftPPM_eq_shielding hgamma₂ hB0 href]

/-- A reference-compound sample has zero chemical shift. -/
theorem shiftPPM_ref {gamma sigmaRef B0 : ℝ} (hgamma : gamma ≠ 0) (hB0 : B0 ≠ 0)
    (href : 1 - sigmaRef ≠ 0) : shiftPPM gamma sigmaRef B0 sigmaRef = 0 := by
  rw [shiftPPM_eq_shielding hgamma hB0 href]
  unfold shiftPPMOfShielding
  ring

/-- A nucleus shielded less than the reference resonates at a positive shift, that is
downfield. -/
theorem shiftPPM_pos_iff {sigma sigmaRef : ℝ} (href : sigmaRef < 1) :
    0 < shiftPPMOfShielding sigma sigmaRef ↔ sigma < sigmaRef := by
  unfold shiftPPMOfShielding
  have hnum : 0 < (1e6 : ℝ) / (1 - sigmaRef) :=
    div_pos (by norm_num) (by linarith)
  rw [show (1e6 : ℝ) * (sigmaRef - sigma) / (1 - sigmaRef) =
    ((1e6 : ℝ) / (1 - sigmaRef)) * (sigmaRef - sigma) by ring,
    mul_pos_iff_of_pos_left hnum]
  constructor <;> intro h <;> linarith

/-- On the shielded domain the ppm shift decreases strictly with the shielding
constant, so deshielded nuclei sit downfield of shielded ones. -/
theorem shiftPPM_strictAntiOn_shielding {sigmaRef : ℝ} (href : sigmaRef < 1) :
    StrictAntiOn (fun s => shiftPPMOfShielding s sigmaRef) (Set.Iic 1) := by
  have hnum : 0 < (1e6 : ℝ) / (1 - sigmaRef) :=
    div_pos (by norm_num) (by linarith)
  intro x _ y _ hxy
  unfold shiftPPMOfShielding
  apply div_lt_div_of_pos_right _ (by linarith : (0 : ℝ) < 1 - sigmaRef)
  nlinarith

/-- The Lamb shielding grows strictly with the density when the density grows on every
shell and strictly on at least one of them, since every shell enters with a positive
weight. -/
private theorem lambDiamagneticShielding_strictMono {n : ℕ} {c : ℝ} {w r : Fin n → ℝ}
    {rho1 rho2 : Fin n → ℝ} (hc : 0 < c) (hw : ∀ i, 0 < w i) (hr : ∀ i, 0 < r i)
    (hle : ∀ i, rho1 i ≤ rho2 i) (hlt : ∃ i, rho1 i < rho2 i) :
    lambDiamagneticShielding c w r rho1 < lambDiamagneticShielding c w r rho2 := by
  unfold lambDiamagneticShielding
  refine mul_lt_mul_of_pos_left ?_ hc
  refine Finset.sum_lt_sum ?_ ?_
  · intro i _
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hle i) (le_of_lt (hw i))) (le_of_lt (hr i))
  · obtain ⟨i, hi⟩ := hlt
    exact ⟨i, Finset.mem_univ i,
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hi (hw i)) (hr i)⟩

/-- The first-principles diamagnetic response. In the Lamb model the shielding is a
positive-weight sum of the electron density over radial shells, so a density that is
larger on every shell and strictly larger on at least one strictly raises the shielding
and therefore strictly lowers both the Larmor frequency and the ppm shift. The
hypothesis `hshield` keeps the denser sample in the shielded regime. -/
theorem lambDiamagneticShielding_strictResponse {n : ℕ} {c : ℝ} {w r : Fin n → ℝ}
    {rho1 rho2 : Fin n → ℝ} {gamma B0 sigmaRef : ℝ}
    (hc : 0 < c) (hw : ∀ i, 0 < w i) (hr : ∀ i, 0 < r i)
    (hle : ∀ i, rho1 i ≤ rho2 i) (hlt : ∃ i, rho1 i < rho2 i)
    (hshield : lambDiamagneticShielding c w r rho2 < 1)
    (hgamma : 0 < gamma) (hB0 : 0 < B0) (href : sigmaRef < 1) :
    lambDiamagneticShielding c w r rho1 < lambDiamagneticShielding c w r rho2 ∧
      densityLarmorFreq c w r rho2 gamma B0 < densityLarmorFreq c w r rho1 gamma B0 ∧
      shiftPPMOfShielding (lambDiamagneticShielding c w r rho2) sigmaRef <
        shiftPPMOfShielding (lambDiamagneticShielding c w r rho1) sigmaRef := by
  have hmono := lambDiamagneticShielding_strictMono hc hw hr hle hlt
  have h1 : lambDiamagneticShielding c w r rho1 < 1 := lt_trans hmono hshield
  have hmem1 : lambDiamagneticShielding c w r rho1 ∈ Set.Iic (1 : ℝ) :=
    Set.mem_Iic.mpr (le_of_lt h1)
  have hmem2 : lambDiamagneticShielding c w r rho2 ∈ Set.Iic (1 : ℝ) :=
    Set.mem_Iic.mpr (le_of_lt hshield)
  exact ⟨hmono, larmorFreq_strictAntiOn_shielding hgamma hB0 hmem1 hmem2 hmono,
    shiftPPM_strictAntiOn_shielding href hmem1 hmem2 hmono⟩

-- Non-vacuity of the diamagnetic response: a single shell whose density rises from zero
-- to one half satisfies every hypothesis, and the Larmor frequency and the ppm shift both
-- fall strictly. The constant `c`, the shell weight and the shell radius are all one and
-- the reference shielding is zero.
example :
    densityLarmorFreq (n := 1) 1 (fun _ => 1) (fun _ => 1) (fun _ => (1 / 2 : ℝ)) 1 1 <
      densityLarmorFreq (n := 1) 1 (fun _ => 1) (fun _ => 1) (fun _ => (0 : ℝ)) 1 1 ∧
      shiftPPMOfShielding (lambDiamagneticShielding (n := 1) 1 (fun _ => 1) (fun _ => 1)
        (fun _ => (1 / 2 : ℝ))) 0 <
      shiftPPMOfShielding (lambDiamagneticShielding (n := 1) 1 (fun _ => 1) (fun _ => 1)
        (fun _ => (0 : ℝ))) 0 :=
  (lambDiamagneticShielding_strictResponse (n := 1) (c := 1) (w := fun _ => 1)
    (r := fun _ => 1) (rho1 := fun _ => (0 : ℝ)) (rho2 := fun _ => (1 / 2 : ℝ))
    (gamma := 1) (B0 := 1) (sigmaRef := 0)
    one_pos (fun _ => one_pos) (fun _ => one_pos) (fun _ => by norm_num)
    ⟨0, by norm_num⟩ (by norm_num [lambDiamagneticShielding]) one_pos one_pos
    (by norm_num)).2

/-- Changing the reference standard both rescales the reported shift and moves its zero:
the shift against the new reference is the old shift multiplied by the ratio of the two
shielded residuals, plus an additive offset carrying the reference shielding gap over the
new shielded residual. -/
theorem shiftPPM_change_reference {sigma sigmaRef sigmaRef₂ : ℝ}
    (href : sigmaRef < 1) (href₂ : sigmaRef₂ < 1) :
    shiftPPMOfShielding sigma sigmaRef₂ =
      shiftPPMOfShielding sigma sigmaRef * (1 - sigmaRef) / (1 - sigmaRef₂) +
        (1e6 : ℝ) * (sigmaRef₂ - sigmaRef) / (1 - sigmaRef₂) := by
  unfold shiftPPMOfShielding
  field_simp
  ring

/-- The model is internally consistent: the Larmor frequency at the stated shielding is
positive, the frequency-based shift equals the shielding-based shift, and a nucleus
shielded less than the reference has a positive shift. -/
theorem modelAssumptions_bridge (M : ModelAssumptions) :
    0 < larmorFreq M.gamma M.sigma M.B0 ∧
      shiftPPM M.gamma M.sigma M.B0 M.sigmaRef =
        shiftPPMOfShielding M.sigma M.sigmaRef ∧
      (0 < shiftPPMOfShielding M.sigma M.sigmaRef ↔ M.sigma < M.sigmaRef) := by
  have hres : 0 < 1 - M.sigmaRef := by linarith [M.sigmaRef_lt_one]
  refine ⟨?_, shiftPPM_eq_shielding M.gamma_pos.ne' M.B0_pos.ne' hres.ne', ?_⟩
  · have hgamma : 0 < M.gamma / twoPi :=
      div_pos M.gamma_pos (by unfold twoPi; positivity)
    have hfield : 0 < localField M.sigma M.B0 :=
      mul_pos (by linarith [M.sigma_lt_one]) M.B0_pos
    exact mul_pos hgamma hfield
  · exact shiftPPM_pos_iff M.sigmaRef_lt_one

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨1, one_pos, 1, one_pos, 0, zero_lt_one, 0, zero_lt_one⟩⟩

end ChemPaperLib.SpectroscopyAndPhotochemistry.ChemicalShift
