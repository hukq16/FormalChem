import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Radiocarbon dating: activity inversion and calibration ambiguity

A closed single reservoir with constant initial specific activity decays exponentially, so
the age follows from the measured activity as the mean life times the logarithm of the
activity ratio, and the half-life is the age at half the initial activity.

Real calibration curves are piecewise monotone. The curve used here is the identity below
`t₁`, a genuine constant plateau `c(t) = t₁` of positive length on `[t₁, t₂]`, and the
shifted identity above `t₂`. A plateau makes the calibration non-injective, so a single
measurement need not determine one calendar age; outside the plateau the two monotone
segments are invertible. Because the age is a logarithm, the derivative of the age with
respect to activity is `-1/(λ A)`, and a constant relative activity uncertainty produces a
constant absolute age uncertainty to first order, with the exact difference
`log((A + dA)/A)/λ` as the nonlinear correction. Reservoir variation, contamination and
three-parameter reservoir models are excluded.
-/

namespace ChemPaperLib.NuclearAndRadiochemistry.RadiocarbonDating

noncomputable section

/-- Decay data of one closed radiocarbon reservoir. -/
structure ModelAssumptions where
  lam : ℝ
  lam_pos : 0 < lam
  A0 : ℝ
  A0_pos : 0 < A0
  A : ℝ
  A_pos : 0 < A

/-- Specific activity remaining after time `t`. -/
noncomputable def activity (A0 lam t : ℝ) : ℝ := A0 * Real.exp (-(lam * t))

/-- Mean life of the radionuclide. -/
noncomputable def meanLife (lam : ℝ) : ℝ := 1 / lam

/-- Age inferred from an initial and a measured specific activity. -/
noncomputable def age (lam A0 A : ℝ) : ℝ := Real.log (A0 / A) / lam

/-- Piecewise calibration with a genuine plateau of positive length on `[t₁, t₂]`. -/
noncomputable def calibration (t₁ t₂ x : ℝ) : ℝ :=
  if x < t₁ then x else if x ≤ t₂ then t₁ else x - t₂ + t₁

/-- First-order absolute age uncertainty for an activity uncertainty `dA`. -/
noncomputable def ageUncertainty (lam A dA : ℝ) : ℝ := dA / (lam * A)

theorem activity_pos {A0 lam t : ℝ} (hA0 : 0 < A0) : 0 < activity A0 lam t := by
  unfold activity
  positivity

theorem activity_zero (A0 lam : ℝ) : activity A0 lam 0 = A0 := by
  simp [activity]

theorem activity_strictAntiOn {A0 lam : ℝ} (hA0 : 0 < A0) (hlam : 0 < lam) :
    StrictAntiOn (fun t => activity A0 lam t) (Set.Ici 0) := by
  intro s _ t _ hst
  unfold activity
  refine mul_lt_mul_of_pos_left ?_ hA0
  refine Real.exp_lt_exp.mpr ?_
  nlinarith

theorem age_activity {lam A0 t : ℝ} (hA0 : 0 < A0) (hlam : 0 < lam) :
    age lam A0 (activity A0 lam t) = t := by
  have hexp : Real.exp (lam * t) * Real.exp (-(lam * t)) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    simp
  have hratio : A0 / activity A0 lam t = Real.exp (lam * t) := by
    unfold activity
    rw [div_eq_iff (by positivity)]
    calc A0 = A0 * 1 := by ring
      _ = A0 * (Real.exp (lam * t) * Real.exp (-(lam * t))) := by rw [hexp]
      _ = Real.exp (lam * t) * (A0 * Real.exp (-(lam * t))) := by ring
  unfold age
  rw [hratio, Real.log_exp]
  field_simp

theorem age_eq_meanLife_mul_log {lam A0 A : ℝ} (hlam : lam ≠ 0) :
    age lam A0 A = meanLife lam * Real.log (A0 / A) := by
  unfold age meanLife
  field_simp

theorem age_half_life {lam A0 : ℝ} (hA0 : 0 < A0) :
    age lam A0 (A0 / 2) = Real.log 2 / lam := by
  have h : A0 / (A0 / 2) = 2 := by
    field_simp
  unfold age
  rw [h]

theorem age_zero {lam A0 : ℝ} (hA0 : 0 < A0) : age lam A0 A0 = 0 := by
  unfold age
  rw [div_self hA0.ne', Real.log_one]
  simp

theorem age_pos {lam A0 A : ℝ} (hA : 0 < A) (hlam : 0 < lam) (hlt : A < A0) :
    0 < age lam A0 A := by
  unfold age
  have h : 1 < A0 / A := by
    rw [lt_div_iff₀ hA]
    simpa using hlt
  exact div_pos (Real.log_pos h) hlam

theorem age_strictAntiOn {lam A0 : ℝ} (hA0 : 0 < A0) (hlam : 0 < lam) :
    StrictAntiOn (fun A => age lam A0 A) (Set.Ioi 0) := by
  intro A hA B hB hAB
  unfold age
  have h1 : 0 < A0 / B := div_pos hA0 hB
  have h2 : A0 / B < A0 / A := by
    rw [div_lt_div_iff₀ hB hA]
    nlinarith
  exact div_lt_div_of_pos_right (Real.log_lt_log h1 h2) hlam

/-- Every point of the calibration plateau has the same calibration value. -/
theorem calibration_plateau {t₁ t₂ x : ℝ} (hx1 : t₁ ≤ x) (hx2 : x ≤ t₂) :
    calibration t₁ t₂ x = t₁ := by
  unfold calibration
  rw [ite_eq_right (not_lt.mpr hx1), ite_eq_left hx2]

/-- Below the plateau the calibration is the identity. -/
theorem calibration_left_strictMonoOn (t₁ t₂ : ℝ) :
    StrictMonoOn (calibration t₁ t₂) (Set.Iio t₁) := by
  intro x hx y hy hxy
  have hx' : x < t₁ := hx
  have hy' : y < t₁ := hy
  unfold calibration
  rw [ite_eq_left hx', ite_eq_left hy']
  exact hxy

/-- Above the plateau the calibration is a strictly increasing shift. -/
theorem calibration_right_strictMonoOn {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    StrictMonoOn (calibration t₁ t₂) (Set.Ici t₂) := by
  intro x hx y _ hxy
  have hx2 : t₂ ≤ x := hx
  unfold calibration
  rcases lt_or_eq_of_le hx2 with hlt | heq
  · have hx1 : ¬ x < t₁ := by linarith
    have hx3 : ¬ x ≤ t₂ := by linarith
    have hy1 : ¬ y < t₁ := by linarith
    have hy3 : ¬ y ≤ t₂ := by linarith
    rw [ite_eq_right hx1, ite_eq_right hx3, ite_eq_right hy1, ite_eq_right hy3]
    linarith
  · subst heq
    have hy1 : ¬ y < t₁ := by linarith
    have hy3 : ¬ y ≤ t₂ := by linarith
    rw [ite_eq_right (by linarith : ¬ t₂ < t₁), ite_eq_left (le_refl t₂),
      ite_eq_right hy1, ite_eq_right hy3]
    linarith

/-- A plateau of positive length makes the calibration non-injective. -/
theorem calibration_not_injective {t₁ t₂ : ℝ} (h : t₁ < t₂) :
    ¬ Function.Injective (calibration t₁ t₂) := by
  intro hinj
  have h1 : calibration t₁ t₂ t₁ = t₁ := calibration_plateau le_rfl h.le
  have h2 : calibration t₁ t₂ t₂ = t₁ := calibration_plateau h.le le_rfl
  have heq : calibration t₁ t₂ t₁ = calibration t₁ t₂ t₂ := by rw [h1, h2]
  have := hinj heq
  linarith

/-- Derivative of the age with respect to the measured activity. -/
theorem age_hasDerivAt {lam A0 A : ℝ} (hA0 : 0 < A0) (hlam : 0 < lam) (hA : 0 < A) :
    HasDerivAt (age lam A0) (-(1 / (lam * A))) A := by
  have hinv : HasDerivAt (fun x : ℝ => A0 / x) (-(A0 / A ^ 2)) A := by
    have h1 : HasDerivAt (fun x : ℝ => x⁻¹) (-(A ^ 2)⁻¹) A := by
      simpa using (hasDerivAt_inv hA.ne')
    have := h1.const_mul A0
    convert this using 1
    field_simp
    ring
  have hlog : HasDerivAt (fun x : ℝ => Real.log (A0 / x)) (-(1 / A)) A := by
    have h := hinv.log (by positivity : A0 / A ≠ 0)
    convert h using 1
    field_simp
  have hdiv := hlog.div_const lam
  convert hdiv using 1
  · funext x
    rfl
  · field_simp

/-- Linear uncertainty propagation and its exact nonlinear correction: the first-order age
uncertainty is `dA / (λ A)`, while the exact change of age is `log((A + dA)/A) / λ`. -/
theorem age_linear_uncertainty {lam A0 A dA : ℝ} (hA0 : 0 < A0) (hlam : 0 < lam) (hA : 0 < A)
    (hdA : 0 < dA) :
    |deriv (age lam A0) A| * dA = dA / (lam * A) ∧
      |age lam A0 (A + dA) - age lam A0 A| =
        Real.log ((A + dA) / A) / lam := by
  have hderiv : deriv (age lam A0) A = -(1 / (lam * A)) :=
    (age_hasDerivAt hA0 hlam hA).deriv
  have hpos : 0 < 1 / (lam * A) := by positivity
  constructor
  · rw [hderiv, abs_neg, abs_of_pos hpos]
    ring
  · have hA' : 0 < A + dA := by linarith
    have hlt : age lam A0 (A + dA) < age lam A0 A := by
      have hratio : A0 / (A + dA) < A0 / A := by
        rw [div_lt_div_iff₀ hA' hA]
        nlinarith [hA0, hdA]
      unfold age
      exact div_lt_div_of_pos_right (Real.log_lt_log (div_pos hA0 hA') hratio) hlam
    have hnonneg : 0 ≤ age lam A0 A - age lam A0 (A + dA) := by linarith
    rw [show age lam A0 (A + dA) - age lam A0 A =
        -(age lam A0 A - age lam A0 (A + dA)) by ring, abs_neg, abs_of_nonneg hnonneg]
    unfold age
    rw [show Real.log (A0 / A) / lam - Real.log (A0 / (A + dA)) / lam =
        (Real.log (A0 / A) - Real.log (A0 / (A + dA))) / lam by ring]
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    0 < activity M.A0 M.lam 0 ∧
      age M.lam M.A0 (activity M.A0 M.lam 0) = 0 ∧
      HasDerivAt (age M.lam M.A0) (-(1 / (M.lam * M.A))) M.A ∧
      |deriv (age M.lam M.A0) M.A| * 1 = 1 / (M.lam * M.A) := by
  refine ⟨activity_pos M.A0_pos, ?_, age_hasDerivAt M.A0_pos M.lam_pos M.A_pos, ?_⟩
  · rw [activity_zero, age_zero M.A0_pos]
  · have h := age_linear_uncertainty M.A0_pos M.lam_pos M.A_pos (by norm_num : (0:ℝ) < 1)
    exact h.1

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one⟩⟩

end ChemPaperLib.NuclearAndRadiochemistry.RadiocarbonDating
