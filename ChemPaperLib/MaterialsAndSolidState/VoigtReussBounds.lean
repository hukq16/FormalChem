import ChemPaperLib.Thermodynamics.LegendreStability
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Voigt and Reuss bounds

Scalar, linearly elastic phases are sampled with their conditional volume
probabilities. A field may vary within each phase. At unit macroscopic strain,
the effective stiffness is the infimum of twice the stored energy over the
kinematically compatible fields. Geometry enters only through that class; a
uniform strain is a compatible trial for every cell considered here.
-/

namespace ChemPaperLib.MaterialsAndSolidState.VoigtReussBounds

open MeasureTheory Set
noncomputable section

structure Phases where
  fraction : ℝ
  first : ℝ
  second : ℝ

/-- Volume fractions and stability of the two scalar Hooke laws. -/
structure ModelAssumptions (p : Phases) : Prop where
  fraction_nonneg : 0 ≤ p.fraction
  fraction_le_one : p.fraction ≤ 1
  first_pos : 0 < p.first
  second_pos : 0 < p.second

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

abbrev Field (X Y : Type*) := (X → ℝ) × (Y → ℝ)

def phaseConstants (u v : ℝ) : Field X Y := (fun _ => u, fun _ => v)

def volumeMean (p : Phases) (e : Field X Y) : ℝ :=
  p.fraction * (∫ x, e.1 x ∂μ) + (1 - p.fraction) * (∫ y, e.2 y ∂ν)

def stress (p : Phases) (e : Field X Y) : Field X Y :=
  (fun x => p.first * e.1 x, fun y => p.second * e.2 y)

def strainAtStress (p : Phases) (s : ℝ) : Field X Y :=
  phaseConstants (s / p.first) (s / p.second)

/-- Moduli read from the mean response to unit strain and unit stress. -/
def voigt (p : Phases) : ℝ := volumeMean μ ν p (stress p (phaseConstants 1 1))

def reuss (p : Phases) : ℝ := (volumeMean μ ν p (strainAtStress p 1))⁻¹

/-- Twice the local Hookean energy, averaged over the specimen. -/
def energy (p : Phases) (e : Field X Y) : ℝ :=
  volumeMean μ ν p (fun x => p.first * e.1 x ^ 2, fun y => p.second * e.2 y ^ 2)

structure UnitLoad (p : Phases) (e : Field X Y) : Prop where
  first_integrable : Integrable e.1 μ
  second_integrable : Integrable e.2 ν
  first_square : Integrable (fun x => e.1 x ^ 2) μ
  second_square : Integrable (fun y => e.2 y ^ 2) ν
  mean_one : volumeMean μ ν p e = 1

/-- The class A expresses the geometric compatibility conditions at unit load. -/
def effective (p : Phases) (A : Set (Field X Y)) : ℝ :=
  sInf (energy μ ν p '' {e | e ∈ A ∧ UnitLoad μ ν p e})

private theorem mean_constants (p : Phases) (u v : ℝ) :
    volumeMean μ ν p (phaseConstants u v) = p.fraction * u + (1 - p.fraction) * v := by
  simp [volumeMean, phaseConstants]

theorem uniform_strain_response (p : Phases) (t : ℝ) :
    volumeMean μ ν p (stress p (phaseConstants t t)) =
      (p.fraction * p.first + (1 - p.fraction) * p.second) * t := by
  simp [volumeMean, stress, phaseConstants]
  ring

private theorem mean_at_stress (p : Phases) (s : ℝ) :
    volumeMean μ ν p (strainAtStress p s) =
      (p.fraction / p.first + (1 - p.fraction) / p.second) * s := by
  rw [strainAtStress, mean_constants]
  ring

/-- Inverting both phase laws gives the prescribed stress at every point. -/
theorem uniform_stress_response {p : Phases} (h : ModelAssumptions p) (s : ℝ) :
    stress p (strainAtStress p s) = (phaseConstants s s : Field X Y) ∧
    volumeMean μ ν p (strainAtStress p s) =
      (p.fraction / p.first + (1 - p.fraction) / p.second) * s := by
  refine ⟨?_, mean_at_stress μ ν p s⟩
  apply Prod.ext <;> funext x
  · change p.first * (s / p.first) = s
    field_simp [h.first_pos.ne']
  · change p.second * (s / p.second) = s
    field_simp [h.second_pos.ne']

theorem voigt_eq_arithmetic (p : Phases) :
    voigt μ ν p = p.fraction * p.first + (1 - p.fraction) * p.second := by
  simpa [voigt] using uniform_strain_response μ ν p 1

theorem reuss_eq_harmonic (p : Phases) :
    reuss μ ν p = 1 / (p.fraction / p.first + (1 - p.fraction) / p.second) := by
  simp [reuss, mean_at_stress, one_div]

private theorem denominator_pos {p : Phases} (h : ModelAssumptions p) :
    0 < p.fraction * p.second + (1 - p.fraction) * p.first := by
  rcases eq_or_lt_of_le h.fraction_nonneg with hf | hf
  · simp [← hf, h.first_pos]
  · exact add_pos_of_pos_of_nonneg (mul_pos hf h.second_pos)
      (mul_nonneg (sub_nonneg.mpr h.fraction_le_one) h.first_pos.le)

private theorem compliance_pos {p : Phases} (h : ModelAssumptions p) :
    0 < p.fraction / p.first + (1 - p.fraction) / p.second := by
  have he : p.fraction / p.first + (1 - p.fraction) / p.second =
      (p.fraction * p.second + (1 - p.fraction) * p.first) / (p.first * p.second) := by
    field_simp [h.first_pos.ne', h.second_pos.ne']
  rw [he]
  exact div_pos (denominator_pos h) (mul_pos h.first_pos h.second_pos)

private theorem normalized_reuss {p : Phases} (h : ModelAssumptions p) :
    (p.fraction / p.first + (1 - p.fraction) / p.second) * reuss μ ν p = 1 := by
  rw [reuss_eq_harmonic]
  field_simp [(compliance_pos h).ne']

private theorem load_constants {p : Phases} {u v : ℝ}
    (hm : volumeMean μ ν p (phaseConstants u v) = 1) :
    UnitLoad μ ν p (phaseConstants u v) :=
  ⟨integrable_const _, integrable_const _, integrable_const _, integrable_const _, hm⟩

private theorem load_uniform (p : Phases) : UnitLoad μ ν p (phaseConstants 1 1) := by
  apply load_constants
  rw [mean_constants]
  ring

private theorem load_reuss {p : Phases} (h : ModelAssumptions p) :
    UnitLoad μ ν p (strainAtStress p (reuss μ ν p)) := by
  apply load_constants
  exact (mean_at_stress μ ν p _).trans (normalized_reuss μ ν h)

private theorem energy_constants (p : Phases) (u v : ℝ) :
    energy μ ν p (phaseConstants u v) =
      p.fraction * (p.first * u ^ 2) + (1 - p.fraction) * (p.second * v ^ 2) := by
  simp [energy, volumeMean, phaseConstants]

private theorem energy_uniform (p : Phases) : energy μ ν p (phaseConstants 1 1) = voigt μ ν p := by
  simp [energy_constants, voigt_eq_arithmetic]

private theorem energy_reuss {p : Phases} (h : ModelAssumptions p) :
    energy μ ν p (strainAtStress p (reuss μ ν p)) = reuss μ ν p := by
  rw [strainAtStress, energy_constants]
  let r := reuss μ ν p
  calc
    _ = ((p.fraction / p.first + (1 - p.fraction) / p.second) * r) * r := by
      dsimp [r]
      field_simp [h.first_pos.ne', h.second_pos.ne']
    _ = _ := by rw [show (p.fraction / p.first + (1 - p.fraction) / p.second) * r = 1 from
                          normalized_reuss μ ν h, one_mul]

private theorem centered_integral {g : X → ℝ} (hg : Integrable g μ)
    (hg₂ : Integrable (fun x => g x ^ 2) μ) (u : ℝ) :
    (∫ x, (g x - u) ^ 2 ∂μ) =
      (∫ x, g x ^ 2 ∂μ) - 2 * u * (∫ x, g x ∂μ) + u ^ 2 := by
  have he (x : X) : (g x - u) ^ 2 = (g x ^ 2 - (2 * u) * g x) + u ^ 2 := by ring
  simp_rw [he]
  have hi : Integrable (fun x => g x ^ 2 - (2 * u) * g x) μ := hg₂.sub (hg.const_mul _)
  rw [integral_add hi (integrable_const (u ^ 2)),
    integral_sub hg₂ (hg.const_mul (2 * u)), integral_const_mul]
  simp

/-- Exact integrated square completion about arbitrary constant phase strains. -/
theorem energy_excess (p : Phases) {e : Field X Y} (he : UnitLoad μ ν p e) (u v : ℝ) :
    energy μ ν p e - energy μ ν p (phaseConstants u v) =
      2 * (p.fraction * (p.first * u) * ((∫ x, e.1 x ∂μ) - u) +
        (1 - p.fraction) * (p.second * v) * ((∫ y, e.2 y ∂ν) - v)) +
      p.fraction * p.first * (∫ x, (e.1 x - u) ^ 2 ∂μ) +
      (1 - p.fraction) * p.second * (∫ y, (e.2 y - v) ^ 2 ∂ν) := by
  rw [energy_constants, centered_integral μ he.first_integrable he.first_square,
    centered_integral ν he.second_integrable he.second_square]
  simp only [energy, volumeMean, integral_const_mul]
  ring

private theorem tangent_bound {p : Phases} (h : ModelAssumptions p) {e : Field X Y}
    (he : UnitLoad μ ν p e) (u v : ℝ)
    (work : p.fraction * (p.first * u) * ((∫ x, e.1 x ∂μ) - u) +
      (1 - p.fraction) * (p.second * v) * ((∫ y, e.2 y ∂ν) - v) = 0) :
    energy μ ν p (phaseConstants u v) ≤ energy μ ν p e := by
  have hx := energy_excess μ ν p he u v
  rw [work, mul_zero, zero_add] at hx
  apply sub_nonneg.mp
  rw [hx]
  exact add_nonneg
    (mul_nonneg (mul_nonneg h.fraction_nonneg h.first_pos.le) (integral_nonneg fun _ => sq_nonneg _))
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr h.fraction_le_one) h.second_pos.le)
      (integral_nonneg fun _ => sq_nonneg _))

private theorem reuss_le_energy {p : Phases} (h : ModelAssumptions p) {e : Field X Y}
    (he : UnitLoad μ ν p e) : reuss μ ν p ≤ energy μ ν p e := by
  let r := reuss μ ν p
  calc
    _ = energy μ ν p (strainAtStress p r) := (energy_reuss μ ν h).symm
    _ ≤ _ := by
      apply tangent_bound μ ν h he
      rw [show p.first * (r / p.first) = r by field_simp [h.first_pos.ne'],
        show p.second * (r / p.second) = r by field_simp [h.second_pos.ne']]
      have hm := he.mean_one
      unfold volumeMean at hm
      have hn : (p.fraction / p.first + (1 - p.fraction) / p.second) * r = 1 :=
        normalized_reuss μ ν h
      linear_combination r * hm - r * hn

variable {A : Set (Field X Y)}

private theorem energy_lower {p : Phases} (h : ModelAssumptions p) :
    BddBelow (energy μ ν p '' {e | e ∈ A ∧ UnitLoad μ ν p e}) := by
  refine ⟨reuss μ ν p, ?_⟩
  rintro _ ⟨e, ⟨_, he⟩, rfl⟩
  exact reuss_le_energy μ ν h he

theorem reuss_le_effective {p : Phases} (h : ModelAssumptions p) (ha : phaseConstants 1 1 ∈ A) :
    reuss μ ν p ≤ effective μ ν p A := by
  unfold effective
  apply le_csInf (s := energy μ ν p '' {e | e ∈ A ∧ UnitLoad μ ν p e})
    ⟨_, ⟨_, ⟨ha, load_uniform μ ν p⟩, rfl⟩⟩
  rintro _ ⟨e, ⟨_, he⟩, rfl⟩
  exact reuss_le_energy μ ν h he

theorem effective_le_voigt {p : Phases} (h : ModelAssumptions p) (ha : phaseConstants 1 1 ∈ A) :
    effective μ ν p A ≤ voigt μ ν p := by
  rw [← energy_uniform]
  exact csInf_le (energy_lower μ ν h) ⟨_, ⟨ha, load_uniform μ ν p⟩, rfl⟩

/-- A compatible uniform strain is an equilibrium if its stress does no work
on any admissible strain increment. Its trial energy is then exact. -/
theorem effective_eq_voigt_of_uniform_strain {p : Phases} (h : ModelAssumptions p)
    (ha : phaseConstants 1 1 ∈ A)
    (equilibrium : ∀ e ∈ A, UnitLoad μ ν p e →
      p.fraction * p.first * ((∫ x, e.1 x ∂μ) - 1) +
      (1 - p.fraction) * p.second * ((∫ y, e.2 y ∂ν) - 1) = 0) :
    effective μ ν p A = voigt μ ν p := by
  apply le_antisymm (effective_le_voigt μ ν h ha)
  unfold effective
  apply le_csInf (s := energy μ ν p '' {e | e ∈ A ∧ UnitLoad μ ν p e})
    ⟨_, ⟨_, ⟨ha, load_uniform μ ν p⟩, rfl⟩⟩
  rintro _ ⟨e, ⟨hm, he⟩, rfl⟩
  rw [← energy_uniform]
  exact tangent_bound μ ν h he 1 1 (by simpa using equilibrium e hm he)

/-- If the common-stress strain field is compatible, it attains the lower bound. -/
theorem effective_eq_reuss_of_uniform_stress {p : Phases} (h : ModelAssumptions p)
    (ha : phaseConstants 1 1 ∈ A) (hs : strainAtStress p (reuss μ ν p) ∈ A) :
    effective μ ν p A = reuss μ ν p := by
  apply le_antisymm _ (reuss_le_effective μ ν h ha)
  rw [← energy_reuss μ ν h]
  exact csInf_le (energy_lower μ ν h) ⟨_, ⟨hs, load_reuss μ ν h⟩, rfl⟩

theorem voigt_reuss_gap {p : Phases} (h : ModelAssumptions p) :
    voigt μ ν p - reuss μ ν p =
      p.fraction * (1 - p.fraction) * (p.first - p.second) ^ 2 /
      (p.fraction * p.second + (1 - p.fraction) * p.first) := by
  rw [voigt_eq_arithmetic, reuss_eq_harmonic]
  rw [div_add_div _ _ h.first_pos.ne' h.second_pos.ne', one_div_div]
  apply (eq_div_iff (denominator_pos h).ne').2
  rw [sub_mul, mul_comm p.first (1 - p.fraction), div_mul_cancel₀ _ (denominator_pos h).ne']
  ring

theorem bounds_coincide_iff {p : Phases} (h : ModelAssumptions p) :
    voigt μ ν p = reuss μ ν p ↔ p.fraction = 0 ∨ p.fraction = 1 ∨ p.first = p.second := by
  rw [← sub_eq_zero, voigt_reuss_gap μ ν h]
  simp [div_eq_zero_iff, (denominator_pos h).ne', mul_eq_zero, sub_eq_zero, or_assoc]
  tauto

theorem bounds_coincide_iff_same_stiffness {p : Phases} (h : ModelAssumptions p)
    (hf : 0 < p.fraction) (hg : p.fraction < 1) :
    voigt μ ν p = reuss μ ν p ↔ p.first = p.second := by
  simp [bounds_coincide_iff μ ν h, hf.ne', hg.ne]

theorem identical_phases_effective {p : Phases} (h : ModelAssumptions p)
    (ha : phaseConstants 1 1 ∈ A) (hk : p.first = p.second) :
    effective μ ν p A = p.first := by
  have hv : voigt μ ν p = p.first := by rw [voigt_eq_arithmetic, hk]; ring
  have hr := (bounds_coincide_iff μ ν h).2 (Or.inr (Or.inr hk))
  exact le_antisymm ((effective_le_voigt μ ν h ha).trans_eq hv)
    ((hr.symm.trans hv) ▸ reuss_le_effective μ ν h ha)

theorem pure_phase_effective {p : Phases} (h : ModelAssumptions p) (ha : phaseConstants 1 1 ∈ A) :
    (p.fraction = 0 → effective μ ν p A = p.second) ∧
    (p.fraction = 1 → effective μ ν p A = p.first) := by
  have collapse (hc : p.fraction = 0 ∨ p.fraction = 1 ∨ p.first = p.second) :
      effective μ ν p A = voigt μ ν p := by
    exact le_antisymm (effective_le_voigt μ ν h ha)
      ((bounds_coincide_iff μ ν h).2 hc ▸ reuss_le_effective μ ν h ha)
  constructor
  · intro hf
    simp [collapse (Or.inl hf), voigt_eq_arithmetic, hf]
  · intro hf
    simp [collapse (Or.inr (Or.inl hf)), voigt_eq_arithmetic, hf]

/-- Both parallel bars connect the same end plates, so each has unit mean
strain. In series only the overall elongation is fixed. The minimizing
fields attain opposite bounds with the same unequal phase stiffnesses. -/
theorem distinct_phases_can_attain_either :
    let p : Phases := ⟨1 / 2, 1, 4⟩
    ModelAssumptions p ∧ reuss μ ν p < voigt μ ν p ∧
      effective μ ν p {e | (∫ x, e.1 x ∂μ) = 1 ∧ (∫ y, e.2 y ∂ν) = 1} = voigt μ ν p ∧
      effective μ ν p univ = reuss μ ν p := by
  dsimp only
  let p : Phases := ⟨1 / 2, 1, 4⟩
  have h : ModelAssumptions p := by constructor <;> norm_num [p]
  refine ⟨h, ?_, effective_eq_voigt_of_uniform_strain μ ν h (A := {e |
    (∫ x, e.1 x ∂μ) = 1 ∧ (∫ y, e.2 y ∂ν) = 1}) ?_ ?_,
    effective_eq_reuss_of_uniform_stress μ ν h (mem_univ _) (mem_univ _)⟩
  · norm_num [reuss_eq_harmonic, voigt_eq_arithmetic, p]
  · exact ⟨by simp [phaseConstants], by simp [phaseConstants]⟩
  · rintro e ⟨he₁, he₂⟩ _
    simp [he₁, he₂]

theorem modelAssumptions_bridge {p : Phases} (h : ModelAssumptions p)
    (ha : phaseConstants 1 1 ∈ A) :
    0 < reuss μ ν p ∧ reuss μ ν p ≤ effective μ ν p A ∧ effective μ ν p A ≤ voigt μ ν p :=
  ⟨by rw [reuss_eq_harmonic]; exact one_div_pos.mpr (compliance_pos h),
    reuss_le_effective μ ν h ha, effective_le_voigt μ ν h ha⟩

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions ⟨1 / 2, 1, 4⟩) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num

end ChemPaperLib.MaterialsAndSolidState.VoigtReussBounds
