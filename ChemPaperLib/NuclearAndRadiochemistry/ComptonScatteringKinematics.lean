import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Compton scattering from a free electron at rest

The incident photon travels along the x axis. Momenta are multiplied by the
speed of light, so photon momentum magnitudes in these coordinates equal
photon energies. The electron initially has zero momentum and rest energy R.
The angle is in radians. Binding and initial electron motion are excluded.
-/

namespace ChemPaperLib.NuclearAndRadiochemistry.ComptonScatteringKinematics

/-- E and R are incident photon and electron rest energies. The functions
give scattered photon energy, electron total energy and its two scaled
momentum components, respectively, as functions of the scattering angle. -/
structure ModelAssumptions (E R : ℝ) (s u px py : ℝ → ℝ) : Prop where
  incident_pos : 0 < E
  rest_pos : 0 < R
  energy : ∀ t, E + R = s t + u t
  momentum_x : ∀ t, E = s t * Real.cos t + px t
  momentum_y : ∀ t, 0 = s t * Real.sin t + py t
  mass_shell : ∀ t, u t ^ 2 = R ^ 2 + px t ^ 2 + py t ^ 2

variable {E R : ℝ} {s u px py : ℝ → ℝ}

private theorem shell_iff (E R q t : ℝ) :
    (E + R - q) ^ 2 = R ^ 2 + (E - q * Real.cos t) ^ 2 + (-(q * Real.sin t)) ^ 2 ↔
      q * (R + E * (1 - Real.cos t)) = E * R := by
  constructor <;> intro h
  · linear_combination -h / 2 - q^2 / 2 * (Real.sin_sq_add_cos_sq t)
  · linear_combination -2 * h - q^2 * (Real.sin_sq_add_cos_sq t)

theorem scattering_balance (m : ModelAssumptions E R s u px py) (t : ℝ) :
    s t * (R + E * (1 - Real.cos t)) = E * R := by
  apply (shell_iff E R (s t) t).mp
  have h := m.mass_shell t
  rw [show px t = E - s t * Real.cos t by linarith [m.momentum_x t],
      show py t = -(s t * Real.sin t) by linarith [m.momentum_y t],
      show u t = E + R - s t by linarith [m.energy t]] at h
  exact h

private theorem denom_pos (hE : 0 < E) (hR : 0 < R) (t : ℝ) :
    0 < 1 + E / R * (1 - Real.cos t) :=
  add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (div_pos hE hR).le (sub_nonneg.mpr (Real.cos_le_one t)))

theorem scattered_energy (m : ModelAssumptions E R s u px py) (t : ℝ) :
    s t = E / (1 + E / R * (1 - Real.cos t)) := by
  apply (eq_div_iff (denom_pos m.incident_pos m.rest_pos t).ne').2
  field_simp [m.rest_pos.ne']
  linear_combination scattering_balance m t

theorem scattered_energy_pos (m : ModelAssumptions E R s u px py) (t : ℝ) :
    0 < s t := by
  rw [scattered_energy m]
  exact div_pos m.incident_pos (denom_pos m.incident_pos m.rest_pos t)

theorem reciprocal_energy_shift (m : ModelAssumptions E R s u px py) (t : ℝ) :
    1 / s t - 1 / E = (1 - Real.cos t) / R := by
  field_simp [m.incident_pos.ne', m.rest_pos.ne', (scattered_energy_pos m t).ne']
  linear_combination -(scattering_balance m t)

/-- With k = h*c, the photon wavelength is k divided by its energy,
and the electron Compton wavelength is k divided by its rest energy. -/
theorem wavelength_shift (m : ModelAssumptions E R s u px py) (k t : ℝ) :
    k / s t - k / E = k / R * (1 - Real.cos t) := by
  linear_combination k * reciprocal_energy_shift m t

theorem forward_energy (m : ModelAssumptions E R s u px py) : s 0 = E := by
  simp [scattered_energy m]

theorem backward_energy (m : ModelAssumptions E R s u px py) :
    s Real.pi = E / (1 + 2 * (E / R)) := by
  rw [scattered_energy m, Real.cos_pi]
  ring_nf

theorem scattered_energy_strictAntiOn (m : ModelAssumptions E R s u px py) :
    StrictAntiOn s (Set.Icc 0 Real.pi) := by
  intro a ha b hb hab
  rw [scattered_energy m a, scattered_energy m b]
  apply div_lt_div_of_pos_left m.incident_pos (denom_pos m.incident_pos m.rest_pos a)
  exact add_lt_add_right (mul_lt_mul_of_pos_left
    (sub_lt_sub_left (Real.strictAntiOn_cos ha hb hab) 1) (div_pos m.incident_pos m.rest_pos)) _

-- Extending the angle periodically to the real line loses monotonicity.
private theorem not_antitone_on_real_line (m : ModelAssumptions E R s u px py) :
    ¬ Antitone s := by
  intro h
  have hreturn : s (2 * Real.pi) = E := by simp [scattered_energy m]
  have hdrop := scattered_energy_strictAntiOn m (a := 0) (b := Real.pi)
    ⟨le_rfl, Real.pi_pos.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ Real.pi_pos
  have hle := h (show Real.pi ≤ 2 * Real.pi by linarith [Real.pi_pos])
  rw [forward_energy m] at hdrop
  rw [hreturn] at hle
  exact (not_lt_of_ge hle) hdrop

theorem backward_minimum (m : ModelAssumptions E R s u px py) {t : ℝ}
    (ht : t ∈ Set.Icc 0 Real.pi) : s Real.pi ≤ s t :=
  (scattered_energy_strictAntiOn m).antitoneOn ht ⟨Real.pi_pos.le, le_rfl⟩ ht.2

theorem recoil_energy_transfer (m : ModelAssumptions E R s u px py) (t : ℝ) :
    u t - R = E - s t := by linarith [m.energy t]

theorem recoil_strictMonoOn (m : ModelAssumptions E R s u px py) :
    StrictMonoOn (fun t => u t - R) (Set.Icc 0 Real.pi) := by
  intro a ha b hb hab
  simpa only [recoil_energy_transfer m] using
    sub_lt_sub_left (scattered_energy_strictAntiOn m ha hb hab) E

theorem backward_maximum (m : ModelAssumptions E R s u px py) {t : ℝ}
    (ht : t ∈ Set.Icc 0 Real.pi) : u t - R ≤ u Real.pi - R :=
  (recoil_strictMonoOn m).monotoneOn ht ⟨Real.pi_pos.le, le_rfl⟩ ht.2

theorem recoil_edge (m : ModelAssumptions E R s u px py) :
    u Real.pi - R = 2 * E ^ 2 / (R + 2 * E) := by
  rw [recoil_energy_transfer m, backward_energy m]
  have hd : 0 < R + 2 * E := by linarith [m.rest_pos, m.incident_pos]
  field_simp [m.rest_pos.ne', hd.ne']
  ring_nf at hd ⊢
  grind

theorem recoil_nonneg (m : ModelAssumptions E R s u px py) {t : ℝ}
    (ht : t ∈ Set.Icc 0 Real.pi) : 0 ≤ u t - R := by
  have h := (recoil_strictMonoOn m).monotoneOn (a := 0) ⟨le_rfl, Real.pi_pos.le⟩ ht ht.1
  simpa only [recoil_energy_transfer m 0, forward_energy m, sub_self] using h

theorem model_exists (hE : 0 < E) (hR : 0 < R) :
    ∃ s u px py, ModelAssumptions E R s u px py := by
  let q := fun t => E * R / (R + E * (1 - Real.cos t))
  refine ⟨q, fun t => E + R - q t, fun t => E - q t * Real.cos t,
    fun t => -(q t * Real.sin t), hE, hR, fun t => by ring,
    fun t => by ring, fun t => by ring, fun t => ?_⟩
  apply (shell_iff E R (q t) t).2
  exact div_mul_cancel₀ _ (add_pos_of_pos_of_nonneg hR
    (mul_nonneg hE.le (sub_nonneg.mpr (Real.cos_le_one t)))).ne'

theorem modelAssumptions_bridge (m : ModelAssumptions E R s u px py) (k : ℝ) :
    (∀ t, k / s t - k / E = k / R * (1 - Real.cos t)) ∧
    StrictAntiOn s (Set.Icc 0 Real.pi) ∧ s Real.pi = E / (1 + 2 * (E / R)) ∧
    (∀ t, u t - R = E - s t) ∧ StrictMonoOn (fun t => u t - R) (Set.Icc 0 Real.pi) :=
  ⟨wavelength_shift m k, scattered_energy_strictAntiOn m, backward_energy m,
    recoil_energy_transfer m, recoil_strictMonoOn m⟩

end ChemPaperLib.NuclearAndRadiochemistry.ComptonScatteringKinematics

namespace ChemPaperLib.NuclearAndRadiochemistry.ComptonScatteringKinematics

theorem modelAssumptions_nonempty :
    ∃ s u px py, Nonempty (ModelAssumptions 1 1 s u px py) := by
  obtain ⟨s, u, px, py, h⟩ := model_exists (E := 1) (R := 1) one_pos one_pos
  exact ⟨s, u, px, py, ⟨h⟩⟩

end ChemPaperLib.NuclearAndRadiochemistry.ComptonScatteringKinematics
