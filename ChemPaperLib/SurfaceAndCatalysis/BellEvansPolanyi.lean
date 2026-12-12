import ChemPaperLib.SurfaceAndCatalysis.ArrheniusLaw
import ChemPaperLib.SurfaceAndCatalysis.AdsorptionVanHoff

/-!
# Bell-Evans-Polanyi linear free-energy relation

## ModelAssumptions

Across the reaction family the forward barrier is affine in reaction enthalpy
with fixed slope α and intercept β. Both directions share a transition state.
Temperature, reaction entropy and positive Arrhenius prefactors are fixed.
Their prefactor ratio is exp(ΔS/R), with R and T positive. The barrier interval
requires 0 < α < 1; thermodynamic consistency holds for any real α and β.

Reference: M. G. Evans and M. Polanyi, *Inertia and driving force of chemical
reactions*, Trans. Faraday Soc. 34 (1938), 11–24.
-/

namespace ChemPaperLib.SurfaceAndCatalysis.BellEvansPolanyi

noncomputable section

open ChemPaperLib.Kinetics.ArrheniusLaw (arrhenius arrhenius_pos log_arrhenius)
open AdsorptionVanHoff (equilibriumConstant equilibriumConstant_eq_exp)

def forwardBarrier (α β H : ℝ) : ℝ := α * H + β

def reverseBarrier (α β H : ℝ) : ℝ := forwardBarrier α β H - H

theorem reverseBarrier_eq (α β H : ℝ) :
    reverseBarrier α β H = (1 - α) * (-H) + β := by
  unfold reverseBarrier forwardBarrier
  ring

theorem reverseBarrier_pos_iff (α β H : ℝ) :
    0 < reverseBarrier α β H ↔ H < forwardBarrier α β H :=
  sub_pos

theorem barriers_under_reversal (α β H : ℝ) :
    forwardBarrier (1 - α) β (-H) = reverseBarrier α β H ∧
      reverseBarrier (1 - α) β (-H) = forwardBarrier α β H := by
  constructor <;> simp only [reverseBarrier, forwardBarrier] <;> ring

/-- The interval equivalence also holds for β ≤ 0, when the interval is empty. -/
theorem barriers_pos_iff {α : ℝ} (hα : 0 < α) (hα' : α < 1) (β H : ℝ) :
    0 < forwardBarrier α β H ∧ 0 < reverseBarrier α β H ↔
      -β / α < H ∧ H < β / (1 - α) := by
  rw [div_lt_iff₀ hα, lt_div_iff₀ (sub_pos.mpr hα'), reverseBarrier_eq]
  unfold forwardBarrier
  constructor <;> rintro ⟨hf, hr⟩ <;> constructor <;> linarith only [hf, hr]

structure ModelAssumptions where
  R : ℝ
  T : ℝ
  ΔS : ℝ
  Af : ℝ
  Ar : ℝ
  R_pos : 0 < R
  T_pos : 0 < T
  Af_pos : 0 < Af
  Ar_pos : 0 < Ar
  prefactor_ratio : Af / Ar = Real.exp (ΔS / R)

variable (M : ModelAssumptions)

def forwardRate (α β H : ℝ) : ℝ := arrhenius M.Af (forwardBarrier α β H) M.R M.T

def reverseRate (α β H : ℝ) : ℝ := arrhenius M.Ar (reverseBarrier α β H) M.R M.T

def logEquilibrium (H : ℝ) : ℝ := Real.log (equilibriumConstant H M.ΔS M.R M.T)

theorem logEquilibrium_eq (H : ℝ) :
    logEquilibrium M H = M.ΔS / M.R - H / (M.R * M.T) := by
  rw [logEquilibrium, equilibriumConstant_eq_exp M.R_pos M.T_pos, Real.log_exp]
  ring

/-- Detailed balance for every slope and intercept of the BEP family. -/
theorem rateRatio_eq_equilibriumConstant (α β H : ℝ) :
    forwardRate M α β H / reverseRate M α β H = equilibriumConstant H M.ΔS M.R M.T := by
  have hp := congrArg Real.log M.prefactor_ratio
  rw [Real.log_div M.Af_pos.ne' M.Ar_pos.ne', Real.log_exp] at hp
  have hf : 0 < forwardRate M α β H := arrhenius_pos M.Af_pos
  have hr : 0 < reverseRate M α β H := arrhenius_pos M.Ar_pos
  apply Real.log_injOn_pos (div_pos hf hr) (Real.exp_pos _)
  change Real.log (forwardRate M α β H / reverseRate M α β H) = logEquilibrium M H
  rw [Real.log_div hf.ne' hr.ne', forwardRate, reverseRate]
  rw [log_arrhenius M.Af_pos, log_arrhenius M.Ar_pos, logEquilibrium_eq, ← hp, reverseBarrier]
  ring

theorem logForwardRate_affine_logEquilibrium (α β H : ℝ) :
    Real.log (forwardRate M α β H) = α * logEquilibrium M H +
      (Real.log M.Af - β / (M.R * M.T) - α * (M.ΔS / M.R)) := by
  rw [forwardRate, log_arrhenius M.Af_pos, forwardBarrier, logEquilibrium_eq]
  ring

theorem logForwardRate_hasDerivAt_enthalpy (α β H : ℝ) :
    HasDerivAt (fun h => Real.log (forwardRate M α β h)) (-α / (M.R * M.T)) H := by
  simp only [forwardRate, log_arrhenius M.Af_pos, forwardBarrier]
  simpa [neg_div] using (((((hasDerivAt_id H).const_mul α).add_const β).div_const
    (M.R * M.T)).const_sub (Real.log M.Af))

theorem logReverseRate_hasDerivAt_enthalpy (α β H : ℝ) :
    HasDerivAt (fun h => Real.log (reverseRate M α β h)) ((1 - α) / (M.R * M.T)) H := by
  simp only [reverseRate, log_arrhenius M.Ar_pos, reverseBarrier_eq]
  have hd := ((hasDerivAt_id H).neg.const_mul (1 - α)).add_const β
  apply ((hd.div_const (M.R * M.T)).const_sub (Real.log M.Ar)).congr_deriv
  ring

theorem logEquilibrium_hasDerivAt_enthalpy (H : ℝ) :
    HasDerivAt (logEquilibrium M) (-1 / (M.R * M.T)) H := by
  change HasDerivAt (fun h => logEquilibrium M h) _ H
  simp only [logEquilibrium_eq]
  simpa [neg_div] using (((hasDerivAt_id H).div_const (M.R * M.T)).const_sub (M.ΔS / M.R))

/-- Enthalpy at a specified log equilibrium constant x, with T and ΔS fixed. -/
def enthalpyOfLogEquilibrium (x : ℝ) : ℝ := (M.ΔS / M.R - x) * (M.R * M.T)

theorem logEquilibrium_enthalpyOfLogEquilibrium (x : ℝ) :
    logEquilibrium M (enthalpyOfLogEquilibrium M x) = x := by
  rw [logEquilibrium_eq, enthalpyOfLogEquilibrium, mul_div_cancel_right₀ _
    (mul_pos M.R_pos M.T_pos).ne']
  ring

private theorem enthalpyOfLogEquilibrium_hasDerivAt (x : ℝ) :
    HasDerivAt (enthalpyOfLogEquilibrium M) (-(M.R * M.T)) x := by
  unfold enthalpyOfLogEquilibrium
  simpa using
    (((hasDerivAt_id x).const_sub (M.ΔS / M.R)).mul_const (M.R * M.T))

theorem logForwardRate_hasDerivAt_logEquilibrium (α β x : ℝ) :
    HasDerivAt (fun y => Real.log (forwardRate M α β (enthalpyOfLogEquilibrium M y))) α x := by
  apply ((logForwardRate_hasDerivAt_enthalpy M α β _).comp x
    (enthalpyOfLogEquilibrium_hasDerivAt M x)).congr_deriv
  field_simp [M.R_pos.ne', M.T_pos.ne']

theorem logReverseRate_hasDerivAt_logEquilibrium (α β x : ℝ) :
    HasDerivAt (fun y => Real.log (reverseRate M α β (enthalpyOfLogEquilibrium M y)))
      (-(1 - α)) x := by
  apply ((logReverseRate_hasDerivAt_enthalpy M α β _).comp x
    (enthalpyOfLogEquilibrium_hasDerivAt M x)).congr_deriv
  field_simp [M.R_pos.ne', M.T_pos.ne']

theorem bronstedExponent_difference (α β x : ℝ) :
    deriv (fun y => Real.log (forwardRate M α β (enthalpyOfLogEquilibrium M y))) x -
      deriv (fun y => Real.log (reverseRate M α β (enthalpyOfLogEquilibrium M y))) x = 1 := by
  rw [(logForwardRate_hasDerivAt_logEquilibrium M α β x).deriv,
    (logReverseRate_hasDerivAt_logEquilibrium M α β x).deriv]
  ring

/-- Enthalpy at a specified log reverse rate y. This coordinate requires α ≠ 1. -/
def enthalpyOfLogReverseRate (α β y : ℝ) : ℝ :=
  ((y - Real.log M.Ar) * (M.R * M.T) + β) / (1 - α)

theorem logReverseRate_enthalpyOfLogReverseRate {α : ℝ} (hα : α ≠ 1) (β y : ℝ) :
    Real.log (reverseRate M α β (enthalpyOfLogReverseRate M α β y)) = y := by
  rw [reverseRate, log_arrhenius M.Ar_pos, reverseBarrier_eq, enthalpyOfLogReverseRate]
  field_simp [sub_ne_zero.mpr hα.symm, M.R_pos.ne', M.T_pos.ne']
  ring

theorem logForwardRate_hasDerivAt_logReverseRate {α : ℝ} (hα : α ≠ 1) (β y : ℝ) :
    HasDerivAt (fun z => Real.log (forwardRate M α β (enthalpyOfLogReverseRate M α β z)))
      (-α / (1 - α)) y := by
  have hi : HasDerivAt (enthalpyOfLogReverseRate M α β) ((M.R * M.T) / (1 - α)) y := by
    unfold enthalpyOfLogReverseRate
    have hd := ((hasDerivAt_id y).sub_const (Real.log M.Ar)).mul_const (M.R * M.T)
    simpa using (hd.add_const β).div_const (1 - α)
  apply ((logForwardRate_hasDerivAt_enthalpy M α β _).comp y hi).congr_deriv
  field_simp [sub_ne_zero.mpr hα.symm, M.R_pos.ne', M.T_pos.ne']

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨1, 1, 1, Real.exp 1, 1, one_pos, one_pos, Real.exp_pos _, one_pos, by simp⟩⟩

end
end ChemPaperLib.SurfaceAndCatalysis.BellEvansPolanyi
