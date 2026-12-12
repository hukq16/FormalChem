import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.LinearCombination
import ChemPaperLib.AnalyticalChemistry.AcidBase

/-!
# Debye-Huckel activity coefficients and ionic strength

Concentrations are number densities, eps is the absolute permittivity, and
thermal is the thermal energy per particle. The input from linearized
Poisson-Boltzmann theory is the screened point-charge potential and its
screening susceptibility in a uniform dielectric with one Debye length.
Charging a test ion holds that susceptibility fixed.

Reference: P. Debye and E. Huckel, Zur Theorie der Elektrolyte,
Phys. Z. 24 (1923), 185-206.
-/

namespace ChemPaperLib.Electrochemistry.DebyeHuckelActivity

noncomputable section

open Filter
open scoped Topology

variable {ι : Type*} [Fintype ι]

def ionicStrength (z c : ι → ℝ) : ℝ := (∑ i, c i * z i ^ 2) / 2

theorem ionicStrength_nonneg (z : ι → ℝ) {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) :
    0 ≤ ionicStrength z c := by
  exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _)) (by norm_num)

/-- The concentration domain of the linear functional also allows signed increments. -/
theorem ionicStrength_linear (z c d : ι → ℝ) (a b : ℝ) :
    ionicStrength z (fun i => a * c i + b * d i) =
      a * ionicStrength z c + b * ionicStrength z d := by
  simp only [ionicStrength, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Neutral components can share species: their number densities add pointwise. -/
theorem neutralComponents_add (z c d : ι → ℝ)
    (hc : ∑ i, c i * z i = 0) (hd : ∑ i, d i * z i = 0) :
    (∑ i, (c i + d i) * z i) = 0 ∧
      ionicStrength z (fun i => c i + d i) = ionicStrength z c + ionicStrength z d := by
  exact ⟨by simp [add_mul, Finset.sum_add_distrib, hc, hd],
    by simpa using ionicStrength_linear z c d 1 1⟩

/-- The argument c in the binary examples counts formula units per volume. -/
theorem ionicStrength_one_one (c : ℝ) : ionicStrength ![1, -1] ![c, c] = c := by
  simp [ionicStrength, Fin.sum_univ_two]

/-- Either choice of sign for the divalent ion gives the same strength. -/
theorem ionicStrength_one_two (c : ℝ) :
    ionicStrength ![1, -2] ![2 * c, c] = 3 * c ∧
      ionicStrength ![2, -1] ![c, 2 * c] = 3 * c := by
  constructor <;> simp [ionicStrength, Fin.sum_univ_two] <;> ring

theorem ionicStrength_two_two (c : ℝ) : ionicStrength ![2, -2] ![c, c] = 4 * c := by
  simp [ionicStrength, Fin.sum_univ_two]
  ring

def coulombPotential (eps q r : ℝ) : ℝ := q / (4 * Real.pi * eps * r)

def screenedPotential (eps k q r : ℝ) : ℝ :=
  coulombPotential eps q r * Real.exp (-k * r)

theorem atmospherePotential_tendsto (eps k q : ℝ) :
    Tendsto (fun r => screenedPotential eps k q r - coulombPotential eps q r)
      (𝓝[>] 0) (𝓝 (-(q * k) / (4 * Real.pi * eps))) := by
  have hd : HasDerivAt (fun r : ℝ => Real.exp (-k * r)) (-k) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (-k)).exp)
  have h := hd.tendsto_slope_zero_right.const_mul (q / (4 * Real.pi * eps))
  convert h using 1
  · funext r
    simp [screenedPotential, coulombPotential, div_eq_mul_inv]
    ring
  · congr 1
    ring

/-- Reversible excess work, integrating the regular part of the potential. -/
def chargingEnergy (eps k q : ℝ) : ℝ :=
  ∫ u in 0..q, limUnder (𝓝[>] (0 : ℝ))
    (fun r => screenedPotential eps k u r - coulombPotential eps u r)

theorem chargingEnergy_eq (eps k q : ℝ) :
    chargingEnergy eps k q = -(q ^ 2 * k) / (8 * Real.pi * eps) := by
  unfold chargingEnergy
  calc
    _ = ∫ u in 0..q, u * (-k / (4 * Real.pi * eps)) := by
      apply intervalIntegral.integral_congr
      intro u _
      dsimp only
      rw [(atmospherePotential_tendsto eps k u).limUnder_eq]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_mul_const, integral_id]
      ring

/-- Positive-root screening parameter from the linearized charge susceptibility. -/
def inverseDebyeLength (eps thermal e : ℝ) (z c : ι → ℝ) : ℝ :=
  Real.sqrt ((e ^ 2 / (eps * thermal)) * ∑ i, c i * z i ^ 2)

def screeningScale (eps thermal e : ℝ) : ℝ := Real.sqrt (2 * e ^ 2 / (eps * thermal))

theorem inverseDebyeLength_eq (eps thermal e : ℝ) (z c : ι → ℝ)
    (hε : 0 < eps) (ht : 0 < thermal) :
    inverseDebyeLength eps thermal e z c =
      screeningScale eps thermal e * Real.sqrt (ionicStrength z c) := by
  unfold inverseDebyeLength screeningScale ionicStrength
  rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * e ^ 2 / (eps * thermal))]
  congr 1
  ring

/-- Thermodynamic relation between excess chemical potential and activity. -/
def singleIonActivity (eps thermal k q : ℝ) : ℝ := Real.exp (chargingEnergy eps k q / thermal)

def limitingCoefficient (eps thermal e : ℝ) : ℝ :=
  e ^ 2 * screeningScale eps thermal e / (8 * Real.pi * eps * thermal)

theorem log_singleIonActivity (eps thermal e z I : ℝ) :
    Real.log (singleIonActivity eps thermal (screeningScale eps thermal e * Real.sqrt I) (e * z)) =
      -limitingCoefficient eps thermal e * z ^ 2 * Real.sqrt I := by
  rw [singleIonActivity, Real.log_exp, chargingEnergy_eq, limitingCoefficient]
  ring

/-- Stoichiometric geometric mean with positive real multiplicities. -/
def meanActivity (np nm gp gm : ℝ) : ℝ := (gp ^ np * gm ^ nm) ^ (1 / (np + nm))

theorem log_meanActivity {np nm zp zm gp gm A I : ℝ}
    (hp : 0 < np) (hm : 0 < nm) (hzp : 0 < zp) (hzm : zm < 0)
    (hn : np * zp + nm * zm = 0) (hgp : 0 < gp) (hgm : 0 < gm)
    (hlp : Real.log gp = -A * zp ^ 2 * Real.sqrt I)
    (hlm : Real.log gm = -A * zm ^ 2 * Real.sqrt I) :
    Real.log (meanActivity np nm gp gm) = -A * |zp * zm| * Real.sqrt I := by
  have hcharge : np * zp ^ 2 + nm * zm ^ 2 = -(zp * zm) * (np + nm) := by
    linear_combination (zp + zm) * hn
  rw [meanActivity, Real.log_rpow (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hgp, Real.log_rpow hgm, hlp, hlm, abs_of_neg (mul_neg_of_pos_of_neg hzp hzm)]
  field_simp [(add_pos hp hm).ne']
  linear_combination -A * Real.sqrt I * hcharge

theorem log10_meanActivity {np nm zp zm gp gm A I : ℝ}
    (hp : 0 < np) (hm : 0 < nm) (hzp : 0 < zp) (hzm : zm < 0)
    (hn : np * zp + nm * zm = 0) (hgp : 0 < gp) (hgm : 0 < gm)
    (hlp : Real.log gp = -A * zp ^ 2 * Real.sqrt I)
    (hlm : Real.log gm = -A * zm ^ 2 * Real.sqrt I) :
    Real.logb 10 (meanActivity np nm gp gm) = -(A / Real.log 10) * |zp * zm| * Real.sqrt I := by
  rw [Real.logb, log_meanActivity hp hm hzp hzm hn hgp hgm hlp hlm]
  ring

/-- Mean activity along a dilution curve, computed from the two charging integrals. -/
def meanActivityAt (eps thermal e np nm zp zm I : ℝ) : ℝ :=
  let k := screeningScale eps thermal e * Real.sqrt I
  meanActivity np nm (singleIonActivity eps thermal k (e * zp))
    (singleIonActivity eps thermal k (e * zm))

section Dilution

variable {np nm zp zm : ℝ} (hp : 0 < np) (hm : 0 < nm) (hzp : 0 < zp) (hzm : zm < 0)
  (hn : np * zp + nm * zm = 0)
include hp hm hzp hzm hn

theorem meanActivityAt_eq_exp (eps thermal e I : ℝ) :
    meanActivityAt eps thermal e np nm zp zm I =
      Real.exp (-limitingCoefficient eps thermal e * |zp * zm| * Real.sqrt I) := by
  unfold meanActivityAt
  rw [← log_meanActivity hp hm hzp hzm hn (Real.exp_pos _) (Real.exp_pos _)
    (log_singleIonActivity eps thermal e zp I) (log_singleIonActivity eps thermal e zm I)]
  apply (Real.exp_log _).symm
  exact Real.rpow_pos_of_pos
    (mul_pos (Real.rpow_pos_of_pos (Real.exp_pos _) _) (Real.rpow_pos_of_pos (Real.exp_pos _) _)) _

theorem meanActivityAt_tendsto_one (eps thermal e : ℝ) :
    Tendsto (meanActivityAt eps thermal e np nm zp zm) (𝓝[>] 0) (𝓝 1) := by
  rw [funext (meanActivityAt_eq_exp hp hm hzp hzm hn eps thermal e)]
  have h := (Real.continuous_sqrt.tendsto (0 : ℝ)).const_mul
    (-limitingCoefficient eps thermal e * |zp * zm|)
  simpa using h.rexp.mono_left nhdsWithin_le_nhds

theorem meanActivityAt_strictAntiOn (eps thermal e : ℝ) (hA : 0 < limitingCoefficient eps thermal e) :
    StrictAntiOn (meanActivityAt eps thermal e np nm zp zm) (Set.Ici 0) := by
  intro x hx y _ hxy
  rw [meanActivityAt_eq_exp hp hm hzp hzm hn, meanActivityAt_eq_exp hp hm hzp hzm hn,
    Real.exp_lt_exp]
  exact mul_lt_mul_of_neg_left (Real.sqrt_lt_sqrt hx hxy)
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hA) (abs_pos.mpr (mul_ne_zero hzp.ne' hzm.ne)))

end Dilution

structure ModelAssumptions (eps thermal e np nm zp zm : ℝ) (c : ι → ℝ) : Prop where
  permittivity_pos : 0 < eps
  thermal_pos : 0 < thermal
  chargeUnit_pos : 0 < e
  concentration_nonneg : ∀ i, 0 ≤ c i
  cationMultiplicity_pos : 0 < np
  anionMultiplicity_pos : 0 < nm
  cationValence_pos : 0 < zp
  anionValence_neg : zm < 0
  neutral : np * zp + nm * zm = 0

/-- Connect a finite background mixture to the activities of a neutral binary salt. -/
theorem modelAssumptions_bridge {eps thermal e np nm zp zm : ℝ} {c : ι → ℝ} (z : ι → ℝ)
    (h : ModelAssumptions eps thermal e np nm zp zm c) :
    let I := ionicStrength z c
    let k := inverseDebyeLength eps thermal e z c
    0 ≤ I ∧ 0 < limitingCoefficient eps thermal e ∧
      Real.log (meanActivity np nm (singleIonActivity eps thermal k (e * zp))
        (singleIonActivity eps thermal k (e * zm))) =
        -limitingCoefficient eps thermal e * |zp * zm| * Real.sqrt I := by
  rcases h with ⟨hε, ht, he, hc, hp, hm, hzp, hzm, hn⟩
  dsimp only
  refine ⟨ionicStrength_nonneg z hc, ?_, ?_⟩
  · unfold limitingCoefficient screeningScale
    positivity
  · rw [inverseDebyeLength_eq eps thermal e z c hε ht]
    exact log_meanActivity hp hm hzp hzm hn (Real.exp_pos _) (Real.exp_pos _)
      (log_singleIonActivity eps thermal e zp _) (log_singleIonActivity eps thermal e zm _)

theorem modelAssumptions_nonempty :
    Nonempty (ModelAssumptions 1 1 1 1 1 1 (-1) (fun _ : Fin 2 => 1)) :=
  ⟨⟨one_pos, one_pos, one_pos, fun _ => zero_le_one, one_pos, one_pos, one_pos,
    by norm_num, by norm_num⟩⟩

end

end ChemPaperLib.Electrochemistry.DebyeHuckelActivity
