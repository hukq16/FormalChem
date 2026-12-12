import ChemPaperLib.AnalyticalChemistry.AcidBase
import ChemPaperLib.Electrochemistry.NernstEquation

/-!
# Chemiosmotic coupling

Reference: Nicholls and Ferguson, Bioenergetics 4 (2013), Ch. 3.
Voltage and pH differences are inside minus outside. Activities are positive
and dimensionless, with the same standard state on both sides. Inward transfer
therefore costs F * dp per mole of protons; outward transfer costs -F * dp.
The ATP energy bound uses downhill transport. The P/O bound assumes a steady
proton budget, fixed synthase stoichiometry and no leak. Other coupled work
may use some of the pumped protons. Oxygen is counted in oxygen atoms.
Passive proton equilibration is treated separately from this flux budget.
-/

namespace ChemPaperLib.Biochemistry.ProtonMotiveForce

noncomputable section

open ChemPaperLib.AnalyticalChemistry ChemPaperLib.Electrochemistry

/-- Molar Gibbs energy of inward ion transfer, for signed charge number z. -/
def transferEnergy (R T F z voltage inside outside : ℝ) : ℝ :=
  z * F * voltage + R * T * Real.log (inside / outside)

/-- Signed inward proton transfer energy expressed as a voltage. -/
def protonMotiveForce (R T F voltage inside outside : ℝ) : ℝ :=
  transferEnergy R T F 1 voltage inside outside / F

/-- Gibbs energy for one ATP coupled to n protons in the downhill direction.
The two possible molar transfer energies are g and -g. -/
def synthesisEnergy (atpCost n g : ℝ) : ℝ := atpCost + n * min g (-g)

variable {R T F z voltage inside outside : ℝ}

/-- Transfer energy is the difference of ideal electrochemical potentials.
The common reference chemical potential cancels. -/
theorem transferEnergy_eq_potential_difference (reference psiIn psiOut : ℝ)
    (hi : 0 < inside) (ho : 0 < outside) :
    transferEnergy R T F z (psiIn - psiOut) inside outside =
      (reference + R * T * Real.log inside + z * F * psiIn) -
      (reference + R * T * Real.log outside + z * F * psiOut) := by
  rw [transferEnergy, Real.log_div hi.ne' ho.ne']
  ring

theorem log_ratio_eq_pH_difference (hi : 0 < inside) (ho : 0 < outside) :
    Real.log (inside / outside) =
      -Real.log 10 * (AcidBase.pH inside - AcidBase.pH outside) := by
  rw [Real.log_div hi.ne' ho.ne']
  unfold AcidBase.pH Real.logb
  field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 10)).ne']
  ring

/-- The usual coefficient 2.303 is the rounded natural logarithm of ten. -/
theorem mitchell_equation (hF : 0 < F) (hi : 0 < inside) (ho : 0 < outside) :
    protonMotiveForce R T F voltage inside outside =
      voltage - Real.log 10 * R * T / F * (AcidBase.pH inside - AcidBase.pH outside) := by
  rw [protonMotiveForce, transferEnergy, log_ratio_eq_pH_difference hi ho]
  field_simp [hF.ne']
  ring

theorem pH_coefficient_pos (hR : 0 < R) (hT : 0 < T) (hF : 0 < F) :
    0 < Real.log 10 * R * T / F :=
  div_pos (mul_pos (mul_pos (Real.log_pos (by norm_num)) hR) hT) hF

theorem outward_proton_gibbs_energy (hF : 0 < F) (hi : 0 < inside) (ho : 0 < outside) :
    transferEnergy R T F 1 (-voltage) outside inside =
      -F * protonMotiveForce R T F voltage inside outside := by
  unfold protonMotiveForce transferEnergy
  rw [Real.log_div hi.ne' ho.ne', Real.log_div ho.ne' hi.ne']
  field_simp [hF.ne']
  ring

local notation "gH" => transferEnergy R T F 1 voltage inside outside
local notation "dp" => protonMotiveForce R T F voltage inside outside

theorem downhill_proton_gibbs_energy (hF : 0 < F) : min gH (-gH) = -(F * |dp|) := by
  rw [protonMotiveForce, abs_div, abs_of_pos hF, ← mul_div_assoc, mul_div_cancel_left₀ _ hF.ne']
  rcases le_total 0 gH with h | h
  · rw [abs_of_nonneg h, min_eq_right (by linarith)]
  · rw [abs_of_nonpos h, neg_neg, min_eq_left (by linarith)]

variable {atpCost n : ℝ}

/-- Nonpositive coupled Gibbs energy gives the minimum thermodynamic H+/ATP ratio. -/
theorem atp_stoichiometry_iff (hF : 0 < F) (hdp : dp ≠ 0) :
    synthesisEnergy atpCost n gH ≤ 0 ↔ atpCost / (F * |dp|) ≤ n := by
  rw [synthesisEnergy, downhill_proton_gibbs_energy hF,
    div_le_iff₀ (mul_pos hF (abs_pos.mpr hdp))]
  constructor <;> intro h <;> linarith

/-- At a fixed positive stoichiometry, equality is the reversible stall voltage magnitude. -/
theorem atp_stall_iff (hF : 0 < F) (hn : 0 < n) :
    synthesisEnergy atpCost n gH = 0 ↔ |dp| = atpCost / (n * F) := by
  rw [synthesisEnergy, downhill_proton_gibbs_energy hF, eq_div_iff (mul_pos hn hF).ne']
  constructor <;> intro h <;> linarith

theorem synthesisEnergy_at_zero_pmf (hF : 0 < F) (hdp : dp = 0) :
    synthesisEnergy atpCost n gH = atpCost := by
  simp [synthesisEnergy, downhill_proton_gibbs_energy hF, hdp]

variable {oxygen atp perO other : ℝ}

/-- A steady budget allocates pumped protons to ATP formation and other coupled work. -/
theorem phosphate_oxygen_bound (hO : 0 < oxygen) (hn : 0 < n) (hOther : 0 ≤ other)
    (budget : perO * oxygen = n * atp + other) : atp / oxygen ≤ perO / n := by
  rw [div_le_div_iff₀ hO hn]
  linarith

theorem phosphate_oxygen_eq_iff (hO : 0 < oxygen) (hn : 0 < n)
    (budget : perO * oxygen = n * atp + other) :
    atp / oxygen = perO / n ↔ other = 0 := by
  rw [div_eq_div_iff hO.ne' hn.ne']
  constructor <;> intro h <;> linarith

local notation "Eion" => NernstEquation.nernst 0 R T z F (inside / outside)

/-- The signed electrical driving voltage is the displacement from the Nernst potential. -/
theorem ion_energy_eq_nernst_displacement (hz : z ≠ 0) (hF : 0 < F)
    (hi : 0 < inside) (ho : 0 < outside) :
    transferEnergy R T F z voltage inside outside = z * F * (voltage - Eion) := by
  rw [transferEnergy, NernstEquation.nernst_conc_cell (div_pos hi ho)]
  field_simp [hz, hF.ne']
  ring

theorem permeant_ion_equilibrium_iff (hz : z ≠ 0) (hF : 0 < F)
    (hi : 0 < inside) (ho : 0 < outside) :
    transferEnergy R T F z voltage inside outside = 0 ↔ voltage = Eion := by
  rw [ion_energy_eq_nernst_displacement hz hF hi ho]
  simp [hz, hF.ne', sub_eq_zero]

/-- A passive proton conductor equilibrates at the voltage balancing the pH difference. -/
theorem uncoupler_equilibrium_iff (hF : 0 < F) (hi : 0 < inside) (ho : 0 < outside) :
    gH = 0 ↔ voltage = Real.log 10 * R * T / F * (AcidBase.pH inside - AcidBase.pH outside) := by
  have h : dp = 0 ↔ gH = 0 := by simp [protonMotiveForce, hF.ne']
  rw [← h, mitchell_equation hF hi ho, sub_eq_zero]

/-- At passive proton equilibrium a positive ATP cost cannot be paid by proton transfer. -/
theorem atp_uphill_at_uncoupler_equilibrium (hCost : 0 < atpCost) (heq : gH = 0) :
    0 < synthesisEnergy atpCost n gH := by
  simpa [synthesisEnergy, heq] using hCost

/-- Physical domain and leak-free steady proton balance for one observation interval. -/
structure ModelAssumptions (R T F inside outside oxygen atp perO n other : ℝ) : Prop where
  gas_pos : 0 < R
  temperature_pos : 0 < T
  faraday_pos : 0 < F
  inside_pos : 0 < inside
  outside_pos : 0 < outside
  oxygen_pos : 0 < oxygen
  stoichiometry_pos : 0 < n
  other_nonneg : 0 ≤ other
  proton_balance : perO * oxygen = n * atp + other

theorem modelAssumptions_bridge (M : ModelAssumptions R T F inside outside oxygen atp perO n other)
    : 0 < Real.log 10 * R * T / F ∧
    dp = voltage - Real.log 10 * R * T / F * (AcidBase.pH inside - AcidBase.pH outside) ∧
    atp / oxygen ≤ perO / n ∧
    (gH = 0 ↔ voltage = NernstEquation.nernst 0 R T 1 F (inside / outside)) :=
  ⟨pH_coefficient_pos M.gas_pos M.temperature_pos M.faraday_pos,
   mitchell_equation M.faraday_pos M.inside_pos M.outside_pos,
   phosphate_oxygen_bound M.oxygen_pos M.stoichiometry_pos M.other_nonneg M.proton_balance,
   permeant_ion_equilibrium_iff one_ne_zero M.faraday_pos M.inside_pos M.outside_pos⟩

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions 1 1 1 1 2 1 1 3 3 0) := by
  refine ⟨⟨zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, by norm_num,
    zero_lt_one, by norm_num, le_rfl, ?_⟩⟩
  norm_num

end ChemPaperLib.Biochemistry.ProtonMotiveForce
