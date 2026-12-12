import ChemPaperLib.PolymerAndSoftMatter.FloryHuggins
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Osmotic virial expansion of a binary polymer solution

The incompressible Flory-Huggins lattice uses one solvent molar volume per
site. At fixed polymer content the derivative of the extensive mixing free
energy with respect to solvent content is f - phi * f'. Solvent equilibrium
balances this chemical potential against the pressure work V1 * Pi.

Mass concentration c gives phi = vBar * c, with constant partial specific
volume vBar. The number of sites per chain is based on the number-average
molar mass Mn. The model has one constant binary interaction parameter and
excludes ternary interactions and polyelectrolyte effects.

Reference: P. J. Flory, Principles of Polymer Chemistry (1953), Ch. XII.
-/

namespace ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial

open Filter Set
open scoped Topology

noncomputable section

structure ModelAssumptions where
  R : ℝ
  T : ℝ
  Mn : ℝ
  V1 : ℝ
  vBar : ℝ
  χ : ℝ
  R_pos : 0 < R
  T_pos : 0 < T
  Mn_pos : 0 < Mn
  V1_pos : 0 < V1
  vBar_pos : 0 < vBar

/-- Molar polymer volume divided by molar solvent volume. -/
def chainSites (m : ModelAssumptions) : ℝ := m.vBar * m.Mn / m.V1

/-- Solvent chemical potential of mixing in units of R*T. -/
def solventPotential (N χ φ : ℝ) : ℝ :=
  Real.log (1 - φ) + (1 - 1 / N) * φ + χ * φ ^ 2

/-- Pressure obtained by balancing solvent mixing and pressure work. -/
def osmoticPressure (m : ModelAssumptions) (c : ℝ) : ℝ :=
  -(m.R * m.T / m.V1) * solventPotential (chainSites m) m.χ (m.vBar * c)

def secondVirial (m : ModelAssumptions) : ℝ :=
  m.vBar ^ 2 / m.V1 * (1 / 2 - m.χ)

/-- Pressure of independent chains at mass concentration c (van 't Hoff law). -/
def idealPressure (m : ModelAssumptions) (c : ℝ) : ℝ := m.R * m.T * c / m.Mn

/-- Tail of -log(1 - phi) after retaining the linear and quadratic terms. -/
def logTail (φ : ℝ) : ℝ := -Real.log (1 - φ) - φ - φ ^ 2 / 2

variable (m : ModelAssumptions)

theorem solventPotential_eq_freeEnergy_sub {N χ φ : ℝ} (hN : 0 < N) (hφ : φ ∈ Ioo 0 1) :
    solventPotential N χ φ = FloryHuggins.mixingFreeEnergy N χ φ -
      φ * deriv (FloryHuggins.mixingFreeEnergy N χ) φ := by
  rw [(FloryHuggins.hasDerivAt_fhFreeEnergy (χ := χ) hN hφ).deriv]
  unfold solventPotential FloryHuggins.mixingFreeEnergy FloryHuggins.fhDeriv1
    FloryHuggins.mixingFreeEnergyDeriv1
  ring

/-- At fixed polymer content, adding solvent changes total lattice volume x one-for-one.
The reference volume is one mole of sites. -/
theorem solventPotential_hasDerivAt_totalFreeEnergy {N χ φ : ℝ} (hN : 0 < N) (hφ : φ ∈ Ioo 0 1) :
    HasDerivAt (fun x => x * FloryHuggins.mixingFreeEnergy N χ (φ / x))
      (solventPotential N χ φ) 1 := by
  have hfrac : HasDerivAt (fun x : ℝ => φ / x) (-φ) 1 := by
    simpa using (hasDerivAt_const (1 : ℝ) φ).fun_div (hasDerivAt_id 1) one_ne_zero
  have hf := FloryHuggins.hasDerivAt_fhFreeEnergy (χ := χ) hN hφ
  have hf' : HasDerivAt (FloryHuggins.mixingFreeEnergy N χ) (FloryHuggins.fhDeriv1 N χ φ)
      (φ / 1) := by simpa using hf
  have hcomp := hf'.comp 1 hfrac
  apply ((hasDerivAt_id (1 : ℝ)).mul hcomp).congr_deriv
  rw [solventPotential_eq_freeEnergy_sub hN hφ, hf.deriv]
  simp
  ring

theorem osmoticPressure_eq_iff_equilibrium (c p : ℝ) :
    p = osmoticPressure m c ↔
      m.V1 * p + m.R * m.T * solventPotential (chainSites m) m.χ (m.vBar * c) = 0 := by
  unfold osmoticPressure
  field_simp [m.V1_pos.ne']
  constructor <;> intro h <;> linarith

theorem osmoticPressure_zero : osmoticPressure m 0 = 0 := by
  simp [osmoticPressure, solventPotential]

theorem logTail_abs_le {φ : ℝ} (hφ : |φ| < 1) :
    |logTail φ| ≤ |φ| ^ 3 / (1 - |φ|) := by
  have h := Real.abs_log_sub_add_sum_range_le hφ 2
  norm_num [Finset.sum_range_succ] at h
  rw [show logTail φ = -(φ + φ ^ 2 / 2 + Real.log (1 - φ)) by unfold logTail; ring, abs_neg]
  exact h

theorem osmoticPressure_virial (c : ℝ) :
    osmoticPressure m c = idealPressure m c + m.R * m.T * secondVirial m * c ^ 2 +
      (m.R * m.T / m.V1) * logTail (m.vBar * c) := by
  unfold osmoticPressure solventPotential chainSites idealPressure secondVirial logTail
  field_simp [m.vBar_pos.ne', m.Mn_pos.ne', m.V1_pos.ne']
  ring

theorem osmoticPressure_virial_factored {c : ℝ} (hc : 0 < c) :
    osmoticPressure m c = idealPressure m c *
      (1 + secondVirial m * m.Mn * c + m.Mn * logTail (m.vBar * c) / (m.V1 * c)) := by
  rw [osmoticPressure_virial, idealPressure]
  field_simp [hc.ne', m.Mn_pos.ne', m.V1_pos.ne']

theorem osmoticPressure_remainder_bound {c : ℝ} (hc : 0 ≤ c) (hφ : m.vBar * c < 1) :
    |osmoticPressure m c - idealPressure m c - m.R * m.T * secondVirial m * c ^ 2| ≤
      (m.R * m.T / m.V1) * (m.vBar * c) ^ 3 / (1 - m.vBar * c) := by
  have hnn := mul_nonneg m.vBar_pos.le hc
  have hscale := div_pos (mul_pos m.R_pos m.T_pos) m.V1_pos
  have h := logTail_abs_le (show |m.vBar * c| < 1 by rwa [abs_of_nonneg hnn])
  rw [abs_of_nonneg hnn] at h
  rw [osmoticPressure_virial, show ∀ a b d : ℝ, a + b + d - a - b = d by intros; ring,
    abs_mul, abs_of_pos hscale, mul_div_assoc (m.R * m.T / m.V1)]
  exact mul_le_mul_of_nonneg_left h hscale.le

theorem secondVirial_pos_iff : 0 < secondVirial m ↔ m.χ < 1 / 2 := by
  simp [secondVirial, mul_pos_iff_of_pos_left (div_pos (sq_pos_of_pos m.vBar_pos) m.V1_pos)]

theorem secondVirial_zero_iff : secondVirial m = 0 ↔ m.χ = 1 / 2 := by
  rw [secondVirial, mul_eq_zero, or_iff_right (div_pos (sq_pos_of_pos m.vBar_pos) m.V1_pos).ne',
    sub_eq_zero, eq_comm]

theorem secondVirial_neg_iff : secondVirial m < 0 ↔ 1 / 2 < m.χ := by
  have h := div_pos (sq_pos_of_pos m.vBar_pos) m.V1_pos
  rw [secondVirial, mul_neg_iff]
  simp [h, h.not_gt]

theorem idealPressure_strictMono : StrictMono (idealPressure m) := by
  intro a b hab
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hab (mul_pos m.R_pos m.T_pos)) m.Mn_pos

theorem osmoticPressure_hasDerivAt_zero :
    HasDerivAt (osmoticPressure m) (m.R * m.T / m.Mn) 0 := by
  have hx := (hasDerivAt_id (0 : ℝ)).const_mul m.vBar
  have hlog := (hx.const_sub 1).log (by simp : (1 : ℝ) - m.vBar * 0 ≠ 0)
  apply (((hlog.add (hx.const_mul (1 - 1 / chainSites m))).add
    ((hx.pow 2).const_mul m.χ)).const_mul (-(m.R * m.T / m.V1))).congr_deriv
  simp [chainSites]
  field_simp [m.V1_pos.ne', m.Mn_pos.ne', m.vBar_pos.ne']
  ring

/-- The zero-concentration intercept of the reduced pressure gives reciprocal Mn. -/
theorem reducedPressure_tendsto_inv_molarMass :
    Tendsto (fun c => osmoticPressure m c / (m.R * m.T * c)) (𝓝[>] 0) (𝓝 (1 / m.Mn)) := by
  have h := (osmoticPressure_hasDerivAt_zero m).tendsto_slope_zero_right.div_const (m.R * m.T)
  rw [show m.R * m.T / m.Mn / (m.R * m.T) = 1 / m.Mn by
    field_simp [m.R_pos.ne', m.T_pos.ne']] at h
  simpa [osmoticPressure_zero, smul_eq_mul, div_eq_mul_inv,
    mul_comm, mul_left_comm, mul_assoc] using h

/-- The exact lattice pressure is asymptotic to the ideal pressure on dilution. -/
theorem osmoticPressure_div_ideal_tendsto_one :
    Tendsto (fun c => osmoticPressure m c / idealPressure m c) (𝓝[>] 0) (𝓝 1) := by
  have h := (reducedPressure_tendsto_inv_molarMass m).mul_const m.Mn
  simpa [idealPressure, div_eq_mul_inv, m.Mn_pos.ne', mul_comm, mul_left_comm, mul_assoc] using h

theorem modelAssumptions_bridge :
    (∀ c, 0 ≤ c → m.vBar * c < 1 →
      |osmoticPressure m c - idealPressure m c - m.R * m.T * secondVirial m * c ^ 2| ≤
        (m.R * m.T / m.V1) * (m.vBar * c) ^ 3 / (1 - m.vBar * c)) ∧
    (0 < secondVirial m ↔ m.χ < 1 / 2) ∧ (secondVirial m = 0 ↔ m.χ = 1 / 2) ∧
    (secondVirial m < 0 ↔ 1 / 2 < m.χ) ∧ StrictMono (idealPressure m) ∧
    Tendsto (fun c => osmoticPressure m c / (m.R * m.T * c)) (𝓝[>] 0) (𝓝 (1 / m.Mn)) :=
  ⟨fun _ => osmoticPressure_remainder_bound m, secondVirial_pos_iff m, secondVirial_zero_iff m,
    secondVirial_neg_iff m, idealPressure_strictMono m, reducedPressure_tendsto_inv_molarMass m⟩

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨{
    R := 1
    T := 1
    Mn := 1
    V1 := 1
    vBar := 1
    χ := 0
    R_pos := zero_lt_one
    T_pos := zero_lt_one
    Mn_pos := zero_lt_one
    V1_pos := zero_lt_one
    vBar_pos := zero_lt_one }⟩

end ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial
