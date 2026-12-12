import ChemPaperLib.StatisticalMechanics.BoltzmannGibbs
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic

/-!
# Alkane torsional potentials and rotamer populations

Ethane uses the staggered origin. Butane uses the methyl dihedral, with anti
at pi and the two gauche states at pi/3 and -pi/3. A single threefold term alone
cannot split these wells. For butane we integrate the restoring torque
sin(3*x)*(b - s*cos(x)), choosing zero energy at anti. The positive
modulation (0 < s < b) preserves all six stationary points per revolution.

The rigid-rotor profiles are fitted models. The canonical ensemble samples
their staggered minima as discrete states with equal intrawell factors.
Vibration-rotation coupling, solvent effects and dispersion corrections to
the fitted profiles are outside the model. No absolute barrier is assigned.

Reference: Carey and Sundberg, Advanced Organic Chemistry, Part A, 5th ed.,
chapter 3 (2007).
-/

namespace ChemPaperLib.OrganicAndInorganic.AlkaneConformationalAnalysis

open Real
open ChemPaperLib.StatisticalMechanics.BoltzmannGibbs

noncomputable section

structure ModelAssumptions where
  ethaneBarrier : ℝ
  barrier_pos : 0 < ethaneBarrier
  torqueScale : ℝ
  splitting : ℝ
  splitting_pos : 0 < splitting
  splitting_lt : splitting < torqueScale
  gasConstant : ℝ
  gasConstant_pos : 0 < gasConstant
  temperature : ℝ
  temperature_pos : 0 < temperature

def ethane (v x : ℝ) : ℝ := v / 2 * (1 - cos (3 * x))

theorem ethane_periodic (v : ℝ) : Function.Periodic (ethane v) (2 * π / 3) := by
  intro x
  simp [ethane, show 3 * (x + 2 * π / 3) = 3 * x + 2 * π by ring]

private theorem phase_deriv (n x : ℝ) : HasDerivAt (fun y : ℝ => n * y) n x := by
  simpa using (hasDerivAt_id x).const_mul n

private theorem ethane_slope (v x : ℝ) :
    HasDerivAt (ethane v) (3 * v / 2 * sin (3 * x)) x := by
  apply (((phase_deriv 3 x).cos.const_sub 1).const_mul (v / 2)).congr_deriv
  ring

theorem ethane_derivatives (v x : ℝ) :
    deriv (ethane v) x = 3 * v / 2 * sin (3 * x) ∧
    deriv (deriv (ethane v)) x = 9 * v / 2 * cos (3 * x) := by
  refine ⟨(ethane_slope v x).deriv, ?_⟩
  rw [show deriv (ethane v) = _ from funext fun y => (ethane_slope v y).deriv]
  apply HasDerivAt.deriv
  apply ((phase_deriv 3 x).sin.const_mul (3 * v / 2)).congr_deriv
  ring

/-- All stationary angles, with curvature distinguished by phase. -/
theorem ethane_stationary_curvature {v : ℝ} (hv : 0 < v) (x : ℝ) :
    (deriv (ethane v) x = 0 ↔ ∃ k : ℤ, k * π = 3 * x) ∧
    (cos (3 * x) = 1 → 0 < deriv (deriv (ethane v)) x) ∧
    (cos (3 * x) = -1 → deriv (deriv (ethane v)) x < 0) := by
  obtain ⟨h, hh⟩ := ethane_derivatives v x
  rw [h, hh, mul_eq_zero, or_iff_right (by positivity : 3 * v / 2 ≠ 0), sin_eq_zero_iff]
  exact ⟨Iff.rfl, fun hc => by rw [hc]; linarith, fun hc => by rw [hc]; linarith⟩

theorem ethane_global_minima {v : ℝ} (hv : 0 < v) (x : ℝ) :
    0 ≤ ethane v x ∧ (ethane v x = 0 ↔ ∃ k : ℤ, k * (2 * π) = 3 * x) := by
  unfold ethane
  refine ⟨mul_nonneg (by positivity) (sub_nonneg.mpr (cos_le_one _)), ?_⟩
  rw [mul_eq_zero, or_iff_right (by positivity : v / 2 ≠ 0), sub_eq_zero, eq_comm,
    cos_eq_one_iff]

theorem ethane_global_maxima {v : ℝ} (hv : 0 < v) (x : ℝ) :
    ethane v x ≤ v ∧ (ethane v x = v ↔ ∃ k : ℤ, π + k * (2 * π) = 3 * x) := by
  unfold ethane
  have h := mul_nonneg hv.le (show 0 ≤ 1 + cos (3 * x) by linarith [neg_one_le_cos (3 * x)])
  refine ⟨by nlinarith, ?_⟩
  rw [← Real.cos_eq_neg_one_iff]
  constructor
  · intro he
    have hz : v * (1 + cos (3 * x)) = 0 := by linarith [he]
    linarith [(mul_eq_zero.mp hz).resolve_left hv.ne']
  · intro hc
    rw [hc]
    ring

def butane (b s x : ℝ) : ℝ :=
  b / 3 * (1 + cos (3 * x)) + s * ((1 - cos (4 * x)) / 8 + (1 - cos (2 * x)) / 4)

private theorem harmonic_period (n : ℕ) (x : ℝ) :
    cos (n * (x + 2 * π)) = cos (n * x) := by
  rw [mul_add, cos_add_nat_mul_two_pi]

theorem butane_periodic (b s : ℝ) : Function.Periodic (butane b s) (2 * π) := by
  intro x
  have h2 := harmonic_period 2 x
  have h3 := harmonic_period 3 x
  have h4 := harmonic_period 4 x
  norm_num only [Nat.cast_ofNat] at h2 h3 h4
  unfold butane
  rw [h2, h3, h4]

private theorem butane_slope (b s x : ℝ) :
    HasDerivAt (butane b s) (-(b - s * cos x) * sin (3 * x)) x := by
  have base := ((phase_deriv 3 x).cos.const_add 1).const_mul (b / 3)
  have fourth := ((phase_deriv 4 x).cos.const_sub 1).div_const 8
  have second := ((phase_deriv 2 x).cos.const_sub 1).div_const 4
  apply (base.add ((fourth.add second).const_mul s)).congr_deriv
  have hs := sin_add_sin (4 * x) (2 * x)
  rw [show (4 * x + 2 * x) / 2 = 3 * x by ring, show (4 * x - 2 * x) / 2 = x by ring] at hs
  linear_combination (s / 2) * hs

theorem butane_derivatives (b s x : ℝ) :
    deriv (butane b s) x = -(b - s * cos x) * sin (3 * x) ∧
    deriv (deriv (butane b s)) x =
      -s * sin x * sin (3 * x) - 3 * (b - s * cos x) * cos (3 * x) := by
  refine ⟨(butane_slope b s x).deriv, ?_⟩
  rw [show deriv (butane b s) = _ from funext fun y => (butane_slope b s y).deriv]
  apply HasDerivAt.deriv
  apply (((((Real.hasDerivAt_cos x).const_mul s).const_sub b).neg).mul
    (phase_deriv 3 x).sin).congr_deriv
  simp only [Pi.neg_apply]
  ring

private theorem torque_factor_pos {b s : ℝ} (hs : 0 < s) (hb : s < b) (x : ℝ) :
    0 < b - s * cos x := by
  linarith [mul_le_mul_of_nonneg_left (cos_le_one x) hs.le]

theorem butane_stationary_iff {b s : ℝ} (hs : 0 < s) (hb : s < b) (x : ℝ) :
    deriv (butane b s) x = 0 ↔ ∃ k : ℤ, k * π = 3 * x := by
  rw [(butane_derivatives b s x).1, mul_eq_zero, or_iff_right
    (neg_ne_zero.mpr (torque_factor_pos hs hb x).ne'), sin_eq_zero_iff]

private theorem harmonics (x : ℝ) :
    cos (4 * x) = 2 * (2 * cos x ^ 2 - 1) ^ 2 - 1 := by
  rw [show 4 * x = 2 * (2 * x) by ring, cos_two_mul, cos_two_mul]

/-- The zero of energy is attained exactly at anti modulo a full turn. -/
theorem butane_anti_unique_minimum {b s : ℝ} (hs : 0 < s) (hb : s < b) (x : ℝ) :
    0 ≤ butane b s x ∧ (butane b s x = 0 ↔ ∃ k : ℤ, π + k * (2 * π) = x) := by
  unfold butane
  have h3 : 0 ≤ 1 + cos (3 * x) := by linarith [neg_one_le_cos (3 * x)]
  have h4 := sub_nonneg.mpr (cos_le_one (4 * x))
  have h2 := sub_nonneg.mpr (cos_le_one (2 * x))
  have hp : 0 < b / 3 := by linarith
  have ha := mul_nonneg hp.le h3
  have hc : 0 ≤ (1 - cos (4 * x)) / 8 + (1 - cos (2 * x)) / 4 := by positivity
  have hd := mul_nonneg hs.le hc
  refine ⟨add_nonneg ha hd, ?_⟩
  rw [← Real.cos_eq_neg_one_iff]
  constructor
  · intro he
    have hz₁ : b / 3 * (1 + cos (3 * x)) = 0 := by linarith
    have hz₂ : s * ((1 - cos (4 * x)) / 8 + (1 - cos (2 * x)) / 4) = 0 := by linarith
    have hc₃ := (mul_eq_zero.mp hz₁).resolve_left hp.ne'
    have hc₂ : cos (2 * x) = 1 := by linarith [(mul_eq_zero.mp hz₂).resolve_left hs.ne']
    have hz := (sin_eq_zero_iff_cos_eq.mpr (Or.inl hc₂))
    calc
      cos x = cos (3 * x - 2 * x) := by congr 1; ring
      _ = -1 := by rw [cos_sub, hc₂, hz]; linarith
  · intro hx
    rw [cos_three_mul, harmonics, cos_two_mul, hx]
    ring

private theorem gauche_energy (b s x : ℝ) (hx : cos x = 1 / 2) :
    butane b s x = 9 * s / 16 := by
  rw [butane, cos_three_mul, harmonics, cos_two_mul, hx]
  ring

private theorem gauche_min {b s : ℝ} (hs : 0 < s) (hb : s < b) (x : ℝ)
    (hx : cos x = 1 / 2) : IsLocalMin (butane b s) x := by
  have hc : cos (3 * x) = -1 := by rw [cos_three_mul, hx]; norm_num
  have hz := sin_eq_zero_iff_cos_eq.mpr (Or.inr hc)
  obtain ⟨h, hh⟩ := butane_derivatives b s x
  apply isLocalMin_of_deriv_deriv_pos _ _ (butane_slope b s x).continuousAt
  · rw [hh, hc, hz]
    linarith [torque_factor_pos hs hb x]
  · rw [h, hz, mul_zero]

/-- The two gauche angles are local minima at the same positive energy. -/
theorem butane_gauche_minima {b s : ℝ} (hs : 0 < s) (hb : s < b) :
    IsLocalMin (butane b s) (π / 3) ∧ IsLocalMin (butane b s) (-(π / 3)) ∧
    butane b s (π / 3) = 9 * s / 16 ∧ butane b s (-(π / 3)) = 9 * s / 16 := by
  have hn : cos (-(π / 3)) = 1 / 2 := by rw [cos_neg, cos_pi_div_three]
  exact ⟨gauche_min hs hb _ cos_pi_div_three, gauche_min hs hb _ hn,
    gauche_energy _ _ _ cos_pi_div_three, gauche_energy _ _ _ hn⟩

theorem butane_eclipsed_maxima {b s : ℝ} (hs : 0 < s) (hb : s < b)
    (x : ℝ) (hx : cos (3 * x) = 1) : IsLocalMax (butane b s) x := by
  have hz := sin_eq_zero_iff_cos_eq.mpr (Or.inl hx)
  obtain ⟨h, hh⟩ := butane_derivatives b s x
  apply isLocalMax_of_deriv_deriv_neg _ _ (butane_slope b s x).continuousAt
  · rw [hh, hx, hz]
    linarith [torque_factor_pos hs hb x]
  · rw [h, hz, mul_zero]

/-- In order: anti, gauche plus, gauche minus. Energies are per mole. -/
def rotamerEnergy (b s : ℝ) : Fin 3 → ℝ :=
  ![butane b s π, butane b s (π / 3), butane b s (-(π / 3))]

def population (b s R T : ℝ) : Fin 3 → ℝ :=
  boltz (1 / (R * T)) (rotamerEnergy b s)

theorem populations_sum_one (b s : ℝ) {R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    population b s R T 0 + population b s R T 1 + population b s R T 2 = 1 := by
  simpa [population, Fin.sum_univ_three, add_assoc] using
    boltz_sum_one (1 / (R * T)) (rotamerEnergy b s) (by positivity)

theorem anti_to_gauche_ratio (b s : ℝ) {R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    population b s R T 0 / population b s R T 1 =
      exp (-(butane b s π - butane b s (π / 3)) / (R * T)) := by
  rw [population, boltz_ratio _ _ (by positivity)]
  congr 1
  change -(1 / (R * T) * (butane b s π - butane b s (π / 3))) = _
  ring

theorem gauche_populations_equal (b s R T : ℝ) :
    population b s R T 1 = population b s R T 2 := by
  have hn : cos (-(π / 3)) = 1 / 2 := by rw [cos_neg, cos_pi_div_three]
  unfold population boltz
  change exp (-(1 / (R * T) * butane b s (π / 3))) / _ =
    exp (-(1 / (R * T) * butane b s (-(π / 3)))) / _
  rw [gauche_energy _ _ _ cos_pi_div_three, gauche_energy _ _ _ hn]

theorem total_gauche_to_anti_ratio {b s R T : ℝ} (hs : 0 < s) (hb : s < b)
    (hR : 0 < R) (hT : 0 < T) :
    (population b s R T 1 + population b s R T 2) / population b s R T 0 =
      2 * exp (-(9 * s / 16) / (R * T)) := by
  have ha := (butane_anti_unique_minimum hs hb π).2.mpr ⟨0, by simp⟩
  rw [← gauche_populations_equal, add_div, ← two_mul, population,
    boltz_ratio _ _ (by positivity)]
  change 2 * exp (-(1 / (R * T) * (butane b s (π / 3) - butane b s π))) = _
  rw [ha, gauche_energy _ _ _ cos_pi_div_three]
  congr 2
  ring

/-- Positive barrier, resolved rotamer wells, and their thermal population ratio. -/
theorem modelAssumptions_bridge (m : ModelAssumptions) :
    0 < deriv (deriv (ethane m.ethaneBarrier)) 0 ∧
    IsLocalMin (butane m.torqueScale m.splitting) (π / 3) ∧
    let p := population m.torqueScale m.splitting m.gasConstant m.temperature
    (p 1 + p 2) / p 0 = 2 * exp (-(9 * m.splitting / 16) / (m.gasConstant * m.temperature)) := by
  exact ⟨(ethane_stationary_curvature m.barrier_pos 0).2.1 (by simp),
    (butane_gauche_minima m.splitting_pos m.splitting_lt).1,
    total_gauche_to_anti_ratio m.splitting_pos m.splitting_lt m.gasConstant_pos
      m.temperature_pos⟩

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨{
    ethaneBarrier := 1
    barrier_pos := zero_lt_one
    torqueScale := 2
    splitting := 1
    splitting_pos := zero_lt_one
    splitting_lt := by norm_num
    gasConstant := 1
    gasConstant_pos := zero_lt_one
    temperature := 1
    temperature_pos := zero_lt_one }⟩

end ChemPaperLib.OrganicAndInorganic.AlkaneConformationalAnalysis
