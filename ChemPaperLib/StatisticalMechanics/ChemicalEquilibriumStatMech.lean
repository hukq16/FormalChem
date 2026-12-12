import ChemPaperLib.StatisticalMechanics.RigidRotor
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Ideal gas chemical equilibrium

The concentration convention uses number densities in a fixed volume unit.
The single-molecule partition function is referenced to its ground energy.
For independent indistinguishable molecules the occupation weights carry
the Gibbs factorial. Chemical equilibrium is zero reaction affinity.
-/

namespace ChemPaperLib.StatisticalMechanics.ChemicalEquilibriumStatMech

noncomputable section
open MeasureTheory
open scoped BigOperators
open ChemPaperLib.StatisticalMechanics.RigidRotor (rotPartitionClassical)

def grandPartition (x : ℝ) : ℝ := ∑' n : ℕ, x ^ n / n.factorial

/-- Mean particle count from the normalized grand canonical weights. -/
def meanOccupation (x : ℝ) : ℝ :=
  (∑' n : ℕ, (n : ℝ) * (x ^ n / n.factorial)) / grandPartition x

def density (V β q E μ : ℝ) : ℝ :=
  meanOccupation (q * Real.exp (β * (μ - E))) / V

theorem grandPartition_eq_exp (x : ℝ) : grandPartition x = Real.exp x := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rfl

theorem meanOccupation_eq (x : ℝ) : meanOccupation x = x := by
  let w (n : ℕ) := (n : ℝ) * (x ^ n / n.factorial)
  have shift (n : ℕ) : w (n + 1) = x * (x ^ n / n.factorial) := by
    simp only [w, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have hs : Summable w := (summable_nat_add_iff 1).mp (by
    simpa only [shift] using (Real.summable_pow_div_factorial x).mul_left x)
  change (∑' n, w n) / grandPartition x = x
  rw [hs.tsum_eq_zero_add]
  simp only [shift, tsum_mul_left, show w 0 = 0 by simp [w], zero_add]
  change x * grandPartition x / grandPartition x = x
  rw [grandPartition_eq_exp]
  exact mul_div_cancel_right₀ _ (Real.exp_ne_zero _)

theorem density_eq (V β q E μ : ℝ) :
    density V β q E μ = q / V * Real.exp (β * μ - β * E) := by
  rw [density, meanOccupation_eq, mul_sub]
  ring

private theorem exp_int (x : ℝ) (n : ℤ) : Real.exp (n * x) = Real.exp x ^ n := by
  cases n with
  | ofNat n => simpa using Real.exp_nat_mul x n
  | negSucc n =>
    rw [Int.cast_negSucc, neg_mul, Real.exp_neg, zpow_negSucc]
    congr 1
    simpa using Real.exp_nat_mul x (n + 1)

variable {ι : Type*} [Fintype ι]

/-- At zero affinity the equilibrium density quotient contains only molecular data. -/
theorem equilibrium_density_product (V β : ℝ) (ν : ι → ℤ) (q E μ : ι → ℝ)
    (balance : ∑ i, (ν i : ℝ) * μ i = 0) :
    (∏ i, density V β (q i) (E i) (μ i) ^ ν i) =
      (∏ i, (q i / V) ^ ν i) * Real.exp (-β * ∑ i, (ν i : ℝ) * E i) := by
  simp only [density_eq, mul_zpow, Finset.prod_mul_distrib, ← exp_int, ← Real.exp_sum]
  congr 2
  calc
    _ = β * (∑ i, (ν i : ℝ) * μ i) - β * (∑ i, (ν i : ℝ) * E i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [balance]; ring

/-- Phase space integral for three independent Cartesian momentum coordinates. -/
def translation (V h β m : ℝ) : ℝ :=
  V * ((∫ p : ℝ, Real.exp (-(β / (2 * m)) * p ^ 2)) / h) ^ 3

def wavelength (h β m : ℝ) : ℝ := h / Real.sqrt (2 * Real.pi * m / β)

theorem translation_gaussian {β m : ℝ} (V h : ℝ) (hb : 0 < β) (hm : 0 < m) :
    translation V h β m = V * (Real.sqrt (2 * Real.pi * m / β) / h) ^ 3 := by
  rw [translation, integral_gaussian]
  congr 4
  field_simp

theorem translation_wavelength {β m : ℝ} (V h : ℝ) (hb : 0 < β) (hm : 0 < m) :
    translation V h β m = V / wavelength h β m ^ 3 := by
  rw [translation_gaussian V h hb hm, wavelength]
  simp [div_eq_mul_inv, mul_pow, mul_comm]

theorem wavelength_ratio_cubed {V h β a b : ℝ} (hV : 0 < V) (hh : 0 < h)
    (hb : 0 < β) (ha : 0 < a) (hc : 0 < b) :
    translation V h β a / translation V h β b =
      (wavelength h β b / wavelength h β a) ^ 3 := by
  rw [translation_wavelength V h hb ha, translation_wavelength V h hb hc]
  simp only [wavelength, div_pow]
  field_simp

private theorem gaussian_mass {β m : ℝ} (V h : ℝ) (hb : 0 < β) (hm : 0 < m) :
    translation V h β m = V * (Real.sqrt (2 * Real.pi / β) / h) ^ 3 * Real.sqrt m ^ 3 := by
  rw [translation_gaussian V h hb hm,
    show 2 * Real.pi * m / β = (2 * Real.pi / β) * m by ring,
    Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi / β)]
  ring

theorem translation_mass_ratio {V h β a b : ℝ} (hV : 0 < V) (hh : 0 < h)
    (hb : 0 < β) (ha : 0 < a) (hc : 0 < b) :
    translation V h β a / translation V h β b = (a / b) ^ (3 / 2 : ℝ) := by
  rw [gaussian_mass V h hb ha, gaussian_mass V h hb hc,
    show (3 / 2 : ℝ) = 1 / 2 * (3 : ℕ) by norm_num,
    Real.rpow_mul (by positivity), ← Real.sqrt_eq_rpow, Real.rpow_natCast,
    Real.sqrt_div ha.le]
  have hp : 0 < Real.sqrt (2 * Real.pi / β) := by positivity
  field_simp

theorem wavelength_exponent_counterexample :
    translation 1 1 (2 * Real.pi) 16 / translation 1 1 (2 * Real.pi) 1 ≠
      (wavelength 1 (2 * Real.pi) 1 / wavelength 1 (2 * Real.pi) 16) ^ (3 / 2 : ℝ) := by
  have hb : 0 < 2 * Real.pi := by positivity
  rw [wavelength_ratio_cubed (by norm_num) (by norm_num) hb (by norm_num) (by norm_num)]
  have scale (m : ℝ) : 2 * Real.pi * m / (2 * Real.pi) = m := by field_simp
  simp only [wavelength, scale]
  rw [show (3 / 2 : ℝ) = 1 / 2 * (3 : ℕ) by norm_num, Real.rpow_mul (by positivity),
    ← Real.sqrt_eq_rpow, Real.rpow_natCast]
  norm_num

/-- Independent internal modes have product weights; translation is already integrated. -/
theorem separable_state_sum {R W G : Type*} [Fintype R] [Fintype W] [Fintype G]
    (t : ℝ) (r : R → ℝ) (w : W → ℝ) (g : G → ℝ) :
    (∑ i, ∑ j, ∑ k, t * r i * w j * g k) =
      t * (∑ i, r i) * (∑ j, w j) * (∑ k, g k) := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

/-- Two molecules on each side, indexed by the same two slots. -/
theorem exchange_partition_ratio (V β : ℝ) (hV : 0 < V)
    (qp qr ep er up ur : Fin 2 → ℝ) (hr : ∀ i, 0 < qr i)
    (balance : up 0 + up 1 = ur 0 + ur 1) :
    (∏ i, density V β (qp i) (ep i) (up i)) / (∏ i, density V β (qr i) (er i) (ur i)) =
      ((∏ i, qp i) / ∏ i, qr i) * Real.exp (-β * ((ep 0 + ep 1) - (er 0 + er 1))) := by
  simp only [Fin.prod_univ_two, density_eq]
  have hex : Real.exp (β * up 0 - β * ep 0) * Real.exp (β * up 1 - β * ep 1) =
      Real.exp (-β * (ep 0 + ep 1 - (er 0 + er 1))) *
      (Real.exp (β * ur 0 - β * er 0) * Real.exp (β * ur 1 - β * er 1)) := by
    simp only [← Real.exp_add]
    congr 1
    linear_combination β * balance
  have h0 := hr 0
  have h1 := hr 1
  field_simp
  simp only [mul_sub, neg_mul, neg_sub, sub_neg_eq_add] at hex ⊢
  ring_nf at hex ⊢
  linear_combination (qp 0 * qp 1) * hex

/-- Classical linear rotor with rotational temperature c/I in fixed units. -/
structure RotorSpecies where
  mass : ℝ
  inertia : ℝ
  symmetry : ℕ
  vibrational : ℝ
  electronic : ℝ

def rotorMolecule (V h β T c : ℝ) (s : RotorSpecies) : ℝ :=
  translation V h β s.mass * rotPartitionClassical T s.symmetry (c / s.inertia) *
    s.vibrational * s.electronic

theorem rotorMolecule_factors {β : ℝ} (V h T c : ℝ) (s : RotorSpecies)
    (hb : 0 < β) (hm : 0 < s.mass) :
    rotorMolecule V h β T c s =
      (V * (Real.sqrt (2 * Real.pi / β) / h) ^ 3 * (T / c)) *
      (Real.sqrt s.mass ^ 3 * s.inertia / s.symmetry) * (s.vibrational * s.electronic) := by
  rw [rotorMolecule, gaussian_mass V h hb hm, rotPartitionClassical]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- Inertia includes reduced-mass dependence at fixed bond geometry. -/
def mechanicalFactor (s : RotorSpecies) : ℝ := Real.sqrt s.mass ^ 3 * s.inertia / s.symmetry

theorem isotope_mechanical_reduction {V h β T c : ℝ} (hV : 0 < V) (hh : 0 < h)
    (hb : 0 < β) (hT : 0 < T) (hc : 0 < c) (p r : Fin 2 → RotorSpecies)
    (hp : ∀ i, 0 < (p i).mass) (hr : ∀ i, 0 < (r i).mass)
    (modes : (∏ i, (p i).vibrational * (p i).electronic) =
      ∏ i, (r i).vibrational * (r i).electronic)
    (hn : (∏ i, (r i).vibrational * (r i).electronic) ≠ 0) :
    (∏ i, rotorMolecule V h β T c (p i)) / (∏ i, rotorMolecule V h β T c (r i)) =
      (∏ i, mechanicalFactor (p i)) / ∏ i, mechanicalFactor (r i) := by
  let C := V * (Real.sqrt (2 * Real.pi / β) / h) ^ 3 * (T / c)
  have hC : 0 < C := by dsimp [C]; positivity
  have split (s : Fin 2 → RotorSpecies) (hs : ∀ i, 0 < (s i).mass) :
      (∏ i, rotorMolecule V h β T c (s i)) =
      C ^ 2 * (∏ i, mechanicalFactor (s i)) * (∏ i, (s i).vibrational * (s i).electronic) := by
    simp only [Fin.prod_univ_two, rotorMolecule_factors V h T c _ hb (hs _),
      mechanicalFactor, C]
    ring
  rw [split p hp, split r hr, modes, mul_div_mul_right _ _ hn,
    mul_div_mul_left _ _ (pow_ne_zero _ hC.ne')]


/-- Even with identical mechanical factors an uncancelled vibrational factor changes the ratio. -/
private theorem vibrational_counterexample :
    let p : RotorSpecies := ⟨1, 1, 1, 2, 1⟩
    let r : RotorSpecies := ⟨1, 1, 1, 1, 1⟩
    rotorMolecule 1 1 1 1 1 p ^ 2 / rotorMolecule 1 1 1 1 1 r ^ 2 = 4 ∧
      mechanicalFactor p ^ 2 / mechanicalFactor r ^ 2 = 1 := by
  dsimp only
  rw [rotorMolecule_factors _ _ _ _ _ zero_lt_one zero_lt_one,
    rotorMolecule_factors _ _ _ _ _ zero_lt_one zero_lt_one]
  norm_num [mechanicalFactor]
  have h : 0 < Real.sqrt (2 * Real.pi) := by positivity
  field_simp
  norm_num

theorem diatomic_mass_factor (s : RotorSpecies) (a b length : ℝ)
    (hm : s.mass = a + b) (hi : s.inertia = a * b / (a + b) * length ^ 2) :
    mechanicalFactor s = Real.sqrt (a + b) ^ 3 * (a * b / (a + b)) *
      length ^ 2 / s.symmetry := by
  rw [mechanicalFactor, hm, hi]
  ring

theorem ground_energy_cancels {β ep er : ℝ} (hb : 0 < β) :
    Real.exp (-β * (ep - er)) = 1 ↔ ep = er := by
  simp [Real.exp_eq_one_iff, hb.ne', sub_eq_zero]

structure ModelAssumptions where
  volume : ℝ
  actionUnit : ℝ
  beta : ℝ
  mass : ℝ
  volume_pos : 0 < volume
  actionUnit_pos : 0 < actionUnit
  beta_pos : 0 < beta
  mass_pos : 0 < mass

private theorem model_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨1, 1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one⟩⟩

theorem modelAssumptions_bridge (s : ModelAssumptions) :
    0 < translation s.volume s.actionUnit s.beta s.mass ∧
    translation s.volume s.actionUnit s.beta s.mass =
      s.volume / wavelength s.actionUnit s.beta s.mass ^ 3 := by
  refine ⟨?_, translation_wavelength _ _ s.beta_pos s.mass_pos⟩
  rw [translation_gaussian _ _ s.beta_pos s.mass_pos]
  exact mul_pos s.volume_pos (pow_pos (div_pos (Real.sqrt_pos.2
    (div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) s.mass_pos) s.beta_pos))
    s.actionUnit_pos) _)

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  model_nonempty

end ChemPaperLib.StatisticalMechanics.ChemicalEquilibriumStatMech
