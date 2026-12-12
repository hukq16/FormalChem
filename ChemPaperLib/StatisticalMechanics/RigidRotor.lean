import ChemPaperLib.StatisticalMechanics.Equipartition
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic

/-!
# Rigid rotor partition function, symmetry number and rotational heat capacity

A linear rotor has levels `theta * J * (J + 1)` in temperature units with degeneracy `2 * J + 1`,
so its exact quantum partition function is the level sum over `J`. The mean rotational energy and
the rotational heat capacity are obtained from that same sum, the heat capacity being the energy
variance divided by the square of the temperature, and it is exactly the temperature derivative of
the mean rotational energy: differentiating the level sum reproduces the variance of the level
distribution. The heat capacity vanishes exponentially at low temperature, overshoots the classical
value of one gas constant near the rotational temperature and approaches it from above at high
temperature, while the partition function itself approaches the classical expression temperature
over rotational temperature. The symmetry number divides the partition function and lowers the
rotational entropy by the logarithm of that number, the classical heat capacity equals one gas
constant and is positive, and the classical two-degree-of-freedom energy matches the equipartition
value. Centrifugal distortion, internal rotation and nuclear-spin statistics lie outside these
statements.
-/

namespace ChemPaperLib.StatisticalMechanics.RigidRotor

noncomputable section
open Filter Topology

/-- Height of the rotational energy ladder in temperature units, `h ^ 2 / (8 * pi ^ 2 * I * k)`. -/
noncomputable def rotationalTemperature (h I k : ℝ) : ℝ := h ^ 2 / (8 * Real.pi ^ 2 * I * k)

/-- Rotational energy of level `J` in temperature units. -/
def rotorLevel (theta : ℝ) (J : ℕ) : ℝ := theta * ((J : ℝ) * ((J : ℝ) + 1))

/-- Degeneracy of the rotational level `J`. -/
def rotorDegeneracy (J : ℕ) : ℝ := 2 * (J : ℝ) + 1

/-- Boltzmann weight of the rotational level `J`. -/
noncomputable def rotorWeight (theta T : ℝ) (J : ℕ) : ℝ :=
  rotorDegeneracy J * Real.exp (-(rotorLevel theta J / T))

/-- Exact quantum rotational partition function of a linear rotor. -/
noncomputable def rotPartitionQuantum (theta T : ℝ) : ℝ := ∑' J, rotorWeight theta T J

/-- Mean rotational energy in temperature units, obtained from the level sum. -/
noncomputable def rotEnergyQuantum (theta T : ℝ) : ℝ :=
  (∑' J, rotorLevel theta J * rotorWeight theta T J) / rotPartitionQuantum theta T

/-- Energy variance of the rotational level distribution, the fluctuation form of the heat
capacity. -/
noncomputable def rotEnergyVariance (theta T : ℝ) : ℝ :=
  (∑' J, rotorLevel theta J ^ 2 * rotorWeight theta T J) / rotPartitionQuantum theta T -
    rotEnergyQuantum theta T ^ 2

/-- Rotational heat capacity in units of the gas constant, the energy variance divided by the
square of the temperature. -/
noncomputable def rotHeatCapacityOverR (theta T : ℝ) : ℝ := rotEnergyVariance theta T / T ^ 2

/-- High-temperature rotational partition function of a linear rotor with symmetry number
`sigma`. -/
def rotPartitionClassical (T sigma theta : ℝ) : ℝ := T / (sigma * theta)

/-- Molar rotational entropy per gas constant of the classical partition function. -/
noncomputable def rotEntropyOverR (T sigma theta : ℝ) : ℝ :=
  Real.log (rotPartitionClassical T sigma theta) + 1

/-- Classical rotational energy obtained by differentiating the logarithm of the classical
partition function. -/
noncomputable def rotClassicalEnergy (sigma theta T : ℝ) : ℝ :=
  T ^ 2 * deriv (fun s => Real.log (rotPartitionClassical s sigma theta)) T

/-- Classical rotational heat capacity in units of the gas constant, the temperature derivative of
the classical energy. -/
noncomputable def rotClassicalHeatCapacityOverR (sigma theta T : ℝ) : ℝ :=
  deriv (fun s => rotClassicalEnergy sigma theta s) T

/-- Molar classical rotational heat capacity. -/
noncomputable def rotClassicalHeatCapacity (R sigma theta T : ℝ) : ℝ :=
  R * rotClassicalHeatCapacityOverR sigma theta T

/-- Rotational energy per molecule from the two classical rotational degrees of freedom. -/
noncomputable def rotationalEnergyPerMolecule (k T : ℝ) : ℝ :=
  ChemPaperLib.StatisticalMechanics.Equipartition.dofEnergy k T 1 +
    ChemPaperLib.StatisticalMechanics.Equipartition.dofEnergy k T 1

/-- Data for a linear rigid rotor with a distinguished molecular frame. -/
structure ModelAssumptions where
  T : ℝ
  T_pos : 0 < T
  theta : ℝ
  theta_pos : 0 < theta
  sigma : ℕ
  sigma_pos : 0 < sigma
  R : ℝ
  R_pos : 0 < R

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨1, one_pos, 1, one_pos, 1, one_pos, 1, one_pos⟩⟩

theorem rotorLevel_zero (theta : ℝ) : rotorLevel theta 0 = 0 := by
  simp [rotorLevel]

theorem rotorLevel_strictMono {theta : ℝ} (ht : 0 < theta) : StrictMono (rotorLevel theta) := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold rotorLevel
  push_cast
  apply mul_lt_mul_of_pos_left _ ht
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem rotorWeight_pos {theta T : ℝ} (ht : 0 < theta) (hT : 0 < T) (J : ℕ) :
    0 < rotorWeight theta T J := by
  have hlevel : 0 ≤ rotorLevel theta J := by unfold rotorLevel; positivity
  have hden := Real.one_le_exp (div_nonneg hlevel hT.le)
  rw [rotorWeight, Real.exp_neg]
  exact mul_pos (by unfold rotorDegeneracy; positivity) (inv_pos.mpr (zero_lt_one.trans_le hden))

private def ladder (n : ℕ) : ℝ := (n : ℝ) * (n + 1)
private def kernel (k : ℕ) (x : ℝ) : ℝ := x ^ k * Real.exp (-x)
/-- Unnormalized moment of the energy in units of temperature. -/
private def moment (k : ℕ) (a : ℝ) : ℝ :=
  ∑' n, rotorDegeneracy n * kernel k (a * ladder n)

private theorem ladder_nonneg (n : ℕ) : 0 ≤ ladder n := by unfold ladder; positivity

private theorem kernel_bound (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    kernel k x ≤ (2 ^ k * (k.factorial : ℝ)) * Real.exp (-x / 2) := by
  have hf : (0 : ℝ) < k.factorial := by positivity
  have h := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (x / 2) (show 0 ≤ x / 2 by positivity) k)
  rw [div_pow, div_le_iff₀ (by positivity)] at h
  calc
    _ ≤ (Real.exp (x / 2) * k.factorial * 2 ^ k) * Real.exp (-x) :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = _ := by
      rw [show -x / 2 = x / 2 + -x by ring, Real.exp_add]
      ring

private theorem moment_majorant (k : ℕ) {b a : ℝ} (hb : 0 < b) (ha : b ≤ a) (n : ℕ) :
    ‖rotorDegeneracy n * kernel k (a * ladder n)‖ ≤
      (2 ^ k * (k.factorial : ℝ)) * (rotorDegeneracy n * Real.exp (-b / 2) ^ n) := by
  have hn := ladder_nonneg n
  have hd : 0 ≤ rotorDegeneracy n := by unfold rotorDegeneracy; positivity
  have hx := mul_nonneg (hb.le.trans ha) hn
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ rotorDegeneracy n * kernel k (a * ladder n) from mul_nonneg hd (mul_nonneg (pow_nonneg hx k) (Real.exp_pos _).le))]
  have hel : b * (n : ℝ) ≤ a * ladder n := by
    refine (mul_le_mul_of_nonneg_left ?_ hb.le).trans (mul_le_mul_of_nonneg_right ha hn)
    unfold ladder
    nlinarith [sq_nonneg (n : ℝ)]
  calc
    _ ≤ rotorDegeneracy n * ((2 ^ k * (k.factorial : ℝ)) * Real.exp (-(a * ladder n) / 2)) :=
      mul_le_mul_of_nonneg_left (kernel_bound k hx) hd
    _ ≤ rotorDegeneracy n * ((2 ^ k * (k.factorial : ℝ)) * Real.exp (-b / 2) ^ n) := by
      gcongr
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by linarith)
    _ = _ := by ring

private theorem majorant_summable (k : ℕ) {b : ℝ} (hb : 0 < b) :
    Summable (fun n : ℕ => (2 ^ k * (k.factorial : ℝ)) *
      (rotorDegeneracy n * Real.exp (-b / 2) ^ n)) := by
  let r := Real.exp (-b / 2)
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    linarith
  have h := ((summable_pow_mul_geometric_of_norm_lt_one 1 hr).mul_left 2).add
    (summable_geometric_of_norm_lt_one hr)
  apply Summable.mul_left
  exact h.congr fun n => by simp [rotorDegeneracy, r]; ring

private theorem moment_summable (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Summable (fun n => rotorDegeneracy n * kernel k (a * ladder n)) :=
  (majorant_summable k ha).of_norm_bounded (moment_majorant k ha le_rfl)

private theorem scaled_term (k : ℕ) (theta T : ℝ) (n : ℕ) :
    rotorDegeneracy n * kernel k (theta / T * ladder n) =
      (rotorLevel theta n / T) ^ k * rotorWeight theta T n := by
  simp only [kernel, rotorWeight, rotorLevel, ladder]
  rw [show theta / T * ((n : ℝ) * (n + 1)) = theta * (n * (n + 1)) / T by ring]
  ring

private theorem raw_summable (k : ℕ) {theta T : ℝ} (ht : 0 < theta) (hT : 0 < T) :
    Summable (fun n => rotorLevel theta n ^ k * rotorWeight theta T n) := by
  apply ((moment_summable k (div_pos ht hT)).mul_left (T ^ k)).congr
  intro n
  rw [scaled_term, div_pow]
  field_simp

theorem rotorWeight_summable {theta T : ℝ} (ht : 0 < theta) (hT : 0 < T) :
    Summable (rotorWeight theta T) := by
  simpa using raw_summable 0 ht hT

theorem rotPartitionQuantum_pos {theta T : ℝ} (ht : 0 < theta) (hT : 0 < T) :
    0 < rotPartitionQuantum theta T := by
  exact (rotorWeight_summable ht hT).tsum_pos (fun n => (rotorWeight_pos ht hT n).le) 0
    (rotorWeight_pos ht hT 0)

theorem rotPartitionQuantum_strictMono_temperature {theta T1 T2 : ℝ} (ht : 0 < theta) (hT1 : 0 < T1)
    (hT : T1 < T2) :
    rotPartitionQuantum theta T1 < rotPartitionQuantum theta T2 := by
  apply Summable.tsum_lt_tsum (i := 1) _ _ (rotorWeight_summable ht hT1) (rotorWeight_summable ht (hT1.trans hT))
  · intro n
    unfold rotorWeight rotorDegeneracy
    gcongr
    exact mul_nonneg ht.le (ladder_nonneg n)
  · unfold rotorWeight rotorDegeneracy
    gcongr
    unfold rotorLevel
    positivity

theorem rotationalEnergy_eq_equipartition {k T : ℝ} (hk : 0 < k) (hT : 0 < T) :
    rotationalEnergyPerMolecule k T = k * T := by
  rw [rotationalEnergyPerMolecule, Equipartition.equipartition_per_degree hk hT zero_lt_one]
  ring

open MeasureTheory Set

/-- The interval between two consecutive squared mesh points has length
`s² (2n + 1)`, exactly the scaled degeneracy of level `n`. -/
private def bin (s y : ℝ) : ℕ := ⌊Real.sqrt y / s⌋₊

private def cell (s : ℝ) (n : ℕ) : Set ℝ :=
  Ico ((s * n) ^ 2) ((s * (n + 1)) ^ 2)

private theorem mem_cell {s y : ℝ} (hs : 0 < s) (n : ℕ) :
    y ∈ cell s n ↔ 0 ≤ y ∧ bin s y = n := by
  have h0 : 0 ≤ s * n := by positivity
  have h1 : 0 ≤ s * ((n : ℝ) + 1) := by positivity
  change ( (s * n) ^ 2 ≤ y ∧ y < (s * (n + 1)) ^ 2) ↔ _
  rw [bin, Nat.floor_eq_iff (div_nonneg (Real.sqrt_nonneg _) hs.le),
    le_div_iff₀ hs, div_lt_iff₀ hs, mul_comm (n : ℝ) s, mul_comm ((n : ℝ) + 1) s]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hy := (sq_nonneg _).trans hlo
    exact ⟨hy, (Real.le_sqrt h0 hy).mpr hlo, (Real.sqrt_lt hy h1).mpr hhi⟩
  · rintro ⟨hy, hlo, hhi⟩
    exact ⟨(Real.le_sqrt h0 hy).mp hlo, (Real.sqrt_lt hy h1).mp hhi⟩

private def meshEnergy (s y : ℝ) : ℝ := s ^ 2 * ladder (bin s y)

private theorem mesh_measurable (k : ℕ) (s : ℝ) : Measurable (fun y => kernel k (meshEnergy s y)) := by
  exact (measurable_of_countable (f := fun n => kernel k (s ^ 2 * ladder n))).comp
    ((Real.continuous_sqrt.measurable.div_const s).nat_floor)

private theorem mesh_bounds {s y : ℝ} (hs : 0 < s) :
    s * bin s y ≤ Real.sqrt y ∧ Real.sqrt y < s * bin s y + s := by
  have hlo := (le_div_iff₀ hs).mp (Nat.floor_le (div_nonneg (Real.sqrt_nonneg y) hs.le))
  have hhi := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one (Real.sqrt y / s))
  unfold bin
  constructor <;> linarith

private theorem mesh_limit {y : ℝ} (hy : 0 ≤ y) :
    Tendsto (fun s => meshEnergy s y) (𝓝[>] 0) (𝓝 y) := by
  have hz : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hx : Tendsto (fun s => s * (bin s y : ℝ)) (𝓝[>] 0) (𝓝 (Real.sqrt y)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun s : ℝ => Real.sqrt y - s)
      (h := fun _ : ℝ => Real.sqrt y) (by simpa using tendsto_const_nhds.sub hz) tendsto_const_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      linarith [(mesh_bounds (y := y) hs).2]
    · filter_upwards [self_mem_nhdsWithin] with s hs using (mesh_bounds hs).1
  have h := hx.mul (hx.add hz)
  simpa only [add_zero, ← sq, Real.sq_sqrt hy] using h.congr
    (fun s => (show s * (bin s y : ℝ) * (s * bin s y + s) = meshEnergy s y by
      unfold meshEnergy ladder; ring))

/-- An integrable exponential bound uniform over mesh widths at most one. -/
private def envelope (k : ℕ) (y : ℝ) : ℝ :=
  (2 ^ k * (k.factorial : ℝ) * Real.exp 1) * Real.exp (-(1 / 4) * y)

private theorem envelope_integrable (k : ℕ) : IntegrableOn (envelope k) (Ici 0) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 4 : ℝ) < 0) 0).const_mul _

private theorem mesh_dominated (k : ℕ) {s y : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hy : 0 ≤ y) :
    ‖kernel k (meshEnergy s y)‖ ≤ envelope k y := by
  let x := s * (bin s y : ℝ)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hsqr := Real.sq_sqrt hy
  have hu : meshEnergy s y = x * (x + s) := by unfold meshEnergy x ladder; ring
  have hxs : Real.sqrt y ≤ x + 1 := le_trans (mesh_bounds hs).2.le (by dsimp [x]; linarith)
  have hyx := mul_self_le_mul_self (Real.sqrt_nonneg y) hxs
  have he : -(meshEnergy s y) / 2 ≤ 1 + -(1 / 4) * y := by
    rw [hu]
    nlinarith [sq_nonneg (x-1), mul_nonneg hx hs.le]
  have hpos : 0 ≤ meshEnergy s y := by rw [hu]; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ kernel k (meshEnergy s y) by unfold kernel; positivity)]
  refine (kernel_bound k hpos).trans ?_
  unfold envelope
  rw [mul_assoc (2 ^ k * (k.factorial : ℝ)), ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)

private theorem mesh_integral (k : ℕ) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    (∫ y in Ici (0 : ℝ), kernel k (meshEnergy s y)) = s ^ 2 * moment k (s ^ 2) := by
  have hcover : ⋃ n, cell s n = Ici 0 := by
    ext y
    simp only [mem_iUnion, mem_cell hs, mem_Ici]
    exact ⟨fun ⟨_, hy, _⟩ => hy, fun hy => ⟨_, hy, rfl⟩⟩
  have hdis : Pairwise (fun i j => Disjoint (cell s i) (cell s j)) := by
    intro m n hmn
    apply disjoint_left.mpr
    intro y hm hn
    exact hmn (((mem_cell hs m).mp hm).2.symm.trans ((mem_cell hs n).mp hn).2)
  have hi : IntegrableOn (fun y => kernel k (meshEnergy s y)) (⋃ n, cell s n) := by
    rw [hcover]
    apply (envelope_integrable k).mono' (mesh_measurable k s).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy using mesh_dominated k hs hs1 hy
  rw [← hcover, integral_iUnion (s := cell s) (fun _ => measurableSet_Ico) hdis hi, moment, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hwidth : (s * (n : ℝ)) ^ 2 ≤ (s * (n + 1)) ^ 2 := by gcongr; linarith
  calc
    _ = ∫ _ : ℝ in cell s n, kernel k (s ^ 2 * ladder n) := by
      apply setIntegral_congr_fun measurableSet_Ico
      intro y hy
      change kernel k (s^2 * ladder (bin s y)) = kernel k (s^2 * ladder n)
      rw [((mem_cell hs n).mp hy).2]
    _ = _ := by
      rw [setIntegral_const, cell, Real.volume_real_Ico_of_le hwidth, smul_eq_mul]
      unfold rotorDegeneracy
      ring

private theorem moment_mesh_limit (k : ℕ) :
    Tendsto (fun s : ℝ => s ^ 2 * moment k (s ^ 2)) (𝓝[>] 0) (𝓝 (k.factorial : ℝ)) := by
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ici 0))
    (l := 𝓝[>] (0 : ℝ)) (F := fun s y => kernel k (meshEnergy s y)) (f := kernel k)
    (envelope k) (.of_forall fun s => (mesh_measurable k s).aestronglyMeasurable)
    (by
      filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
        with s hs hs1
      filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy using mesh_dominated k hs hs1.le hy)
    (envelope_integrable k) (by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
      exact (show Continuous (kernel k) by unfold kernel; fun_prop).continuousAt.tendsto.comp
        (mesh_limit hy))
  have hgamma : (∫ y in Ici (0 : ℝ), kernel k y) = k.factorial := by
    rw [integral_Ici_eq_integral_Ioi]
    simpa [kernel, Real.Gamma_nat_eq_factorial] using
      (integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := (k:ℝ)) (b := 1)
        zero_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) k]) zero_lt_one)
  rw [hgamma] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with s hs hs1 using mesh_integral k hs hs1.le

private theorem high_moment (k : ℕ) {theta : ℝ} (ht : 0 < theta) :
    Tendsto (fun T : ℝ => theta / T * moment k (theta / T)) atTop (𝓝 (k.factorial : ℝ)) := by
  have ha : Tendsto (fun T : ℝ => theta / T) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul theta
  have hs : Tendsto (fun T : ℝ => Real.sqrt (theta / T)) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto _).comp ha, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT using Real.sqrt_pos.mpr (div_pos ht hT)
  apply ((moment_mesh_limit k).comp hs).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  simp [Real.sq_sqrt (div_pos ht hT).le]

private theorem moment_eq (k : ℕ) (theta T : ℝ) :
    moment k (theta / T) = (∑' n, rotorLevel theta n ^ k * rotorWeight theta T n) / T ^ k := by
  unfold moment
  simp_rw [scaled_term, div_pow]
  rw [← tsum_div_const]
  exact tsum_congr fun n => by ring

private theorem partition_moment (theta T : ℝ) :
    moment 0 (theta / T) = rotPartitionQuantum theta T := by
  simp [moment_eq, rotPartitionQuantum]

/-- The quantum partition function divided by the classical expression tends to one. -/
theorem rotPartitionQuantum_tendsto_classical {theta : ℝ} (ht : 0 < theta) :
    Tendsto (fun T => rotPartitionQuantum theta T * theta / T) atTop (nhds 1) := by
  simpa [partition_moment, div_mul_eq_mul_div, mul_comm] using high_moment 0 ht

private theorem capacity_moments {theta T : ℝ} (ht : 0 < theta) (hT : 0 < T) :
    rotHeatCapacityOverR theta T = moment 2 (theta / T) / moment 0 (theta / T) -
      (moment 1 (theta / T) / moment 0 (theta / T)) ^ 2 := by
  rw [partition_moment, moment_eq, moment_eq]
  simp only [rotHeatCapacityOverR, rotEnergyVariance, rotEnergyQuantum, pow_one]
  field_simp [(rotPartitionQuantum_pos ht hT).ne', hT.ne']

theorem rotHeatCapacityOverR_tendsto_one_atTop {theta : ℝ} (ht : 0 < theta) :
    Tendsto (fun T => rotHeatCapacityOverR theta T) atTop (nhds 1) := by
  have h := ((high_moment 2 ht).div (high_moment 0 ht) (by norm_num)).sub
    (((high_moment 1 ht).div (high_moment 0 ht) (by norm_num)).pow 2)
  norm_num [Nat.factorial] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [capacity_moments ht hT]
  simp [mul_div_mul_left _ _ (div_pos ht hT).ne']

/-- Only the ground state survives when the inverse temperature tends to infinity. -/
private theorem cold_moment (k : ℕ) :
    Tendsto (moment k) atTop (𝓝 ((0 : ℝ) ^ k)) := by
  let g : ℕ → ℝ := fun n => if n = 0 then 0 ^ k else 0
  have h := tendsto_tsum_of_dominated_convergence (g := g)
    (𝓕 := atTop) (f := fun a n => rotorDegeneracy n * kernel k (a * ladder n))
    (majorant_summable k zero_lt_one) (by
      intro n
      rcases n with _ | n
      · simp [g, ladder, kernel, rotorDegeneracy]
      · have hn : 0 < ladder (n + 1) := by unfold ladder; positivity
        simpa [g, kernel] using (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
          (tendsto_id.atTop_mul_const hn)).const_mul (rotorDegeneracy (n+1)))) (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha using moment_majorant k zero_lt_one ha)
  change Tendsto (fun a => ∑' n, rotorDegeneracy n * kernel k (a * ladder n)) atTop _
  simpa [g] using h

theorem rotHeatCapacityOverR_tendsto_zero_lowT {theta : ℝ} (ht : 0 < theta) :
    Tendsto (fun T => rotHeatCapacityOverR theta T) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have ha : Tendsto (fun T : ℝ => theta / T) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop ht
  have h := (((cold_moment 2).comp ha).div ((cold_moment 0).comp ha) (by norm_num)).sub
    ((((cold_moment 1).comp ha).div ((cold_moment 0).comp ha) (by norm_num)).pow 2)
  norm_num at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with T hT using (capacity_moments ht hT).symm

private def raw (k : ℕ) (theta T : ℝ) : ℝ :=
  ∑' n, rotorLevel theta n ^ k * rotorWeight theta T n

/-- On a neighborhood of the temperature, the hotter endpoint bounds the Boltzmann
weights and the colder endpoint bounds the inverse squared temperature. -/
private theorem raw_deriv (k : ℕ) {theta T : ℝ} (ht : 0 < theta) (hT : 0 < T) :
    HasDerivAt (fun t => raw k theta t) (raw (k + 1) theta T / T ^ 2) T := by
  let g := fun n t => rotorLevel theta n ^ k * rotorWeight theta t n
  let d := fun n t => rotorLevel theta n ^ (k+1) * rotorWeight theta t n / t ^ 2
  let u := fun n => rotorLevel theta n ^ (k+1) * rotorWeight theta (2*T) n / (T/2) ^ 2
  have hmem : T ∈ Ioo (T / 2) (2 * T) := ⟨by linarith, by linarith⟩
  have hu : Summable u := (raw_summable (k+1) ht (by linarith : 0 < 2*T)).div_const _
  have hd (n : ℕ) (t : ℝ) (hm : t ∈ Ioo (T/2) (2*T)) : HasDerivAt (g n) (d n t) t := by
    have hp : 0 < t := lt_trans (half_pos hT) hm.1
    have he := (((hasDerivAt_const t (rotorLevel theta n)).div (hasDerivAt_id t) hp.ne').neg.exp)
    convert (he.const_mul (rotorDegeneracy n)).const_mul (rotorLevel theta n ^ k) using 1 <;>
      simp [g, d, rotorWeight, pow_succ]; ring
  have hb (n : ℕ) (t : ℝ) (hm : t ∈ Ioo (T/2) (2*T)) : ‖d n t‖ ≤ u n := by
    have hp : 0 < t := lt_trans (half_pos hT) hm.1
    have hE : 0 ≤ rotorLevel theta n := mul_nonneg ht.le (ladder_nonneg n)
    have hw := (rotorWeight_pos ht hp n).le
    dsimp [d, u]
    rw [abs_of_nonneg (by positivity)]
    have hupper := (rotorWeight_pos ht (show 0 < 2 * T by positivity) n).le
    apply div_le_div₀ (by positivity) _ (by positivity) (by gcongr; exact hm.1.le)
    unfold rotorWeight rotorDegeneracy
    gcongr
    exact hm.2.le
  have h := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hd hb hmem
    (raw_summable k ht hT) hmem
  simpa [raw, g, d, tsum_div_const] using h

/-- Differentiating the level-sum energy gives its variance divided by the squared temperature. -/
theorem rotEnergyQuantum_hasDerivAt {theta T : ℝ} (ht : 0 < theta) (hT : 0 < T) :
    HasDerivAt (fun s => rotEnergyQuantum theta s) (rotHeatCapacityOverR theta T) T := by
  have hz := raw_deriv 0 ht hT
  have hm := raw_deriv 1 ht hT
  simp only [raw, pow_zero, one_mul, Nat.zero_add, pow_one] at hz hm
  convert hm.div hz (rotPartitionQuantum_pos ht hT).ne' using 1
  · rfl
  · have hZ : (∑' n, rotorWeight theta T n) ≠ 0 := (rotPartitionQuantum_pos ht hT).ne'
    unfold rotHeatCapacityOverR rotEnergyVariance rotEnergyQuantum rotPartitionQuantum
    field_simp [hT.ne', hZ]

theorem rotHeatCapacityOverR_pos {theta T : ℝ} (ht : 0 < theta) (hT : 0 < T) :
    0 < rotHeatCapacityOverR theta T := by
  let E := rotorLevel theta
  let w := rotorWeight theta T
  let m := rotEnergyQuantum theta T
  let Z := rotPartitionQuantum theta T
  have hz : 0 < Z := rotPartitionQuantum_pos ht hT
  have hw := rotorWeight_summable ht hT
  have h1 : Summable (fun n => E n * w n) := by simpa [E, w] using raw_summable 1 ht hT
  have h2 : Summable (fun n => E n ^ 2 * w n) := raw_summable 2 ht hT
  have hm : 0 < m := by
    apply div_pos _ hz
    apply h1.tsum_pos (fun n => mul_nonneg (mul_nonneg ht.le (ladder_nonneg n))
      (rotorWeight_pos ht hT n).le) 1
    exact mul_pos (by dsimp [E, rotorLevel]; positivity) (rotorWeight_pos ht hT 1)
  let c := fun n => (E n - m) ^ 2 * w n
  have heq (n : ℕ) : c n = E n ^ 2 * w n - (2*m) * (E n * w n) + m^2 * w n := by
    unfold c; ring
  have hc : Summable c :=
    ((h2.sub (h1.mul_left (2*m))).add (hw.mul_left (m^2))).congr fun n => (heq n).symm
  have hpos : 0 < ∑' n, c n := by
    apply hc.tsum_pos (fun n => mul_nonneg (sq_nonneg _) (rotorWeight_pos ht hT n).le) 0
    dsimp [c, E]
    rw [rotorLevel_zero, zero_sub, neg_sq]
    exact mul_pos (sq_pos_of_pos hm) (rotorWeight_pos ht hT 0)
  have hid : (∑' n, c n) = (∑' n, E n ^ 2 * w n) - (2*m) * (∑' n, E n * w n) + m^2 * Z := by
    simp_rw [heq]
    rw [Summable.tsum_add (h2.sub (h1.mul_left _)) (hw.mul_left _),
      Summable.tsum_sub h2 (h1.mul_left _), tsum_mul_left, tsum_mul_left]
    rfl
  have hmZ : (∑' n, E n * w n) = m * Z := (div_mul_cancel₀ _ hz.ne').symm
  rw [hid, hmZ] at hpos
  apply div_pos _ (sq_pos_of_pos hT)
  change 0 < (∑' n, E n ^ 2 * w n) / Z - m ^ 2
  apply sub_pos.mpr
  apply (lt_div_iff₀ hz).mpr
  linarith

theorem rotEntropy_symmetry_shift {T theta : ℝ} (sigma : ℕ) (hs : 0 < sigma) (hT : 0 < T)
    (ht : 0 < theta) :
    rotEntropyOverR T (sigma : ℝ) theta = rotEntropyOverR T 1 theta - Real.log sigma := by
  have hσ : (0 : ℝ) < sigma := by exact_mod_cast hs
  simp only [rotEntropyOverR, rotPartitionClassical, one_mul, Real.log_div hT.ne' ht.ne',
    Real.log_div hT.ne' (mul_pos hσ ht).ne', Real.log_mul hσ.ne' ht.ne']
  ring

theorem rotEntropy_strictAnti_symmetry {T theta : ℝ} (sigma : ℕ) (hs : 1 < sigma) (hT : 0 < T)
    (ht : 0 < theta) :
    rotEntropyOverR T (sigma : ℝ) theta < rotEntropyOverR T 1 theta := by
  rw [rotEntropy_symmetry_shift sigma (Nat.zero_lt_of_lt hs) hT ht]
  exact sub_lt_self _ (Real.log_pos (by exact_mod_cast hs))

private theorem classical_energy {sigma theta T : ℝ} (hs : 0 < sigma) (ht : 0 < theta)
    (hT : 0 < T) : rotClassicalEnergy sigma theta T = T := by
  have hd := ((hasDerivAt_id T).div_const (sigma * theta)).log (div_pos hT (mul_pos hs ht)).ne'
  unfold rotClassicalEnergy rotPartitionClassical
  simp only [id_eq] at hd
  rw [hd.deriv]
  field_simp

theorem rotClassicalHeatCapacity_eq {R sigma theta T : ℝ} (hR : 0 < R) (hs : 0 < sigma)
    (ht : 0 < theta) (hT : 0 < T) :
    rotClassicalHeatCapacity R sigma theta T = R := by
  apply (div_left_inj₀ hR.ne').mp
  rw [rotClassicalHeatCapacity, mul_div_cancel_left₀ _ hR.ne', div_self hR.ne', rotClassicalHeatCapacityOverR]
  apply HasDerivAt.deriv
  apply (hasDerivAt_id T).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hT] with s hs' using classical_energy hs ht hs'

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    0 < rotPartitionQuantum M.theta M.T ∧
      0 < rotHeatCapacityOverR M.theta M.T ∧
      0 < rotClassicalHeatCapacity M.R (M.sigma : ℝ) M.theta M.T ∧
      rotEntropyOverR M.T (M.sigma : ℝ) M.theta =
        rotEntropyOverR M.T 1 M.theta - Real.log M.sigma ∧
      rotClassicalHeatCapacity M.R (M.sigma : ℝ) M.theta M.T = M.R := by
  have hc := rotClassicalHeatCapacity_eq M.R_pos (show (0 : ℝ) < M.sigma by exact_mod_cast M.sigma_pos)
    M.theta_pos M.T_pos
  exact ⟨rotPartitionQuantum_pos M.theta_pos M.T_pos, rotHeatCapacityOverR_pos M.theta_pos M.T_pos,
    hc.symm ▸ M.R_pos, rotEntropy_symmetry_shift _ M.sigma_pos M.T_pos M.theta_pos, hc⟩

end
end ChemPaperLib.StatisticalMechanics.RigidRotor
