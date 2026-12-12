import ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble
import Mathlib.Order.Interval.Set.Monotone
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Two-level system, Schottky anomaly and negative temperature

## ModelAssumptions

There are a positive number of distinguishable, independent spins, each with
one ground state of energy zero and one excited state of energy Δ > 0.
The Boltzmann constant is positive. The heat-capacity peak concerns positive
bath temperatures. For the isolated system we count the finite energy shell
exactly and take the energy derivative of the continuous Shannon entropy
profile in the thermodynamic description.

Reference: Pathria and Beale, *Statistical Mechanics*, 3rd ed. (2011), Ch. 3.
-/

namespace ChemPaperLib.StatisticalMechanics.TwoLevelSystem

noncomputable section

open Real Filter Set
open scoped Topology
open ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble

structure ModelAssumptions where
  N : ℕ
  gap : ℝ
  k : ℝ
  N_pos : 0 < N
  gap_pos : 0 < gap
  k_pos : 0 < k

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨1, 1, 1, one_pos, one_pos, one_pos⟩⟩

variable (M : ModelAssumptions)

/-- Energy of one spin, with true denoting excitation. -/
def levelEnergy (Δ : ℝ) (b : Bool) : ℝ := if b then Δ else 0

def singlePartition (Δ β : ℝ) : ℝ := ∑ b : Bool, exp (-(β * levelEnergy Δ b))

/-- Canonical sum over all configurations with additive energy. -/
def partition (N : ℕ) (Δ β : ℝ) : ℝ :=
  ∑ s : Fin N → Bool, exp (-(β * ∑ i, levelEnergy Δ (s i)))

theorem singlePartition_eq (Δ β : ℝ) : singlePartition Δ β = 1 + exp (-(β * Δ)) := by
  simp [singlePartition, levelEnergy, add_comm]

theorem partition_eq (N : ℕ) (Δ β : ℝ) : partition N Δ β = (1 + exp (-(β * Δ))) ^ N := by
  rw [← singlePartition_eq, singlePartition, Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Real.exp_sum, Finset.mul_sum, Finset.sum_neg_distrib]

def probability (Δ β : ℝ) (b : Bool) : ℝ :=
  exp (-(β * levelEnergy Δ b)) / singlePartition Δ β

theorem level_probabilities (Δ β : ℝ) :
    probability Δ β false = 1 / (1 + exp (-(β * Δ))) ∧
    probability Δ β true = exp (-(β * Δ)) / (1 + exp (-(β * Δ))) := by
  simp [probability, levelEnergy, singlePartition_eq]

theorem population_ratio (Δ β : ℝ) :
    probability Δ β true / probability Δ β false = exp (-(β * Δ)) := by
  rw [(level_probabilities Δ β).1, (level_probabilities Δ β).2]
  field_simp

def meanEnergy (N : ℕ) (Δ β : ℝ) : ℝ := N * Δ / (exp (β * Δ) + 1)

theorem meanEnergy_eq_population (N : ℕ) (Δ β : ℝ) :
    meanEnergy N Δ β = N * Δ * probability Δ β true := by
  rw [meanEnergy, (level_probabilities Δ β).2, Real.exp_neg]
  field_simp

theorem logPartition_hasDerivAt (N : ℕ) (Δ β : ℝ) :
    HasDerivAt (fun b => log (partition N Δ b)) (-meanEnergy N Δ β) β := by
  simp_rw [partition_eq, Real.log_pow]
  have h := (((((hasDerivAt_id β).mul_const Δ).neg.exp).const_add 1).log
    (show 1 + exp (-(β * Δ)) ≠ 0 by positivity)).const_mul (N : ℝ)
  apply h.congr_deriv
  change (N : ℝ) * (exp (-(β * Δ)) * -(1 * Δ) / (1 + exp (-(β * Δ)))) = -meanEnergy N Δ β
  rw [meanEnergy, Real.exp_neg]
  field_simp

/-- Entropy from the canonical thermodynamic identity. -/
def canonicalEntropy (N : ℕ) (k Δ β : ℝ) : ℝ :=
  k * (log (partition N Δ β) + β * meanEnergy N Δ β)

theorem canonicalEntropy_eq_gibbs (N : ℕ) (k Δ β : ℝ) :
    canonicalEntropy N k Δ β = -(N : ℝ) * k *
      (probability Δ β false * log (probability Δ β false) +
       probability Δ β true * log (probability Δ β true)) := by
  rw [canonicalEntropy, partition_eq, Real.log_pow, meanEnergy_eq_population,
    (level_probabilities Δ β).1, (level_probabilities Δ β).2,
    Real.log_div one_ne_zero (by positivity), Real.log_div (Real.exp_pos _).ne' (by positivity),
    Real.log_one, Real.log_exp]
  field_simp
  ring

/-- Dimensionless heat capacity per spin in units of the Boltzmann constant. -/
def schottky (x : ℝ) : ℝ := x ^ 2 * exp x / (1 + exp x) ^ 2

def gapTemperature : ℝ := M.gap / M.k

private theorem scale_pos : 0 < gapTemperature M := div_pos M.gap_pos M.k_pos

def heatCapacity (T : ℝ) : ℝ := M.N * M.k * schottky (gapTemperature M / T)

theorem meanEnergy_temperature_hasDerivAt {T : ℝ} (hT : 0 < T) :
    HasDerivAt (fun t => meanEnergy M.N M.gap (1 / (M.k * t))) (heatCapacity M T) T := by
  have he (t : ℝ) : 1 / (M.k * t) * M.gap = gapTemperature M / t := by
    unfold gapTemperature
    ring
  simp_rw [meanEnergy, he]
  have hx := (hasDerivAt_const T (gapTemperature M)).div (hasDerivAt_id T) hT.ne'
  have hd := (hasDerivAt_const T ((M.N : ℝ) * M.gap)).div (hx.exp.add_const 1)
    (show exp (gapTemperature M / T) + 1 ≠ 0 by positivity)
  apply hd.congr_deriv
  change (0 * _ - _ * (exp (gapTemperature M / T) *
    ((0 * T - gapTemperature M * 1) / T ^ 2))) / (exp (gapTemperature M / T) + 1) ^ 2 = _
  unfold heatCapacity schottky
  rw [add_comm (exp _) 1]
  generalize exp (gapTemperature M / T) = z
  unfold gapTemperature
  field_simp [M.k_pos.ne', hT.ne']
  ring

private theorem exp_half_sq (x : ℝ) : exp x = exp (x / 2) ^ 2 := by
  rw [sq, ← Real.exp_add]
  congr 1
  ring

theorem schottky_cosh (x : ℝ) : schottky x = (x / (2 * cosh (x / 2))) ^ 2 := by
  rw [schottky, exp_half_sq x, Real.cosh_eq, Real.exp_neg]
  field_simp
  ring

theorem heatCapacity_pos {T : ℝ} (hT : 0 < T) : 0 < heatCapacity M T := by
  have := M.N_pos
  have := M.k_pos
  have := scale_pos M
  unfold heatCapacity schottky
  positivity

private theorem schottky_negative_exp (x : ℝ) :
    schottky x = x ^ 2 * exp (-x) / (1 + exp (-x)) ^ 2 := by
  rw [schottky, Real.exp_neg]
  field_simp
  ring

private theorem cold_argument :
    Tendsto (fun T => gapTemperature M / T) (𝓝[>] 0) atTop := by
  simpa only [div_eq_mul_inv] using
    tendsto_inv_nhdsGT_zero.const_mul_atTop (scale_pos M)

private theorem hot_argument :
    Tendsto (fun T => gapTemperature M / T) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv, mul_zero] using
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (gapTemperature M)

theorem heatCapacity_cold_limit : Tendsto (heatCapacity M) (𝓝[>] 0) (𝓝 0) := by
  have he := Real.tendsto_exp_neg_atTop_nhds_zero
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).div
    ((he.const_add 1).pow 2) (by norm_num)
  unfold heatCapacity
  simp_rw [schottky_negative_exp]
  simpa only [Pi.div_apply, Function.comp_def, add_zero,
    one_pow, div_one, mul_zero] using (h.comp (cold_argument M)).const_mul ((M.N : ℝ) * M.k)

/-- At low temperature the leading factor is x² exp(-x), including its coefficient. -/
theorem heatCapacity_cold_asymptotic :
    Tendsto (fun T => heatCapacity M T /
      ((gapTemperature M / T) ^ 2 * exp (-(gapTemperature M / T)))) (𝓝[>] 0)
      (𝓝 ((M.N : ℝ) * M.k)) := by
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp (cold_argument M)
  have h := (tendsto_const_nhds (x := (M.N : ℝ) * M.k)).div ((he.const_add 1).pow 2)
    (by norm_num)
  norm_num at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with T hT
  have ht : 0 < T := hT
  simp only [Pi.div_apply, heatCapacity, schottky_negative_exp]
  field_simp [(scale_pos M).ne', ht.ne']

theorem heatCapacity_hot_limit : Tendsto (heatCapacity M) atTop (𝓝 0) := by
  have hc : ContinuousAt schottky 0 := by unfold schottky; fun_prop (disch := positivity)
  unfold heatCapacity
  simpa [Function.comp_def, schottky] using
    (hc.tendsto.comp (hot_argument M)).const_mul ((M.N : ℝ) * M.k)

/-- High-temperature coefficient of the inverse-square law. -/
theorem heatCapacity_hot_asymptotic :
    Tendsto (fun T => T ^ 2 * heatCapacity M T) atTop
      (𝓝 ((M.N : ℝ) * M.k * gapTemperature M ^ 2 / 4)) := by
  have he := Real.continuous_exp.continuousAt.tendsto.comp (hot_argument M)
  have h := (he.const_mul ((M.N : ℝ) * M.k * gapTemperature M ^ 2)).div
    ((he.const_add 1).pow 2) (by norm_num)
  have h' := h.congr' (f₂ := fun T => T ^ 2 * heatCapacity M T) (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    simp only [Pi.div_apply, heatCapacity, schottky, Function.comp_apply]
    field_simp)
  norm_num at h'
  exact h'

/-- The factor controlling the sign of the dimensionless heat-capacity derivative. -/
def peakEquation (x : ℝ) : ℝ := (2 - x) * exp x + (2 + x)

theorem schottky_hasDerivAt (x : ℝ) :
    HasDerivAt schottky (x * exp x / (1 + exp x) ^ 3 * peakEquation x) x := by
  have h := (((hasDerivAt_id x).pow 2).mul (Real.hasDerivAt_exp x)).div
    (((Real.hasDerivAt_exp x).const_add 1).pow 2) (show (1 + exp x) ^ 2 ≠ 0 by positivity)
  apply h.congr_deriv
  simp [peakEquation]
  field_simp
  ring

theorem schottky_stationary_iff {x : ℝ} (hx : 0 < x) :
    deriv schottky x = 0 ↔ peakEquation x = 0 := by
  rw [(schottky_hasDerivAt x).deriv, mul_eq_zero]
  simp [ne_of_gt (show 0 < x * exp x / (1 + exp x) ^ 3 by positivity)]

theorem peakEquation_iff_coth {x : ℝ} (hx : 0 < x) :
    peakEquation x = 0 ↔ x / 2 = cosh (x / 2) / sinh (x / 2) := by
  have hs : 0 < sinh (x / 2) := Real.sinh_pos_iff.mpr (by positivity)
  rw [eq_div_iff hs.ne', Real.sinh_eq, Real.cosh_eq, Real.exp_neg, peakEquation, exp_half_sq x]
  constructor <;> intro h <;> field_simp at * <;> linarith

theorem peakEquation_iff_exp {x : ℝ} (hx : 2 < x) :
    peakEquation x = 0 ↔ exp x = (x + 2) / (x - 2) := by
  rw [eq_div_iff (sub_pos.mpr hx).ne', peakEquation]
  constructor <;> intro h <;> linarith

/-- Dividing the peak equation by exp(x) gives a strictly decreasing function on x > 0. -/
private def reducedPeak (x : ℝ) : ℝ := (2 - x) + (2 + x) * exp (-x)

private theorem peak_factor (x : ℝ) : peakEquation x = exp x * reducedPeak x := by
  rw [peakEquation, reducedPeak, Real.exp_neg]
  field_simp

private theorem reducedPeak_anti : StrictAntiOn reducedPeak (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · unfold reducedPeak
    fun_prop
  intro x hx
  have hx' : 0 < x := interior_subset hx
  have hd := ((hasDerivAt_id x).const_sub 2).add
    (((hasDerivAt_id x).const_add 2).mul (hasDerivAt_id x).neg.exp)
  rw [show deriv reducedPeak x = _ from hd.deriv]
  change -1 + (1 * exp (-x) + (2 + x) * (exp (-x) * -1)) < 0
  nlinarith [Real.exp_pos (-x), mul_pos hx' (Real.exp_pos (-x))]

private theorem peak_bracket : 0 < peakEquation (23 / 10) ∧ peakEquation (5 / 2) < 0 := by
  have hsq : exp (5 / 2) ^ 2 = exp 1 ^ 5 := by
    rw [← exp_half_sq, ← Real.exp_nat_mul]
    norm_num
  have hupper : exp 1 ^ 5 < (11 / 4 : ℝ) ^ 5 :=
    pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos _).le (by decide)
  have hlower : (5 / 2 : ℝ) ^ 5 < exp 1 ^ 5 :=
    pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by decide)
  have h23 := Real.exp_lt_exp.mpr (show (23 / 10 : ℝ) < 5 / 2 by norm_num)
  have hu : exp (5 / 2) < 14 := by nlinarith [Real.exp_pos (5 / 2)]
  have hl : 9 < exp (5 / 2) := by nlinarith [Real.exp_pos (5 / 2)]
  unfold peakEquation
  constructor <;> linarith

theorem schottky_unique_root :
    ∃ x ∈ Ioo (23 / 10 : ℝ) (5 / 2), peakEquation x = 0 ∧
      ∀ y, 0 < y → peakEquation y = 0 → y = x := by
  have hc : Continuous peakEquation := by unfold peakEquation; fun_prop
  obtain ⟨x, hx, hz⟩ := intermediate_value_Icc' (show (23 / 10 : ℝ) ≤ 5 / 2 by norm_num)
    hc.continuousOn (show 0 ∈ Icc _ _ from ⟨peak_bracket.2.le, peak_bracket.1.le⟩)
  have ha : 23 / 10 < x := hx.1.lt_of_ne (by rintro rfl; linarith [peak_bracket.1])
  have hb : x < 5 / 2 := hx.2.lt_of_ne (by rintro rfl; linarith [peak_bracket.2])
  refine ⟨x, ⟨ha, hb⟩, hz, fun y hy hyz => reducedPeak_anti.injOn hy (by
    change 0 < x; linarith) ?_⟩
  rw [peak_factor] at hz hyz
  exact ((mul_eq_zero.mp hyz).resolve_left (Real.exp_pos _).ne').trans
    ((mul_eq_zero.mp hz).resolve_left (Real.exp_pos _).ne').symm

private theorem schottky_sides {r : ℝ} (hr : 0 < r) (hz : peakEquation r = 0) :
    StrictMonoOn schottky (Icc 0 r) ∧ StrictAntiOn schottky (Ici r) := by
  have hc : Continuous schottky := continuous_iff_continuousAt.mpr fun x =>
    (schottky_hasDerivAt x).continuousAt
  rw [peak_factor] at hz
  have hzero := (mul_eq_zero.mp hz).resolve_left (Real.exp_pos _).ne'
  constructor
  · apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    have hp := reducedPeak_anti hx.1 hr hx.2
    rw [hzero] at hp
    rw [(schottky_hasDerivAt x).deriv, peak_factor]
    have := hx.1
    positivity
  · apply strictAntiOn_of_deriv_neg (convex_Ici _) hc.continuousOn
    intro x hx
    rw [interior_Ici] at hx
    have hx' : 0 < x := hr.trans hx
    have hp := reducedPeak_anti hr hx' hx
    rw [hzero] at hp
    rw [(schottky_hasDerivAt x).deriv, peak_factor]
    exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg (Real.exp_pos _) hp)

/-- The peak belongs to both intervals, so the strict inequalities also compare
every other positive temperature with the peak itself. -/
theorem schottky_anomaly :
    ∃ r ∈ Ioo (23 / 10 : ℝ) (5 / 2), peakEquation r = 0 ∧
      let Tstar := gapTemperature M / r
      0 < Tstar ∧ StrictMonoOn (heatCapacity M) (Ioc 0 Tstar) ∧
      StrictAntiOn (heatCapacity M) (Ici Tstar) ∧
      ∀ T, 0 < T → T ≠ Tstar → heatCapacity M T < heatCapacity M Tstar := by
  obtain ⟨r, hbr, hz, _⟩ := schottky_unique_root
  refine ⟨r, hbr, hz, ?_⟩
  let t := gapTemperature M / r
  have hr : 0 < r := lt_trans (by norm_num : (0 : ℝ) < 23 / 10) hbr.1
  have ht : 0 < t := div_pos (scale_pos M) hr
  have hi : gapTemperature M / t = r := by dsimp [t]; field_simp [(scale_pos M).ne']
  have flip {a b : ℝ} (ha : 0 < a) (hab : a < b) :
      gapTemperature M / b < gapTemperature M / a :=
    div_lt_div_of_pos_left (scale_pos M) ha hab
  have hn : 0 < (M.N : ℝ) * M.k := mul_pos (by exact_mod_cast M.N_pos) M.k_pos
  obtain ⟨hup, hdown⟩ := schottky_sides hr hz
  have inc : StrictMonoOn (heatCapacity M) (Ioc 0 t) := by
    intro a ha b hb hab
    have side {y : ℝ} (hy : y ∈ Ioc 0 t) : r ≤ gapTemperature M / y := by
      rw [← hi]
      exact (div_le_div_iff_of_pos_left (scale_pos M) ht hy.1).mpr hy.2
    exact mul_lt_mul_of_pos_left (hdown (side hb) (side ha) (flip ha.1 hab)) hn
  have dec : StrictAntiOn (heatCapacity M) (Ici t) := by
    intro a ha b hb hab
    have side {y : ℝ} (hy : t ≤ y) : gapTemperature M / y ∈ Icc 0 r := by
      refine ⟨(div_pos (scale_pos M) (ht.trans_le hy)).le, ?_⟩
      rw [← hi]
      exact (div_le_div_iff_of_pos_left (scale_pos M) (ht.trans_le hy) ht).mpr hy
    exact mul_lt_mul_of_pos_left (hup (side hb) (side ha) (flip (ht.trans_le ha) hab)) hn
  refine ⟨ht, inc, dec, fun T hT hne => ?_⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact inc ⟨hT, h.le⟩ ⟨ht, le_rfl⟩ h
  · exact dec (show t ≤ t from le_rfl) (show t ≤ T from h.le) h

/-- An isolated configuration is specified by the subset of excited sites.
Its energy is the cardinality of this subset times the excitation gap. -/
def spinShell (N n : ℕ) (Δ : ℝ) : Finset (Finset (Fin N)) :=
  energyShell Finset.univ (fun s => (s.card : ℝ) * Δ) (n * Δ)

/-- Counting excited sites gives the same energy as the sum used in the canonical ensemble. -/
theorem configuration_energy (N : ℕ) (Δ : ℝ) (s : Fin N → Bool) :
    ∑ i, levelEnergy Δ (s i) = ((Finset.univ.filter fun i => s i = true).card : ℝ) * Δ := by
  classical
  simp [levelEnergy, ← Finset.sum_filter, nsmul_eq_mul]

theorem multiplicity (N n : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) :
    (spinShell N n Δ).card = N.choose n := by
  have heq : spinShell N n Δ = Finset.univ.powersetCard n := by
    ext s
    simp [spinShell, mem_energyShell, hΔ.ne']
  rw [heq]
  simp

theorem shellEntropy_eq (N n : ℕ) (k : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (hn : n ≤ N) :
    shellEntropy k (spinShell N n Δ) = k * log (N.choose n) := by
  have hp := Nat.choose_pos hn
  rw [boltzmann_entropy (Finset.card_pos.mp (by rwa [multiplicity N n hΔ])), multiplicity N n hΔ]

theorem multiplicity_symmetric {N n : ℕ} (hn : n ≤ N) : N.choose n = N.choose (N - n) :=
  (Nat.choose_symm hn).symm

theorem multiplicity_increasing (N : ℕ) : StrictMonoOn N.choose (Iic (N / 2)) := by
  apply strictMonoOn_Iic_of_lt_succ
  intro n hn
  change N.choose n < N.choose (n + 1)
  have hp := Nat.choose_pos (show n ≤ N by omega)
  have h := Nat.mul_lt_mul_of_pos_left (show n + 1 < N - n by omega) hp
  rw [← Nat.choose_succ_right_eq] at h
  exact Nat.lt_of_mul_lt_mul_right h

theorem multiplicity_central_max (N n : ℕ) : N.choose n ≤ N.choose (N / 2) :=
  Nat.choose_le_middle n N

/-- The upper branch starts at ceil(N/2). For odd N the two central counts coincide. -/
theorem multiplicity_decreasing (N : ℕ) :
    StrictAntiOn N.choose (Icc (N - N / 2) N) := by
  intro a ha b hb hab
  obtain ⟨hal, hau⟩ := ha
  obtain ⟨hbl, hbu⟩ := hb
  rw [multiplicity_symmetric hbu, multiplicity_symmetric hau]
  apply multiplicity_increasing N
  · change N - b ≤ N / 2
    omega
  · change N - a ≤ N / 2
    omega
  · omega

def entropyPerSpin (k u : ℝ) : ℝ := k * Real.binEntropy u

theorem entropyPerSpin_eq (k u : ℝ) :
    entropyPerSpin k u = -k * (u * log u + (1 - u) * log (1 - u)) := by
  simp only [entropyPerSpin, Real.binEntropy, Real.log_inv]
  ring

theorem entropyPerSpin_hasDerivAt (k : ℝ) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    HasDerivAt (entropyPerSpin k) (k * log ((1 - u) / u)) u := by
  rw [Real.log_div (sub_pos.mpr hu.2).ne' hu.1.ne']
  exact (Real.hasDerivAt_binEntropy hu.1.ne' hu.2.ne).const_mul k

/-- Extensive smooth entropy as a function of total energy. -/
def entropyAtEnergy (E : ℝ) : ℝ := M.N * entropyPerSpin M.k (E / (M.N * M.gap))

def inverseTemperature (u : ℝ) : ℝ := M.k / M.gap * log ((1 - u) / u)

theorem entropyAtEnergy_hasDerivAt {E : ℝ} (hu : E / (M.N * M.gap) ∈ Ioo 0 1) :
    HasDerivAt (entropyAtEnergy M) (inverseTemperature M (E / (M.N * M.gap))) E := by
  have hd := ((entropyPerSpin_hasDerivAt M.k hu).comp E
    ((hasDerivAt_id E).div_const ((M.N : ℝ) * M.gap))).const_mul (M.N : ℝ)
  apply hd.congr_deriv
  unfold inverseTemperature
  have hn : (M.N : ℝ) ≠ 0 := by exact_mod_cast M.N_pos.ne'
  field_simp [hn, M.gap_pos.ne']

theorem inverseTemperature_eq_entropy_deriv {u : ℝ} (hu : u ∈ Ioo 0 1) :
    inverseTemperature M u = (1 / M.gap) * deriv (entropyPerSpin M.k) u := by
  rw [(entropyPerSpin_hasDerivAt M.k hu).deriv, inverseTemperature]
  ring

theorem temperature_below_half {u : ℝ} (hu : u ∈ Ioo 0 (1 / 2)) :
    0 < inverseTemperature M u ∧ 0 < (inverseTemperature M u)⁻¹ := by
  have hr : 1 < (1 - u) / u := (one_lt_div hu.1).mpr (by linarith [hu.2])
  have h := mul_pos (div_pos M.k_pos M.gap_pos) (Real.log_pos hr)
  exact ⟨h, inv_pos.mpr h⟩

theorem entropy_maximum :
    inverseTemperature M (1 / 2) = 0 ∧ entropyPerSpin M.k (1 / 2) = M.k * log 2 ∧
    ∀ u : ℝ, u ≠ 1 / 2 → entropyPerSpin M.k u < entropyPerSpin M.k (1 / 2) := by
  have he : entropyPerSpin M.k (1 / 2) = M.k * log 2 := by
    simp [entropyPerSpin, one_div]
  refine ⟨by norm_num [inverseTemperature], he, fun u h => ?_⟩
  rw [he]
  exact mul_lt_mul_of_pos_left (Real.binEntropy_lt_log_two.mpr (by simpa only [one_div] using h))
    M.k_pos

theorem temperature_under_inversion {u : ℝ} (hu : u ∈ Ioo (1 / 2) 1) :
    inverseTemperature M u < 0 ∧ (inverseTemperature M u)⁻¹ < 0 := by
  have hp : 0 < u := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hu.1
  have hr : (1 - u) / u < 1 := (div_lt_one hp).mpr (by linarith [hu.1])
  have h := mul_neg_of_pos_of_neg (div_pos M.k_pos M.gap_pos)
    (Real.log_neg (div_pos (sub_pos.mpr hu.2) hp) hr)
  exact ⟨h, inv_lt_zero.mpr h⟩

theorem entropyAtEnergy_monotonicity :
    StrictMonoOn (entropyAtEnergy M) (Icc 0 (M.N * M.gap / 2)) ∧
    StrictAntiOn (entropyAtEnergy M) (Icc (M.N * M.gap / 2) (M.N * M.gap)) := by
  have hn : 0 < (M.N : ℝ) := by exact_mod_cast M.N_pos
  have hc := mul_pos hn M.gap_pos
  have lower {E : ℝ} (h : E ∈ Icc 0 (M.N * M.gap / 2)) :
      E / (M.N * M.gap) ∈ Icc 0 (2 : ℝ)⁻¹ := by
    exact ⟨div_nonneg h.1 hc.le, (div_le_iff₀ hc).mpr (by linarith [h.2])⟩
  have upper {E : ℝ} (h : E ∈ Icc (M.N * M.gap / 2) (M.N * M.gap)) :
      E / (M.N * M.gap) ∈ Icc (2 : ℝ)⁻¹ 1 := by
    exact ⟨(le_div_iff₀ hc).mpr (by linarith [h.1]), (div_le_one hc).mpr h.2⟩
  constructor
  · intro a ha b hb hab
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left
      (Real.binEntropy_strictMonoOn (lower ha) (lower hb) ((div_lt_div_iff_of_pos_right hc).mpr hab))
      M.k_pos) hn
  · intro a ha b hb hab
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left
      (Real.binEntropy_strictAntiOn (upper ha) (upper hb) ((div_lt_div_iff_of_pos_right hc).mpr hab))
      M.k_pos) hn

end

end ChemPaperLib.StatisticalMechanics.TwoLevelSystem
