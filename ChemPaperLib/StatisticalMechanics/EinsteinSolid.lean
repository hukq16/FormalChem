import ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble
import ChemPaperLib.MaterialsAndSolidState.DulongPetit
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

/-!
# Einstein solid, harmonic partition function and Dulong-Petit limit

## ModelAssumptions

A positive number of distinguishable sites have three independent harmonic modes each,
with the same positive frequency. Planck's reduced constant and Boltzmann's constant
are positive. The canonical formulas apply at positive inverse temperature or positive
absolute temperature. Volume and frequency are fixed in the temperature derivative.

Reference: Pathria and Beale, *Statistical Mechanics*, 3rd ed. (2011), Ch. 3.
-/

namespace ChemPaperLib.StatisticalMechanics.EinsteinSolid

noncomputable section
open Filter Topology Real
open ChemPaperLib.MaterialsAndSolidState.DulongPetit
open ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble (shellEntropy boltzmann_entropy)

structure ModelAssumptions where
  N : ℕ
  hbar : ℝ
  omega : ℝ
  kB : ℝ
  sites_pos : 0 < N
  hbar_pos : 0 < hbar
  omega_pos : 0 < omega
  kB_pos : 0 < kB

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos⟩⟩

variable (M : ModelAssumptions)

/-- Energy of one excitation quantum. -/
def quantum := M.hbar * M.omega

/-- Einstein temperature. -/
def theta := quantum M / M.kB

def inverseTemperature (T : ℝ) := 1 / (M.kB * T)

/-- The offset is zero for excitation energies and one half for absolute energies. -/
def level (offset : ℝ) (n : ℕ) := quantum M * (n + offset)

def modeSum (offset β : ℝ) := ∑' n : ℕ, exp (-β * level M offset n)

/-- Independent modes contribute one partition factor per mode. -/
def partition (offset β : ℝ) := ∏ _ : Fin (3 * M.N), modeSum M offset β

def meanEnergy (offset β : ℝ) := -deriv (fun b => log (partition M offset b)) β

def heatCapacity (T : ℝ) := deriv (fun t => meanEnergy M (1 / 2) (inverseTemperature M t)) T

private theorem quantum_pos : 0 < quantum M := mul_pos M.hbar_pos M.omega_pos

private theorem theta_pos : 0 < theta M := div_pos (quantum_pos M) M.kB_pos

/-- Excitation occupations with a prescribed sum of quanta. -/
def occupationShell (q : ℕ) :=
  (Finset.univ : Finset (Fin (3 * M.N))).finsuppAntidiag q

theorem occupationShell_card (q : ℕ) :
    (occupationShell M q).card = (q + 3 * M.N - 1).choose q := by
  simp [occupationShell, Finset.card_finsuppAntidiag_nat_eq_choose, Nat.add_comm]

theorem occupationShell_entropy (q : ℕ) :
    shellEntropy M.kB (occupationShell M q) = M.kB * log ((q + 3 * M.N - 1).choose q) := by
  have hN := M.sites_pos
  have hcard : 0 < (occupationShell M q).card := by
    rw [occupationShell_card]
    exact Nat.choose_pos (by omega)
  rw [boltzmann_entropy (Finset.card_pos.mp hcard), occupationShell_card]

private theorem modeSum_eq (offset : ℝ) {β : ℝ} (hβ : 0 < β) :
    modeSum M offset β = exp (-(β * quantum M) * offset) / (1 - exp (-(β * quantum M))) := by
  have hr := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hβ (quantum_pos M)))
  have weight (n : ℕ) : exp (-β * level M offset n) =
      exp (-(β * quantum M) * offset) * exp (-(β * quantum M)) ^ n := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    unfold level
    ring
  simp only [modeSum, weight, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr,
    div_eq_mul_inv]

theorem modeSum_shifted {β : ℝ} (hβ : 0 < β) :
    modeSum M 0 β = (1 - exp (-(β * quantum M)))⁻¹ := by
  simp [modeSum_eq M 0 hβ]

theorem modeSum_absolute {β : ℝ} (hβ : 0 < β) :
    modeSum M (1 / 2) β = exp (-(β * quantum M) / 2) / (1 - exp (-(β * quantum M))) := by
  rw [modeSum_eq M _ hβ, mul_one_div]

theorem partition_shifted {β : ℝ} (hβ : 0 < β) :
    partition M 0 β = ((1 - exp (-(β * quantum M)))⁻¹) ^ (3 * M.N) := by
  simp [partition, modeSum_shifted M hβ]

theorem partition_absolute {β : ℝ} (hβ : 0 < β) :
    partition M (1 / 2) β =
      (exp (-(β * quantum M) / 2) / (1 - exp (-(β * quantum M)))) ^ (3 * M.N) := by
  simp only [partition, modeSum_absolute M hβ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem logPartition_hasDerivAt (offset : ℝ) {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (fun b => log (partition M offset b))
      (3 * M.N * (-(quantum M) * offset - quantum M / (exp (β * quantum M) - 1))) β := by
  have hx := mul_pos hβ (quantum_pos M)
  have hden := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
  have hplus := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  have harg : HasDerivAt (fun b => -(b * quantum M)) (-quantum M) β := by
    simpa only [id_eq, one_mul, mul_neg] using (hasDerivAt_id β).mul_const (-quantum M)
  have hd := (harg.exp.const_sub 1).log hden.ne'
  have hs := (((harg.mul_const offset).sub hd).const_mul (3 * (M.N : ℝ)))
  have ratio : -(-quantum M * exp (-(β * quantum M))) / (1 - exp (-(β * quantum M))) =
      quantum M / (exp (β * quantum M) - 1) := by
    rw [div_eq_div_iff hden.ne' hplus.ne', Real.exp_neg]
    field_simp
  refine HasDerivAt.congr_of_eventuallyEq (f := fun b : ℝ =>
    3 * (M.N : ℝ) * (-(b * quantum M) * offset - log (1 - exp (-(b * quantum M))))) ?_ ?_
  · convert hs using 1
    rw [← ratio]
    ring
  · filter_upwards [lt_mem_nhds hβ] with b hb
    have hr := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hb (quantum_pos M)))
    simp only [partition, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.log_pow,
      modeSum_eq M offset hb, Real.log_div (Real.exp_ne_zero _) (sub_pos.mpr hr).ne',
      Real.log_exp, Nat.cast_mul, Nat.cast_ofNat]

theorem meanEnergy_shifted {β : ℝ} (hβ : 0 < β) :
    meanEnergy M 0 β = 3 * M.N * quantum M / (exp (β * quantum M) - 1) := by
  rw [meanEnergy, (logPartition_hasDerivAt M 0 hβ).deriv]
  ring

theorem meanEnergy_absolute {β : ℝ} (hβ : 0 < β) :
    meanEnergy M (1 / 2) β =
      (3 / 2) * M.N * quantum M + 3 * M.N * quantum M / (exp (β * quantum M) - 1) := by
  rw [meanEnergy, (logPartition_hasDerivAt M (1 / 2) hβ).deriv]
  ring

private theorem inverseTemperature_mul_quantum (t : ℝ) :
    inverseTemperature M t * quantum M = theta M / t := by
  unfold inverseTemperature theta
  ring

theorem meanEnergy_hasDerivAt_temperature {T : ℝ} (hT : 0 < T) :
    HasDerivAt (fun t => meanEnergy M (1 / 2) (inverseTemperature M t))
      (3 * M.N * M.kB * (theta M / T) ^ 2 * exp (theta M / T) /
        (exp (theta M / T) - 1) ^ 2) T := by
  have hd := (hasDerivAt_modeMeanEnergy (kB := M.kB) (theta_pos M) hT).const_mul
    (3 * (M.N : ℝ))
  refine HasDerivAt.congr_of_eventuallyEq (f := fun t =>
    3 * (M.N : ℝ) * modeMeanEnergy M.kB (theta M) t) ?_ ?_
  · convert hd using 1
    unfold modeHeatCapacity
    ring
  · filter_upwards [lt_mem_nhds hT] with t ht
    have hb : 0 < inverseTemperature M t := div_pos one_pos (mul_pos M.kB_pos ht)
    rw [meanEnergy_absolute M hb, inverseTemperature_mul_quantum, modeMeanEnergy,
      show M.kB * theta M = quantum M by
        unfold theta
        field_simp [M.kB_pos.ne']]
    ring

theorem heatCapacity_eq {T : ℝ} (hT : 0 < T) :
    heatCapacity M T = 3 * M.N * M.kB * (theta M / T) ^ 2 * exp (theta M / T) /
      (exp (theta M / T) - 1) ^ 2 :=
  (meanEnergy_hasDerivAt_temperature M hT).deriv

theorem heatCapacity_bounds {T : ℝ} (hT : 0 < T) :
    0 < heatCapacity M T ∧ heatCapacity M T < 3 * M.N * M.kB := by
  have hx := div_pos (theta_pos M) hT
  have hden := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  have hn : 0 < (M.N : ℝ) := by exact_mod_cast M.sites_pos
  have hscale : 0 < 3 * M.N * M.kB := mul_pos (by positivity) M.kB_pos
  rw [heatCapacity_eq M hT]
  constructor
  · positivity
  · have h := mul_lt_of_lt_one_right hscale (einsteinFactor_lt_one hx)
    simpa only [einsteinFactor, mul_div_assoc, mul_assoc] using h

/-- In the high-temperature limit the exponential difference quotient tends to one. -/
theorem heatCapacity_tendsto_dulongPetit :
    Tendsto (heatCapacity M) atTop (𝓝 (3 * M.N * M.kB)) := by
  have hd : HasDerivAt exp 1 0 := by simpa using Real.hasDerivAt_exp 0
  have hs : Tendsto (fun x : ℝ => (exp x - 1) / x) (𝓝[≠] 0) (𝓝 1) :=
    hd.tendsto_slope.congr fun x => by simp [slope_def_module, div_eq_mul_inv, mul_comm]
  have hx : Tendsto (fun T : ℝ => theta M / T) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (theta M)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT using (div_pos (theta_pos M) hT).ne'
  have he : Tendsto exp (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    simpa using (Real.continuous_exp.tendsto 0).mono_left nhdsWithin_le_nhds
  have h := ((((hs.inv₀ one_ne_zero).pow 2).mul he).comp hx).const_mul (3 * M.N * M.kB)
  simp only [inv_one, one_pow, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [heatCapacity_eq M hT]
  simp only [Function.comp_apply, inv_div, div_pow]
  ring

private theorem tendsto_theta_div :
    Tendsto (fun T : ℝ => theta M / T) (𝓝[>] 0) atTop := by
  simpa [div_eq_mul_inv] using
    (tendsto_inv_nhdsGT_zero : Tendsto (fun T : ℝ => T⁻¹) (𝓝[>] 0) atTop).const_mul_atTop
      (theta_pos M)

private theorem correction_tendsto_one :
    Tendsto (fun T => ((1 - exp (-(theta M / T))) ^ 2)⁻¹) (𝓝[>] 0) (𝓝 1) := by
  have hz := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_theta_div M)
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hz).pow 2
  simpa using h.inv₀ (by norm_num)

private theorem heatCapacity_expForm {T : ℝ} (hT : 0 < T) :
    heatCapacity M T = (3 * M.N * M.kB * (theta M / T) ^ 2 * exp (-(theta M / T))) *
      ((1 - exp (-(theta M / T))) ^ 2)⁻¹ := by
  rw [heatCapacity_eq M hT, Real.exp_neg]
  have hx := Real.one_lt_exp_iff.mpr (div_pos (theta_pos M) hT)
  have he := Real.exp_ne_zero (theta M / T)
  have hd := (sub_pos.mpr hx).ne'
  have hi : 1 - (exp (theta M / T))⁻¹ ≠ 0 := by
    rw [← Real.exp_neg]
    exact (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos (theta_pos M) hT)))).ne'
  field_simp

/-- The leading low-temperature term, including its prefactor, is asymptotically exact. -/
theorem heatCapacity_lowTemperature_ratio :
    Tendsto (fun T => heatCapacity M T /
      (3 * M.N * M.kB * (theta M / T) ^ 2 * exp (-(theta M / T)))) (𝓝[>] 0) (𝓝 1) := by
  refine (correction_tendsto_one M).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  have hx := div_pos (theta_pos M) (show 0 < T from hT)
  have hn : 0 < (M.N : ℝ) := by exact_mod_cast M.sites_pos
  have hk := M.kB_pos
  rw [heatCapacity_expForm M hT, mul_div_cancel_left₀ _ (by positivity)]

theorem heatCapacity_tendsto_zero :
    Tendsto (heatCapacity M) (𝓝[>] 0) (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp (tendsto_theta_div M)).const_mul
    (3 * M.N * M.kB)
  have hc := h.mul (correction_tendsto_one M)
  simp only [mul_zero, zero_mul] at hc
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  rw [heatCapacity_expForm M hT]
  simp [mul_assoc]

end

end ChemPaperLib.StatisticalMechanics.EinsteinSolid
