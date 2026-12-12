import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import ChemPaperLib.StatisticalMechanics.BoltzmannGibbs

/-!
# Einstein model of lattice heat capacity

A solid of N atoms has 3N independent harmonic modes of one frequency.
The spectrum includes zero-point energy and has no dispersion or anharmonicity.
The canonical energy is the negative inverse-temperature derivative of log Z.
Heat capacity is its temperature derivative at fixed mode frequency.

Reference: A. Einstein, Die Plancksche Theorie der Strahlung und die Theorie
der spezifischen Warme, Ann. Phys. 327 (1907), 180-190.
-/

namespace ChemPaperLib.MaterialsAndSolidState.EinsteinHeatCapacity

noncomputable section

open Filter Set Real
open scoped Topology

structure Solid where
  atoms : ℕ
  planck : ℝ
  frequency : ℝ
  boltzmann : ℝ

structure ModelAssumptions (s : Solid) : Prop where
  atoms_pos : 0 < s.atoms
  planck_pos : 0 < s.planck
  frequency_pos : 0 < s.frequency
  boltzmann_pos : 0 < s.boltzmann

def Solid.quantum (s : Solid) : ℝ := s.planck * s.frequency

def Solid.theta (s : Solid) : ℝ := s.quantum / s.boltzmann

def partition (e b : ℝ) : ℝ := ∑' n : ℕ, exp (-(b * e) * (n + 1 / 2))

def oscillatorEnergy (e b : ℝ) : ℝ := -deriv (fun u => log (partition e u)) b

/-- Independence gives the product of the single-mode partition functions. -/
def internalEnergy (s : Solid) (T : ℝ) : ℝ :=
  -deriv (fun b => log (partition s.quantum b ^ (3 * s.atoms))) (1 / (s.boltzmann * T))

def heatCapacity (s : Solid) : ℝ → ℝ := deriv (internalEnergy s)

private theorem ratio_lt_one {e b : ℝ} (he : 0 < e) (hb : 0 < b) :
    exp (-(b * e)) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hb he))

theorem oscillator_hasSum {e b : ℝ} (he : 0 < e) (hb : 0 < b) :
    HasSum (fun n : ℕ => exp (-(b * e) * (n + 1 / 2)))
      (exp (-(b * e) / 2) / (1 - exp (-(b * e)))) := by
  have h := (hasSum_geometric_of_lt_one (exp_pos _).le (ratio_lt_one he hb)).mul_left
    (exp (-(b * e) / 2))
  convert h using 1
  · funext n
    rw [← exp_nat_mul, ← exp_add]
    congr 1
    ring
  · simp [div_eq_mul_inv]

theorem partition_eq {e b : ℝ} (he : 0 < e) (hb : 0 < b) :
    partition e b = exp (-(b * e) / 2) / (1 - exp (-(b * e))) :=
  (oscillator_hasSum he hb).tsum_eq

/-- Finite canonical ensembles on the first m levels converge to the oscillator partition. -/
theorem finitePartition_tendsto {e b : ℝ} (he : 0 < e) (hb : 0 < b) :
    Tendsto (fun m : ℕ => ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.Z b
      (fun n : Fin m => e * (n.val + 1 / 2))) atTop (𝓝 (partition e b)) := by
  rw [partition_eq he hb]
  convert (oscillator_hasSum he hb).tendsto_sum_nat using 1
  funext m
  unfold ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.Z
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro n _
  congr 1
  ring

theorem logPartition_hasDerivAt {e b : ℝ} (he : 0 < e) (hb : 0 < b) :
    HasDerivAt (fun u => log (partition e u)) (-(e * (1 / 2 + 1 / (exp (b * e) - 1)))) b := by
  have hu := ((hasDerivAt_id b).mul_const e).neg
  have hd := (hu.exp.const_sub 1).log (sub_pos.mpr (ratio_lt_one he hb)).ne'
  have h := (hu.div_const 2).sub hd
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hb] with u hu'
    simp [partition_eq he hu', log_div (exp_pos _).ne' (sub_pos.mpr (ratio_lt_one he hu')).ne']
  · dsimp
    rw [exp_neg]
    have hpos := exp_pos (b * e)
    have hgt : 1 < exp (b * e) := one_lt_exp_iff.mpr (mul_pos hb he)
    field_simp
    nlinarith

theorem oscillatorEnergy_eq {e b : ℝ} (he : 0 < e) (hb : 0 < b) :
    oscillatorEnergy e b = e * (1 / 2 + 1 / (exp (b * e) - 1)) := by
  simp [oscillatorEnergy, (logPartition_hasDerivAt he hb).deriv]

variable {s : Solid}

private theorem quantum_pos (a : ModelAssumptions s) : 0 < s.quantum :=
  mul_pos a.planck_pos a.frequency_pos

private theorem theta_pos (a : ModelAssumptions s) : 0 < s.theta :=
  div_pos (quantum_pos a) a.boltzmann_pos

private theorem classical_pos (a : ModelAssumptions s) : 0 < (3 * s.atoms : ℝ) * s.boltzmann :=
  mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr a.atoms_pos)) a.boltzmann_pos

theorem internalEnergy_eq (a : ModelAssumptions s) {T : ℝ} (hT : 0 < T) :
    internalEnergy s T = 3 * s.atoms * s.quantum * (1 / 2 + 1 / (exp (s.theta / T) - 1)) := by
  have hadd : internalEnergy s T =
      (3 * s.atoms : ℝ) * oscillatorEnergy s.quantum (1 / (s.boltzmann * T)) := by
    simp only [internalEnergy, oscillatorEnergy, log_pow, Nat.cast_mul, Nat.cast_ofNat,
      deriv_const_mul_field, mul_neg]
  rw [hadd, oscillatorEnergy_eq (quantum_pos a) (one_div_pos.mpr (mul_pos a.boltzmann_pos hT))]
  rw [show 1 / (s.boltzmann * T) * s.quantum = s.theta / T by unfold Solid.theta; ring]
  ring

theorem internalEnergy_hasDerivAt (a : ModelAssumptions s) {T : ℝ} (hT : 0 < T) :
    HasDerivAt (internalEnergy s)
      (3 * s.atoms * s.boltzmann * (s.theta / T)^2 * exp (s.theta / T) /
        (exp (s.theta / T) - 1)^2) T := by
  have hden : exp (s.theta / T) - 1 ≠ 0 :=
    (sub_pos.mpr (one_lt_exp_iff.mpr (div_pos (theta_pos a) hT))).ne'
  have hx := (hasDerivAt_const T s.theta).div (hasDerivAt_id T) hT.ne'
  have hd := (hx.exp.sub_const 1).inv hden
  have h := (hd.const_add (1 / 2)).const_mul (3 * s.atoms * s.quantum : ℝ)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hT] with t ht
    simpa [one_div] using internalEnergy_eq a ht
  · dsimp
    have hq : s.theta * s.boltzmann = s.quantum := div_mul_cancel₀ _ a.boltzmann_pos.ne'
    rw [← hq]
    field_simp [hT.ne', hden]
    ring

theorem heatCapacity_eq (a : ModelAssumptions s) {T : ℝ} (hT : 0 < T) :
    heatCapacity s T = 3 * s.atoms * s.boltzmann * (s.theta / T)^2 * exp (s.theta / T) /
      (exp (s.theta / T) - 1)^2 := (internalEnergy_hasDerivAt a hT).deriv

theorem heatCapacity_pos (a : ModelAssumptions s) {T : ℝ} (hT : 0 < T) : 0 < heatCapacity s T := by
  rw [heatCapacity_eq a hT]
  have hx := div_pos (theta_pos a) hT
  have hd := sub_pos.mpr (one_lt_exp_iff.mpr hx)
  exact div_pos (mul_pos (mul_pos (classical_pos a) (sq_pos_of_pos hx)) (exp_pos _))
    (sq_pos_of_pos hd)

/-- The half-argument form separates the temperature dependence from the classical limit. -/
private theorem capacity_sinh (a : ModelAssumptions s) {T : ℝ} (hT : 0 < T) :
    heatCapacity s T = 3 * s.atoms * s.boltzmann *
      ((s.theta / T / 2) / sinh (s.theta / T / 2))^2 := by
  rw [heatCapacity_eq a hT]
  set y := s.theta / T / 2
  have hy : 0 < y := half_pos (div_pos (theta_pos a) hT)
  have hx : s.theta / T = y + y := by dsimp [y]; ring
  have hs : sinh y = (exp y ^ 2 - 1) / (2 * exp y) := by
    rw [sinh_eq, exp_neg]
    field_simp
  have hd : exp y ^ 2 - 1 ≠ 0 := by
    have h := one_lt_exp_iff.mpr hy
    nlinarith [sq_nonneg (exp y - 1)]
  rw [hs, hx, exp_add, ← sq]
  field_simp [hd]
  ring

private theorem sinh_div_strictMono : StrictMonoOn (fun y : ℝ => sinh y / y) (Ioi 0) := by
  have hgap : StrictMonoOn (fun y : ℝ => y * cosh y - sinh y) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact ((continuous_id.mul continuous_cosh).sub continuous_sinh).continuousOn
    · intro y hy
      rw [interior_Ici, mem_Ioi] at hy
      have hd := ((hasDerivAt_id y).mul (hasDerivAt_cosh y)).sub (hasDerivAt_sinh y)
      rw [show deriv (fun y : ℝ => y * cosh y - sinh y) y = _ from hd.deriv]
      simpa using mul_pos hy (sinh_pos_iff.mpr hy)
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact continuous_sinh.continuousOn.div continuous_id.continuousOn fun _ hy => ne_of_gt hy
  · intro y hy
    rw [isOpen_Ioi.interior_eq, mem_Ioi] at hy
    have hg := hgap (show (0 : ℝ) ∈ Ici 0 from le_refl (0 : ℝ)) hy.le hy
    simp only [zero_mul, sinh_zero, sub_zero] at hg
    have hd := (hasDerivAt_sinh y).div (hasDerivAt_id y) hy.ne'
    rw [show deriv (fun y : ℝ => sinh y / y) y = _ from hd.deriv]
    simpa [mul_comm] using div_pos hg (sq_pos_of_pos hy)

theorem heatCapacity_strictMonoOn (a : ModelAssumptions s) :
    StrictMonoOn (heatCapacity s) (Ioi 0) := by
  intro T hT S hS hTS
  rw [capacity_sinh a hT, capacity_sinh a hS]
  have h₁ := half_pos (div_pos (theta_pos a) hT)
  have h₂ := half_pos (div_pos (theta_pos a) hS)
  have hlt := div_lt_div_of_pos_right (div_lt_div_of_pos_left (theta_pos a) hT hTS) zero_lt_two
  have hr := sinh_div_strictMono h₂ h₁ hlt
  have hi := one_div_lt_one_div_of_lt (div_pos (sinh_pos_iff.mpr h₂) h₂) hr
  simp only [one_div_div] at hi
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hi (div_pos h₁ (sinh_pos_iff.mpr h₁)).le
    (by decide : (2 : ℕ) ≠ 0)) (classical_pos a)

theorem heatCapacity_lt_classical (a : ModelAssumptions s) {T : ℝ} (hT : 0 < T) :
    heatCapacity s T < 3 * s.atoms * s.boltzmann := by
  rw [capacity_sinh a hT]
  have hy := half_pos (div_pos (theta_pos a) hT)
  have hs := sinh_pos_iff.mpr hy
  have hlt := (div_lt_one hs).mpr (self_lt_sinh_iff.mpr hy)
  exact mul_lt_of_lt_one_right (classical_pos a) (pow_lt_one₀ (div_pos hy hs).le hlt (by decide))

theorem heatCapacity_tendsto_classical (a : ModelAssumptions s) :
    Tendsto (heatCapacity s) atTop (𝓝 (3 * s.atoms * s.boltzmann)) := by
  have hx : Tendsto (fun T : ℝ => s.theta / T / 2) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using ((tendsto_id : Tendsto id atTop (atTop : Filter ℝ)).const_div_atTop s.theta).div_const 2
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      exact half_pos (div_pos (theta_pos a) hT)
  have hg : Tendsto (fun y : ℝ => sinh y / y) (𝓝[>] 0) (𝓝 1) := by
    simpa [smul_eq_mul, div_eq_inv_mul] using (hasDerivAt_sinh 0).tendsto_slope_zero_right
  have hi := ((hg.comp hx).inv₀ one_ne_zero).pow 2
  have hc := hi.const_mul (3 * s.atoms * s.boltzmann : ℝ)
  apply (tendsto_congr' ?_).mpr (by simpa [Function.comp_def] using hc)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact capacity_sinh a hT

theorem heatCapacity_eq_decay (a : ModelAssumptions s) {T : ℝ} (hT : 0 < T) :
    heatCapacity s T = 3 * s.atoms * s.boltzmann * (s.theta / T)^2 * exp (-(s.theta / T)) /
      (1 - exp (-(s.theta / T)))^2 := by
  rw [heatCapacity_eq a hT, exp_neg]
  have he := exp_pos (s.theta / T)
  have hd := sub_pos.mpr (one_lt_exp_iff.mpr (div_pos (theta_pos a) hT))
  have h : 1 - (exp (s.theta / T))⁻¹ = (exp (s.theta / T) - 1) / exp (s.theta / T) := by
    field_simp
  rw [h]
  field_simp [hd.ne']

private theorem reducedTemperature_at_zero (a : ModelAssumptions s) :
    Tendsto (fun T : ℝ => s.theta / T) (𝓝[>] 0) atTop := by
  simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop (theta_pos a)

private theorem correction_at_zero (a : ModelAssumptions s) :
    Tendsto (fun T : ℝ => (1 - exp (-(s.theta / T)))^2) (𝓝[>] 0) (𝓝 1) := by
  have he := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (reducedTemperature_at_zero a))
  simpa [Function.comp_def] using ((tendsto_const_nhds (x := (1 : ℝ))).sub he).pow 2

theorem heatCapacity_decay_ratio (a : ModelAssumptions s) :
    Tendsto (fun T => heatCapacity s T /
      (3 * s.atoms * s.boltzmann * (s.theta / T)^2 * exp (-(s.theta / T)))) (𝓝[>] 0) (𝓝 1) := by
  have h := (correction_at_zero a).inv₀ one_ne_zero
  apply (tendsto_congr' ?_).mpr (by simpa using h)
  filter_upwards [self_mem_nhdsWithin] with T hT
  rw [heatCapacity_eq_decay a hT]
  have hp := mul_pos (mul_pos (classical_pos a) (sq_pos_of_pos (div_pos (theta_pos a) hT)))
    (exp_pos (-(s.theta / T)))
  rw [div_right_comm, div_self hp.ne', one_div]

theorem heatCapacity_tendsto_zero (a : ModelAssumptions s) :
    Tendsto (heatCapacity s) (𝓝[>] 0) (𝓝 0) := by
  have hn := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (reducedTemperature_at_zero a)).const_mul (3 * s.atoms * s.boltzmann : ℝ)
  have h := hn.div (correction_at_zero a) one_ne_zero
  apply (tendsto_congr' ?_).mpr (by simpa [Function.comp_def, ← mul_assoc] using h)
  filter_upwards [self_mem_nhdsWithin] with T hT
  exact heatCapacity_eq_decay a hT

theorem modelAssumptions_bridge (a : ModelAssumptions s) {T : ℝ} (hT : 0 < T) :
    0 < heatCapacity s T ∧ heatCapacity s T < 3 * s.atoms * s.boltzmann ∧
      StrictMonoOn (heatCapacity s) (Ioi 0) :=
  ⟨heatCapacity_pos a hT, heatCapacity_lt_classical a hT, heatCapacity_strictMonoOn a⟩

end

theorem modelAssumptions_nonempty : ModelAssumptions ⟨1, 1, 1, 1⟩ :=
  ⟨Nat.zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one⟩

end ChemPaperLib.MaterialsAndSolidState.EinsteinHeatCapacity
