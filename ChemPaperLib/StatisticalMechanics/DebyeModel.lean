import ChemPaperLib.StatisticalMechanics.EinsteinSolid
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.NumberTheory.ZetaValues

/-!
# Debye heat capacity of an isotropic solid

## ModelAssumptions

A positive integral number of atoms occupies a positive volume. Three independent
linear acoustic branches have the same positive sound speed and a common sharp cutoff.
Each mode has the Einstein oscillator heat capacity. The reduced Planck constant,
Boltzmann constant, and temperatures used for the thermal laws are positive.

Reference: Kittel, *Introduction to Solid State Physics*, 8th ed. (2005), Ch. 5.
-/

namespace ChemPaperLib.StatisticalMechanics.DebyeModel

noncomputable section

open Real Set Filter Topology MeasureTheory
open ChemPaperLib.MaterialsAndSolidState.DulongPetit (modeHeatCapacity einsteinFactor)

structure ModelAssumptions where
  N : ℕ
  V : ℝ
  soundSpeed : ℝ
  hbar : ℝ
  kB : ℝ
  sites_pos : 0 < N
  volume_pos : 0 < V
  speed_pos : 0 < soundSpeed
  hbar_pos : 0 < hbar
  kB_pos : 0 < kB

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨1, 1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos, one_pos⟩⟩

variable (M : ModelAssumptions)

/-- Density per unit angular frequency on the acoustic band. -/
def density (ω : ℝ) := 3 * M.V / (2 * π ^ 2 * M.soundSpeed ^ 3) * ω ^ 2

def cutoff := M.soundSpeed * (6 * π ^ 2 * M.N / M.V) ^ (1 / 3 : ℝ)

def debyeTemperature := M.hbar * cutoff M / M.kB

private theorem atom_pos : 0 < (M.N : ℝ) := by exact_mod_cast M.sites_pos

private theorem cutoff_pos : 0 < cutoff M := by
  unfold cutoff
  have := atom_pos M
  have := M.volume_pos
  exact mul_pos M.speed_pos (Real.rpow_pos_of_pos (by positivity) _)

private theorem theta_pos : 0 < debyeTemperature M :=
  div_pos (mul_pos M.hbar_pos (cutoff_pos M)) M.kB_pos

private theorem cutoff_cube :
    cutoff M ^ 3 = M.soundSpeed ^ 3 * (6 * π ^ 2 * M.N / M.V) := by
  have := M.volume_pos
  simpa only [cutoff, mul_pow, one_div, Nat.cast_ofNat] using congrArg (M.soundSpeed ^ 3 * ·)
    (Real.rpow_inv_natCast_pow (x := 6 * π ^ 2 * M.N / M.V) (by positivity) (by decide : 3 ≠ 0))

theorem modeCount (b : ℝ) :
    (∫ ω in 0..b, density M ω) = M.V * b ^ 3 / (2 * π ^ 2 * M.soundSpeed ^ 3) := by
  simp only [density, intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

/-- Counting three modes per atom uniquely determines the frequency cutoff. -/
theorem modeCount_eq_iff (b : ℝ) :
    (∫ ω in 0..b, density M ω) = 3 * M.N ↔ b = cutoff M := by
  have hden : 2 * π ^ 2 * M.soundSpeed ^ 3 ≠ 0 := by have := M.speed_pos; positivity
  rw [modeCount, div_eq_iff hden]
  have h := cutoff_cube M
  field_simp [M.volume_pos.ne'] at h
  constructor
  · intro hb
    apply (show Odd 3 by decide).pow_injective (R := ℝ)
    apply mul_left_cancel₀ M.volume_pos.ne'
    linarith only [hb, h]
  · rintro rfl
    linarith only [h]

theorem density_normalized (ω : ℝ) :
    density M ω = 9 * M.N * ω ^ 2 / cutoff M ^ 3 := by
  rw [density, cutoff_cube]
  have := atom_pos M
  field_simp [M.speed_pos.ne', M.volume_pos.ne', Real.pi_ne_zero, this.ne']
  ring

/-- The mode response is the single-mode contribution to the canonical Einstein solid. -/
theorem einstein_mode (E : EinsteinSolid.ModelAssumptions) {T : ℝ} (hT : 0 < T) :
    EinsteinSolid.heatCapacity E T =
      3 * E.N * modeHeatCapacity E.kB (EinsteinSolid.theta E) T := by
  rw [EinsteinSolid.heatCapacity_eq E hT, modeHeatCapacity]
  ring

private def einsteinAt {ω : ℝ} (hω : 0 < ω) : EinsteinSolid.ModelAssumptions :=
  ⟨M.N, M.hbar, ω, M.kB, M.sites_pos, M.hbar_pos, hω, M.kB_pos⟩

/-- Per-mode canonical heat capacity, obtained by dividing the Einstein solid's
temperature derivative by its number of independent modes. At zero frequency
the response takes its continuous limiting value. -/
def oscillatorCapacity (ω T : ℝ) :=
  if hω : 0 < ω then EinsteinSolid.heatCapacity (einsteinAt M hω) T / (3 * M.N) else M.kB

theorem oscillatorCapacity_eq {ω T : ℝ} (hω : 0 < ω) (hT : 0 < T) :
    oscillatorCapacity M ω T = modeHeatCapacity M.kB (M.hbar * ω / M.kB) T := by
  rw [oscillatorCapacity, dite_eq_left hω, einstein_mode _ hT]
  have := atom_pos M
  exact mul_div_cancel_left₀ _ (by positivity : 3 * (M.N : ℝ) ≠ 0)

/-- The heat capacity before changing the frequency variable. -/
def heatCapacity (T : ℝ) :=
  ∫ ω in 0..cutoff M, density M ω * oscillatorCapacity M ω T

private def modeFactor (x : ℝ) := exp x / dslope exp 0 x ^ 2

private theorem slope_ne (x : ℝ) : dslope exp 0 x ≠ 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [dslope_same, Real.deriv_exp]
  · rw [dslope_of_ne _ hx, slope_def_field, exp_zero, sub_zero]
    exact div_ne_zero (sub_ne_zero.mpr (by simpa using hx)) hx

private theorem slope_cont : Continuous (dslope exp 0) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · exact continuousAt_dslope_same.mpr (Real.differentiable_exp 0)
  · exact (continuousAt_dslope_of_ne hx).mpr Real.continuous_exp.continuousAt

private theorem factor_cont : Continuous modeFactor :=
  Real.continuous_exp.div (slope_cont.pow 2) fun x => pow_ne_zero _ (slope_ne x)

private theorem factor_zero : modeFactor 0 = 1 := by simp [modeFactor, dslope_same, Real.deriv_exp]

private theorem factor_eq {x : ℝ} (hx : x ≠ 0) : modeFactor x = einsteinFactor x := by
  rw [modeFactor, dslope_of_ne _ hx, slope_def_field, exp_zero, sub_zero, einsteinFactor]
  rw [div_pow, div_div_eq_mul_div]
  ring

/-- The removable value of the weighted integrand at zero is zero. -/
def kernel (x : ℝ) := x ^ 4 * exp x / (exp x - 1) ^ 2

private theorem kernel_eq (x : ℝ) : kernel x = x ^ 2 * modeFactor x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [kernel]
  · rw [factor_eq hx, einsteinFactor, kernel]
    ring

theorem kernel_continuous : Continuous kernel := by
  simp_rw [funext kernel_eq]
  exact (continuous_id.pow 2).mul factor_cont

theorem kernel_intervalIntegrable (a b : ℝ) : IntervalIntegrable kernel volume a b :=
  kernel_continuous.intervalIntegrable _ _

theorem kernel_quadratic :
    Tendsto (fun x => kernel x / x ^ 2) (𝓝[≠] 0) (𝓝 1) := by
  rw [← factor_zero]
  refine ((factor_cont.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [kernel_eq, mul_div_cancel_left₀ _ (pow_ne_zero 2 hx)]

private def scale (T : ℝ) := M.hbar / M.kB / T

private theorem scale_pos {T : ℝ} (hT : 0 < T) : 0 < scale M T :=
  div_pos (div_pos M.hbar_pos M.kB_pos) hT

private theorem scale_cutoff (T : ℝ) : scale M T * cutoff M = debyeTemperature M / T := by
  unfold scale debyeTemperature
  ring

private def weight (ω : ℝ) := density M ω * M.kB

private theorem weight_pos {ω : ℝ} (hω : 0 < ω) : 0 < weight M ω := by
  unfold weight density
  have := M.volume_pos
  have := M.speed_pos
  have := M.kB_pos
  positivity

private theorem weight_cont : Continuous (weight M) := by unfold weight density; fun_prop

private theorem weight_integral :
    (∫ ω in 0..cutoff M, weight M ω) = 3 * M.N * M.kB := by
  unfold weight
  rw [intervalIntegral.integral_mul_const, (modeCount_eq_iff M _).mpr rfl]

private theorem capacity_eq_weight {T : ℝ} (hT : 0 < T) :
    heatCapacity M T = ∫ ω in 0..cutoff M, weight M ω * modeFactor (scale M T * ω) := by
  unfold heatCapacity
  apply intervalIntegral.integral_congr
  intro ω hω
  simp only [uIcc_of_le (cutoff_pos M).le] at hω
  rcases eq_or_lt_of_le hω.1 with rfl | hp
  · simp [weight, density]
  · dsimp only
    rw [oscillatorCapacity_eq M hp hT, factor_eq (mul_ne_zero (scale_pos M hT).ne' hp.ne'),
      einsteinFactor, modeHeatCapacity, weight,
      show M.hbar * ω / M.kB / T = scale M T * ω by unfold scale; ring]
    ring

theorem heatCapacity_integral {T : ℝ} (hT : 0 < T) :
    heatCapacity M T = 9 * M.N * M.kB * (T / debyeTemperature M) ^ 3 *
      ∫ x in 0..debyeTemperature M / T, kernel x := by
  let a := scale M T
  have ha : a ≠ 0 := (scale_pos M hT).ne'
  have hD := (cutoff_pos M).ne'
  have had : a * cutoff M = debyeTemperature M / T := scale_cutoff M T
  have he (ω : ℝ) : weight M ω * modeFactor (a * ω) =
      (9 * M.N * M.kB / (cutoff M ^ 3 * a ^ 2)) * kernel (a * ω) := by
    rw [weight, density_normalized, kernel_eq]
    field_simp
  rw [capacity_eq_weight M hT]
  change (∫ ω in 0..cutoff M, weight M ω * modeFactor (a * ω)) = _
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left kernel ha,
    mul_zero, had, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [show T / debyeTemperature M = (a * cutoff M)⁻¹ by rw [had, inv_div]]
  field_simp

private theorem factor_strictAnti : StrictAntiOn modeFactor (Ioi 0) := by
  -- The sign of the derivative reduces to (x - 2) exp x + x + 2 > 0.
  have hinc : StrictMonoOn (fun x : ℝ => (x - 2) * exp x + x + 2) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (by fun_prop)
    intro x hx
    have hx' : 0 < x := by simpa using hx
    have hh := ((((hasDerivAt_id x).sub_const 2).mul (Real.hasDerivAt_exp x)).add
      (hasDerivAt_id x)).add_const 2
    rw [show deriv (fun t : ℝ => (t - 2) * exp t + t + 2) x = _ from hh.deriv]
    have h := Real.add_one_lt_exp (neg_ne_zero.mpr hx'.ne')
    rw [exp_neg, ← one_div, lt_div_iff₀ (exp_pos x)] at h
    dsimp
    linarith
  apply strictAntiOn_of_deriv_neg (convex_Ioi _) factor_cont.continuousOn
  intro x hx
  have hp : 0 < x := interior_subset hx
  have hd := sub_pos.mpr (one_lt_exp_iff.mpr hp)
  have hsign := hinc (show (0 : ℝ) ∈ Ici 0 by simp) hp.le hp
  simp only [exp_zero, zero_sub, mul_one, add_zero] at hsign
  have hder := (((hasDerivAt_id x).pow 2).mul (Real.hasDerivAt_exp x)).div
    (((Real.hasDerivAt_exp x).sub_const 1).pow 2) (pow_ne_zero _ hd.ne')
  have heq : modeFactor =ᶠ[𝓝 x] einsteinFactor :=
    (lt_mem_nhds hp).mono fun y hy => factor_eq hy.ne'
  rw [heq.deriv_eq, show deriv einsteinFactor x = _ from hder.deriv]
  dsimp
  apply div_neg_of_neg_of_pos _ (by positivity)
  have hneg := mul_neg_of_pos_of_neg (mul_pos (mul_pos hp (exp_pos x)) hd)
    (neg_neg_of_pos (show 0 < (x - 2) * exp x + x + 2 by linarith))
  linarith only [hneg]

private theorem weighted_cont (a : ℝ) :
    Continuous (fun ω => weight M ω * modeFactor (a * ω)) :=
  (weight_cont M).mul (factor_cont.comp (continuous_const.mul continuous_id))

private theorem compare_integrals {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ ω, 0 < ω → f ω < g ω) :
    (∫ ω in 0..cutoff M, f ω) < ∫ ω in 0..cutoff M, g ω :=
  intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (cutoff_pos M)
    hf.continuousOn hg.continuousOn (fun ω hω => (h ω hω.1).le)
    ⟨cutoff M, ⟨(cutoff_pos M).le, le_rfl⟩, h _ (cutoff_pos M)⟩

theorem heatCapacity_bounds {T : ℝ} (hT : 0 < T) :
    0 < heatCapacity M T ∧ heatCapacity M T < 3 * M.N * M.kB := by
  rw [capacity_eq_weight M hT, ← weight_integral M]
  constructor
  · have h := compare_integrals M (f := fun _ => 0) continuous_const
      (weighted_cont M (scale M T)) (fun ω hω => mul_pos (weight_pos M hω)
        (div_pos (exp_pos _) (sq_pos_of_ne_zero (slope_ne _))))
    simpa using h
  · apply compare_integrals M (weighted_cont M _) (weight_cont M)
    intro ω hω
    have hx := mul_pos (scale_pos M hT) hω
    rw [factor_eq hx.ne']
    exact mul_lt_of_lt_one_right (weight_pos M hω)
      (ChemPaperLib.MaterialsAndSolidState.DulongPetit.einsteinFactor_lt_one hx)

theorem heatCapacity_strictMono : StrictMonoOn (heatCapacity M) (Ioi 0) := by
  intro T hT U hU hTU
  rw [capacity_eq_weight M hT, capacity_eq_weight M hU]
  apply compare_integrals M (weighted_cont M _) (weighted_cont M _)
  intro ω hω
  apply mul_lt_mul_of_pos_left _ (weight_pos M hω)
  apply factor_strictAnti (mul_pos (scale_pos M hU) hω) (mul_pos (scale_pos M hT) hω)
  exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_left (div_pos M.hbar_pos M.kB_pos) hT hTU) hω

/-- Rescaling to the unit interval isolates the quadratic leading term of the
kernel. Its normalized integral at zero is three times the integral of u². -/
theorem kernel_normalized_tendsto :
    Tendsto (fun y : ℝ => 3 / y ^ 3 * ∫ x in 0..y, kernel x) (𝓝[≠] 0) (𝓝 1) := by
  have hc := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun y u : ℝ => u ^ 2 * modeFactor (y * u))
    (by
      change Continuous (fun p : ℝ × ℝ => p.2 ^ 2 * modeFactor (p.1 * p.2))
      apply Continuous.mul
      · exact continuous_snd.pow 2
      · exact factor_cont.comp (continuous_fst.mul continuous_snd)) 0 1
  have h := ((hc.tendsto 0).mono_left (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).const_mul 3
  simp only [zero_mul, factor_zero, mul_one, integral_pow] at h
  norm_num at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hne : y ≠ 0 := hy
  have hs := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1) kernel y
  simp only [smul_eq_mul, mul_zero, mul_one] at hs
  have he (u : ℝ) : kernel (y * u) = y ^ 2 * (u ^ 2 * modeFactor (y * u)) := by
    rw [kernel_eq, mul_pow, mul_assoc]
  simp_rw [he] at hs
  rw [intervalIntegral.integral_const_mul] at hs
  rw [← hs]
  field_simp
  simp only [mul_comm y]

theorem heatCapacity_tendsto_dulongPetit :
    Tendsto (heatCapacity M) atTop (𝓝 (3 * M.N * M.kB)) := by
  have hs : Tendsto (fun T : ℝ => debyeTemperature M / T) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (debyeTemperature M)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT using (div_pos (theta_pos M) hT).ne'
  have h := (kernel_normalized_tendsto.comp hs).const_mul (3 * M.N * M.kB)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [heatCapacity_integral M hT]
  dsimp only [Function.comp_apply]
  simp only [div_eq_mul_inv, mul_pow, inv_pow, mul_inv_rev, inv_inv]
  ring

/-- The Bose integral obtained after integration by parts. -/
private def bose (x : ℝ) := x ^ 3 / (exp x - 1)

private theorem bose_cont : Continuous bose := by
  have he (x : ℝ) : bose x = x ^ 2 / dslope exp 0 x := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp [bose]
    · rw [dslope_of_ne _ hx, slope_def_field, exp_zero, sub_zero, bose, div_div_eq_mul_div]
      ring
  rw [funext he]
  exact (continuous_id.pow 2).div slope_cont slope_ne

/-- Evaluation of the Bose integral by geometric expansion, the Gamma integral
at four, and the real zeta series at four. -/
theorem bose_integral :
    (∫ x : ℝ in Ioi 0, x ^ 3 / (exp x - 1)) = π ^ 4 / 15 := by
  let term (n : ℕ) (x : ℝ) := x ^ 3 * exp (-(((n : ℝ) + 1) * x))
  have hterm (n : ℕ) : (∫ x in Ioi 0, term n x) = 6 * (1 / (n + 1 : ℝ) ^ 4) := by
    have hg : Gamma 4 = 6 := by convert Gamma_nat_eq_factorial 3 using 1 <;> norm_num
    have h := integral_rpow_mul_exp_neg_mul_Ioi (a := 4) (r := (n : ℝ) + 1)
      (by norm_num) (by positivity)
    norm_num only [show (4 : ℝ) - 1 = 3 by norm_num, Real.rpow_ofNat, hg, div_pow, one_pow] at h
    exact h.trans (mul_comm ..)
  have hsum : HasSum (fun n : ℕ => 6 * (1 / (n + 1 : ℝ) ^ 4)) (π ^ 4 / 15) := by
    have h := ((hasSum_nat_add_iff' 1).mpr hasSum_zeta_four).mul_left 6
    convert h using 1 <;> simp
    ring
  have hInt (n : ℕ) : IntegrableOn (term n) (Ioi 0) := by
    by_contra hn
    have eq := (hterm n).symm.trans (integral_undef hn)
    exact (by positivity : 0 < 6 * (1 / (n + 1 : ℝ) ^ 4)).ne' eq
  have hnorm (n : ℕ) : (∫ x in Ioi 0, ‖term n x‖) = ∫ x in Ioi 0, term n x := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    exact Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx.le _) (exp_pos _).le)
  have hinter := hasSum_integral_of_summable_integral_norm hInt
    (by simpa only [hnorm, hterm] using hsum.summable)
  have he (x : ℝ) (hx : 0 < x) : (∑' n, term n x) = x ^ 3 / (exp x - 1) := by
    have hr := exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
    have heq (n : ℕ) : term n x = (x ^ 3 * exp (-x)) * exp (-x) ^ n := by
      dsimp only [term]
      rw [← exp_nat_mul, mul_assoc, ← exp_add]
      congr 2
      ring
    simp_rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (exp_pos _).le hr, exp_neg]
    have hd := (sub_pos.mpr (one_lt_exp_iff.mpr hx)).ne'
    have hr' : 1 - (exp x)⁻¹ ≠ 0 := by rw [← exp_neg]; exact (sub_pos.mpr hr).ne'
    field_simp
  calc
    _ = ∫ x in Ioi 0, ∑' n, term n x :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx => (he x hx).symm
    _ = _ := hinter.unique (hsum.congr_fun hterm)

private theorem bose_integrable : IntegrableOn bose (Ioi 0) := by
  by_contra h
  have eq := bose_integral.symm.trans (integral_undef (f := bose) h)
  exact (by positivity : 0 < π ^ 4 / 15).ne' eq

/-- Finite-cutoff integration by parts. The boundary term at zero vanishes. -/
private theorem truncated_integral {y : ℝ} (hy : 0 ≤ y) :
    (∫ x in 0..y, kernel x) = 4 * (∫ x in 0..y, bose x) - y * bose y := by
  have hder (x : ℝ) (hx : x ∈ Ioo 0 y) :
      HasDerivAt (fun t => t * bose t) (4 * bose x - kernel x) x := by
    have hd := (sub_pos.mpr (one_lt_exp_iff.mpr hx.1)).ne'
    have h := (hasDerivAt_id x).mul (((hasDerivAt_id x).pow 3).div
      ((Real.hasDerivAt_exp x).sub_const 1) hd)
    convert h using 1
    · rfl
    · unfold bose kernel
      dsimp
      field_simp
      ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy
    (continuous_id.mul bose_cont).continuousOn hder
    (((continuous_const.mul bose_cont).sub kernel_continuous).intervalIntegrable 0 y)
  change (∫ x in 0..y, 4 * bose x - kernel x) = y * bose y - 0 * bose 0 at hi
  rw [intervalIntegral.integral_sub (f := fun x => 4 * bose x)
    ((continuous_const.mul bose_cont).intervalIntegrable _ _)
    (kernel_intervalIntegrable _ _), intervalIntegral.integral_const_mul, zero_mul, sub_zero] at hi
  linarith only [hi]

private theorem boundary_tendsto :
    Tendsto (fun y => y * bose y) atTop (𝓝 0) := by
  have hd := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_exp_neg_atTop_nhds_zero
  have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).div hd (by norm_num)
  simp only [sub_zero, div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  change y ^ 4 * exp (-y) / (1 - exp (-y)) = y * bose y
  rw [exp_neg, bose]
  have hd₁ := (sub_pos.mpr (one_lt_exp_iff.mpr hy)).ne'
  have hd₂ : 1 - (exp y)⁻¹ ≠ 0 := by
    rw [← exp_neg]
    exact (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hy))).ne'
  field_simp

private theorem truncated_tendsto :
    Tendsto (fun y => ∫ x in 0..y, kernel x) atTop (𝓝 (4 * π ^ 4 / 15)) := by
  have h := ((intervalIntegral_tendsto_integral_Ioi 0 bose_integrable tendsto_id).const_mul
    4).sub boundary_tendsto
  change Tendsto _ _ (𝓝 (4 * (∫ x in Ioi 0, x ^ 3 / (exp x - 1)) - 0)) at h
  rw [bose_integral, sub_zero, ← mul_div_assoc] at h
  exact h.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun _ hy => (truncated_integral hy).symm)

theorem kernel_integrable : IntegrableOn kernel (Ioi 0) := by
  apply integrableOn_Ioi_of_intervalIntegral_norm_tendsto (4 * π ^ 4 / 15) 0
    (fun y => (kernel_intervalIntegrable 0 y).1) tendsto_id
  have hnorm (x : ℝ) : ‖kernel x‖ = kernel x := by
    apply Real.norm_of_nonneg
    unfold kernel
    positivity
  simpa only [hnorm, id_eq] using truncated_tendsto

theorem debye_integral : (∫ x in Ioi 0, kernel x) = 4 * π ^ 4 / 15 :=
  tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 kernel_integrable tendsto_id)
    truncated_tendsto

theorem heatCapacity_lowTemperature_ratio :
    Tendsto (fun T => heatCapacity M T / (9 * M.N * M.kB * (T / debyeTemperature M) ^ 3))
      (𝓝[>] 0) (𝓝 (∫ x in Ioi 0, kernel x)) := by
  have hs : Tendsto (fun T : ℝ => debyeTemperature M / T) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_nhdsGT_zero : Tendsto (fun T : ℝ => T⁻¹) (𝓝[>] 0) atTop).const_mul_atTop
        (theta_pos M)
  refine (intervalIntegral_tendsto_integral_Ioi 0 kernel_integrable hs).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  have hp : 0 < T := hT
  have := atom_pos M
  have := M.kB_pos
  have := theta_pos M
  rw [heatCapacity_integral M hp, mul_div_cancel_left₀ _ (by positivity)]

/-- The exact coefficient of the low-temperature cubic law. -/
theorem heatCapacity_cubic_law :
    Tendsto (fun T => heatCapacity M T / (T / debyeTemperature M) ^ 3) (𝓝[>] 0)
      (𝓝 (12 * π ^ 4 / 5 * M.N * M.kB)) := by
  have h := (heatCapacity_lowTemperature_ratio M).const_mul (9 * M.N * M.kB)
  rw [debye_integral] at h
  convert h using 1
  · funext T
    have := atom_pos M
    have := M.kB_pos
    rw [← div_div, ← mul_div_assoc, mul_div_cancel₀ _ (by positivity)]
  · congr 1
    ring

end

end ChemPaperLib.StatisticalMechanics.DebyeModel
