import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble

/-!
# Photon gas, Planck spectrum and the Stefan-Boltzmann law

## ModelAssumptions

A cavity mode of frequency `ν` has excitation energies `n h ν`, with the ground
state energy subtracted and photon chemical potential zero. The two transverse
polarizations have independent occupation numbers. Frequencies are ordinary
frequencies (cycles per unit time). The temperature, Planck constant, Boltzmann
constant and light speed are positive. The continuum spectrum is the mean energy
per mode times the two-polarization mode density. Isotropy gives a
uniform direction cosine on the interval from −1 to 1.

Reference: Pathria and Beale, *Statistical Mechanics*, 3rd ed. (2011), Ch. 7.
-/

namespace ChemPaperLib.StatisticalMechanics.PlanckRadiation

noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology

/-- Canonical weight of the level with `n` photons. -/
def weight (β h ν : ℝ) (n : ℕ) : ℝ := exp (-(β * h * ν) * n)

/-- Single-mode partition sum. -/
def partition (β h ν : ℝ) : ℝ := ∑' n, weight β h ν n

/-- Normalized canonical expectation of the photon number. -/
def occupation (β h ν : ℝ) : ℝ := (∑' n : ℕ, n * weight β h ν n) / partition β h ν

private theorem weight_eq (β h ν : ℝ) (n : ℕ) :
    weight β h ν n = exp (-(β * h * ν)) ^ n := by
  rw [weight, mul_comm, Real.exp_nat_mul]

theorem partition_eq {β h ν : ℝ} (hβ : 0 < β) (hh : 0 < h) (hν : 0 < ν) :
    partition β h ν = (1 - exp (-(β * h * ν)))⁻¹ := by
  simp_rw [partition, weight_eq]
  exact tsum_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))

private theorem moment_sum {β h ν : ℝ} (hβ : 0 < β) (hh : 0 < h) (hν : 0 < ν) :
    ∑' n : ℕ, n * weight β h ν n = exp (-(β * h * ν)) / (1 - exp (-(β * h * ν))) ^ 2 := by
  simp_rw [weight_eq]
  apply tsum_coe_mul_geometric_of_norm_lt_one
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_lt_one_iff]
  exact neg_neg_of_pos (by positivity)

/-- Grouping the states of two polarizations by total excitation recovers
the square of the one-polarization partition function. -/
theorem polarization_pair_partition {β h ν : ℝ} (hβ : 0 < β) (hh : 0 < h) (hν : 0 < ν) :
    ∑' n : ℕ, ((MicrocanonicalEnsemble.oscillatorShell n).card : ℝ) * weight β h ν n =
      partition β h ν ^ 2 := by
  let q := exp (-(β * h * ν))
  have hq : q < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  have hn : ‖q‖ < 1 := by simpa [q, Real.norm_eq_abs, abs_of_pos (exp_pos _)] using hq
  simp_rw [MicrocanonicalEnsemble.oscillator_shell_card, Nat.cast_add, Nat.cast_one,
    weight_eq, add_mul, one_mul]
  rw [partition_eq hβ hh hν]
  change ∑' n : ℕ, ((n : ℝ) * q ^ n + q ^ n) = (1 - q)⁻¹ ^ 2
  rw [((hasSum_coe_mul_geometric_of_norm_lt_one hn).add
    (hasSum_geometric_of_lt_one (exp_pos _).le hq)).tsum_eq]
  change q / (1 - q) ^ 2 + (1 - q)⁻¹ = (1 - q)⁻¹ ^ 2
  field_simp [sub_ne_zero.mpr hq.ne']
  ring

private theorem ratio_eq (x : ℝ) :
    exp (-x) / (1 - exp (-x)) = 1 / (exp x - 1) := by
  rw [exp_neg]
  rw [show 1 - (exp x)⁻¹ = (exp x - 1) / exp x by field_simp]
  simp [div_eq_mul_inv, exp_ne_zero]

theorem occupation_eq {β h ν : ℝ} (hβ : 0 < β) (hh : 0 < h) (hν : 0 < ν) :
    occupation β h ν = 1 / (exp (β * h * ν) - 1) := by
  rw [occupation, moment_sum hβ hh hν, partition_eq hβ hh hν, ← ratio_eq]
  have hq : exp (-(β * h * ν)) < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  field_simp [sub_ne_zero.mpr hq.ne']

theorem occupation_pos {β h ν : ℝ} (hβ : 0 < β) (hh : 0 < h) (hν : 0 < ν) :
    0 < occupation β h ν := by
  rw [occupation_eq hβ hh hν]
  exact one_div_pos.mpr (sub_pos.mpr (one_lt_exp_iff.mpr (by positivity)))

theorem occupation_eq_log_deriv {β h ν : ℝ} (hβ : 0 < β) (hh : 0 < h) (hν : 0 < ν) :
    occupation β h ν = -(1 / (h * ν)) * deriv (fun b => log (partition b h ν)) β := by
  let q := exp (-(β * h * ν))
  have hq : q < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  have hd : HasDerivAt (fun b : ℝ => exp (-(b * h * ν))) (q * -(h * ν)) β := by
    simpa [q] using (((hasDerivAt_id β).mul_const h).mul_const ν).neg.exp
  have hd' := ((hd.const_sub 1).log (sub_ne_zero.mpr hq.ne')).neg
  have he : (fun b => log (partition b h ν)) =ᶠ[𝓝 β]
      (fun b => -log (1 - exp (-(b * h * ν)))) := by
    filter_upwards [lt_mem_nhds hβ] with b hb
    rw [partition_eq hb hh hν, log_inv]
  have hdLog : HasDerivAt (fun b => -log (1 - exp (-(b * h * ν))))
      (-(-(q * -(h * ν)) / (1 - q))) β := hd'
  rw [he.deriv_eq, hdLog.deriv, occupation_eq hβ hh hν, ← ratio_eq]
  change q / (1 - q) = _
  field_simp [hh.ne', hν.ne', sub_ne_zero.mpr hq.ne']

theorem rayleigh_jeans_limit {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) :
    Tendsto (fun ν => occupation β h ν * (β * h * ν)) (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun ν : ℝ => exp (β * h * ν)) (β * h) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (β * h)).exp
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  simp only [slope_fun_def_field, mul_zero, exp_zero, sub_zero] at hs
  have hl := (tendsto_const_nhds (x := β * h)).div hs (mul_pos hβ hh).ne'
  rw [div_self (mul_pos hβ hh).ne'] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ν hν
  rw [occupation_eq hβ hh hν]
  change β * h / ((exp (β * h * ν) - 1) / ν) = _
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem wien_tail {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) :
    Tendsto (fun ν => occupation β h ν / exp (-(β * h * ν))) atTop (𝓝 1) := by
  have he := tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_const_mul_atTop_of_pos (mul_pos hβ hh)).mpr tendsto_id)
  have hl := ((tendsto_const_nhds (x := (1 : ℝ))).sub he).inv₀ (by norm_num)
  simp only [sub_zero, inv_one] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν
  rw [occupation_eq hβ hh hν, ← ratio_eq]
  change (1 - exp (-(β * h * ν)))⁻¹ = _
  field_simp

/-- Continuum cavity mode density per unit volume and ordinary frequency,
including both transverse polarizations. -/
def modeDensity (c ν : ℝ) : ℝ := 8 * π * ν ^ 2 / c ^ 3

/-- Spectral energy density is the mode density times mean energy per mode. -/
def spectralDensity (h k c T ν : ℝ) : ℝ :=
  modeDensity c ν * (h * ν) * occupation (1 / (k * T)) h ν

/-- Dimensionless frequency profile. -/
def profile (x : ℝ) : ℝ := x ^ 3 / (exp x - 1)

theorem planck_spectrum {h k T ν : ℝ} (c : ℝ) (hh : 0 < h) (hk : 0 < k)
    (hT : 0 < T) (hν : 0 < ν) :
    spectralDensity h k c T ν = (8 * π * h * ν ^ 3 / c ^ 3) / (exp (h * ν / (k * T)) - 1) := by
  rw [spectralDensity, occupation_eq (by positivity) hh hν, modeDensity,
    show 1 / (k * T) * h * ν = h * ν / (k * T) by ring]
  ring

theorem spectral_scaling {h k T ν : ℝ} (c : ℝ) (hh : 0 < h) (hk : 0 < k)
    (hT : 0 < T) (hν : 0 < ν) :
    spectralDensity h k c T ν =
      (8 * π * k ^ 3 * T ^ 3 / (c ^ 3 * h ^ 2)) * profile (h * ν / (k * T)) := by
  rw [planck_spectrum c hh hk hT hν, profile]
  simp only [mul_pow, div_eq_mul_inv, mul_inv_rev, inv_pow]
  field_simp [hh.ne', hk.ne', hT.ne']

private def wienNumerator (x : ℝ) := (3 - x) * exp x - 3

private theorem numerator_deriv (x : ℝ) :
    HasDerivAt wienNumerator ((2 - x) * exp x) x := by
  convert (((hasDerivAt_id x).const_sub 3).mul (hasDerivAt_exp x)).sub_const 3 using 1 <;>
    first | rfl | (simp only [id_eq]; ring)

theorem profile_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt profile (x ^ 2 * ((3 - x) * exp x - 3) / (exp x - 1) ^ 2) x := by
  have he := sub_ne_zero.mpr (one_lt_exp_iff.mpr hx).ne'
  convert ((hasDerivAt_pow 3 x).div ((hasDerivAt_exp x).sub_const 1) he) using 1 <;>
    first | rfl | ring

private theorem numerator_increases : StrictMonoOn wienNumerator (Icc 0 2) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..)
    (fun x _ => (numerator_deriv x).continuousAt.continuousWithinAt)
  intro x hx
  rw [interior_Icc] at hx
  rw [(numerator_deriv x).deriv]
  exact mul_pos (sub_pos.mpr hx.2) (exp_pos _)

private theorem numerator_decreases : StrictAntiOn wienNumerator (Ici 2) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
    (fun x _ => (numerator_deriv x).continuousAt.continuousWithinAt)
  intro x hx
  rw [interior_Ici] at hx
  rw [(numerator_deriv x).deriv]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hx) (exp_pos _)

private theorem exists_wien_root : ∃ x ∈ Ioo 2 3, wienNumerator x = 0 := by
  apply intermediate_value_Ioo' (by norm_num : (2 : ℝ) ≤ 3)
    (fun x _ => (numerator_deriv x).continuousAt.continuousWithinAt)
  constructor
  · norm_num [wienNumerator]
  · have hp := numerator_increases (show (0 : ℝ) ∈ Icc 0 2 by constructor <;> norm_num)
      (show (2 : ℝ) ∈ Icc 0 2 by constructor <;> norm_num) (by norm_num)
    simpa [wienNumerator] using hp

/-- Dimensionless peak frequency selected by the Wien equation. -/
def wienRoot : ℝ := exists_wien_root.choose

theorem wien_root_bounds : wienRoot ∈ Ioo 2 3 := exists_wien_root.choose_spec.1

theorem wien_equation : (3 - wienRoot) * exp wienRoot = 3 :=
  sub_eq_zero.mp exists_wien_root.choose_spec.2

theorem wien_equation_exp_neg : wienRoot + 3 * exp (-wienRoot) = 3 := by
  rw [exp_neg]
  field_simp
  linarith [wien_equation]

private theorem numerator_pos {x : ℝ} (hx : 0 < x) (h : x < wienRoot) : 0 < wienNumerator x := by
  by_cases h₂ : x ≤ 2
  · have hp := numerator_increases (show (0 : ℝ) ∈ Icc 0 2 by constructor <;> norm_num)
      ⟨hx.le, h₂⟩ hx
    simpa [wienNumerator] using hp
  · rw [← (show wienNumerator wienRoot = 0 from exists_wien_root.choose_spec.2)]
    exact numerator_decreases (le_of_not_ge h₂) wien_root_bounds.1.le h

private theorem numerator_neg {x : ℝ} (h : wienRoot < x) : wienNumerator x < 0 := by
  rw [← (show wienNumerator wienRoot = 0 from exists_wien_root.choose_spec.2)]
  exact numerator_decreases wien_root_bounds.1.le (wien_root_bounds.1.trans h).le h

theorem wien_equation_iff {x : ℝ} (hx : 0 < x) :
    (3 - x) * exp x = 3 ↔ x = wienRoot := by
  refine ⟨fun he => ?_, fun he => he ▸ wien_equation⟩
  have hz : wienNumerator x = 0 := sub_eq_zero.mpr he
  rcases lt_trichotomy x wienRoot with h | h | h
  · exact ((numerator_pos hx h).ne' hz).elim
  · exact h
  · exact ((numerator_neg h).ne hz).elim

theorem profile_increases : StrictMonoOn profile (Ioc 0 wienRoot) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc ..)
    (fun x hx => (profile_hasDerivAt hx.1).continuousAt.continuousWithinAt)
  intro x hx
  rw [interior_Ioc] at hx
  rw [(profile_hasDerivAt hx.1).deriv]
  exact div_pos (mul_pos (pow_pos hx.1 _) (numerator_pos hx.1 hx.2))
    (pow_pos (sub_pos.mpr (one_lt_exp_iff.mpr hx.1)) _)

theorem profile_decreases : StrictAntiOn profile (Ici wienRoot) := by
  have hp : 0 < wienRoot := lt_trans (by norm_num) wien_root_bounds.1
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
    (fun x hx => (profile_hasDerivAt (hp.trans_le hx)).continuousAt.continuousWithinAt)
  intro x hx
  rw [interior_Ici, mem_Ioi] at hx
  rw [(profile_hasDerivAt (hp.trans hx)).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (pow_pos (hp.trans hx) _) (numerator_neg hx))
    (pow_pos (sub_pos.mpr (one_lt_exp_iff.mpr (hp.trans hx))) _)

/-- The strict comparison with every other positive frequency gives uniqueness. -/
theorem profile_strict_max {x : ℝ} (hx : 0 < x) (hne : x ≠ wienRoot) :
    profile x < profile wienRoot := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact profile_increases ⟨hx, h.le⟩ ⟨hx.trans h, le_rfl⟩ h
  · exact profile_decreases (Set.mem_Ici.mpr (le_refl wienRoot)) h.le h

/-- Wien's displacement law in the frequency parametrization. -/
def peakFrequency (h k T : ℝ) : ℝ := (wienRoot * k / h) * T

theorem peakFrequency_strictMono {h k : ℝ} (hh : 0 < h) (hk : 0 < k) :
    StrictMono (peakFrequency h k) := by
  have hp : 0 < wienRoot := lt_trans (by norm_num) wien_root_bounds.1
  exact fun _ _ hlt => mul_lt_mul_of_pos_left hlt (div_pos (mul_pos hp hk) hh)

theorem spectrum_strict_max {h k c T ν : ℝ} (hh : 0 < h) (hk : 0 < k) (hc : 0 < c)
    (hT : 0 < T) (hν : 0 < ν) (hne : ν ≠ peakFrequency h k T) :
    spectralDensity h k c T ν < spectralDensity h k c T (peakFrequency h k T) := by
  have hp : 0 < wienRoot := lt_trans (by norm_num) wien_root_bounds.1
  have hv : 0 < peakFrequency h k T := by unfold peakFrequency; positivity
  have he : h * peakFrequency h k T / (k * T) = wienRoot := by
    unfold peakFrequency
    field_simp
  rw [spectral_scaling c hh hk hT hν, spectral_scaling c hh hk hT hv, he]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  apply profile_strict_max (by positivity)
  intro heq
  apply hne
  unfold peakFrequency
  field_simp at heq ⊢
  linarith

/-- Geometric expansion with the zero-energy term removed. -/
theorem bose_kernel_series {x : ℝ} (hx : 0 < x) :
    ∑' n : ℕ, exp (-(((n : ℝ) + 1) * x)) = 1 / (exp x - 1) := by
  have he (n : ℕ) : exp (-(((n : ℝ) + 1) * x)) = exp (-x) * exp (-x) ^ n := by
    rw [← exp_nat_mul, ← exp_add]
    congr 1
    ring
  simp_rw [he]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)),
    ← div_eq_mul_inv, ratio_eq]

/-- Third Laplace moment, obtained from the defining Gamma integral. -/
theorem integral_cubic_exp {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ in Ioi 0, x ^ 3 * exp (-(a * x)) = 6 / a ^ 4 := by
  have hg : Gamma 4 = 6 := by norm_num [Nat.factorial]
  have hi := integral_rpow_mul_exp_neg_mul_Ioi (a := 4) (by norm_num) ha
  norm_num [hg, Real.rpow_ofNat, div_pow] at hi
  simpa [div_eq_mul_inv, mul_comm] using hi

private theorem zeta_four_shifted :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 4) (π ^ 4 / 90) := by
  simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_four

/-- Absolute summability of the integrated thermal modes justifies exchanging
the infinite sum and the integral. -/
theorem profile_integral_series :
    (∫ x : ℝ in Ioi 0, profile x) = 6 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 4 := by
  let term (n : ℕ) (x : ℝ) := x ^ 3 * exp (-(((n : ℝ) + 1) * x))
  have hi (n : ℕ) : ∫ x in Ioi 0, term n x = 6 / ((n : ℝ) + 1) ^ 4 :=
    integral_cubic_exp (by positivity)
  have hint (n : ℕ) : IntegrableOn (term n) (Ioi 0) :=
    .of_integral_ne_zero (by rw [hi]; positivity)
  have hn (n : ℕ) : ∫ x in Ioi 0, ‖term n x‖ = 6 / ((n : ℝ) + 1) ^ 4 := by
    rw [← hi]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    exact Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx.le _) (exp_pos _).le)
  have hs : Summable (fun n : ℕ => ∫ x in Ioi 0, ‖term n x‖) := by
    simp_rw [hn]
    simpa [div_eq_mul_inv] using zeta_four_shifted.summable.mul_left 6
  calc
    _ = ∫ x in Ioi (0 : ℝ), ∑' n, term n x := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      simp only [term, tsum_mul_left, bose_kernel_series hx, profile, div_eq_mul_inv, one_mul]
    _ = ∑' n, ∫ x in Ioi 0, term n x := (integral_tsum_of_summable_integral_norm hint hs).symm
    _ = _ := by simp_rw [hi, div_eq_mul_inv, one_mul, tsum_mul_left]

theorem profile_integral : (∫ x : ℝ in Ioi 0, profile x) = π ^ 4 / 15 := by
  rw [profile_integral_series, zeta_four_shifted.tsum_eq]
  ring

theorem profile_integral_zeta : ((∫ x : ℝ in Ioi 0, profile x : ℝ) : ℂ) = 6 * riemannZeta 4 := by
  rw [profile_integral, riemannZeta_four]
  push_cast
  ring

/-- Total cavity energy density, integrated over positive frequencies. -/
def totalDensity (h k c T : ℝ) : ℝ := ∫ ν in Ioi 0, spectralDensity h k c T ν

theorem totalDensity_scaling {h k T : ℝ} (c : ℝ) (hh : 0 < h) (hk : 0 < k) (hT : 0 < T) :
    totalDensity h k c T =
      (8 * π * k ^ 4 / (c ^ 3 * h ^ 3)) * (∫ x : ℝ in Ioi 0, profile x) * T ^ 4 := by
  let a := h / (k * T)
  have ha : 0 < a := div_pos hh (mul_pos hk hT)
  calc
    _ = ∫ ν in Ioi 0, (8 * π * k ^ 3 * T ^ 3 / (c ^ 3 * h ^ 2)) * profile (a * ν) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro ν hν
      dsimp only
      rw [spectral_scaling c hh hk hT hν, show a * ν = h * ν / (k * T) by dsimp [a]; ring]
    _ = _ := by
      rw [integral_const_mul, integral_comp_mul_left_Ioi profile 0 ha, mul_zero, smul_eq_mul]
      dsimp [a]
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      field_simp [hh.ne', hk.ne', hT.ne']

theorem stefan_boltzmann_density {h k T : ℝ} (c : ℝ) (hh : 0 < h) (hk : 0 < k) (hT : 0 < T) :
    totalDensity h k c T = (8 * π ^ 5 * k ^ 4 / (15 * c ^ 3 * h ^ 3)) * T ^ 4 := by
  rw [totalDensity_scaling c hh hk hT, profile_integral]
  ring

/-- Isotropic radiant flux through a plane. A ray with outward direction
cosine μ contributes its normal velocity c μ, with angular probability dμ/2. -/
def flux (h k c T : ℝ) : ℝ := ((∫ μ : ℝ in 0..1, μ) / 2) * c * totalDensity h k c T

theorem flux_eq_quarter (h k c T : ℝ) : flux h k c T = (c / 4) * totalDensity h k c T := by
  rw [flux, integral_id]
  ring

theorem stefan_boltzmann_flux {h k c T : ℝ} (hh : 0 < h) (hk : 0 < k) (hc : 0 < c) (hT : 0 < T) :
    flux h k c T = (2 * π ^ 5 * k ^ 4 / (15 * c ^ 2 * h ^ 3)) * T ^ 4 := by
  rw [flux_eq_quarter, stefan_boltzmann_density c hh hk hT]
  field_simp
  ring

/-- An equilibrium cavity with positive constants and a continuum mode count
that agrees with the two-polarization density at every positive frequency. -/
structure ModelAssumptions where
  h : ℝ
  k : ℝ
  c : ℝ
  T : ℝ
  h_pos : 0 < h
  k_pos : 0 < k
  c_pos : 0 < c
  T_pos : 0 < T
  modes : ℝ → ℝ
  continuum : ∀ ν > 0, modes ν = modeDensity c ν

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos, modeDensity 1, fun _ _ => rfl⟩⟩

/-- Integrating the supplied cavity mode count against the canonical mean mode
energy gives the Stefan-Boltzmann density. -/
theorem modelAssumptions_bridge (M : ModelAssumptions) :
    (∫ ν in Ioi 0, M.modes ν * (M.h * ν) * occupation (1 / (M.k * M.T)) M.h ν) =
      (8 * π ^ 5 * M.k ^ 4 / (15 * M.c ^ 3 * M.h ^ 3)) * M.T ^ 4 := by
  rw [← stefan_boltzmann_density M.c M.h_pos M.k_pos M.T_pos]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro ν hν
  simp only [M.continuum ν hν, spectralDensity]

end

end ChemPaperLib.StatisticalMechanics.PlanckRadiation
