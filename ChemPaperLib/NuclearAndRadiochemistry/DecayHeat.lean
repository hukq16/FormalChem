import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Decay heat after shutdown

Time is in seconds. Activity is the number of decays per second. Multiplication
by deposited energy per decay gives thermal power. After shutdown the channels
are independent, with no production, capture, or daughter feeding.

The continuum calculation uses a scale-free density of equilibrium heat weights
in decay-rate space. Its exponent and normalization require physical input.
Finite irradiation at constant production multiplies each weight by its buildup
fraction. The continuum limit of increasingly fine and broad finite spectra and
the late-time limit of a fixed finite inventory are different limits.
-/

noncomputable section

namespace ChemPaperLib.NuclearAndRadiochemistry.DecayHeat

open Real Set Filter MeasureTheory
open scoped Topology BigOperators Interval

variable {ι : Type*} [Fintype ι]

/-- Independent first-order depletion on the physical cooling half-line. -/
def Decays (rate : ι → ℝ) (N : ι → ℝ → ℝ) : Prop :=
  ∀ i t, 0 ≤ t → HasDerivWithinAt (N i) (-rate i * N i t) (Ici 0) t

/-- The instantaneous deposited power, evaluated from the current inventory. -/
def heatPower (energy rate : ι → ℝ) (N : ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i, energy i * (rate i * N i t)

/-- An active finite inventory, with nonnegative deposited energies and populations. -/
structure ModelAssumptions (energy rate : ι → ℝ) (N : ι → ℝ → ℝ) : Prop where
  depletion : Decays rate N
  rate_pos : ∀ i, 0 < rate i
  energy_nonneg : ∀ i, 0 ≤ energy i
  initial_nonneg : ∀ i, 0 ≤ N i 0
  active : ∃ i, 0 < energy i ∧ 0 < N i 0

private theorem exp_deriv (r t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (r * s)) (exp (r * t) * r) t := by
  simpa using ((hasDerivAt_id t).const_mul r).exp

omit [Fintype ι] in
theorem inventory_after_shutdown {rate : ι → ℝ} {N : ι → ℝ → ℝ}
    (h : Decays rate N) (i : ι) {t : ℝ} (ht : 0 ≤ t) :
    N i t = N i 0 * exp (-rate i * t) := by
  let f (s : ℝ) := N i s * exp (rate i * s)
  have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt f 0 (Ici 0) s := by
    convert (h i s hs).mul (exp_deriv (rate i) s).hasDerivWithinAt using 1
    ring
  have eq := constant_of_has_deriv_right_zero (a := 0) (b := t) (f := f)
    (fun s hs => (hd s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs => (hd s hs.1).mono (Ici_subset_Ici.mpr hs.1)) t ⟨ht, le_rfl⟩
  simp [f] at eq
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, eq_div_iff (exp_pos _).ne']
  exact eq

theorem heatPower_exponential_sum {rate : ι → ℝ} {N : ι → ℝ → ℝ}
    (h : Decays rate N) (energy : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    heatPower energy rate N t =
      ∑ i, energy i * (rate i * N i 0) * exp (-rate i * t) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [inventory_after_shutdown h i ht]
  ring

/-- A fixed finite positive-rate inventory cannot have a nonzero power-law tail. -/
theorem finite_inventory_scaled_limit {rate : ι → ℝ} {N : ι → ℝ → ℝ}
    (h : Decays rate N) (hr : ∀ i, 0 < rate i) (energy : ι → ℝ) (a : ℝ) :
    Tendsto (fun t : ℝ => t ^ a * heatPower energy rate N t) atTop (𝓝 0) := by
  have hi (i : ι) := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a _ (hr i)).const_mul
    (energy i * (rate i * N i 0))
  have hs := tendsto_finsetSum Finset.univ (fun i _ => hi i)
  simp only [mul_zero, Finset.sum_const_zero] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [heatPower_exponential_sum h energy ht, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The buildup of one channel is the accumulation of surviving production cohorts. -/
theorem constant_production_buildup (r T : ℝ) :
    (∫ s in (0 : ℝ)..T, r * exp (-r * s)) = 1 - exp (-r * T) := by
  have hd (s : ℝ) : HasDerivAt (fun x : ℝ => -exp (-r * x)) (r * exp (-r * s)) s := by
    convert (exp_deriv (-r) s).neg using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((by fun_prop : Continuous (fun s : ℝ => r * exp (-r * s))).intervalIntegrable 0 T)]
  simp
  ring

/-- Energy released by any cooling time equals deposited energy per depleted nucleus. -/
theorem integrated_heat_inventory_loss {rate : ι → ℝ} {N : ι → ℝ → ℝ}
    (h : Decays rate N) (energy : ι → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    (∫ s in (0 : ℝ)..T, heatPower energy rate N s) =
      ∑ i, energy i * (N i 0 - N i T) := by
  let f (i : ι) (s : ℝ) := energy i * (rate i * N i 0) * exp (-rate i * s)
  have hc (i : ι) : Continuous (f i) := by dsimp [f]; fun_prop
  calc
    _ = ∫ s in (0 : ℝ)..T, ∑ i, f i s := intervalIntegral.integral_congr
      fun s hs => heatPower_exponential_sum h energy ((uIcc_of_le hT ▸ hs).1)
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum (fun i _ => (hc i).intervalIntegrable _ _)]
      apply Finset.sum_congr rfl
      intro i _
      have hd (s : ℝ) : HasDerivAt (fun x => -(energy i * N i 0) * exp (-rate i * x))
          (f i s) s := by
        convert (exp_deriv (-rate i) s).const_mul (-(energy i * N i 0)) using 1
        dsimp [f]
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
        ((hc i).intervalIntegrable _ _), inventory_after_shutdown h i hT]
      simp only [mul_zero, exp_zero, mul_one]
      ring

private theorem heat_antitone {energy rate : ι → ℝ} {N : ι → ℝ → ℝ}
    (h : ModelAssumptions energy rate N) : AntitoneOn (heatPower energy rate N) (Ici 0) := by
  intro s hs t ht hst
  rw [heatPower_exponential_sum h.depletion energy ht, heatPower_exponential_sum h.depletion energy hs]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hst (neg_nonpos.mpr (h.rate_pos i).le)))
    (mul_nonneg (h.energy_nonneg i) (mul_nonneg (h.rate_pos i).le (h.initial_nonneg i)))

private theorem heat_positive {energy rate : ι → ℝ} {N : ι → ℝ → ℝ}
    (h : ModelAssumptions energy rate N) {t : ℝ} (ht : 0 ≤ t) : 0 < heatPower energy rate N t := by
  rw [heatPower_exponential_sum h.depletion energy ht]
  obtain ⟨i, he, hn⟩ := h.active
  exact Finset.sum_pos' (fun j _ => mul_nonneg (mul_nonneg (h.energy_nonneg j)
    (mul_nonneg (h.rate_pos j).le (h.initial_nonneg j))) (exp_pos _).le)
    ⟨i, Finset.mem_univ _, mul_pos (mul_pos he (mul_pos (h.rate_pos i) hn)) (exp_pos _)⟩

private theorem heat_integrable {rate : ι → ℝ} {N : ι → ℝ → ℝ} (h : Decays rate N)
    (energy : ι → ℝ) {T : ℝ} (ht : 0 ≤ T) :
    IntervalIntegrable (heatPower energy rate N) volume 0 T := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le ht]
  unfold heatPower
  exact continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (continuousOn_const.mul
    (fun s hs => (h i s hs.1).continuousWithinAt.mono Icc_subset_Ici_self))

/-- Bounds on the first-hour energy relative to an hour at operating power. -/
theorem firstHour_fraction_bounds {energy rate : ι → ℝ} {N : ι → ℝ → ℝ}
    (h : ModelAssumptions energy rate N) {P : ℝ} (hP : 0 < P) :
    let Q := heatPower energy rate N
    Q 3600 / P ≤ (∫ s in (0 : ℝ)..3600, Q s) / (3600 * P) ∧
      (∫ s in (0 : ℝ)..3600, Q s) / (3600 * P) ≤ Q 0 / P := by
  dsimp only
  let Q := heatPower energy rate N
  have hi := heat_integrable h.depletion energy (T := 3600) (by norm_num)
  have hlo := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 3600)
    (g := Q) (f := fun _ => Q 3600) intervalIntegrable_const hi
    (fun s hs => heat_antitone h hs.1 (by norm_num : (0 : ℝ) ≤ 3600) hs.2)
  have hhi := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 3600)
    (f := Q) (g := fun _ => Q 0) hi intervalIntegrable_const
    (fun s hs => heat_antitone h (by exact (le_refl (0 : ℝ))) hs.1 hs.1)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hlo hhi
  change Q 3600 / P ≤ _ ∧ _ ≤ Q 0 / P
  constructor <;> field_simp <;> linarith

/-- Constant-rate depletion alone allows every strictly positive first-hour fraction. -/
theorem firstHour_fraction_arbitrary {q : ℝ} (hq : 0 < q) :
    ∃ N : Unit → ℝ → ℝ, ModelAssumptions (fun _ => 1) (fun _ => 1) N ∧
      (∫ s in (0 : ℝ)..3600, heatPower (fun _ => 1) (fun _ => 1) N s) / 3600 = q := by
  let k := 3600 * q / (1 - exp (-3600))
  have hd : 0 < 1 - exp (-3600) := sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))
  have hk : 0 < k := div_pos (mul_pos (by norm_num) hq) hd
  let N (_ : Unit) (s : ℝ) := k * exp (-s)
  have hn : Decays (fun _ => 1) N := by
    intro i t _
    convert ((exp_deriv (-1) t).const_mul k).hasDerivWithinAt using 1 <;> simp [N]
  have hm : ModelAssumptions (fun _ => 1) (fun _ => 1) N :=
    ⟨hn, fun _ => zero_lt_one, fun _ => zero_le_one, fun _ => by simpa [N] using hk.le,
      ⟨(), zero_lt_one, by simpa [N] using hk⟩⟩
  refine ⟨N, hm, ?_⟩
  rw [integrated_heat_inventory_loss hn _ (by norm_num)]
  simp [N, k]
  field_simp [hd.ne']

/-- An energy balance and a bound on permitted storage give a minimum removal duty. -/
theorem firstHour_removal_required {energy rate : ι → ℝ} {N : ι → ℝ → ℝ}
    (h : Decays rate N) (removed stored : ℝ → ℝ) (capacity : ℝ)
    (hr : IntervalIntegrable removed volume 0 3600)
    (balance : ∀ s ∈ Icc (0 : ℝ) 3600, HasDerivAt stored (heatPower energy rate N s - removed s) s)
    (limit : stored 3600 - stored 0 ≤ capacity) :
    (∑ i, energy i * (N i 0 - N i 3600)) - capacity ≤ ∫ s in (0 : ℝ)..3600, removed s := by
  have hi := heat_integrable h energy (T := 3600) (by norm_num)
  have hb := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 3600)
    (fun s hs => balance s (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3600) ▸ hs)) (hi.sub hr)
  rw [intervalIntegral.integral_sub hi hr, integrated_heat_inventory_loss h energy (by norm_num)] at hb
  linarith

/-- Thermal power per unit decay rate for an equilibrium scale-free spectrum. -/
def spectralKernel (a t r : ℝ) := r ^ (a - 1) * exp (-(t * r))

private theorem kernel_integrable {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    IntegrableOn (spectralKernel a t) (Ioi 0) := by
  unfold spectralKernel
  simpa only [rpow_one, neg_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow
    (p := 1) (s := a - 1) (by linarith) zero_lt_one ht

theorem equilibrium_spectrum_power_law {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (∫ r in Ioi (0 : ℝ), spectralKernel a t r) = Gamma a * t ^ (-a) := by
  unfold spectralKernel
  rw [integral_rpow_mul_exp_neg_mul_Ioi ha ht, one_div, rpow_neg_eq_inv_rpow,
    mul_comm]

/-- Give each bin its exact equilibrium heat weight and use its right endpoint as decay rate. -/
def binnedPower (a t d : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (∫ r in (k : ℝ) * d..((k : ℝ) + 1) * d, r ^ (a - 1)) *
    exp (-(t * (((k : ℝ) + 1) * d)))

/-- On a finite band the multiplicative loss from rounding a rate up is bounded. -/
theorem binned_spectrum_bounds {a t d : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (hd : 0 ≤ d) (n : ℕ) :
    let band := ∫ r in (0 : ℝ)..(n : ℝ) * d, spectralKernel a t r
    band * exp (-(t * d)) ≤ binnedPower a t d n ∧ binnedPower a t d n ≤ band := by
  let edge (k : ℕ) : ℝ := k * d
  have step (k : ℕ) : edge (k+1) = edge k + d := by simp [edge, add_mul]
  have hw (u v : ℝ) := intervalIntegral.intervalIntegrable_rpow' (a := u) (b := v)
    (r := a-1) (by linarith : -1 < a-1)
  have hf (u v : ℝ) : IntervalIntegrable (spectralKernel a t) volume u v :=
    (hw u v).mul_continuousOn (g := fun r : ℝ => exp (-(t*r))) (by fun_prop)
  let mass (k : ℕ) := ∫ r in edge k..edge (k+1), r ^ (a-1)
  let term (k : ℕ) := mass k * exp (-(t * edge (k+1)))
  let area (k : ℕ) := ∫ r in edge k..edge (k+1), spectralKernel a t r
  have bound (k : ℕ) : area k * exp (-(t*d)) ≤ term k ∧ term k ≤ area k := by
    have hab : edge k ≤ edge (k+1) := by rw [step]; linarith
    have hw0 {r : ℝ} (hr : r ∈ Icc (edge k) (edge (k+1))) : 0 ≤ r ^ (a-1) :=
      rpow_nonneg ((mul_nonneg (Nat.cast_nonneg k) hd).trans hr.1) _
    dsimp only [area, term, mass]
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const]
    constructor
    · apply intervalIntegral.integral_mono_on hab ((hf _ _).mul_const _) ((hw _ _).mul_const _)
      intro r hr
      rw [spectralKernel, mul_assoc, ← exp_add]
      apply mul_le_mul_of_nonneg_left _ (hw0 hr)
      apply exp_le_exp.mpr
      rw [step]
      nlinarith [mul_le_mul_of_nonneg_left hr.1 ht]
    · apply intervalIntegral.integral_mono_on hab ((hw _ _).mul_const _) (hf _ _)
      intro r hr
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_left hr.2 ht))) (hw0 hr)
  have total := intervalIntegral.sum_integral_adjacent_intervals (a := edge) (n := n)
    (fun k _ => hf (edge k) (edge (k+1)))
  have he : (∑ k ∈ Finset.range n, area k) = ∫ r in (0 : ℝ)..(n : ℝ)*d, spectralKernel a t r := by
    simpa [area, edge] using total
  have hb : binnedPower a t d n = ∑ k ∈ Finset.range n, term k := by
    simp [binnedPower, term, mass, edge]
  dsimp only
  rw [← he, hb, Finset.sum_mul]
  exact ⟨Finset.sum_le_sum fun k _ => (bound k).1, Finset.sum_le_sum fun k _ => (bound k).2⟩

/-- A single sequence of finite positive-rate spectra converges at every positive cooling time. -/
theorem binned_spectrum_power_law_limit {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    Tendsto (fun n : ℕ => binnedPower a t (1 / ((n : ℝ) + 1)) ((n+1)^2))
      atTop (𝓝 (Gamma a * t ^ (-a))) := by
  let d (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let band (n : ℕ) := ∫ r in (0 : ℝ)..((n : ℝ)+1), spectralKernel a t r
  have hb : Tendsto band atTop (𝓝 (Gamma a * t ^ (-a))) := by
    rw [← equilibrium_spectrum_power_law ha ht]
    exact intervalIntegral_tendsto_integral_Ioi 0 (kernel_integrable ha ht)
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have he : Tendsto (fun n => exp (-(t * d n))) atTop (𝓝 1) := by
    apply tendsto_exp_nhds_zero_nhds_one.comp
    simpa [d] using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul t).neg
  have hh (n : ℕ) := binned_spectrum_bounds ha ht.le (d := d n) (by dsimp [d]; positivity) ((n+1)^2)
  have edge (n : ℕ) : (((n+1)^2 : ℕ) : ℝ) * d n = (n : ℝ)+1 := by
    dsimp [d]
    push_cast
    field_simp
  simp only [edge] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hb.mul he) hb
    (fun n => (hh n).1) (fun n => (hh n).2)

/-- Integrate the retained production cohorts for the entire rate spectrum. -/
def irradiationPower (a T t : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), spectralKernel a t r * (∫ s in (0 : ℝ)..T, r * exp (-r*s))

/-- The finite-irradiation Way-Wigner difference follows from the two Laplace integrals. -/
theorem finite_irradiation_power_law {a t T : ℝ} (ha : 0 < a) (ht : 0 < t) (hT : 0 ≤ T) :
    irradiationPower a T t = Gamma a * (t ^ (-a) - (t+T) ^ (-a)) := by
  have hsum : 0 < t+T := add_pos_of_pos_of_nonneg ht hT
  unfold irradiationPower
  have eq (r : ℝ) : spectralKernel a t r * (∫ s in (0 : ℝ)..T, r * exp (-r*s)) =
      spectralKernel a t r - spectralKernel a (t+T) r := by
    rw [constant_production_buildup, spectralKernel, spectralKernel, mul_sub, mul_one,
      mul_assoc, ← exp_add]
    congr 3
    ring
  simp_rw [eq]
  rw [integral_sub (kernel_integrable ha ht) (kernel_integrable ha hsum),
    equilibrium_spectrum_power_law ha ht, equilibrium_spectrum_power_law ha hsum, mul_sub]

theorem long_irradiation_limit {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    Tendsto (fun T => irradiationPower a T t) atTop (𝓝 (Gamma a * t ^ (-a))) := by
  have h := (tendsto_rpow_neg_atTop ha).comp (tendsto_atTop_add_const_left atTop t tendsto_id)
  have hlim := (h.const_sub (t ^ (-a))).const_mul (Gamma a)
  simp only [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  exact (finite_irradiation_power_law ha ht hT).symm

private theorem inverse_fifth_bounds {x lo hi : ℝ} (hx : 0 < x) (hu : 0 ≤ hi)
    (hl : lo ^ 5 ≤ 1 / x) (hh : 1 / x ≤ hi ^ 5) :
    lo ≤ x ^ (-(1/5 : ℝ)) ∧ x ^ (-(1/5 : ℝ)) ≤ hi := by
  have hpow : (x ^ (-(1/5 : ℝ))) ^ (5 : ℕ) = 1 / x := by
    rw [← rpow_natCast, ← rpow_mul hx.le, show -(1/5 : ℝ) * (5 : ℕ) = -1 by norm_num,
      rpow_neg_one, one_div]
  rw [← hpow] at hl hh
  exact ⟨le_of_pow_le_pow_left₀ (by decide) (rpow_pos_of_pos hx _).le hl,
    le_of_pow_le_pow_left₀ (by decide) hu hh⟩

/-- Three U-235 total-heat observations after 35 days of irradiation, in MeV/s
divided by the operating fission rate in fissions/s (Friesenhahn et al., EPRI NP-998,
1979; Gauld, Data Compilation and Analysis of Fission Product Decay Heat, Table 7).
https://www-nds.iaea.org/media/docs/fission/Gauld_SummaryReport_2019.pdf
With 200 MeV per operating fission and coefficient 0.066 in seconds, the prediction
is between 73 and 84 percent of the reported central value at each of these times. -/
theorem wayWigner_measured_samples {t observed : ℝ}
    (sample : (t = 32.9 ∧ observed = 7.6860) ∨ (t = 402.1 ∧ observed = 4.4701) ∨
      (t = 3636.7 ∧ observed = 2.2788)) :
    let predicted := (200 * 0.066 / Gamma (1/5)) * irradiationPower (1/5) (35*86400) t
    0.73 * observed < predicted ∧ predicted < 0.84 * observed := by
  have ht : 0 < t := by rcases sample with h | h | h <;> rw [h.1] <;> norm_num
  dsimp only
  rw [finite_irradiation_power_law (by norm_num) ht (by norm_num), ← mul_assoc,
    div_mul_cancel₀ _ (Gamma_pos_of_pos (by norm_num : 0 < (1/5 : ℝ))).ne']
  have tail (x : ℝ) (hx : 32 ≤ x) (hy : x ≤ 3637) :
      0.0505 ≤ (x+35*86400) ^ (-(1/5 : ℝ)) ∧ (x+35*86400) ^ (-(1/5 : ℝ)) ≤ 0.0506 := by
    have hp : 0 < x+35*86400 := by linarith
    apply inverse_fifth_bounds hp (by norm_num)
    · apply (le_div_iff₀ hp).mpr
      linarith
    · apply (div_le_iff₀ hp).mpr
      linarith
  rcases sample with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨hl, hu⟩ := inverse_fifth_bounds (x := 32.9) (lo := 0.4972) (hi := 0.4973)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨el, eu⟩ := tail 32.9 (by norm_num) (by norm_num)
    constructor <;> linarith
  · obtain ⟨hl, hu⟩ := inverse_fifth_bounds (x := 402.1) (lo := 0.3013) (hi := 0.3014)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨el, eu⟩ := tail 402.1 (by norm_num) (by norm_num)
    constructor <;> linarith
  · obtain ⟨hl, hu⟩ := inverse_fifth_bounds (x := 3636.7) (lo := 0.1940) (hi := 0.1941)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨el, eu⟩ := tail 3636.7 (by norm_num) (by norm_num)
    constructor <;> linarith

/-- The calibrated equilibrium continuum extrapolated over the entire first hour.
Its singularity at zero is integrable. This is a model integral. -/
theorem wayWigner_firstHour_fraction :
    let fraction := (∫ t in (0 : ℝ)..3600,
      (0.066 / Gamma (1/5)) * ∫ r in Ioi (0 : ℝ), spectralKernel (1/5) t r) / 3600
    0.015 < fraction ∧ fraction < 0.017 := by
  have eq : (∫ t in (0 : ℝ)..3600,
      (0.066 / Gamma (1/5)) * ∫ r in Ioi (0 : ℝ), spectralKernel (1/5) t r) =
      ∫ t in (0 : ℝ)..3600, 0.066 * t ^ (-(1/5 : ℝ)) := by
    rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [equilibrium_spectrum_power_law (a := 1/5) (by norm_num) ht.1, ← mul_assoc,
      div_mul_cancel₀ _ (Gamma_pos_of_pos (by norm_num : 0 < (1/5 : ℝ))).ne']
  dsimp only
  rw [eq, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
    Real.zero_rpow (by norm_num), sub_zero, rpow_add_one (by norm_num)]
  obtain ⟨hl, hu⟩ := inverse_fifth_bounds (x := 3600) (lo := 0.19) (hi := 0.20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  generalize (3600 : ℝ) ^ (-(1/5 : ℝ)) = y at hl hu ⊢
  constructor <;> ring_nf <;> linarith only [hl, hu]

/-- Endpoint powers bracket the average; measured endpoint bounds therefore bound
the energy fraction for an active inventory independently of its number of channels. -/
theorem modelAssumptions_bridge {energy rate : ι → ℝ} {N : ι → ℝ → ℝ}
    (h : ModelAssumptions energy rate N) {P lower upper : ℝ} (hP : 0 < P)
    (end_bound : lower * P ≤ heatPower energy rate N 3600)
    (start_bound : heatPower energy rate N 0 ≤ upper * P) :
    let fraction := (∫ s in (0 : ℝ)..3600, heatPower energy rate N s) / (3600 * P)
    0 < fraction ∧ lower ≤ fraction ∧ fraction ≤ upper := by
  obtain ⟨hl, hu⟩ := firstHour_fraction_bounds h hP
  exact ⟨lt_of_lt_of_le (div_pos (heat_positive h (by norm_num)) hP) hl,
    ((le_div_iff₀ hP).mpr end_bound).trans hl, hu.trans ((div_le_iff₀ hP).mpr start_bound)⟩

end ChemPaperLib.NuclearAndRadiochemistry.DecayHeat

end

namespace ChemPaperLib.NuclearAndRadiochemistry.DecayHeat

theorem modelAssumptions_nonempty :
    ∃ N : Unit → ℝ → ℝ, Nonempty (ModelAssumptions (fun _ => 1) (fun _ => 1) N) := by
  obtain ⟨N, h, _⟩ := firstHour_fraction_arbitrary (q := 1) one_pos
  exact ⟨N, ⟨h⟩⟩

end ChemPaperLib.NuclearAndRadiochemistry.DecayHeat
