import ChemPaperLib.Kinetics.LindemannFalloff
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# RRKM microcanonical rate and its thermal average

## ModelAssumptions

We use a tight dividing surface with unit transmission, a positive barrier and
positive Planck constant. The transition-state density is continuous, the reactant
density is measurable, and both are positive at positive energies. Only their
restrictions to nonnegative energies enter the model.
Canonical averages require finite Boltzmann integrals at positive temperature.
The harmonic specialization uses classical state counts for s reactant modes
and s − 1 stable transition-state modes. The bath model uses equal collisional
activation and deactivation coefficients at each energy.

R. A. Marcus, J. Chem. Phys. 20 (1952), 359–364.
-/

namespace ChemPaperLib.Kinetics.RRKMRate

noncomputable section

open Set Filter Topology MeasureTheory Real

/-- The cumulative number of transition-state states at excess energy x ≥ 0. -/
def stateSum (ts : ℝ → ℝ) (x : ℝ) : ℝ := ∫ u in 0..x, ts u

def microRate (ts rho : ℝ → ℝ) (h barrier E : ℝ) : ℝ :=
  if barrier ≤ E then stateSum ts (E - barrier) / (h * rho E) else 0

theorem microRate_below {ts rho : ℝ → ℝ} {h barrier E : ℝ} (hE : E < barrier) :
    microRate ts rho h barrier E = 0 := by simp [microRate, not_le.mpr hE]

theorem microRate_above {ts rho : ℝ → ℝ} {h barrier E : ℝ} (hE : barrier ≤ E) :
    microRate ts rho h barrier E = stateSum ts (E - barrier) / (h * rho E) := by simp [microRate, hE]

theorem microRate_at_threshold (ts rho : ℝ → ℝ) (h barrier : ℝ) :
    microRate ts rho h barrier barrier = 0 := by simp [microRate, stateSum]

theorem stateSum_pos {ts : ℝ → ℝ} (hc : Continuous ts) (hp : ∀ u > 0, 0 < ts u)
    {x : ℝ} (hx : 0 < x) : 0 < stateSum ts x :=
  intervalIntegral.integral_pos hx hc.continuousOn (fun u hu => (hp u hu.1).le)
    ⟨x, ⟨hx.le, le_rfl⟩, hp x hx⟩

theorem microRate_pos {ts rho : ℝ → ℝ} {h barrier E : ℝ} (hh : 0 < h)
    (hc : Continuous ts) (hp : ∀ u > 0, 0 < ts u) (hr : 0 < rho E) (hE : barrier < E) :
    0 < microRate ts rho h barrier E := by
  rw [microRate_above hE.le]
  exact div_pos (stateSum_pos hc hp (sub_pos.mpr hE)) (mul_pos hh hr)

/-- On the open reactive energy range, dominance of the logarithmic slope
of the state sum over that of the reactant density suffices for monotonicity. -/
theorem microRate_monotone_of_log_slopes {ts rho : ℝ → ℝ} {h barrier : ℝ} (hh : 0 < h)
    (hc : Continuous ts) (hp : ∀ u > 0, 0 < ts u) (hr : ∀ E > barrier, 0 < rho E)
    (hdN : ∀ E > barrier, DifferentiableAt ℝ (fun x => log (stateSum ts (x - barrier))) E)
    (hdR : ∀ E > barrier, DifferentiableAt ℝ (fun x => log (rho x)) E)
    (hs : ∀ E > barrier, deriv (fun x => log (rho x)) E ≤
      deriv (fun x => log (stateSum ts (x - barrier))) E) :
    MonotoneOn (microRate ts rho h barrier) (Ioi barrier) := by
  let f := fun x => log (stateSum ts (x - barrier)) - log (rho x)
  have hd (x) (hx : x ∈ Ioi barrier) := (hdN x hx).sub (hdR x hx)
  have hm : MonotoneOn f (Ioi barrier) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · rw [isOpen_Ioi.interior_eq]
      exact fun x hx => (hd x hx).differentiableWithinAt
    · rw [isOpen_Ioi.interior_eq]
      intro x hx
      simpa [f, deriv_fun_sub (hdN x hx) (hdR x hx)] using sub_nonneg.mpr (hs x hx)
  intro x hx y hy hxy
  have hn (z) (hz : barrier < z) := stateSum_pos hc hp (sub_pos.mpr hz)
  have hl := hm hx hy hxy
  change log _ - log _ ≤ log _ - log _ at hl
  rw [← log_div (hn x hx).ne' (hr x hx).ne', ← log_div (hn y hy).ne' (hr y hy).ne',
    log_le_log_iff (div_pos (hn x hx) (hr x hx)) (div_pos (hn y hy) (hr y hy))] at hl
  simpa only [microRate_above (le_of_lt hx), microRate_above (le_of_lt hy), mul_comm h,
    ← div_div] using div_le_div_of_nonneg_right hl hh.le

/-- Classical density for n + 1 harmonic modes, with each quantum equal to ℏω. -/
def harmonicDensity (n : ℕ) (quanta : Fin (n + 1) → ℝ) (E : ℝ) : ℝ :=
  E ^ n / (n.factorial * ∏ i, quanta i)

theorem harmonic_stateSum (n : ℕ) (ts : Fin (n + 1) → ℝ) (x : ℝ) :
    stateSum (harmonicDensity n ts) x = x ^ (n + 1) / ((n + 1).factorial * ∏ i, ts i) := by
  unfold stateSum harmonicDensity
  rw [intervalIntegral.integral_div, integral_pow, Nat.factorial_succ]
  push_cast
  simp only [zero_pow (Nat.succ_ne_zero n), sub_zero, div_div]
  ring

/-- The reactant has s = n + 2 modes and the saddle has n + 1. -/
def harmonicRate (n : ℕ) (r : Fin (n + 2) → ℝ) (t : Fin (n + 1) → ℝ) :=
  microRate (harmonicDensity n t) (harmonicDensity (n + 1) r)

def harmonicPrefactor {n : ℕ} (r : Fin (n + 2) → ℝ) (t : Fin (n + 1) → ℝ) (h : ℝ) :=
  (∏ i, r i) / (h * ∏ i, t i)

theorem harmonic_rate_eq {n : ℕ} {r : Fin (n + 2) → ℝ} {t : Fin (n + 1) → ℝ}
    {h barrier E : ℝ} (hb : 0 < barrier) (hE : barrier ≤ E) :
    harmonicRate n r t h barrier E = harmonicPrefactor r t h * (1 - barrier / E) ^ (n + 1) := by
  have heq : 1 - barrier / E = (E - barrier) / E := by rw [sub_div, div_self (hb.trans_le hE).ne']
  rw [harmonicRate, microRate_above hE, harmonic_stateSum, harmonicDensity, harmonicPrefactor,
    heq, div_pow]
  have hf : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  field_simp [hf]

private theorem prefactor_pos {n : ℕ} {r : Fin (n + 2) → ℝ} {t : Fin (n + 1) → ℝ}
    (hr : ∀ i, 0 < r i) (ht : ∀ i, 0 < t i) {h : ℝ} (hh : 0 < h) :
    0 < harmonicPrefactor r t h :=
  div_pos (Finset.prod_pos fun i _ => hr i) (mul_pos hh (Finset.prod_pos fun i _ => ht i))

theorem harmonic_strictMono {n : ℕ} {r : Fin (n + 2) → ℝ} {t : Fin (n + 1) → ℝ}
    (hr : ∀ i, 0 < r i) (ht : ∀ i, 0 < t i) {h barrier : ℝ} (hh : 0 < h) (hb : 0 < barrier) :
    StrictMonoOn (harmonicRate n r t h barrier) (Ici barrier) := by
  intro x hx y hy hxy
  rw [harmonic_rate_eq hb hx, harmonic_rate_eq hb hy]
  apply mul_lt_mul_of_pos_left _ (prefactor_pos hr ht hh)
  exact pow_lt_pow_left₀ (sub_lt_sub_left (div_lt_div_of_pos_left hb (hb.trans_le hx) hxy) _)
    (sub_nonneg.mpr ((div_le_one (hb.trans_le hx)).2 hx)) (Nat.succ_ne_zero n)

theorem harmonic_lt_prefactor {n : ℕ} {r : Fin (n + 2) → ℝ} {t : Fin (n + 1) → ℝ}
    (hr : ∀ i, 0 < r i) (ht : ∀ i, 0 < t i) {h barrier E : ℝ}
    (hh : 0 < h) (hb : 0 < barrier) (hE : barrier ≤ E) :
    harmonicRate n r t h barrier E < harmonicPrefactor r t h := by
  rw [harmonic_rate_eq hb hE]
  exact mul_lt_of_lt_one_right (prefactor_pos hr ht hh) (pow_lt_one₀
    (sub_nonneg.mpr ((div_le_one (hb.trans_le hE)).2 hE))
    (sub_lt_self _ (div_pos hb (hb.trans_le hE))) (Nat.succ_ne_zero n))

theorem harmonic_high_energy_limit {n : ℕ} (r : Fin (n + 2) → ℝ) (t : Fin (n + 1) → ℝ)
    (h : ℝ) {barrier : ℝ} (hb : 0 < barrier) :
    Tendsto (harmonicRate n r t h barrier) atTop (𝓝 (harmonicPrefactor r t h)) := by
  have hz : Tendsto (fun E : ℝ => barrier / E) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul barrier
  have hl := (((tendsto_const_nhds (x := (1 : ℝ))).sub hz).pow (n + 1)).const_mul
    (harmonicPrefactor r t h)
  apply (show Tendsto _ _ (𝓝 (harmonicPrefactor r t h)) by simpa using hl).congr'
  filter_upwards [eventually_ge_atTop barrier] with E hE
  exact (harmonic_rate_eq hb hE).symm

/-- The canonical weight before normalization. -/
def weight (rho : ℝ → ℝ) (beta E : ℝ) := rho E * exp (-beta * E)

def partition (rho : ℝ → ℝ) (beta : ℝ) := ∫ E in Ioi 0, weight rho beta E

theorem partition_pos {rho : ℝ → ℝ} {beta : ℝ} (hp : ∀ E > 0, 0 < rho E)
    (hi : IntegrableOn (weight rho beta) (Ioi 0)) : 0 < partition rho beta := by
  have hw (E : ℝ) (hE : E ∈ Ioi 0) : 0 < weight rho beta E := mul_pos (hp E hE) (exp_pos _)
  unfold partition
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun E hE => (hw E hE).le) hi).2
  rw [inter_eq_right.mpr (fun E hE => (hw E hE).ne')]
  simp

/-- Integrating the triangle 0 < u ≤ x by its two families of slices gives
the Laplace transform of the cumulative count and proves its integrability. -/
theorem boltzmann_stateSum {ts : ℝ → ℝ} {beta : ℝ} (hb : 0 < beta)
    (hc : Measurable ts) (hp : ∀ u > 0, 0 ≤ ts u)
    (hi : IntegrableOn (weight ts beta) (Ioi 0)) :
    IntegrableOn (weight (stateSum ts) beta) (Ioi 0) ∧
      partition (stateSum ts) beta = partition ts beta / beta := by
  let mu := volume.restrict (Ioi (0 : ℝ))
  let K := fun u x : ℝ => if u ≤ x then ts u * exp (-beta * x) else 0
  have hmeas : Measurable (Function.uncurry K) :=
    Measurable.ite (measurableSet_le measurable_fst measurable_snd)
      ((hc.comp measurable_fst).mul (continuous_exp.measurable.comp
        (measurable_const.mul measurable_snd))) measurable_const
  have hrow (u : ℝ) : K u = (Ici u).indicator (fun x => ts u * exp (-beta * x)) := by
    rfl
  have hr (u : ℝ) (hu : 0 < u) : ∫ x, K u x ∂mu = weight ts beta u / beta := by
    rw [hrow, integral_indicator measurableSet_Ici]
    dsimp [mu]
    rw [Measure.restrict_restrict_of_subset (show Ici u ⊆ Ioi 0 from fun _ hx => hu.trans_le hx),
      integral_Ici_eq_integral_Ioi, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hb)]
    unfold weight
    ring
  have hcol (x : ℝ) (hx : 0 < x) : ∫ u, K u x ∂mu = weight (stateSum ts) beta x := by
    change ∫ u, (Iic x).indicator (fun u => ts u * exp (-beta * x)) u ∂mu = _
    rw [integral_indicator measurableSet_Iic]
    dsimp [mu]
    rw [Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi, integral_mul_const]
    simp [weight, stateSum, intervalIntegral.integral_of_le hx.le]
  have hprod : Integrable (Function.uncurry K) (mu.prod mu) := by
    apply (integrable_prod_iff hmeas.aestronglyMeasurable).2
    constructor
    · apply ae_of_all
      intro u
      change Integrable (K u) mu
      rw [hrow]
      exact ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0).const_mul (ts u)).indicator
        measurableSet_Ici
    · apply (hi.div_const beta).congr
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with u hu
      rw [← hr u hu]
      apply integral_congr_ae
      exact ae_of_all _ fun x => (Real.norm_of_nonneg (show 0 ≤ K u x by
        dsimp [K]; split
        · exact mul_nonneg (hp u hu) (exp_pos _).le
        · exact le_rfl)).symm
  have hcols : (fun x => ∫ u, K u x ∂mu) =ᵐ[mu] weight (stateSum ts) beta :=
    (ae_restrict_mem measurableSet_Ioi).mono hcol
  refine ⟨hprod.integral_prod_right.congr hcols, ?_⟩
  unfold partition
  rw [← integral_congr_ae hcols, ← integral_integral_swap hprod,
    integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono hr), integral_div]

/-- Positive model parameters and convergent partition integrals at the chosen temperature. -/
structure ModelAssumptions where
  ts : ℝ → ℝ
  rho : ℝ → ℝ
  h : ℝ
  barrier : ℝ
  kB : ℝ
  T : ℝ
  planck_pos : 0 < h
  barrier_pos : 0 < barrier
  boltzmann_pos : 0 < kB
  temperature_pos : 0 < T
  ts_cont : Continuous ts
  rho_meas : Measurable rho
  ts_pos : ∀ u > 0, 0 < ts u
  rho_pos : ∀ E > 0, 0 < rho E
  ts_integrable : IntegrableOn (weight ts (kB * T)⁻¹) (Ioi 0)
  rho_integrable : IntegrableOn (weight rho (kB * T)⁻¹) (Ioi 0)

variable (p : ModelAssumptions)

def beta := (p.kB * p.T)⁻¹

def rate := microRate p.ts p.rho p.h p.barrier

def thermalRate :=
  (∫ E in Ioi p.barrier, rate p E * weight p.rho (beta p) E) / partition p.rho (beta p)

private theorem thermal_energy_pos : 0 < p.kB * p.T := mul_pos p.boltzmann_pos p.temperature_pos

private theorem stateSum_transform :
    IntegrableOn (weight (stateSum p.ts) (beta p)) (Ioi 0) ∧
      partition (stateSum p.ts) (beta p) = partition p.ts (beta p) / beta p :=
  boltzmann_stateSum (inv_pos.mpr (thermal_energy_pos p)) p.ts_cont.measurable
    (fun u hu => (p.ts_pos u hu).le) p.ts_integrable

/-- In temperature units the state-sum transform contributes the Eyring factor kB T. -/
theorem boltzmann_stateSum_at_temperature :
    partition (stateSum p.ts) (beta p) = p.kB * p.T * partition p.ts (beta p) := by
  rw [(stateSum_transform p).2, beta, div_inv_eq_mul, mul_comm]

private theorem cancel_density {E : ℝ} (hE : p.barrier < E) :
    rate p E * weight p.rho (beta p) E =
      weight (stateSum p.ts) (beta p) (E - p.barrier) * (exp (-beta p * p.barrier) / p.h) := by
  rw [rate, microRate_above hE.le]
  unfold weight
  have he : -beta p * E = -beta p * (E - p.barrier) + -beta p * p.barrier := by ring
  rw [he, Real.exp_add]
  field_simp [(p.rho_pos E (p.barrier_pos.trans hE)).ne', p.planck_pos.ne']

private theorem shift_domain :
    (fun E : ℝ => E + -p.barrier) ⁻¹' Ioi 0 = Ioi p.barrier := by
  ext x
  change (0 < x + -p.barrier) ↔ p.barrier < x
  constructor <;> intro hx <;> linarith

private theorem thermal_integrable :
    IntegrableOn (fun E => rate p E * weight p.rho (beta p) E) (Ioi p.barrier) := by
  have hs := ((measurePreserving_add_right volume (-p.barrier)).integrableOn_comp_preimage
    (f := weight (stateSum p.ts) (beta p)) (Homeomorph.addRight (-p.barrier)).measurableEmbedding).2 (stateSum_transform p).1
  rw [shift_domain] at hs
  exact (hs.mul_const (exp (-beta p * p.barrier) / p.h)).congr
    ((ae_restrict_mem measurableSet_Ioi).mono fun E hE => (cancel_density p hE).symm)

/-- The exact tight-transition-state thermal rate with unit transmission. -/
theorem thermal_rate_eq_tst :
    thermalRate p = p.kB * p.T / p.h * (partition p.ts (beta p) / partition p.rho (beta p)) *
      exp (-p.barrier / (p.kB * p.T)) := by
  have hs := (measurePreserving_add_right volume (-p.barrier)).setIntegral_preimage_emb
    (Homeomorph.addRight (-p.barrier)).measurableEmbedding (weight (stateSum p.ts) (beta p)) (Ioi 0)
  rw [shift_domain] at hs
  unfold thermalRate
  rw [setIntegral_congr_fun measurableSet_Ioi (fun E hE => cancel_density p hE), integral_mul_const]
  change (∫ E in Ioi p.barrier, weight (stateSum p.ts) (beta p) (E + -p.barrier)) * _ / _ = _
  rw [hs]
  change partition (stateSum p.ts) (beta p) * _ / _ = _
  rw [boltzmann_stateSum_at_temperature]
  simp only [beta, div_eq_mul_inv, neg_mul]
  ring_nf

/-- Collision-limited decay frequency at one energy for collision coefficient omega
and bath concentration M. -/
def collisionRate (k omega M : ℝ) := k * omega * M / (omega * M + k)

/-- For reactive energies, equal Lindemann activation and deactivation coefficients
give precisely the energy-resolved collision law. -/
theorem collisionRate_eq_lindemann {k omega : ℝ} (hk : 0 < k) (hw : 0 < omega) (M : ℝ) :
    collisionRate k omega M =
      LindemannFalloff.effectiveRate ⟨omega, omega, k, hw, hw, hk⟩ M := by
  rw [LindemannFalloff.effectiveRate_eq]
  simp [collisionRate, mul_comm k omega]

theorem collisionRate_limit {k omega : ℝ} (hk : 0 < k) (hw : 0 < omega) :
    Tendsto (collisionRate k omega) atTop (𝓝 k) := by
  simpa only [funext (collisionRate_eq_lindemann hk hw)] using
    (LindemannFalloff.high_pressure_limit_normalized ⟨omega, omega, k, hw, hw, hk⟩ rfl)

private theorem collision_bounds {k omega M : ℝ} (hk : 0 < k) (hw : 0 < omega) (hM : 0 < M) :
    0 ≤ collisionRate k omega M ∧ collisionRate k omega M ≤ k := by
  unfold collisionRate
  have hd := add_pos (mul_pos hw hM) hk
  constructor
  · positivity
  · rw [div_le_iff₀ hd]
    nlinarith [sq_nonneg k]

/-- Canonical average of the energy-resolved Lindemann rate. -/
def unimolecularRate (omega M : ℝ) :=
  (∫ E in Ioi p.barrier, collisionRate (rate p E) omega M * weight p.rho (beta p) E) /
    partition p.rho (beta p)

private theorem rate_pos {E : ℝ} (hE : p.barrier < E) : 0 < rate p E :=
  microRate_pos p.planck_pos p.ts_cont p.ts_pos (p.rho_pos _ (p.barrier_pos.trans hE)) hE

private theorem weight_pos {E : ℝ} (hE : p.barrier < E) : 0 < weight p.rho (beta p) E :=
  mul_pos (p.rho_pos _ (p.barrier_pos.trans hE)) (exp_pos _)

private theorem rate_measurable : Measurable (rate p) := by
  have hs : Continuous (stateSum p.ts) :=
    intervalIntegral.continuous_primitive p.ts_cont.intervalIntegrable 0
  exact Measurable.ite measurableSet_Ici
    ((hs.measurable.comp (measurable_id.sub_const p.barrier)).div
      (measurable_const.mul p.rho_meas)) measurable_const

private theorem collision_measurable (omega M : ℝ) :
    Measurable (fun E => collisionRate (rate p E) omega M * weight p.rho (beta p) E) :=
  ((((rate_measurable p).mul_const omega).mul_const M).div
    (measurable_const.add (rate_measurable p))).mul
    (p.rho_meas.mul (continuous_exp.measurable.comp (measurable_const.mul measurable_id)))

private theorem weighted_bounds {omega M E : ℝ} (hw : 0 < omega) (hM : 0 < M)
    (hE : p.barrier < E) :
    0 ≤ collisionRate (rate p E) omega M * weight p.rho (beta p) E ∧
    collisionRate (rate p E) omega M * weight p.rho (beta p) E ≤
      rate p E * weight p.rho (beta p) E := by
  have hb := collision_bounds (rate_pos p hE) hw hM
  exact ⟨mul_nonneg hb.1 (weight_pos p hE).le, mul_le_mul_of_nonneg_right hb.2 (weight_pos p hE).le⟩

private theorem collision_domination {omega M : ℝ} (hw : 0 < omega) (hM : 0 < M) :
    ∀ᵐ E ∂volume.restrict (Ioi p.barrier),
      ‖collisionRate (rate p E) omega M * weight p.rho (beta p) E‖ ≤
        rate p E * weight p.rho (beta p) E := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
  have hb := weighted_bounds p hw hM hE
  simpa only [Real.norm_of_nonneg hb.1] using hb.2

theorem unimolecular_le_thermal {omega M : ℝ} (hw : 0 < omega) (hM : 0 < M) :
    unimolecularRate p omega M ≤ thermalRate p := by
  apply div_le_div_of_nonneg_right _ (partition_pos p.rho_pos p.rho_integrable).le
  refine integral_mono_ae ?_ (thermal_integrable p) ?_
  · exact (thermal_integrable p).mono' (collision_measurable p omega M).aestronglyMeasurable
      (collision_domination p hw hM)
  · exact (ae_restrict_mem measurableSet_Ioi).mono fun E hE => (weighted_bounds p hw hM hE).2

/-- Dominated convergence lifts the normalized Lindemann high-pressure limit to
the canonical energy distribution. -/
theorem unimolecular_high_pressure_limit {omega : ℝ} (hw : 0 < omega) :
    Tendsto (unimolecularRate p omega) atTop (𝓝 (thermalRate p)) := by
  apply Tendsto.div_const
  apply tendsto_integral_filter_of_dominated_convergence
    (fun E => rate p E * weight p.rho (beta p) E)
  · exact .of_forall fun M => (collision_measurable p omega M).aestronglyMeasurable
  · exact (eventually_gt_atTop 0).mono fun _ hM => collision_domination p hw hM
  · exact thermal_integrable p
  · exact (ae_restrict_mem measurableSet_Ioi).mono fun E hE =>
      (collisionRate_limit (rate_pos p hE) hw).mul_const _

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions := by
  have hInt : IntegrableOn (weight (fun _ => 1) ((1 : ℝ) * 1)⁻¹) (Ioi 0) := by
    change IntegrableOn (fun E : ℝ => 1 * exp (-((1 * 1 : ℝ)⁻¹) * E)) (Ioi 0)
    simpa using integrableOn_exp_neg_Ioi 0
  exact ⟨{ ts := fun _ => 1, rho := fun _ => 1
           h := 1, barrier := 1, kB := 1, T := 1
           planck_pos := zero_lt_one, barrier_pos := zero_lt_one
           boltzmann_pos := zero_lt_one, temperature_pos := zero_lt_one
           ts_cont := continuous_const, rho_meas := measurable_const
           ts_pos := fun _ _ => zero_lt_one, rho_pos := fun _ _ => zero_lt_one
           ts_integrable := hInt, rho_integrable := hInt }⟩

end
end ChemPaperLib.Kinetics.RRKMRate
