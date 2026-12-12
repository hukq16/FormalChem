import ChemPaperLib.ChemicalEngineering.FickDiffusion
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Transient diffusion from a finite source

An instantaneous planar source releases mass `M` per unit area at the origin of
an infinite homogeneous medium. J. Crank, *The Mathematics of Diffusion*,
2nd ed., Oxford University Press (1975), Ch. 2.

## ModelAssumptions

The released mass per unit area and the constant diffusivity are strictly
positive. Space is the real line and the solution is evaluated at positive times.
-/

namespace ChemPaperLib.EnvironmentalAndGeochemistry.TransientDiffusion

open Filter MeasureTheory Real Set
open scoped Topology
open ChemPaperLib.ChemicalEngineering.FickDiffusion

noncomputable section

/-- Physical parameters of the planar release on the infinite line. -/
structure ModelAssumptions (M D : ℝ) : Prop where
  mass_pos : 0 < M
  diffusivity_pos : 0 < D

/-- Concentration at position `x` and time `t` after an instantaneous release. -/
def concentration (M D x t : ℝ) : ℝ :=
  M / (2 * √(π * D * t)) * exp (-(x ^ 2) / (4 * D * t))

/-- Arrival time of the concentration maximum at an observation point. -/
def peakTime (D x : ℝ) : ℝ := x ^ 2 / (2 * D)

variable {M D x t : ℝ}

theorem concentration_pos (hM : 0 < M) (hD : 0 < D) (ht : 0 < t) :
    0 < concentration M D x t := by unfold concentration; positivity

private theorem split_time (M x t : ℝ) (hD : 0 < D) :
    concentration M D x t =
      (M / (2 * √(π * D))) * (√t)⁻¹ * exp (-(x ^ 2) / (4 * D * t)) := by
  rw [concentration, Real.sqrt_mul (mul_nonneg pi_pos.le hD.le)]
  ring

theorem hasDerivAt_space (M D x t : ℝ) :
    HasDerivAt (fun y => concentration M D y t)
      ((-x / (2 * D * t)) * concentration M D x t) x := by
  unfold concentration
  apply (((((hasDerivAt_id x).pow 2).neg.div_const (4 * D * t)).exp).const_mul _).congr_deriv
  dsimp
  ring

theorem hasDerivAt_time (M x : ℝ) (hD : 0 < D) (ht : 0 < t) :
    HasDerivAt (concentration M D x)
      (concentration M D x t * (x ^ 2 - 2 * D * t) / (4 * D * t ^ 2)) t := by
  have hs := (Real.hasDerivAt_sqrt ht.ne').inv (Real.sqrt_pos.2 ht).ne'
  have he := ((hasDerivAt_const t (-(x ^ 2))).div
    ((hasDerivAt_id t).const_mul (4 * D)) (by dsimp; positivity)).exp
  simp_rw [show concentration M D x = _ from funext (fun u => split_time M x u hD)]
  apply ((hs.const_mul (M / (2 * √(π * D)))).mul he).congr_deriv
  dsimp
  field_simp [ht.ne', hD.ne', (Real.sqrt_pos.2 ht).ne']
  ring_nf
  simp only [Real.sq_sqrt ht.le]
  ring

theorem hasDerivAt_space_second (M D x t : ℝ) :
    HasDerivAt (fun y => deriv (fun z => concentration M D z t) y)
      ((x ^ 2 - 2 * D * t) / (4 * D ^ 2 * t ^ 2) * concentration M D x t) x := by
  simp_rw [(hasDerivAt_space M D _ t).deriv]
  apply (((hasDerivAt_id x).neg.div_const (2 * D * t)).mul
    (hasDerivAt_space M D x t)).congr_deriv
  dsimp
  by_cases h : D * t = 0
  · rcases mul_eq_zero.mp h with h | h <;> simp [h]
  · field_simp [left_ne_zero_of_mul h, right_ne_zero_of_mul h]
    ring

/-- The Gaussian solves the diffusion equation everywhere in space. -/
theorem diffusion_equation (M x : ℝ) (hD : 0 < D) (ht : 0 < t) :
    deriv (concentration M D x) t =
      D * deriv (fun y => deriv (fun z => concentration M D z t) y) x := by
  rw [(hasDerivAt_time M x hD ht).deriv, (hasDerivAt_space_second M D x t).deriv]
  field_simp

/-- The steady slab flux computed from adjacent plume values converges to the local Fick flux. -/
theorem slabFlux_tendsto (M x t : ℝ) (hD : 0 < D) :
    Tendsto (fun L => slabFlux D L (concentration M D x t - concentration M D (x + L) t))
      (𝓝[>] 0) (𝓝 (-D * ((-x / (2 * D * t)) * concentration M D x t))) := by
  apply ((hasDerivAt_space M D x t).tendsto_slope_zero_right.const_mul (-D)).congr'
  filter_upwards [self_mem_nhdsWithin] with L hL
  have hs := steadyFlux_eq (affineSolution (a := concentration M D x t - concentration M D (x + L) t)
    (b := 0) hD hL) (left_mem_Icc.mpr (le_of_lt hL))
  dsimp at hs ⊢
  rw [sub_zero] at hs
  rw [hs]
  ring

private theorem exponent_eq (D x t : ℝ) :
    -(x ^ 2) / (4 * D * t) = -(4 * D * t)⁻¹ * x ^ 2 := by ring

/-- Absolute integrability of every nonnegative integer moment. -/
private theorem integrable_moment (M : ℝ) (hD : 0 < D) (ht : 0 < t) (n : ℕ) :
    Integrable (fun x => x ^ n * concentration M D x t) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := (4 * D * t)⁻¹) (by positivity)
    (s := (n : ℝ)) (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  simp only [Real.rpow_natCast] at h
  convert h.const_mul (M / (2 * √(π * D * t))) using 1
  ext x
  rw [concentration, exponent_eq]
  ring

theorem mass_conservation (M : ℝ) (hD : 0 < D) (ht : 0 < t) :
    (∫ x, concentration M D x t) = M := by
  simp_rw [concentration, exponent_eq]
  rw [integral_const_mul, integral_gaussian, div_inv_eq_mul,
    show π * (4 * D * t) = 4 * (π * D * t) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  field_simp

theorem first_moment (M D t : ℝ) : (∫ x, x * concentration M D x t) = 0 := by
  unfold concentration
  have h := integral_neg_eq_self (fun x => x * concentration M D x t) volume
  simp only [concentration, neg_sq, neg_mul] at h
  rw [integral_neg] at h
  linarith

/-- Integration by parts with `u(x) = x` converts the second moment to total mass. -/
theorem second_moment (M : ℝ) (hD : 0 < D) (ht : 0 < t) :
    (∫ x, x ^ 2 * concentration M D x t) = 2 * D * t * M := by
  let c := fun x => concentration M D x t
  have h₀ : Integrable c := by simpa [c] using integrable_moment M hD ht 0
  have h₁ : Integrable (fun x => x * c x) := by simpa [c] using integrable_moment M hD ht 1
  have factor (x : ℝ) : x * ((-x / (2 * D * t)) * c x) =
      (-(2 * D * t)⁻¹) * (x ^ 2 * c x) := by ring
  have hi := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x : ℝ => x) (v := c) (u' := fun _ => 1)
    (fun x _ => hasDerivAt_id x) (fun x _ => hasDerivAt_space M D x t)
    (by change Integrable (fun x => x * ((-x / (2 * D * t)) * c x))
        simp_rw [factor]
        exact (integrable_moment M hD ht 2).const_mul (-(2 * D * t)⁻¹))
    (by change Integrable (fun x => 1 * c x); simpa using h₀) h₁
  simp only [factor, integral_const_mul, one_mul, c, mass_conservation M hD ht] at hi
  field_simp at hi
  linarith

theorem variance_growth (hM : 0 < M) (hD : 0 < D) (ht : 0 < t) :
    (1 / M) * (∫ x, x ^ 2 * concentration M D x t) = 2 * D * t := by
  rw [second_moment M hD ht]
  field_simp

theorem concentration_origin (M D t : ℝ) :
    concentration M D 0 t = M / (2 * √(π * D * t)) := by simp [concentration]

theorem tendsto_origin (hM : 0 < M) (hD : 0 < D) :
    Tendsto (concentration M D 0) (𝓝[>] 0) atTop := by
  have h := Real.tendsto_sqrt_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  apply (h.const_mul_atTop (show 0 < M / (2 * √(π * D)) by positivity)).congr
  intro t
  simp [split_time M 0 t hD, Real.sqrt_inv]

theorem tendsto_off_origin (M : ℝ) (hD : 0 < D) (hx : x ≠ 0) :
    Tendsto (concentration M D x) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) (x ^ 2 / (4 * D))
    (div_pos (sq_pos_of_ne_zero hx) (by positivity))).comp tendsto_inv_nhdsGT_zero
  have hc := h.const_mul (M / (2 * √(π * D)))
  rw [mul_zero] at hc
  apply hc.congr
  intro t
  rw [split_time M x t hD]
  simp only [Function.comp_apply, ← Real.sqrt_eq_rpow, Real.sqrt_inv]
  rw [show -(x ^ 2 / (4 * D)) * t⁻¹ = -(x ^ 2) / (4 * D * t) by ring]
  ring

/-- Mass outside the open observation interval is bounded by its second moment
divided by the squared observation radius. -/
private theorem tail_mass_le (hM : 0 < M) (hD : 0 < D) (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) :
    (∫ x in (Ioo (-ε) ε)ᶜ, concentration M D x t) ≤ 2 * D * t * M / ε ^ 2 := by
  have hi : Integrable (fun x => concentration M D x t) := by
    simpa using integrable_moment M hD ht 0
  have hi₂ := integrable_moment M hD ht 2
  apply (le_div_iff₀ (sq_pos_of_pos hε)).2
  rw [← integral_mul_const, ← second_moment M hD ht]
  apply (setIntegral_mono_on (hi.mul_const _).integrableOn hi₂.integrableOn
    measurableSet_Ioo.compl ?_).trans
    (setIntegral_le_integral hi₂ (ae_of_all _ fun x =>
      mul_nonneg (sq_nonneg x) (concentration_pos hM hD ht).le))
  intro x hx
  have habs : ε ≤ |x| := by
    by_contra! h
    exact hx (abs_lt.mp h)
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (concentration_pos hM hD ht).le
  simpa only [sq_abs] using pow_le_pow_left₀ hε.le habs 2

/-- Every neighborhood interval of the source recovers the full mass in the initial limit. -/
theorem tendsto_local_mass (hM : 0 < M) (hD : 0 < D) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t => ∫ x in Ioo (-ε) ε, concentration M D x t) (𝓝[>] 0) (𝓝 M) := by
  have ht₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hbound := ((ht₀.const_mul (2 * D)).mul_const M).div_const (ε ^ 2)
  simp only [mul_zero, zero_mul, zero_div] at hbound
  have htail : Tendsto (fun t => ∫ x in (Ioo (-ε) ε)ᶜ, concentration M D x t)
      (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero' _ _ hbound
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact integral_nonneg fun _ => (concentration_pos hM hD ht).le
    · filter_upwards [self_mem_nhdsWithin] with t ht using tail_mass_le hM hD ht hε
  have h := (tendsto_const_nhds (x := M)).sub htail
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hi : Integrable (fun x => concentration M D x t) := by
    simpa using integrable_moment M hD ht 0
  have he := integral_add_compl (μ := volume) (s := Ioo (-ε) ε) measurableSet_Ioo hi
  rw [mass_conservation M hD ht] at he
  linarith

theorem peakTime_pos (hD : 0 < D) (hx : x ≠ 0) : 0 < peakTime D x :=
  div_pos (sq_pos_of_ne_zero hx) (by positivity)

theorem time_deriv_pos (hM : 0 < M) (hD : 0 < D) (ht : 0 < t) (hp : t < peakTime D x) :
    0 < deriv (concentration M D x) t := by
  rw [(hasDerivAt_time M x hD ht).deriv]
  have h := (lt_div_iff₀ (show 0 < 2 * D by positivity)).mp hp
  exact div_pos (mul_pos (concentration_pos hM hD ht) (by linarith)) (by positivity)

theorem time_deriv_zero_iff (hM : 0 < M) (hD : 0 < D) (ht : 0 < t) :
    deriv (concentration M D x) t = 0 ↔ t = peakTime D x := by
  rw [(hasDerivAt_time M x hD ht).deriv, div_eq_zero_iff, mul_eq_zero,
    peakTime, eq_div_iff (show 2 * D ≠ 0 by positivity)]
  have hc := concentration_pos (x := x) hM hD ht
  have hd : 0 < 4 * D * t ^ 2 := by positivity
  constructor <;> intro h
  · rcases h with (h | h) | h <;> linarith
  · left; right; linarith

theorem time_deriv_neg (hM : 0 < M) (hD : 0 < D) (ht : 0 < t) (hp : peakTime D x < t) :
    deriv (concentration M D x) t < 0 := by
  rw [(hasDerivAt_time M x hD ht).deriv]
  have h := (div_lt_iff₀ (show 0 < 2 * D by positivity)).mp hp
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (concentration_pos hM hD ht)
    (by linarith)) (by positivity)

theorem strictMonoOn_before_peak (hM : 0 < M) (hD : 0 < D) (x : ℝ) :
    StrictMonoOn (concentration M D x) (Ioc 0 (peakTime D x)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc ..)
    (fun t ht => (hasDerivAt_time M x hD ht.1).continuousAt.continuousWithinAt)
  intro t ht
  rw [interior_Ioc] at ht
  exact time_deriv_pos hM hD ht.1 ht.2

theorem strictAntiOn_after_peak (hM : 0 < M) (hD : 0 < D) (hx : x ≠ 0) :
    StrictAntiOn (concentration M D x) (Ici (peakTime D x)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
    (fun t ht => (hasDerivAt_time M x hD ((peakTime_pos hD hx).trans_le ht)).continuousAt.continuousWithinAt)
  intro t ht
  rw [interior_Ici] at ht
  exact time_deriv_neg hM hD ((peakTime_pos hD hx).trans ht) ht

theorem unique_peak (hM : 0 < M) (hD : 0 < D) (hx : x ≠ 0) (ht : 0 < t)
    (hne : t ≠ peakTime D x) :
    concentration M D x t < concentration M D x (peakTime D x) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact strictMonoOn_before_peak hM hD x ⟨ht, h.le⟩ ⟨peakTime_pos hD hx, le_rfl⟩ h
  · exact strictAntiOn_after_peak hM hD hx (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h.le) h

theorem peak_height (M : ℝ) (hD : 0 < D) (hx : x ≠ 0) :
    concentration M D x (peakTime D x) = M / (|x| * √(2 * π * exp 1)) := by
  rw [concentration, peakTime,
    show -(x ^ 2) / (4 * D * (x ^ 2 / (2 * D))) = -(1 / 2 : ℝ) by field_simp; ring,
    exp_neg, exp_half,
    show π * D * (x ^ 2 / (2 * D)) = (π / 2) * x ^ 2 by field_simp,
    Real.sqrt_mul (by positivity : 0 ≤ π / 2), Real.sqrt_sq_eq_abs,
    Real.sqrt_mul (by positivity : 0 ≤ 2 * π)]
  have hs : √(2 * π) = 2 * √(π / 2) := by
    calc
      √(2 * π) = √(2 ^ 2 * (π / 2)) := by congr 1; ring
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
  rw [hs]
  ring

theorem tendsto_at_infty (M x : ℝ) (hD : 0 < D) :
    Tendsto (concentration M D x) atTop (𝓝 0) := by
  have hs := tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have he := (Real.continuous_exp.tendsto 0).comp ((tendsto_const_nhds (x := -(x ^ 2))).div_atTop
    (tendsto_id.const_mul_atTop (show 0 < 4 * D by positivity)))
  have h := (hs.const_mul (M / (2 * √(π * D)))).mul he
  simp only [mul_zero, zero_mul] at h
  exact h.congr (fun t => (split_time M x t hD).symm)

/-- Conservation and initial localization of the classical diffusion solution. -/
theorem modelAssumptions_bridge (h : ModelAssumptions M D) (ht : 0 < t) (x : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    deriv (concentration M D x) t =
        D * deriv (fun y => deriv (fun z => concentration M D z t) y) x ∧
      (∫ y, concentration M D y t) = M ∧
      Tendsto (fun s => ∫ y in Ioo (-ε) ε, concentration M D y s) (𝓝[>] 0) (𝓝 M) :=
  ⟨diffusion_equation M x h.diffusivity_pos ht, mass_conservation M h.diffusivity_pos ht,
    tendsto_local_mass h.mass_pos h.diffusivity_pos hε⟩

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions 1 1) :=
  ⟨⟨zero_lt_one, zero_lt_one⟩⟩

end ChemPaperLib.EnvironmentalAndGeochemistry.TransientDiffusion
