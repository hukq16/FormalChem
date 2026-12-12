import ChemPaperLib.SpectroscopyAndPhotochemistry.Photophysics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Photolysis by a prescribed actinic photon flux

Reference: Seinfeld and Pandis, Atmospheric Chemistry and Physics, 3rd ed.
(2016), chapter 4. The absorber is optically thin locally. The external light
field is prescribed; there is no multiple scattering, temperature dependence,
secondary chemistry or photolysis of products. Cross section and yield may be
held constant separately in each wavelength band. Exponential attenuation of a
whole spectrum uses a common optical depth across that spectrum.
-/

namespace ChemPaperLib.EnvironmentalAndGeochemistry.PhotolysisRate

noncomputable section

open MeasureTheory Set

/-- The difference of cumulative, per-molecule event frequencies at two cutoffs. -/
def bandFrequency (events : ℝ → ℝ) (a b : ℝ) : ℝ := events b - events a

/-- At each interior wavelength, intercepted photons per molecule are given by
cross section times actinic photon flux. A fraction given by the quantum yield
contributes to the derivative of the cumulative dissociation frequency.
Interior derivatives allow jumps of the spectral density at band edges. -/
structure BandBalance (a b : ℝ) (sigma yield flux events : ℝ → ℝ) : Prop where
  ordered : a ≤ b
  continuous : ContinuousOn events (Icc a b)
  local_balance : ∀ w ∈ Ioo a b, ∃ absorbed : ℝ,
    absorbed = sigma w * flux w ∧ HasDerivAt events (yield w * absorbed) w
  integrable : IntervalIntegrable (fun w => sigma w * yield w * flux w) volume a b

variable {a b c k J : ℝ} {sigma yield flux events : ℝ → ℝ}

theorem frequency_eq_integral (h : BandBalance a b sigma yield flux events) :
    bandFrequency events a b = ∫ w in a..b, sigma w * yield w * flux w := by
  apply Eq.symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.ordered h.continuous _ h.integrable
  intro w hw
  obtain ⟨_, rfl, hd⟩ := h.local_balance w hw
  simpa only [mul_left_comm, mul_assoc] using hd

theorem frequency_constant_band {s q : ℝ}
    (h : BandBalance a b (fun _ => s) (fun _ => q) flux events) :
    bandFrequency events a b = (s * q) * ∫ w in a..b, flux w := by
  rw [frequency_eq_integral h, intervalIntegral.integral_const_mul]

theorem frequency_two_bands {s₁ s₂ q₁ q₂ : ℝ}
    (h₁ : BandBalance a b (fun _ => s₁) (fun _ => q₁) flux events)
    (h₂ : BandBalance b c (fun _ => s₂) (fun _ => q₂) flux events) :
    bandFrequency events a c =
      (s₁ * q₁) * (∫ w in a..b, flux w) + (s₂ * q₂) * ∫ w in b..c, flux w := by
  rw [← frequency_constant_band h₁, ← frequency_constant_band h₂]
  unfold bandFrequency
  ring

theorem frequency_nonneg (h : BandBalance a b sigma yield flux events)
    (hs : ∀ w ∈ Icc a b, 0 ≤ sigma w) (hq : ∀ w ∈ Icc a b, 0 ≤ yield w)
    (hf : ∀ w ∈ Icc a b, 0 ≤ flux w) : 0 ≤ bandFrequency events a b := by
  rw [frequency_eq_integral h]
  exact intervalIntegral.integral_nonneg h.ordered fun w hw =>
    mul_nonneg (mul_nonneg (hs w hw) (hq w hw)) (hf w hw)

open ChemPaperLib.SpectroscopyAndPhotochemistry.Photophysics in
/-- If dissociation requires intersystem crossing, the triplet branching
fraction bounds the productive yield. Radiative events cannot contribute. -/
theorem tripletFrequency_le_nonradiative {s q kr kic kisc kq Q : ℝ}
    (h : BandBalance a b (fun _ => s) (fun _ => q) flux events)
    (hs : 0 ≤ s) (hf : ∀ w ∈ Icc a b, 0 ≤ flux w)
    (hr : 0 < kr) (hic : 0 ≤ kic) (hisc : 0 ≤ kisc) (hq : 0 ≤ kq) (hQ : 0 ≤ Q)
    (tripletOnly : q ≤ phiISC kr kic kisc kq Q) :
    bandFrequency events a b ≤ (s * (1 - phiR kr kic kisc kq Q)) * ∫ w in a..b, flux w := by
  have bounds := phi_mem_Icc hr hic hisc hq hQ
  have budget := phi_total hr hic hisc hq hQ
  have hy : q ≤ 1 - phiR kr kic kisc kq Q := by
    linarith only [tripletOnly, budget, bounds.2.1.1, bounds.2.2.2.1]
  rw [frequency_constant_band h]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy hs)
    (intervalIntegral.integral_nonneg h.ordered hf)

theorem frequency_dark (h : BandBalance a b sigma yield (fun _ => 0) events) :
    bandFrequency events a b = 0 := by simp [frequency_eq_integral h]

theorem frequency_scale {scaled : ℝ → ℝ} (h : BandBalance a b sigma yield flux events)
    (hk : BandBalance a b sigma yield (fun w => k * flux w) scaled) :
    bandFrequency scaled a b = k * bandFrequency events a b := by
  rw [frequency_eq_integral hk, frequency_eq_integral h, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun w _ => by ring

theorem frequency_add {flux₂ events₂ combined : ℝ → ℝ}
    (h₁ : BandBalance a b sigma yield flux events)
    (h₂ : BandBalance a b sigma yield flux₂ events₂)
    (h : BandBalance a b sigma yield (fun w => flux w + flux₂ w) combined) :
    bandFrequency combined a b = bandFrequency events a b + bandFrequency events₂ a b := by
  rw [frequency_eq_integral h, frequency_eq_integral h₁, frequency_eq_integral h₂,
    ← intervalIntegral.integral_add h₁.integrable h₂.integrable]
  exact intervalIntegral.integral_congr fun w _ => mul_add _ _ _

/-- Source-free first-order loss on the physical half-line. -/
structure FirstOrderLoss (rate : ℝ) (amount : ℝ → ℝ) : Prop where
  continuous : ContinuousOn amount (Ici 0)
  balance : ∀ t, 0 < t → HasDerivAt amount (-rate * amount t) t

/-- The integrating factor is constant, including at the initial boundary. -/
private theorem solve_loss {f : ℝ → ℝ} (h : FirstOrderLoss k f) {t : ℝ} (ht : 0 ≤ t) :
    f t = f 0 * Real.exp (-k * t) := by
  let factor := fun u : ℝ => Real.exp (k * u)
  have hd (u : ℝ) : HasDerivAt factor (Real.exp (k * u) * k) u := by
    simpa [factor] using (((hasDerivAt_id u).const_mul k).exp)
  have hz (u : ℝ) (hu : u ∈ Ioo 0 t) :
      HasDerivAt (fun v => f v * factor v) 0 u := by
    convert (h.balance u hu.1).mul (hd u) using 1
    dsimp [factor]
    ring
  have hc : ContinuousOn (fun v => f v * factor v) (Icc 0 t) :=
    (h.continuous.mono (show Icc 0 t ⊆ Ici 0 from fun _ hv => hv.1)).mul (fun u _ => (hd u).continuousAt.continuousWithinAt)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hc hz
    (intervalIntegrable_const (c := (0 : ℝ)))
  simp [factor] at he
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, eq_div_iff (Real.exp_pos _).ne']
  linarith

theorem actinicFlux_at_depth {light : ℝ → ℝ → ℝ} {depth w : ℝ}
    (h : FirstOrderLoss 1 (fun d => light d w)) (hd : 0 ≤ depth) :
    light depth w = Real.exp (-depth) * light 0 w := by
  simpa [mul_comm] using solve_loss h hd

theorem frequency_at_depth {light : ℝ → ℝ → ℝ} {depth : ℝ} {atDepth : ℝ → ℝ}
    (h₀ : BandBalance a b sigma yield (light 0) events)
    (h : BandBalance a b sigma yield (light depth) atDepth)
    (extinction : ∀ w, FirstOrderLoss 1 (fun d => light d w)) (hd : 0 ≤ depth) :
    bandFrequency atDepth a b = Real.exp (-depth) * bandFrequency events a b := by
  have shape : light depth = fun w => Real.exp (-depth) * light 0 w :=
    funext fun w => actinicFlux_at_depth (extinction w) hd
  rw [shape] at h
  exact frequency_scale h₀ h

theorem frequency_lt_surface {light : ℝ → ℝ → ℝ} {depth : ℝ} {atDepth : ℝ → ℝ}
    (h₀ : BandBalance a b sigma yield (light 0) events)
    (h : BandBalance a b sigma yield (light depth) atDepth)
    (extinction : ∀ w, FirstOrderLoss 1 (fun d => light d w)) (hd : 0 < depth)
    (hj : 0 < bandFrequency events a b) : bandFrequency atDepth a b < bandFrequency events a b := by
  rw [frequency_at_depth h₀ h extinction hd.le]
  exact mul_lt_of_lt_one_left hj ((Real.exp_lt_one_iff).2 (neg_lt_zero.mpr hd))

variable {amount : ℝ → ℝ} {t : ℝ}

theorem concentration_eq_exponential (h : FirstOrderLoss J amount) (ht : 0 ≤ t) :
    amount t = amount 0 * Real.exp (-J * t) := solve_loss h ht

theorem concentration_constant_in_dark (h : FirstOrderLoss 0 amount) (ht : 0 ≤ t) :
    amount t = amount 0 := by simp [concentration_eq_exponential h ht]

theorem eFoldingTime_iff (h : FirstOrderLoss J amount) (h₀ : 0 < amount 0) (hj : 0 < J)
    (ht : 0 ≤ t) : amount t = amount 0 * Real.exp (-1) ↔ t = 1 / J := by
  rw [concentration_eq_exponential h ht, mul_right_inj' h₀.ne', Real.exp_injective.eq_iff,
    eq_div_iff hj.ne']
  constructor <;> intro he <;> linarith

/-- Mean survival time is the integral of the normalized surviving population. -/
theorem meanLifetime_eq_reciprocal (h : FirstOrderLoss J amount) (h₀ : 0 < amount 0)
    (hj : 0 < J) : (∫ t : ℝ in Ioi 0, amount t / amount 0) = 1 / J := by
  calc
    _ = ∫ t : ℝ in Ioi 0, Real.exp (-J * t) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      change amount t / amount 0 = Real.exp (-J * t)
      rw [concentration_eq_exponential h (le_of_lt ht)]
      field_simp
    _ = _ := by rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hj)]; simp

/-- A single band under steady illumination, with one isolated parent species. -/
structure ModelAssumptions (a b s q : ℝ) (flux events amount : ℝ → ℝ) : Prop where
  spectral : BandBalance a b (fun _ => s) (fun _ => q) flux events
  crossSection_nonneg : 0 ≤ s
  yield_fraction : q ∈ Icc 0 1
  flux_nonneg : ∀ w ∈ Icc a b, 0 ≤ flux w
  kinetics : FirstOrderLoss (bandFrequency events a b) amount
  initially_present : 0 < amount 0

theorem modelAssumptions_bridge {s q : ℝ} (m : ModelAssumptions a b s q flux events amount) :
    let rate := bandFrequency events a b
    rate = (s * q) * (∫ w in a..b, flux w) ∧ 0 ≤ rate ∧
      rate ≤ s * (∫ w in a..b, flux w) ∧
      (∀ t, 0 ≤ t → amount t = amount 0 * Real.exp (-rate * t)) ∧
      (0 < rate → (∫ t : ℝ in Ioi 0, amount t / amount 0) = 1 / rate) := by
  have hflux := intervalIntegral.integral_nonneg (μ := volume) m.spectral.ordered m.flux_nonneg
  refine ⟨frequency_constant_band m.spectral, frequency_nonneg m.spectral
    (fun _ _ => m.crossSection_nonneg) (fun _ _ => m.yield_fraction.1) m.flux_nonneg, ?_,
    fun _ ht => concentration_eq_exponential m.kinetics ht,
    meanLifetime_eq_reciprocal m.kinetics m.initially_present⟩
  rw [frequency_constant_band m.spectral]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right m.crossSection_nonneg m.yield_fraction.2)
    hflux

end

theorem modelAssumptions_nonempty :
    Nonempty (ModelAssumptions 1 2 1 1 (fun _ => 0) (fun _ => 0) (fun _ => 1)) := by
  refine ⟨⟨⟨by norm_num, continuousOn_const, ?_, intervalIntegrable_const⟩, zero_le_one,
    ⟨zero_le_one, le_rfl⟩, fun _ _ => le_rfl, ⟨continuousOn_const, ?_⟩, zero_lt_one⟩⟩
  · intro w _
    exact ⟨0, by simp, by simpa using hasDerivAt_const w (0 : ℝ)⟩
  · intro t _
    simpa [bandFrequency] using hasDerivAt_const t (1 : ℝ)

end ChemPaperLib.EnvironmentalAndGeochemistry.PhotolysisRate
