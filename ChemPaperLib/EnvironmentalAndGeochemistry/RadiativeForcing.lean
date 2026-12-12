import ChemPaperLib.StatisticalMechanics.BoltzmannGibbs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Logarithmic radiative forcing in a saturated band

Consider a well-mixed gas with an opaque band core and weakly absorbing wings
in an otherwise transparent atmosphere. Uniformly optically thin absorption
alone does not give logarithmic forcing. We use a sharp edge at optical depth
one in an exponential wing. Concentration is measured in units of a reference
concentration; the spectral coordinate is measured outward from its band edge.
Fixed atmospheric structure gives a constant outgoing flux contrast across the
narrow spectral strip swept by that edge, combining the two wings. Positive
forcing denotes a reduction in outgoing flux at fixed incoming flux.

This global-mean, annual-mean clear-sky model omits clouds, stratospheric
adjustment and overlap with other absorbers. Its positive concentration domain
describes the idealized equations; application requires the edge to stay in
the exponential wing, with breakdown possible at high concentrations.
Myhre et al., Geophys. Res. Lett. 25 (1998), 2715-2718,
doi:10.1029/98GL01908, supply the empirical CO2 coefficient in W/m^2.
-/

namespace ChemPaperLib.EnvironmentalAndGeochemistry.RadiativeForcing

noncomputable section

/-- Column optical depth in an exponential wing with decay rate s. -/
def opticalDepth (s c x : ℝ) : ℝ := c * Real.exp (-(s * x))

open ChemPaperLib.StatisticalMechanics.BoltzmannGibbs in
/-- For equal line strengths, relative lower-state populations give this wing
profile when the energy gap in thermal units is linear in spectral offset. -/
theorem opticalDepth_of_boltzmann_ratio {ι : Type*} [Fintype ι] [Nonempty ι]
    (E : ι → ℝ) (i j : ι) {β s x : ℝ} (c : ℝ) (hβ : 0 < β)
    (hgap : β * (E i - E j) = s * x) :
    c * (boltz β E i / boltz β E j) = opticalDepth s c x := by
  rw [boltz_ratio β E hβ i j, hgap, opticalDepth]

/-- At positive concentration a decaying wing has exactly one unit-depth edge. -/
theorem existsUnique_unitDepth {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    ∃! x : ℝ, opticalDepth s c x = 1 := by
  have characterize (x : ℝ) : opticalDepth s c x = 1 ↔ s * x = Real.log c := by
    unfold opticalDepth
    rw [Real.exp_neg, ← div_eq_mul_inv, div_eq_one_iff_eq (Real.exp_pos _).ne']
    constructor
    · intro h
      rw [h, Real.log_exp]
    · intro h
      rw [h, Real.exp_log hc]
  refine ⟨Real.log c / s, (characterize _).2 (by field_simp), ?_⟩
  intro x hx
  exact (eq_div_iff hs.ne').2 (by simpa [mul_comm] using (characterize x).1 hx)

/-- Fixed spectral decay rate, flux contrast per unit spectral width and
the optical-depth condition that locates the moving edge. -/
structure ModelAssumptions where
  decay : ℝ
  decay_pos : 0 < decay
  contrast : ℝ
  contrast_pos : 0 < contrast
  edge : ℝ → ℝ
  unitDepth : ∀ c, 0 < c → opticalDepth decay c (edge c) = 1

variable (M : ModelAssumptions)

/-- The change in net flux is the outgoing flux lost over the swept strip. -/
def forcing (b c : ℝ) : ℝ := ∫ _ in M.edge b..M.edge c, M.contrast

/-- Comparing the optical-depth balances eliminates the absolute edge position. -/
theorem edge_shift {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    M.edge c - M.edge b = Real.log (c / b) / M.decay := by
  have balance (x : ℝ) (hx : 0 < x) : Real.log x - M.decay * M.edge x = 0 := by
    have h := congrArg Real.log (M.unitDepth x hx)
    simpa [opticalDepth, Real.log_mul hx.ne' (Real.exp_pos _).ne', sub_eq_add_neg] using h
  rw [Real.log_div hc.ne' hb.ne', eq_div_iff M.decay_pos.ne']
  linarith [balance c hc, balance b hb]

/-- Integrating a constant spectral contrast gives the oriented flux change. -/
theorem forcing_eq_contrast_mul_shift (b c : ℝ) :
    forcing M b c = M.contrast * (M.edge c - M.edge b) := by
  rw [forcing, intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- The optical-depth and energy balances together give the logarithmic law. -/
theorem forcing_log_ratio {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    forcing M b c = (M.contrast / M.decay) * Real.log (c / b) := by
  rw [forcing_eq_contrast_mul_shift, edge_shift M hb hc]
  ring

/-- CO2 calibration of the flux per e-fold concentration increase, in W/m^2. -/
theorem co2_forcing {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hcal : M.contrast / M.decay = 5.35) :
    forcing M b c = 5.35 * Real.log (c / b) := by
  rw [forcing_log_ratio M hb hc, hcal]

/-- Successive concentration changes conserve the total change in outgoing flux. -/
theorem forcing_add (a b c : ℝ) :
    forcing M a b + forcing M b c = forcing M a c := by
  simp only [forcing_eq_contrast_mul_shift]
  ring

theorem forcing_strictMono {b : ℝ} (hb : 0 < b) :
    StrictMonoOn (forcing M b) (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [forcing_log_ratio M hb hx, forcing_log_ratio M hb hy]
  exact mul_lt_mul_of_pos_left (Real.log_lt_log (div_pos hx hb)
    (div_lt_div_of_pos_right hxy hb)) (div_pos M.contrast_pos M.decay_pos)

theorem forcing_hasDerivAt {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    HasDerivAt (forcing M b) ((M.contrast / M.decay) / c) c := by
  have h := ((Real.hasDerivAt_log hc.ne').sub_const (Real.log b)).const_mul
    (M.contrast / M.decay)
  apply (h.congr_deriv (by simp [div_eq_mul_inv])).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hc] with x hx
  rw [forcing_log_ratio M hb hx, Real.log_div hx.ne' hb.ne']

/-- The derivative with respect to the final concentration is strictly decreasing. -/
theorem marginal_forcing_strictAnti {b : ℝ} (hb : 0 < b) :
    StrictAntiOn (deriv (forcing M b)) (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [(forcing_hasDerivAt M hb hy).deriv, (forcing_hasDerivAt M hb hx).deriv]
  exact div_lt_div_of_pos_left (div_pos M.contrast_pos M.decay_pos) hx hxy

/-- Equal positive additions produce smaller forcing at higher baselines. -/
theorem fixed_increment_strictAnti {d : ℝ} (hd : 0 < d) :
    StrictAntiOn (fun b => forcing M b (b + d)) (Set.Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  change forcing M y (y + d) < forcing M x (x + d)
  rw [forcing_log_ratio M hy (add_pos hy hd), forcing_log_ratio M hx (add_pos hx hd)]
  apply mul_lt_mul_of_pos_left _ (div_pos M.contrast_pos M.decay_pos)
  apply Real.log_lt_log (div_pos (add_pos hy hd) hy)
  simpa [add_div, hx.ne', hy.ne'] using
    (add_lt_add_left (div_lt_div_of_pos_left hd hx hxy) (1 : ℝ))

/-- A fixed multiplicative change produces a baseline-independent flux increment. -/
theorem forcing_mul_concentration {b r : ℝ} (hb : 0 < b) (hr : 0 < r) :
    forcing M b (r * b) = (M.contrast / M.decay) * Real.log r := by
  rw [forcing_log_ratio M hb (mul_pos hr hb), mul_div_cancel_right₀ _ hb.ne']

theorem doubling_forcing {b : ℝ} (hb : 0 < b) :
    forcing M b (2 * b) = (M.contrast / M.decay) * Real.log 2 :=
  forcing_mul_concentration M hb (by norm_num)

theorem doubling_baseline_independent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    forcing M a (2 * a) = forcing M b (2 * b) := by
  rw [doubling_forcing M ha, doubling_forcing M hb]

/-- A numerical enclosure of the calibrated doubling increment, in W/m^2. -/
theorem co2_doubling_bounds {b : ℝ} (hb : 0 < b)
    (hcal : M.contrast / M.decay = 5.35) :
    3.708 < forcing M b (2 * b) ∧ forcing M b (2 * b) < 3.709 := by
  rw [doubling_forcing M hb, hcal]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- The optical edge and positive flux contrast imply the forcing law,
diminishing marginal forcing, and the doubling law for this atmosphere. -/
theorem modelAssumptions_bridge {b : ℝ} (hb : 0 < b) :
    (∀ c, 0 < c → forcing M b c = (M.contrast / M.decay) * Real.log (c / b)) ∧
    StrictAntiOn (deriv (forcing M b)) (Set.Ioi 0) ∧
    forcing M b (2 * b) = (M.contrast / M.decay) * Real.log 2 :=
  ⟨fun _ hc => forcing_log_ratio M hb hc, marginal_forcing_strictAnti M hb,
    doubling_forcing M hb⟩

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions := by
  refine ⟨⟨1, zero_lt_one, 1, zero_lt_one, Real.log, ?_⟩⟩
  intro c hc
  simp [opticalDepth, Real.exp_neg, Real.exp_log hc, hc.ne']

end ChemPaperLib.EnvironmentalAndGeochemistry.RadiativeForcing
