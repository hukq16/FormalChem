import ChemPaperLib.Electrochemistry.RandlesSevcik
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Warburg impedance of semi-infinite planar diffusion

## ModelAssumptions

Use phasors with time factor `exp(iωt)`, positive frequency, and distance measured from
the electrode into the electrolyte. Each species obeys Fick diffusion with constant
diffusivity and a vanishing far-field perturbation. Oxidation produces O and consumes R
with equal and opposite outward fluxes. Current and voltage are both oriented anodically;
their ratio is invariant under reversing both conventions. The reversible ideal-solution
Nernst potential is linearized about positive bulk concentrations. The inherited
Randles–Sevcik data supply O's bulk concentration and diffusivity, the thermal voltage,
and the Faradaic conversion factor. R has independent concentration and diffusivity.
-/

namespace ChemPaperLib.Electrochemistry.WarburgImpedance

open Complex Filter Set
open scoped Real Topology InnerProductSpace

noncomputable section

structure ModelAssumptions extends RandlesSevcik.ModelAssumptions where
  Dred : ℝ
  Cred : ℝ
  Dred_pos : 0 < Dred
  Cred_pos : 0 < Cred

/-- Spatial wave number with positive real part for the decaying mode. -/
def waveNumber (D ω : ℝ) : ℂ := (√(ω / (2 * D)) : ℝ) * (1 + I)

theorem waveNumber_sq {D ω : ℝ} (hD : 0 < D) (hω : 0 < ω) :
    waveNumber D ω ^ 2 = I * ω / D := by
  have hs := Real.sq_sqrt (show 0 ≤ ω / (2 * D) by positivity)
  have hc : (1 + I) ^ 2 = 2 * I := by apply Complex.ext <;> norm_num [sq, mul_re, mul_im]
  rw [waveNumber, mul_pow, hc, ← ofReal_pow, hs]
  push_cast
  ring

def concentration (D ω : ℝ) (c : ℂ) (x : ℝ) : ℂ := c * Complex.exp (-waveNumber D ω * x)

theorem concentration_hasDerivAt (D ω : ℝ) (c : ℂ) (x : ℝ) :
    HasDerivAt (concentration D ω c) (-waveNumber D ω * concentration D ω c x) x := by
  have hx : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  apply (((hx.const_mul (-waveNumber D ω)).cexp.const_mul c).congr_deriv)
  unfold concentration
  ring

theorem harmonic_diffusion {D ω : ℝ} (hD : 0 < D) (hω : 0 < ω) (c : ℂ) (x : ℝ) :
    I * ω * concentration D ω c x = D * deriv (deriv (concentration D ω c)) x := by
  have hd : deriv (concentration D ω c) = fun y => -waveNumber D ω * concentration D ω c y :=
    funext fun y => (concentration_hasDerivAt D ω c y).deriv
  rw [hd, ((concentration_hasDerivAt D ω c x).const_mul (-waveNumber D ω)).deriv]
  rw [show (D : ℂ) * (-waveNumber D ω * (-waveNumber D ω * concentration D ω c x)) =
    D * (waveNumber D ω ^ 2) * concentration D ω c x by ring, waveNumber_sq hD hω]
  field_simp [Complex.ofReal_ne_zero.mpr hD.ne']

theorem concentration_boundary (D ω : ℝ) (c : ℂ) :
    concentration D ω c 0 = c ∧ ∀ x, ‖concentration D ω c x‖ =
      ‖c‖ * Real.exp (-√(ω / (2 * D)) * x) := by
  exact ⟨by simp [concentration], fun x => by
    simp [concentration, Complex.norm_exp, waveNumber, mul_re]⟩

theorem concentration_decay {D ω : ℝ} (hD : 0 < D) (hω : 0 < ω) (c : ℂ) :
    Tendsto (concentration D ω c) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp_rw [(concentration_boundary D ω c).2]
  have hk : 0 < √(ω / (2 * D)) := by positivity
  have he := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hk))
  simpa using he.const_mul ‖c‖

/-- A homogeneous boundary perturbation vanishes. Its squared amplitude is convex
because the harmonic term is perpendicular to the concentration in the complex plane. -/
private theorem homogeneous_zero {f g : ℝ → ℂ} {q : ℝ}
    (hc : ContinuousOn f (Ici 0)) (h0 : f 0 = 0) (hlim : Tendsto f atTop (𝓝 0))
    (hd : ∀ x > 0, HasDerivAt f (g x) x)
    (hdd : ∀ x > 0, HasDerivAt g (I * q * f x) x) :
    ∀ x ≥ 0, f x = 0 := by
  have hperp (z : ℂ) : ⟪z, I * q * z⟫_ℝ = 0 := by
    rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply]
    simp
    ring
  have cv : ConvexOn ℝ (Ici 0) (fun x => ‖f x‖ ^ 2) := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (f' := fun x => 2 * ⟪f x, g x⟫_ℝ)
      (f'' := fun x => 2 * ‖g x‖ ^ 2) (convex_Ici _) (hc.norm.pow 2)
    · intro x hx
      rw [interior_Ici] at hx
      exact (hd x hx).norm_sq.hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have h := ((hd x hx).inner ℝ (hdd x hx)).const_mul 2
      simpa only [hperp, zero_add, real_inner_self_eq_norm_sq] using h.hasDerivWithinAt
    · intros
      positivity
  intro x hx
  have hl : Tendsto (fun y => ‖f y‖ ^ 2) atTop (𝓝 0) := by simpa using hlim.norm.pow 2
  have hle : ‖f x‖ ^ 2 ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hl
    -- Use endpoints 0 and y for all sufficiently large y.
    filter_upwards [eventually_ge_atTop x] with y hy
    simpa [h0, max_eq_right (sq_nonneg _)] using
      cv.le_max_of_mem_Icc (le_refl (0 : ℝ)) (hx.trans hy) ⟨hx, hy⟩
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (f x)])

/-- Surface amplitude and far-field decay determine the solution on the whole half-line.
Only continuity is required at the electrode. -/
theorem concentration_unique {D ω : ℝ} (hD : 0 < D) (hω : 0 < ω) (c : ℂ)
    {f g : ℝ → ℂ} (hc : ContinuousOn f (Ici 0)) (h0 : f 0 = c)
    (hlim : Tendsto f atTop (𝓝 0)) (hd : ∀ x > 0, HasDerivAt f (g x) x)
    (hdd : ∀ x > 0, HasDerivAt g (I * (ω / D : ℝ) * f x) x) :
    EqOn f (concentration D ω c) (Ici 0) := by
  let C := concentration D ω c
  let k := waveNumber D ω
  have dC (x : ℝ) : HasDerivAt C (-k * C x) x := concentration_hasDerivAt D ω c x
  have hk : k ^ 2 = I * (ω / D : ℝ) := by simp [k, waveNumber_sq hD hω, mul_div_assoc]
  have h := homogeneous_zero (f := fun x => f x - C x) (g := fun x => g x - -k * C x)
    (q := ω / D) (hc.sub (fun x _ => (dC x).continuousAt.continuousWithinAt))
    (by simp [C, h0, (concentration_boundary D ω c).1])
    (by simpa [C] using hlim.sub (concentration_decay hD hω c))
    (fun x hx => (hd x hx).sub (dC x)) (fun x hx => by
      apply ((hdd x hx).sub ((dC x).const_mul (-k))).congr_deriv
      rw [← hk]
      ring)
  exact fun x hx => sub_eq_zero.mp (h x hx)

/-- Outward Fick flux at the electrode, evaluated from the spatial derivative. -/
def surfaceFlux (D ω : ℝ) (c : ℂ) : ℂ := -(D : ℂ) * deriv (concentration D ω c) 0

theorem surfaceFlux_eq {D ω : ℝ} (hD : 0 < D) (hω : 0 < ω) (c : ℂ) :
    surfaceFlux D ω c = √(ω * D / 2) * (1 + I) * c := by
  have hs : D * √(ω / (2 * D)) = √(ω * D / 2) := by
    rw [← Real.sqrt_sq hD.le, ← Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq hD.le]
    congr 1
    field_simp
  rw [surfaceFlux, (concentration_hasDerivAt D ω c 0).deriv, (concentration_boundary D ω c).1,
    waveNumber, ← hs, ofReal_mul]
  ring

theorem surfaceFlux_eq_principal_sqrt {D ω : ℝ} (hD : 0 < D) (hω : 0 < ω) (c : ℂ) :
    surfaceFlux D ω c = Complex.sqrt (I * (ω * D : ℝ)) * c := by
  rw [surfaceFlux_eq hD hω, Complex.sqrt_eq_real_add_ite]
  generalize ht : ω * D = t at *
  have ht' : 0 ≤ t := ht ▸ mul_nonneg hω.le hD.le
  simp [mul_re, mul_im, ht', abs_of_nonneg ht', mul_add]

/-- A prescribed flux phasor determines exactly one surface concentration phasor. -/
theorem surfaceFlux_bijective {D ω : ℝ} (hD : 0 < D) (hω : 0 < ω) :
    Function.Bijective (surfaceFlux D ω) := by
  let k : ℂ := √(ω * D / 2) * (1 + I)
  have hI : (1 + I : ℂ) ≠ 0 := by intro h; simpa using congrArg Complex.re h
  have hk : k ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) hI
  have h (c : ℂ) : surfaceFlux D ω c = k * c := surfaceFlux_eq hD hω c
  constructor
  · intro a b hab
    exact mul_left_cancel₀ hk (by simpa only [h] using hab)
  · intro j
    exact ⟨j / k, by rw [h]; field_simp⟩

/-- Complex extension of the real Nernst differential. -/
def voltage (m : ModelAssumptions) (cO cR : ℂ) : ℂ :=
  RandlesSevcik.thermal m.toModelAssumptions * (cO / m.C - cR / m.Cred)

theorem nernst_linearization (m : ModelAssumptions) (E₀ u v : ℝ) :
    HasDerivAt (fun t : ℝ => NernstEquation.nernst E₀ m.R m.T m.n m.F
      ((m.Cred + t * v) / (m.C + t * u)))
      (RandlesSevcik.thermal m.toModelAssumptions * (u / m.C - v / m.Cred)) 0 := by
  have hC := m.C_pos
  have hR := m.Cred_pos
  let q (t : ℝ) := (m.Cred + t * v) / (m.C + t * u)
  have hd (a b : ℝ) : HasDerivAt (fun t : ℝ => a + t * b) b 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a)
  have hq : HasDerivAt q ((v * m.C - m.Cred * u) / m.C ^ 2) 0 := by
    simpa [q] using ((hd m.Cred v).fun_div (hd m.C u) (by simpa using hC.ne'))
  have hq0 : q 0 = m.Cred / m.C := by simp [q]
  have hn := NernstEquation.nernst_hasDerivAt_log (E0 := E₀) (R := m.R) (T := m.T)
    (n := m.n) (F := m.F) (div_pos hR hC)
  rw [← hq0] at hn
  exact (hn.comp 0 hq).congr_deriv (by
    rw [hq0]
    change -(m.R * m.T / (m.n * m.F)) / _ * _ = (m.R * m.T / (m.n * m.F)) * _
    generalize m.R * m.T / (m.n * m.F) = k
    field_simp
    ring)

def faradaicCurrent (m : ModelAssumptions) (j : ℂ) : ℂ := (m.n * m.F * m.A : ℝ) * j

def coefficient (m : ModelAssumptions) : ℝ :=
  m.R * m.T / (m.n ^ 2 * m.F ^ 2 * m.A * √2) *
    (1 / (m.C * √m.D) + 1 / (m.Cred * √m.Dred))

def impedance (m : ModelAssumptions) (ω : ℝ) : ℂ := (coefficient m / √ω : ℝ) * (1 - I)

private theorem coefficient_pos (m : ModelAssumptions) : 0 < coefficient m := by
  unfold coefficient
  have := m.R_pos
  have := m.T_pos
  have := m.n_pos
  have := m.F_pos
  have := m.A_pos
  have := m.C_pos
  have := m.Cred_pos
  have := m.D_pos
  have := m.Dred_pos
  positivity

/-- Invert Fick's flux law on the decaying branch. -/
private theorem concentration_from_flux {D ω : ℝ} (hD : 0 < D) (hω : 0 < ω) (c : ℂ) :
    c = surfaceFlux D ω c * (1 - I) / (√2 * √ω * √D : ℝ) := by
  have hs : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : (1 + I) * (1 - I) = 2 := by apply Complex.ext <;> norm_num [mul_re, mul_im]
  rw [surfaceFlux_eq hD hω, Real.sqrt_div (mul_pos hω hD).le, Real.sqrt_mul hω.le]
  push_cast
  have hn : (√2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hw : (√ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hd : (√D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have htwo : (√2 : ℂ) ^ 2 = 2 := by exact_mod_cast hs
  field_simp
  linear_combination c * htwo - c * hc

/-- Both surface perturbations may be arbitrary phasors subject to the two flux balances. -/
theorem warburg_impedance (m : ModelAssumptions) {ω : ℝ} (hω : 0 < ω)
    {cO cR j : ℂ} (hj : j ≠ 0) (hO : surfaceFlux m.D ω cO = j)
    (hR : surfaceFlux m.Dred ω cR = -j) :
    voltage m cO cR / faradaicCurrent m j = impedance m ω := by
  have ho := concentration_from_flux m.D_pos hω cO
  have hr := concentration_from_flux m.Dred_pos hω cR
  rw [hO] at ho
  rw [hR] at hr
  rw [voltage, ho, hr, faradaicCurrent, impedance, coefficient,
    RandlesSevcik.thermal, NernstEquation.nernstSlope]
  push_cast
  simp only [div_eq_mul_inv, mul_inv, neg_mul, sub_neg_eq_add]
  field_simp [hj]

theorem impedance_components (m : ModelAssumptions) (ω : ℝ) :
    (impedance m ω).re = coefficient m / √ω ∧
    (impedance m ω).im = -(coefficient m / √ω) := by
  simp [impedance, mul_re, mul_im]

theorem impedance_magnitudes (m : ModelAssumptions) {ω : ℝ} (hω : 0 < ω) :
    0 < (impedance m ω).re ∧ (impedance m ω).im < 0 ∧
    |(impedance m ω).re| = coefficient m / √ω ∧
    |(impedance m ω).im| = coefficient m / √ω ∧
    ‖impedance m ω‖ = √2 * coefficient m / √ω := by
  have hp := div_pos (coefficient_pos m) (Real.sqrt_pos.mpr hω)
  obtain ⟨hr, hi⟩ := impedance_components m ω
  have hn : ‖(1 - I : ℂ)‖ = √2 := by norm_num [Complex.norm_def, normSq_apply]
  rw [hr, hi, abs_neg, abs_of_pos hp, impedance, norm_mul, Complex.norm_of_nonneg hp.le, hn]
  exact ⟨hp, neg_lt_zero.mpr hp, rfl, rfl, by ring⟩

theorem impedance_arg (m : ModelAssumptions) {ω : ℝ} (hω : 0 < ω) :
    (impedance m ω).arg = -Real.pi / 4 := by
  rw [impedance, arg_real_mul _ (div_pos (coefficient_pos m) (Real.sqrt_pos.mpr hω))]
  have hn : ‖(1 - I : ℂ)‖ = √2 := by norm_num [Complex.norm_def, normSq_apply]
  have hs : 1 / √2 = √2 / 2 := by
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simp [Complex.arg, hn, neg_div, hs, ← Real.sin_pi_div_four,
    Real.arcsin_sin (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 4)
      (by linarith [Real.pi_pos])]

private theorem neg_im_eq_re (m : ModelAssumptions) :
    (fun ω => -(impedance m ω).im) = fun ω => (impedance m ω).re := by
  funext ω
  simp [(impedance_components m ω).1, (impedance_components m ω).2]

theorem components_strictAntiOn (m : ModelAssumptions) :
    StrictAntiOn (fun ω => (impedance m ω).re) (Ioi 0) ∧
    StrictAntiOn (fun ω => -(impedance m ω).im) (Ioi 0) := by
  rw [neg_im_eq_re, and_self]
  intro x hx y _ hxy
  dsimp only
  rw [(impedance_components m x).1, (impedance_components m y).1]
  exact div_lt_div_of_pos_left (coefficient_pos m) (Real.sqrt_pos.mpr hx)
    (Real.sqrt_lt_sqrt (le_of_lt hx) hxy)

theorem components_hasDerivAt (m : ModelAssumptions) {ω : ℝ} (hω : 0 < ω) :
    let slope := -coefficient m / (2 * ω * √ω)
    HasDerivAt (fun u => (impedance m u).re) slope ω ∧
    HasDerivAt (fun u => -(impedance m u).im) slope ω ∧ slope < 0 := by
  dsimp only
  rw [neg_im_eq_re]
  simp_rw [(impedance_components m _).1]
  have hd := (hasDerivAt_const ω (coefficient m)).fun_div
    (Real.hasDerivAt_sqrt hω.ne') (Real.sqrt_pos.mpr hω).ne'
  have hs : HasDerivAt (fun u => coefficient m / √u)
      (-coefficient m / (2 * ω * √ω)) ω := hd.congr_deriv (by
    rw [Real.sq_sqrt hω.le]
    field_simp
    ring)
  exact ⟨hs, hs, div_neg_of_neg_of_pos (neg_lt_zero.mpr (coefficient_pos m)) (by positivity)⟩

theorem components_frequency_limits (m : ModelAssumptions) :
    Tendsto (fun ω => (impedance m ω).re) atTop (𝓝 0) ∧
    Tendsto (fun ω => -(impedance m ω).im) atTop (𝓝 0) ∧
    Tendsto (fun ω => (impedance m ω).re) (𝓝[>] 0) atTop ∧
    Tendsto (fun ω => -(impedance m ω).im) (𝓝[>] 0) atTop := by
  rw [neg_im_eq_re]
  simp_rw [(impedance_components m _).1]
  have hi := (tendsto_const_nhds (x := coefficient m)).div_atTop Real.tendsto_sqrt_atTop
  have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((Real.continuous_sqrt.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0)))
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with u hu
      exact Real.sqrt_pos.mpr hu
  have hl := (tendsto_inv_nhdsGT_zero.comp hs).const_mul_atTop (coefficient_pos m)
  exact ⟨hi, hi, by simpa [div_eq_mul_inv] using hl, by simpa [div_eq_mul_inv] using hl⟩

/-- Every point of the positive unit-slope Nyquist ray occurs, at frequency (σ/x)². -/
theorem nyquist_ray (m : ModelAssumptions) (x y : ℝ) :
    (∃ ω > 0, (impedance m ω).re = x ∧ -(impedance m ω).im = y) ↔ 0 < x ∧ y = x := by
  constructor
  · rintro ⟨ω, hω, rfl, rfl⟩
    exact ⟨(impedance_magnitudes m hω).1, congrFun (neg_im_eq_re m) ω⟩
  · rintro ⟨hx, hy⟩
    subst y
    have h := div_pos (coefficient_pos m) hx
    refine ⟨(coefficient m / x) ^ 2, sq_pos_of_pos h, ?_, ?_⟩ <;>
      simp [(impedance_components m _).1, (impedance_components m _).2, Real.sqrt_sq h.le,
        (coefficient_pos m).ne']

theorem nyquist_slope (m : ModelAssumptions) {ω : ℝ} (hω : 0 < ω) :
    deriv (fun u => -(impedance m u).im) ω / deriv (fun u => (impedance m u).re) ω = 1 := by
  obtain ⟨hr, hi, hn⟩ := components_hasDerivAt m hω
  rw [hr.deriv, hi.deriv, div_self hn.ne]

/-- Exact translation of the diffusion line for the low-frequency series model. -/
theorem randles_series_nyquist (m : ModelAssumptions) (Rs Rct ω : ℝ) :
    let Z := (Rs + Rct : ℝ) + impedance m ω
    Z.im = -(Z.re - Rs - Rct) := by
  dsimp only
  simp [(impedance_components m ω).1, (impedance_components m ω).2]
  ring

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions := by
  obtain ⟨oxidized⟩ := RandlesSevcik.modelAssumptions_nonempty
  exact ⟨⟨oxidized, 2, 1, by norm_num, one_pos⟩⟩

end
end ChemPaperLib.Electrochemistry.WarburgImpedance
