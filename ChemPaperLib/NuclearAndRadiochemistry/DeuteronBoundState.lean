import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The deuteron in a finite spherical square well

We count reduced radial S-wave eigenfunctions up to overall amplitude. The positive binding
energy is measured down from the continuum. In dimensional variables the depth parameter is
`q = k₀ R`, with `k₀² = 2 μ V₀ / ℏ²`. The coordinate outside the well is distance from its edge.
The radius below is the rms neutron–proton separation for the finite well. The angular argument
uses the observed triplet, positive-parity deuteron channel and the one-body quadrupole operator.
-/

noncomputable section

namespace ChemPaperLib.NuclearAndRadiochemistry.DeuteronBoundState

open Real Set Filter MeasureTheory
open scoped Topology Interval

/-- First-order form of the radial ODE on one side of the step.
The one-sided derivatives include the endpoint values of the radial slope. -/
def RadialODE (s : Set ℝ) (c : ℝ) (u v : ℝ → ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt u (v t) s t ∧ HasDerivWithinAt v (c * u t) s t

/-- Regular at the origin, decaying at infinity, and matched in both value and slope.
The nonzero initial slope fixes nontriviality while allowing any normalization. -/
structure Mode (R k κ : ℝ) where
  inside : ℝ → ℝ
  insideSlope : ℝ → ℝ
  outside : ℝ → ℝ
  outsideSlope : ℝ → ℝ
  interiorODE : RadialODE (Icc 0 R) (-(k ^ 2)) inside insideSlope
  exteriorODE : RadialODE (Ici 0) (κ ^ 2) outside outsideSlope
  origin : inside 0 = 0
  nontrivial : insideSlope 0 ≠ 0
  decay : Tendsto outside atTop (𝓝 0)
  valueMatch : inside R = outside 0
  slopeMatch : insideSlope R = outsideSlope 0

private theorem invariant {s : Set ℝ} (hs : Convex ℝ s) {f : ℝ → ℝ}
    (h : ∀ t ∈ s, HasDerivWithinAt f 0 s t) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    f b = f a := by
  have H := hs.norm_image_sub_le_of_norm_hasDerivWithin_le h
    (C := 0) (fun _ _ => by simp) ha hb
  exact sub_eq_zero.mp (by simpa using H)

private theorem dscaled (a t : ℝ) : HasDerivAt (fun x : ℝ => a * x) a t := by
  simpa using (hasDerivAt_id t).const_mul a

private theorem exp_decay {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun t : ℝ => exp (-κ * t)) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ))

/-- The regular interior solution and its slope, derived by conserving two Wronskians. -/
theorem regular_interior {R k : ℝ} {u v : ℝ → ℝ} (h : RadialODE (Icc 0 R) (-(k^2)) u v)
    (hu : u 0 = 0) (hk : 0 < k) {r : ℝ} (hr : r ∈ Icc 0 R) :
    u r = v 0 / k * sin (k*r) ∧ v r = v 0 * cos (k*r) := by
  have h0 : (0 : ℝ) ∈ Icc 0 R := ⟨le_rfl, hr.1.trans hr.2⟩
  have A := invariant (convex_Icc 0 R) (f := fun t => v t * cos (k*t) + k*u t*sin (k*t))
    (fun t ht => by
      obtain ⟨du, dv⟩ := h t ht
      convert (dv.mul (dscaled k t).cos.hasDerivWithinAt).add
        ((du.const_mul k).mul (dscaled k t).sin.hasDerivWithinAt) using 1; ring) h0 hr
  have B := invariant (convex_Icc 0 R) (f := fun t => k*u t*cos (k*t) - v t*sin (k*t))
    (fun t ht => by
      obtain ⟨du, dv⟩ := h t ht
      convert ((du.const_mul k).mul (dscaled k t).cos.hasDerivWithinAt).sub
        (dv.mul (dscaled k t).sin.hasDerivWithinAt) using 1; ring) h0 hr
  simp [hu] at A B
  have T := sin_sq_add_cos_sq (k*r)
  constructor
  · field_simp
    linear_combination sin (k*r) * A + cos (k*r) * B - k*u r * T
  · linear_combination cos (k*r) * A - sin (k*r) * B - v r * T

/-- Decay eliminates the growing solution of the exterior ODE without assuming slope decay. -/
theorem decaying_exterior {κ : ℝ} {u v : ℝ → ℝ} (h : RadialODE (Ici 0) (κ^2) u v)
    (hκ : 0 < κ) (hu : Tendsto u atTop (𝓝 0)) :
    v 0 = -κ * u 0 ∧ ∀ t ≥ 0, u t = u 0 * exp (-κ*t) := by
  have both (a : ℝ) (ha : a^2 = κ^2) (t : ℝ) (ht : 0 ≤ t) :
      (v t + a*u t) * exp (-a*t) = v 0 + a*u 0 := by
    have H := invariant (convex_Ici (0 : ℝ)) (f := fun z => (v z + a*u z)*exp (-a*z))
      (fun z hz => by
        obtain ⟨du, dv⟩ := h z hz
        convert (dv.add (du.const_mul a)).mul (dscaled (-a) z).exp.hasDerivWithinAt using 1
        rw [← ha]; dsimp; ring) (show (0:ℝ) ∈ Ici 0 by simp) (show t ∈ Ici 0 from ht)
    simpa using H
  have relation (t : ℝ) (ht : 0 ≤ t) :
      2*κ*u t*exp (-κ*t) + (v 0 - κ*u 0)*exp (-κ*t)^2 = v 0 + κ*u 0 := by
    have A := both κ rfl t ht
    have B := both (-κ) (by ring) t ht
    simp only [neg_neg, neg_mul, ← sub_eq_add_neg] at B
    have H : exp (κ*t) * exp (-κ*t) = 1 := by rw [← exp_add]; simp
    linear_combination A - exp (-κ*t)^2 * B + (v t - κ*u t)*exp (-κ*t)*H
  have he := exp_decay hκ
  have lim := ((hu.const_mul (2*κ)).mul he).add ((he.pow 2).const_mul (v 0 - κ*u 0))
  have hz : v 0 + κ*u 0 = 0 := by
    have lim' : Tendsto (fun _ : ℝ => v 0 + κ*u 0) atTop (𝓝 0) := by
      simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at lim
      apply lim.congr'
      filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      exact relation t ht
    exact tendsto_nhds_unique tendsto_const_nhds lim'
  refine ⟨by linarith, fun t ht => ?_⟩
  have H := relation t ht
  rw [hz, show v 0 - κ*u 0 = -(2*κ*u 0) by linarith] at H
  have hmul : (2*κ*exp (-κ*t)) * (u t - u 0 * exp (-κ*t)) = 0 := by
    linear_combination H
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (by positivity))

/-- The determinant condition is necessary and sufficient for a nontrivial matched ODE mode. -/
theorem mode_iff_matching {R k κ : ℝ} (hR : 0 ≤ R) (hk : 0 < k) (hκ : 0 < κ) :
    Nonempty (Mode R k κ) ↔ k*cos (k*R) = -κ*sin (k*R) := by
  constructor
  · rintro ⟨m⟩
    obtain ⟨a,b⟩ := regular_interior m.interiorODE m.origin hk (show R ∈ Icc 0 R from ⟨hR, le_rfl⟩)
    have c := (decaying_exterior m.exteriorODE hκ m.decay).1
    rw [← m.slopeMatch, ← m.valueMatch, a, b] at c
    field_simp at c
    apply mul_left_cancel₀ m.nontrivial
    linear_combination c
  · intro hm
    refine ⟨⟨fun t => sin (k*t), fun t => k*cos (k*t),
      fun t => sin (k*R)*exp (-κ*t), fun t => (-κ*sin (k*R))*exp (-κ*t),
      ?_, ?_, by simp, by simpa using hk.ne', ?_, by simp, by simpa using hm⟩⟩
    · intro t _
      exact ⟨by convert (dscaled k t).sin.hasDerivWithinAt using 1; ring,
        by convert ((dscaled k t).cos.const_mul k).hasDerivWithinAt using 1; ring⟩
    · intro t _
      exact ⟨by convert ((dscaled (-κ) t).exp.const_mul (sin (k*R))).hasDerivWithinAt using 1; ring,
        by convert ((dscaled (-κ) t).exp.const_mul (-κ*sin (k*R))).hasDerivWithinAt using 1; ring⟩
    · simpa using (exp_decay hκ).const_mul (sin (k*R))

/-- The matching determinant excludes nodes at the interface, so the logarithmic derivative exists. -/
theorem cotangent_matching {R k κ : ℝ} (hR : 0 ≤ R) (hk : 0 < k) (hκ : 0 < κ)
    (m : Mode R k κ) : sin (k*R) ≠ 0 ∧ k * cot (k*R) = -κ := by
  have H := (mode_iff_matching hR hk hκ).mp ⟨m⟩
  have hn : sin (k*R) ≠ 0 := by
    intro hs
    have hc : cos (k*R) = 0 := (mul_eq_zero.mp (by simpa [hs] using H)).resolve_left hk.ne'
    simpa [hs,hc] using sin_sq_add_cos_sq (k*R)
  refine ⟨hn, ?_⟩
  rw [cot_eq_cos_div_sin, ← mul_div_assoc, div_eq_iff hn]
  exact H

/-- In units of the well radius, `x = kR`, `y = κR`, and `q = k₀R`. -/
def BoundLevel (q x : ℝ) : Prop :=
  0 < x ∧ ∃ y > 0, x^2 + y^2 = q^2 ∧ Nonempty (Mode 1 x y)

private theorem level_iff (q x : ℝ) : BoundLevel q x ↔
    0 < x ∧ ∃ y > 0, x^2 + y^2 = q^2 ∧ x*cos x = -y*sin x := by
  unfold BoundLevel
  constructor <;> rintro ⟨hx,y,hy,h,m⟩ <;> refine ⟨hx,y,hy,h,?_⟩
  · simpa using (mode_iff_matching zero_le_one hx hy).mp m
  · apply (mode_iff_matching zero_le_one hx hy).mpr
    simpa using m

private theorem above_half {q x : ℝ} (h : BoundLevel q x) : π/2 < x := by
  obtain ⟨hx,y,hy,_,hm⟩ := (level_iff q x).mp h
  by_contra! hsmall
  have hc := cos_nonneg_of_mem_Icc (show x ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [pi_pos], hsmall⟩)
  have hs := sin_pos_of_pos_of_lt_pi hx (by linarith [pi_pos])
  linarith [mul_nonneg hx.le hc, mul_pos hy hs]

private theorem below_depth {q x : ℝ} (hq : 0 ≤ q) (h : BoundLevel q x) : x < q := by
  obtain ⟨hx,y,hy,he,_⟩ := h
  nlinarith [sq_pos_of_pos hy]

private theorem first_branch {q x : ℝ} (hq : 0 ≤ q) (hmax : q ≤ 3*π/2)
    (h : BoundLevel q x) : x ∈ Ioo (π/2) π ∧ x = q*sin x := by
  obtain ⟨hx,y,hy,he,hm⟩ := (level_iff q x).mp h
  have hhalf := above_half h
  have hc := cos_neg_of_pi_div_two_lt_of_lt hhalf (by linarith [below_depth hq h])
  have hs : 0 < sin x := by
    by_contra! hn
    linarith [mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hy.le) hn, mul_neg_of_pos_of_neg hx hc]
  have hp : x < π := by
    by_contra! hn
    have hh := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hn)
      (show x - π ≤ π by linarith [below_depth hq h, pi_pos])
    rw [sin_sub_pi] at hh
    linarith
  refine ⟨⟨hhalf,hp⟩, ?_⟩
  have sqeq : x^2 = (q*sin x)^2 := by
    linear_combination (x*cos x - y*sin x)*hm - x^2*(sin_sq_add_cos_sq x) + sin x^2*he
  nlinarith [mul_nonneg hq hs.le, sq_nonneg (x-q*sin x)]

private theorem unique_root {q a b : ℝ} (hq : 0 ≤ q)
    (ha : a ∈ Ioo (π/2) π) (hb : b ∈ Ioo (π/2) π)
    (ea : a = q*sin a) (eb : b = q*sin b) : a = b := by
  have dec (x y : ℝ) (hx : x ∈ Ioo (π/2) π) (hy : y ∈ Ioo (π/2) π) (hle : x ≤ y) :
      sin y ≤ sin x := by
    rw [← sin_pi_sub y, ← sin_pi_sub x]
    apply sin_le_sin_of_le_of_le_pi_div_two <;> linarith [hx.1,hy.2,pi_pos]
  rcases le_total a b with hab | hba
  · linarith [mul_le_mul_of_nonneg_left (dec a b ha hb hab) hq]
  · linarith [mul_le_mul_of_nonneg_left (dec b a hb ha hba) hq]

/-- The half-period shift gives the first or second radial branch. Both endpoints of the
root interval are strict because the exterior decay rate must be positive. -/
private theorem branch_exists {q d : ℝ} (hd : d = 0 ∨ d = π) (hlo : π/2+d < q) :
    ∃ x ∈ Ioo (π/2+d) (π+d), BoundLevel q x := by
  have hd0 : 0 ≤ d := hd.elim (fun h => h ▸ le_rfl) (fun h => h ▸ pi_pos.le)
  have hq : 0 < q := by linarith [pi_pos]
  let f := fun z : ℝ => z+d-q*sin z
  have e := intermediate_value_Icc (show π/2 ≤ π by linarith [pi_pos])
    (f := f) (by dsimp [f]; fun_prop)
  obtain ⟨z,hz,hroot⟩ := e (show (0:ℝ) ∈ Icc (f (π/2)) (f π) by
    simp only [f,sin_pi_div_two,mul_one,sin_pi,mul_zero,sub_zero,mem_Icc]
    exact ⟨by linarith,by linarith [pi_pos]⟩)
  change z+d-q*sin z = 0 at hroot
  have hz' : z ∈ Ioo (π/2) π := by
    refine ⟨lt_of_le_of_ne hz.1 ?_, lt_of_le_of_ne hz.2 ?_⟩ <;> intro he
    · rw [← he, sin_pi_div_two, mul_one] at hroot; linarith
    · rw [he, sin_pi, mul_zero, sub_zero] at hroot; linarith [pi_pos]
  have hc := cos_neg_of_pi_div_two_lt_of_lt hz'.1 (by linarith [hz'.2, pi_pos])
  refine ⟨z+d, ⟨by linarith [hz'.1],by linarith [hz'.2]⟩, (level_iff q (z+d)).mpr
    ⟨by linarith [hz'.1,pi_pos], -q*cos z,mul_pos_of_neg_of_neg (neg_lt_zero.mpr hq) hc, ?_, ?_⟩⟩
  · linear_combination (z+d+q*sin z)*hroot + q^2*sin_sq_add_cos_sq z
  · rcases hd with rfl | rfl
    · simp only [add_zero] at hroot ⊢
      linear_combination cos z*hroot
    · rw [cos_add_pi,sin_add_pi]
      linear_combination -cos z*hroot

/-- Sharp binding threshold, including the zero-energy endpoint. -/
theorem no_bound_state {q : ℝ} (hq : 0 ≤ q) : (¬ ∃ x, BoundLevel q x) ↔ q ≤ π/2 := by
  constructor
  · intro h
    by_contra! hq'
    obtain ⟨x,_,hx⟩ := branch_exists (d := 0) (Or.inl rfl) (by simpa using hq')
    exact h ⟨x,hx⟩
  · rintro hmax ⟨x,h⟩
    linarith [above_half h, below_depth hq h]

/-- Sharp one-level window. Above its upper endpoint two disjoint branches already bind. -/
theorem unique_bound_state {q : ℝ} (hq : 0 ≤ q) :
    (∃! x, BoundLevel q x) ↔ π/2 < q ∧ q ≤ 3*π/2 := by
  constructor
  · intro H
    have hlow := (above_half H.choose_spec.1).trans (below_depth hq H.choose_spec.1)
    refine ⟨hlow, ?_⟩
    by_contra! hhi
    obtain ⟨a,ha,ea⟩ := branch_exists (d := 0) (Or.inl rfl) (by simpa using hlow)
    obtain ⟨b,hb,eb⟩ := branch_exists (d := π) (Or.inr rfl) (q := q) (by linarith)
    linarith [H.unique ea eb,ha.2,hb.1,pi_pos]
  · rintro ⟨hlo,hhi⟩
    obtain ⟨x,_,hx⟩ := branch_exists (d := 0) (Or.inl rfl) (by simpa using hlo)
    obtain ⟨hx',ex⟩ := first_branch hq hhi hx
    refine ⟨x,hx,fun z hz => ?_⟩
    obtain ⟨hz',ez⟩ := first_branch hq hhi hz
    exact unique_root hq hz' hx' ez ex

/-- Every level in the single-level window is on the nodeless branch. -/
theorem no_excited_radial_level {q x : ℝ} (hlo : π/2 < q) (hhi : q ≤ 3*π/2)
    (hx : BoundLevel q x) : (∀ z, BoundLevel q z → z = x) ∧
    ∀ r ∈ Ioc (0:ℝ) 1, 0 < sin (x*r) := by
  have H := (unique_bound_state (by linarith [pi_pos])).mpr ⟨hlo,hhi⟩
  refine ⟨fun z hz => H.unique hz hx, fun r hr => ?_⟩
  apply sin_pos_of_pos_of_lt_pi (mul_pos hx.1 hr.1)
  exact (mul_le_of_le_one_right hx.1.le hr.2).trans_lt
    (first_branch (by linarith [pi_pos]) hhi hx).1.2

/-- A dimensional level before dividing the radius out of the ODE. -/
def PhysicalLevel (R k₀ k κ : ℝ) : Prop :=
  0 < k ∧ 0 < κ ∧ k^2 + κ^2 = k₀^2 ∧ Nonempty (Mode R k κ)

/-- Scaling the length unit is bijective on positive radial wave numbers. -/
theorem physical_level_iff {R k₀ k : ℝ} (hR : 0 < R) :
    (∃ κ, PhysicalLevel R k₀ k κ) ↔ BoundLevel (k₀*R) (k*R) := by
  rw [level_iff]
  constructor
  · rintro ⟨κ,hk,hκ,he,hm⟩
    refine ⟨mul_pos hk hR,κ*R,mul_pos hκ hR,?_,?_⟩
    · linear_combination R^2*he
    · linear_combination R*(mode_iff_matching hR.le hk hκ |>.mp hm)
  · rintro ⟨hx,y,hy,he,hm⟩
    have hk : 0 < k := pos_of_mul_pos_left hx hR.le
    have hκ := div_pos hy hR
    refine ⟨y/R,hk,hκ,?_,(mode_iff_matching hR.le hk hκ).mpr ?_⟩
    · field_simp
      linear_combination he
    · field_simp
      linear_combination hm

/-- Binding energy measured from the continuum, for reduced mass μ and Planck constant ℏ. -/
def bindingEnergy (μ ℏ κ : ℝ) := (ℏ*κ)^2 / (2*μ)

/-- The decay length is fixed by the binding energy in physical units. -/
theorem binding_energy_range {μ ℏ κ : ℝ} (hμ : 0 < μ) (hh : 0 < ℏ) (hκ : 0 < κ) :
    0 < bindingEnergy μ ℏ κ ∧ sqrt (2*μ*bindingEnergy μ ℏ κ) / ℏ = κ := by
  unfold bindingEnergy
  constructor
  · positivity
  · rw [show 2*μ*((ℏ*κ)^2/(2*μ)) = (ℏ*κ)^2 by field_simp, sqrt_sq (mul_pos hh hκ).le]
    field_simp

/-- Every exterior moment in the distance from the edge, per squared boundary amplitude. -/
theorem tail_moments {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    (∫ t : ℝ in Ioi 0, t^n * exp (-(2*κ*t))) = n.factorial / (2*κ)^(n+1) := by
  have H := integral_rpow_mul_exp_neg_mul_Ioi (a := (n:ℝ)+1) (r := 2*κ)
    (by positivity) (by positivity)
  rw [add_sub_cancel_right, Gamma_nat_eq_factorial] at H
  simp only [Real.rpow_natCast, ← Nat.cast_add_one, Real.rpow_natCast, one_div, inv_pow] at H
  simpa [div_eq_mul_inv, mul_comm] using H

/-- Interior norm integral for a regular sine of unit amplitude and positive k. -/
def interiorNorm (k r : ℝ) := r/2 - sin (2*k*r)/(4*k)
/-- Interior second radial moment for the same sine. -/
def interiorSecondMoment (k r : ℝ) :=
  r^3/6 - r^2*sin (2*k*r)/(4*k) - r*cos (2*k*r)/(4*k^2) + sin (2*k*r)/(8*k^3)

private theorem inner_integrals {k : ℝ} (hk : 0 < k) (R : ℝ) :
    (∫ r in (0:ℝ)..R, sin (k*r)^2) = interiorNorm k R ∧
    (∫ r in (0:ℝ)..R, r^2 * sin (k*r)^2) = interiorSecondMoment k R := by
  have hd₀ (r : ℝ) : HasDerivAt (interiorNorm k) (sin (k*r)^2) r := by
    convert ((hasDerivAt_id r).div_const 2).sub (((dscaled (2*k) r).sin).div_const (4*k)) using 1
    · rfl
    rw [sin_sq_eq_half_sub, ← mul_assoc]; field_simp; ring
  have hd₂ (r : ℝ) : HasDerivAt (interiorSecondMoment k) (r^2*sin (k*r)^2) r := by
    have hs := (dscaled (2*k) r).sin
    have hc := (dscaled (2*k) r).cos
    have d := hasDerivAt_id r
    have hd := ((((d.pow 3).div_const 6).sub (((d.pow 2).mul hs).div_const (4*k))).sub
      ((d.mul hc).div_const (4*k^2))).add (hs.div_const (8*k^3))
    convert hd using 1
    · rfl
    dsimp; rw [sin_sq_eq_half_sub, ← mul_assoc 2 k r]; field_simp; ring
  constructor
  · simpa [interiorNorm] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := 0) (b := R) (fun r _ => hd₀ r) (Continuous.intervalIntegrable (by fun_prop) ..)
  · simpa [interiorSecondMoment] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := 0) (b := R) (fun r _ => hd₂ r) (Continuous.intervalIntegrable (by fun_prop) ..)

/-- Coefficients of the zeroth and second radial moments of the finite well.
The exterior factors multiply the squared boundary value of the regular interior solution. -/
def normFactor (R k κ : ℝ) := interiorNorm k R + sin (k*R)^2 / (2*κ)
def secondFactor (R k κ : ℝ) := interiorSecondMoment k R +
  sin (k*R)^2 * (R^2/(2*κ) + 2*R/(2*κ)^2 + 2/(2*κ)^3)

/-- Integrals with the reduced radial measure |u|² dr, including both sides of the step. -/
def radialMoment (R : ℝ) (u w : ℝ → ℝ) (n : ℕ) :=
  (∫ r in (0:ℝ)..R, r^n * (u r)^2) + ∫ t : ℝ in Ioi 0, (R+t)^n * (w t)^2

def rmsRadius (R : ℝ) (u w : ℝ → ℝ) := sqrt (radialMoment R u w 2 / radialMoment R u w 0)

private theorem moment_split {R k κ : ℝ} (hR : 0 ≤ R) (hk : 0 < k) (hκ : 0 < κ)
    (m : Mode R k κ) (n : ℕ) :
    radialMoment R m.inside m.outside n = (m.insideSlope 0 / k)^2 *
      ((∫ r in (0:ℝ)..R, r^n * sin (k*r)^2) + sin (k*R)^2 *
        ∫ t : ℝ in Ioi 0, (R+t)^n * exp (-(2*κ*t))) := by
  let A := m.insideSlope 0 / k
  have hi (r : ℝ) (hr : r ∈ Icc 0 R) := (regular_interior m.interiorODE m.origin hk hr).1
  have he (t : ℝ) (ht : 0 ≤ t) := (decaying_exterior m.exteriorODE hκ m.decay).2 t ht
  have hval := hi R ⟨hR,le_rfl⟩
  have hs (t : ℝ) : exp (-κ*t)^2 = exp (-(2*κ*t)) := by
    rw [sq, ← exp_add]; congr 1; ring
  unfold radialMoment
  rw [intervalIntegral.integral_congr (g := fun r => A^2 * (r^n * sin (k*r)^2)) (by
    intro r hr
    rw [uIcc_of_le hR] at hr
    dsimp only [A]; rw [hi r hr]; ring)]
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t => (A^2 * sin (k*R)^2) *
      ((R+t)^n * exp (-(2*κ*t)))) (by
    intro t ht; dsimp only [A]; rw [he t (le_of_lt ht), ← m.valueMatch, hval, mul_pow, hs]; ring)]
  rw [intervalIntegral.integral_const_mul, integral_const_mul]
  dsimp [A]; ring

private theorem shifted_tail {κ : ℝ} (hκ : 0 < κ) (R : ℝ) :
    (∫ t : ℝ in Ioi 0, (R+t)^2 * exp (-(2*κ*t))) =
      R^2/(2*κ) + 2*R/(2*κ)^2 + 2/(2*κ)^3 := by
  let f (n : ℕ) (t : ℝ) := t^n * exp (-(2*κ*t))
  have hi (n : ℕ) : IntegrableOn (f n) (Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    dsimp [f]; rw [tail_moments hκ]; positivity
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t => R^2*f 0 t + (2*R)*f 1 t + f 2 t)
    (by intro t _; dsimp [f]; ring)]
  have ha := (hi 0).const_mul (R^2)
  have hb := (hi 1).const_mul (2*R)
  have hab : IntegrableOn (fun t => R^2*f 0 t + 2*R*f 1 t) (Ioi 0) := ha.add hb
  rw [integral_add hab (hi 2), integral_add ha hb, integral_const_mul, integral_const_mul]
  dsimp only [f]; rw [tail_moments hκ,tail_moments hκ,tail_moments hκ]; norm_num; ring

/-- Exact whole-well rms separation expressed through B, R, and the interior wave number.
The normalization cancels, and the positive norm factor rules out a zero denominator. -/
theorem rms_radius_binding_energy {R k κ μ ℏ : ℝ} (hR : 0 < R) (hk : 0 < k)
    (hκ : 0 < κ) (hμ : 0 < μ) (hh : 0 < ℏ) (m : Mode R k κ) :
    let γ := sqrt (2*μ*bindingEnergy μ ℏ κ) / ℏ
    0 < normFactor R k γ ∧ rmsRadius R m.inside m.outside =
      sqrt (secondFactor R k γ / normFactor R k γ) := by
  dsimp only
  rw [(binding_energy_range hμ hh hκ).2]
  obtain ⟨a,b⟩ := inner_integrals hk R
  have e0 := tail_moments hκ 0
  simp at e0
  have m0 := moment_split hR.le hk hκ m 0
  simp only [pow_zero,one_mul,a,e0] at m0
  have m2 := moment_split hR.le hk hκ m 2
  rw [b,shifted_tail hκ] at m2
  constructor
  · have hn := (cotangent_matching hR.le hk hκ m).1
    have h₁ : 0 ≤ interiorNorm k R := a ▸ intervalIntegral.integral_nonneg_of_forall hR.le
      (fun r => sq_nonneg (sin (k*r)))
    exact add_pos_of_nonneg_of_pos h₁ (div_pos (sq_pos_of_ne_zero hn) (by positivity))
  · unfold rmsRadius normFactor secondFactor
    rw [m0,m2]; congr 1
    have hA : (m.insideSlope 0 / k)^2 ≠ 0 := pow_ne_zero _ (div_ne_zero m.nontrivial hk.ne')
    rw [mul_div_mul_left _ _ hA]
    congr 1
    ring

/-- Triangle inequalities for the coupling of orbital and spin angular momentum. -/
def Couples (l s J : ℕ) : Prop := l ≤ s+J ∧ s ≤ l+J ∧ J ≤ l+s

/-- In the triplet channel with an S component, angular momentum addition gives J=1,
and fermion antisymmetry gives T=0. The common parity of the partial waves is positive,
so only S and D can contribute. The triplet channel is physical input to the central model. -/
theorem deuteron_quantum_numbers {J T : ℕ} (hJ : Couples 0 1 J) (hT : T ≤ 1)
    (hPauli : Odd (0+1+T)) : J = 1 ∧ T = 0 ∧
    ∀ l : ℕ, Couples l 1 J → (-1:ℤ)^l = (-1:ℤ)^(0:ℕ) → l = 0 ∨ l = 2 := by
  obtain ⟨_,hs,hj⟩ := hJ
  obtain ⟨n,hn⟩ := hPauli
  refine ⟨by omega, by omega, fun l hl hp => ?_⟩
  obtain ⟨hl,_,_⟩ := hl
  have hne : l ≠ 1 := by rintro rfl; norm_num at hp
  omega

/-- Axial one-body quadrupole, up to the fixed charge and angular normalization.
Here z is the directional cosine; ρ is the spin-summed, azimuth-averaged reduced density. -/
def quadrupole (ρ : ℝ → ℝ → ℝ) : ℝ :=
  ∫ r : ℝ in Ioi 0, r^2 * ∫ z in (-1:ℝ)..1, (3*z^2-1)*ρ r z

/-- A spherically symmetric density has zero quadrupole for every radial profile. -/
theorem pure_s_quadrupole_zero {ρ : ℝ → ℝ → ℝ} {p : ℝ → ℝ}
    (h : ∀ r > 0, ∀ z ∈ Icc (-1:ℝ) 1, ρ r z = p r) : quadrupole ρ = 0 := by
  have kernel : (∫ z in (-1:ℝ)..1, 3*z^2-1) = 0 := by
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) ..)
      (Continuous.intervalIntegrable (by fun_prop) ..), intervalIntegral.integral_const_mul,
      integral_pow, intervalIntegral.integral_const]
    norm_num
  unfold quadrupole
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0:ℝ)) (by
    intro r hr; dsimp only
    rw [intervalIntegral.integral_congr (g := fun z => (3*z^2-1)*p r) (by
      intro z hz; dsimp only
      rw [uIcc_of_le (by norm_num)] at hz
      rw [h r hr z hz]), intervalIntegral.integral_mul_const, kernel]; ring)]
  simp

/-- In a partial-wave expansion of the positive-parity triplet, the selection rules and
spherical symmetry of each S amplitude force a nonzero D amplitude whenever Q is nonzero.
The spin components remain complex, so interference and relative phases are retained. -/
theorem nonzero_quadrupole_requires_d {J T : ℕ} (hJ : Couples 0 1 J) (hT : T ≤ 1)
    (hPauli : Odd (0+1+T)) (waves : Finset ℕ)
    (allowed : ∀ l ∈ waves, Couples l 1 J ∧ (-1:ℤ)^l = 1)
    (a : ℕ → ℝ → ℝ → Fin 3 → ℂ)
    (spherical : ∀ r > 0, ∀ z ∈ Icc (-1:ℝ) 1, ∀ i, a 0 r z i = a 0 r 0 i)
    (hQ : quadrupole (fun r z => ∑ i, Complex.normSq (∑ l ∈ waves, a l r z i)) ≠ 0) :
    2 ∈ waves ∧ ∃ r > 0, ∃ z ∈ Icc (-1:ℝ) 1, ∃ i, a 2 r z i ≠ 0 := by
  by_contra hD
  apply hQ
  apply pure_s_quadrupole_zero (p := fun r => ∑ i, Complex.normSq (∑ l ∈ waves, a l r 0 i))
  intro r hr z hz
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  obtain ⟨hc,hp⟩ := allowed l hl
  rcases (deuteron_quantum_numbers hJ hT hPauli).2.2 l hc (by simpa using hp) with rfl | rfl
  · exact spherical r hr z hz i
  · have zeroD (w : ℝ) (hw : w ∈ Icc (-1:ℝ) 1) : a 2 r w i = 0 := by
      by_contra hn
      exact hD ⟨hl,r,hr,w,hw,i,hn⟩
    rw [zeroD z hz,zeroD 0 (by constructor <;> norm_num)]

/-- Dimensional assumptions for a well in the one-S-level window. -/
structure ModelAssumptions (R k₀ μ ℏ : ℝ) : Prop where
  radius_pos : 0 < R
  mass_pos : 0 < μ
  hbar_pos : 0 < ℏ
  above_first : π/2 < k₀*R
  through_second : k₀*R ≤ 3*π/2

/-- The catalog binding energy (in MeV) is attained by a finite well with a matched
nontrivial mode. Choose k₀R=π and scale its radius to fix the binding energy. -/
theorem model_exists {μ ℏ : ℝ} (hμ : 0 < μ) (hh : 0 < ℏ) :
    ∃ R k₀ k κ, ModelAssumptions R k₀ μ ℏ ∧ PhysicalLevel R k₀ k κ ∧
      bindingEnergy μ ℏ κ = 2.224 := by
  obtain ⟨x,hx,_⟩ := (unique_bound_state pi_pos.le).mpr ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  obtain ⟨hkx,y,hy,he,hm⟩ := (level_iff π x).mp hx
  let κ := sqrt (2*μ*2.224) / ℏ
  have hκ : 0 < κ := by unfold κ; positivity
  let R := y/κ
  have hR : 0 < R := div_pos hy hκ
  have hr : κ*R = y := mul_div_cancel₀ _ hκ.ne'
  have hxR : (x/R)*R = x := div_mul_cancel₀ _ hR.ne'
  have hpR : (π/R)*R = π := div_mul_cancel₀ _ hR.ne'
  have hk := div_pos hkx hR
  refine ⟨R,π/R,x/R,κ,⟨hR,hμ,hh,by rw [hpR]; linarith [pi_pos],by rw [hpR]; linarith [pi_pos]⟩,
    ⟨hk,hκ,?_,(mode_iff_matching hR.le hk hκ).mpr ?_⟩, ?_⟩
  · apply mul_right_cancel₀ (pow_ne_zero 2 hR.ne')
    rw [add_mul, ← mul_pow, ← mul_pow, ← mul_pow,hxR,hr,hpR,he]
  · rw [hxR]
    apply mul_right_cancel₀ hR.ne'
    linear_combination cos x * hxR - sin x * (congrArg Neg.neg hr) + hm
  · unfold bindingEnergy κ
    rw [mul_div_cancel₀ _ hh.ne', Real.sq_sqrt (by positivity)]
    field_simp

/-- Positive binding energy of a dimensional matched radial mode. -/
def BoundEnergy (R k₀ μ ℏ B : ℝ) : Prop :=
  0 < B ∧ ∃ k κ, PhysicalLevel R k₀ k κ ∧ B = bindingEnergy μ ℏ κ

/-- Every admissible finite well has precisely one S-wave binding energy in physical units. -/
theorem modelAssumptions_bridge {R k₀ μ ℏ : ℝ} (h : ModelAssumptions R k₀ μ ℏ) :
    ∃! B, BoundEnergy R k₀ μ ℏ B := by
  obtain ⟨x,hx,hunique⟩ := (unique_bound_state (by linarith [h.above_first,pi_pos])).mpr
    ⟨h.above_first,h.through_second⟩
  have heq := div_mul_cancel₀ x h.radius_pos.ne'
  obtain ⟨κ,hm⟩ := (physical_level_iff (k := x/R) h.radius_pos).mpr (heq.symm ▸ hx)
  refine ⟨bindingEnergy μ ℏ κ, ⟨(binding_energy_range h.mass_pos h.hbar_pos hm.2.1).1,
    x/R,κ,hm,rfl⟩, ?_⟩
  rintro B ⟨_,k',κ',hm',rfl⟩
  have he := hunique (k'*R) ((physical_level_iff h.radius_pos).mp ⟨κ',hm'⟩)
  have hk : k' = x/R := mul_right_cancel₀ h.radius_pos.ne' (he.trans heq.symm)
  obtain ⟨_,hp,hd,_⟩ := hm'
  rw [hk] at hd
  have heκ : κ' = κ := by nlinarith [hm.2.2.1, hm.2.1]
  rw [heκ]

end ChemPaperLib.NuclearAndRadiochemistry.DeuteronBoundState

end

namespace ChemPaperLib.NuclearAndRadiochemistry.DeuteronBoundState

theorem modelAssumptions_nonempty :
    ∃ R k₀, Nonempty (ModelAssumptions R k₀ 1 1) := by
  obtain ⟨R, k₀, _, _, h, _⟩ := model_exists (μ := 1) (ℏ := 1) one_pos one_pos
  exact ⟨R, k₀, ⟨h⟩⟩

end ChemPaperLib.NuclearAndRadiochemistry.DeuteronBoundState
