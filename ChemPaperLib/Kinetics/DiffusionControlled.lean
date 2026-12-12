import Mathlib.Probability.Moments.Variance
import ChemPaperLib.Kinetics.CollisionTheory

/-!
# Steady diffusion to a reactive sphere

The exterior radius is the separation of the particle centers. The coordinate
diffusivities are isotropic and the particles move independently outside
contact. Hydrodynamics enters only through Stokes drag. The inward flux is
positive for a concentration increasing away from the surface.

Reference: M. von Smoluchowski, Versuch einer mathematischen Theorie der
Koagulationskinetik kolloider Loesungen, Z. Phys. Chem. 92 (1917), 129-168.
The finite surface reactivity uses the Collins-Kimball radiation condition.
-/

namespace ChemPaperLib.Kinetics.DiffusionControlled

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology

noncomputable section

/-- The exterior Smoluchowski equation with a prescribed value at infinity.
The derivative at contact is taken from the exterior. -/
structure SteadyExterior (R bulk : ℝ) (c slope : ℝ → ℝ) : Prop where
  gradient : ∀ r ∈ Ici R, HasDerivWithinAt c (slope r) (Ici R) r
  conservation : ∀ r ∈ Ici R,
    HasDerivWithinAt (fun x => x ^ 2 * slope x) 0 (Ici R) r
  farField : Tendsto c atTop (𝓝 bulk)

/-- Fick's inward current density integrated over a sphere. -/
def inwardFlux (r D : ℝ) (slope : ℝ → ℝ) : ℝ :=
  4 * Real.pi * r ^ 2 * D * slope r

/-- Uptake per unit far-field concentration. -/
def uptakeRate (R D bulk : ℝ) (slope : ℝ → ℝ) : ℝ :=
  inwardFlux R D slope / bulk

private lemma constant_on_exterior {R : ℝ} {f : ℝ → ℝ}
    (h : ∀ r ∈ Ici R, HasDerivWithinAt f 0 (Ici R) r) {r : ℝ} (hr : R ≤ r) :
    f r = f R := by
  have bound := (convex_Ici R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0 : ℝ)) (C := 0) h (by simp) (Set.mem_Ici.mpr (le_refl R)) hr
  simpa [sub_eq_zero] using bound

variable {R bulk D κ r : ℝ} {c g : ℝ → ℝ}

theorem radialCurrent_constant (s : SteadyExterior R bulk c g) (hr : R ≤ r) :
    r ^ 2 * g r = R ^ 2 * g R :=
  constant_on_exterior s.conservation hr

/-- Integrate the conserved current and fix the additive constant at infinity. -/
theorem exterior_concentration (s : SteadyExterior R bulk c g) (hR : 0 < R) (hr : R ≤ r) :
    c r = bulk - R ^ 2 * g R / r := by
  let A := R ^ 2 * g R
  have fixed (x : ℝ) (hx : R ≤ x) : c x + A / x = c R + A / R := by
    apply constant_on_exterior (f := fun y => c y + A / y) _ hx
    intro y hy
    have yn := (hR.trans_le hy).ne'
    have d := (hasDerivAt_const y A).fun_div (hasDerivAt_id y) yn
    apply ((s.gradient y hy).add d.hasDerivWithinAt).congr_deriv
    have current := radialCurrent_constant s hy
    dsimp [A]
    field_simp [yn]
    nlinarith only [current]
  have lim : Tendsto (fun x => c x + A / x) atTop (𝓝 bulk) := by
    simpa using s.farField.add (tendsto_id.const_div_atTop A)
  have far : bulk = c R + A / R :=
    tendsto_nhds_unique_of_eventuallyEq lim tendsto_const_nhds
      ((eventually_ge_atTop R).mono fixed)
  linarith [fixed r hr]

/-- Every value of the integration constant gives an actual exterior solution. -/
theorem exterior_solution_exists (hR : 0 < R) (A : ℝ) :
    SteadyExterior R bulk (fun x => bulk - A / x) (fun x => A / x ^ 2) := by
  constructor
  · intro x hx
    have xn := (hR.trans_le hx).ne'
    have d := (hasDerivAt_const x bulk).sub ((hasDerivAt_const x A).fun_div (hasDerivAt_id x) xn)
    apply d.hasDerivWithinAt.congr_deriv
    simp [neg_div]
  · intro x hx
    apply (hasDerivWithinAt_const x (Ici R) A).congr_of_mem _ hx
    intro y hy
    field_simp [(hR.trans_le hy).ne']
  · simpa using (tendsto_id.const_div_atTop A).const_sub bulk

private lemma surface_balance (s : SteadyExterior R bulk c g) (hR : 0 < R) :
    c R + R * g R = bulk := by
  have h := exterior_concentration s hR le_rfl
  field_simp [hR.ne'] at h
  linarith only [h]

theorem absorbing_concentration (s : SteadyExterior R bulk c g) (hR : 0 < R)
    (absorb : c R = 0) (hr : R ≤ r) : c r = bulk * (1 - R / r) := by
  have h := surface_balance s hR
  rw [absorb, zero_add] at h
  rw [exterior_concentration s hR hr, ← h]
  ring

theorem absorbing_flux (s : SteadyExterior R bulk c g) (hR : 0 < R)
    (absorb : c R = 0) (hr : R ≤ r) : inwardFlux r D g = 4 * Real.pi * R * D * bulk := by
  have h := surface_balance s hR
  rw [absorb, zero_add] at h
  calc
    inwardFlux r D g = 4 * Real.pi * D * (r ^ 2 * g r) := by unfold inwardFlux; ring
    _ = 4 * Real.pi * R * D * bulk := by rw [radialCurrent_constant s hr, ← h]; ring

theorem smoluchowski_rate (s : SteadyExterior R bulk c g) (hR : 0 < R)
    (hb : 0 < bulk) (absorb : c R = 0) : uptakeRate R D bulk g = 4 * Real.pi * R * D := by
  rw [uptakeRate, absorbing_flux s hR absorb le_rfl, mul_div_cancel_right₀ _ hb.ne']

section IndependentIncrements

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X Y : Ω → ℝ} {t a η kT : ℝ}

/-- Einstein's one-coordinate variance measurement over an elapsed time t. -/
def coordinateDiffusivity (μ : Measure Ω) (X : Ω → ℝ) (t : ℝ) : ℝ :=
  variance X μ / (2 * t)

theorem relativeDiffusivity_add (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (ind : IndepFun X Y μ) :
    coordinateDiffusivity μ (X - Y) t = coordinateDiffusivity μ X t + coordinateDiffusivity μ Y t := by
  simp [coordinateDiffusivity, variance_sub hX hY, ind.covariance_eq_zero hX hY, add_div]

/-- Each sphere obeys the Einstein relation D * drag = kT with Stokes drag. -/
theorem stokesEinstein_relativeDiffusivity (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (ind : IndepFun X Y μ) (ha : 0 < a) (hη : 0 < η)
    (sx : coordinateDiffusivity μ X t * (6 * Real.pi * η * a) = kT)
    (sy : coordinateDiffusivity μ Y t * (6 * Real.pi * η * a) = kT) :
    coordinateDiffusivity μ (X - Y) t = kT / (3 * Real.pi * η * a) := by
  rw [relativeDiffusivity_add hX hY ind]
  apply (eq_div_iff (by positivity)).2
  linarith only [sx, sy]

theorem equivalentSphere_encounterRate (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (ind : IndepFun X Y μ) (ha : 0 < a) (hη : 0 < η)
    (sx : coordinateDiffusivity μ X t * (6 * Real.pi * η * a) = kT)
    (sy : coordinateDiffusivity μ Y t * (6 * Real.pi * η * a) = kT)
    (s : SteadyExterior (2 * a) bulk c g) (hb : 0 < bulk) (absorb : c (2 * a) = 0) :
    uptakeRate (2 * a) (coordinateDiffusivity μ (X - Y) t) bulk g = 8 * kT / (3 * η) := by
  rw [smoluchowski_rate s (by positivity) hb absorb,
    stokesEinstein_relativeDiffusivity hX hY ind ha hη sx sy]
  field_simp [ha.ne', hη.ne', Real.pi_ne_zero]
  ring

end IndependentIncrements

/-- Contact current per unit area equals surface reactivity times concentration. -/
def RadiationBoundary (R D κ : ℝ) (c g : ℝ → ℝ) : Prop := D * g R = κ * c R

theorem radiation_surfaceConcentration (s : SteadyExterior R bulk c g) (hR : 0 < R)
    (hD : 0 < D) (hκ : 0 ≤ κ) (rad : RadiationBoundary R D κ c g) :
    c R = bulk * D / (D + κ * R) := by
  apply (eq_div_iff (add_pos_of_pos_of_nonneg hD (mul_nonneg hκ hR.le)).ne').2
  unfold RadiationBoundary at rad
  linear_combination D * surface_balance s hR - R * rad

theorem collinsKimball_rate (s : SteadyExterior R bulk c g) (hR : 0 < R)
    (hD : 0 < D) (hb : 0 < bulk) (hκ : 0 ≤ κ) (rad : RadiationBoundary R D κ c g) :
    uptakeRate R D bulk g = (4 * Real.pi * R * D) * (κ * R / (D + κ * R)) := by
  have surf := radiation_surfaceConcentration s hR hD hκ rad
  change D * g R = κ * c R at rad
  simp only [uptakeRate, inwardFlux, mul_assoc, rad, surf]
  field_simp [hb.ne', (add_pos_of_pos_of_nonneg hD (mul_nonneg hκ hR.le)).ne']

/-- The backward capture probability vanishes at infinity. At contact its
radiation condition has payoff one upon reaction. -/
theorem encounter_captureProbability {p dp : ℝ → ℝ} (s : SteadyExterior R 0 p dp)
    (hR : 0 < R) (hD : 0 < D) (hκ : 0 ≤ κ) (react : D * dp R = κ * (p R - 1)) :
    p R = κ * R / (D + κ * R) := by
  apply (eq_div_iff (add_pos_of_pos_of_nonneg hD (mul_nonneg hκ hR.le)).ne').2
  linear_combination D * surface_balance s hR - R * react

theorem observedRate_eq_encounterRate_mul_probability {p dp : ℝ → ℝ}
    (s : SteadyExterior R bulk c g) (back : SteadyExterior R 0 p dp)
    (hR : 0 < R) (hD : 0 < D) (hb : 0 < bulk) (hκ : 0 ≤ κ)
    (rad : RadiationBoundary R D κ c g) (react : D * dp R = κ * (p R - 1)) :
    p R ∈ Ico (0 : ℝ) 1 ∧ uptakeRate R D bulk g = (4 * Real.pi * R * D) * p R := by
  rw [encounter_captureProbability back hR hD hκ react]
  have hn := mul_nonneg hκ hR.le
  exact ⟨⟨div_nonneg hn (by positivity), (div_lt_one (by positivity)).2 (by linarith)⟩,
    collinsKimball_rate s hR hD hb hκ rad⟩

section Limits

variable {conc grad : ℝ → ℝ → ℝ}
  (steady : ∀ q > 0, SteadyExterior R bulk (conc q) (grad q))
  (boundary : ∀ q > 0, RadiationBoundary R D q (conc q) (grad q))

include steady boundary

/-- At low surface reactivity the rate is asymptotic to surface area times reactivity. -/
theorem reactionControlled_limit (hR : 0 < R) (hD : 0 < D) (hb : 0 < bulk) :
    Tendsto (fun q => uptakeRate R D bulk (grad q) / (4 * Real.pi * R ^ 2 * q))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have lim : Tendsto (fun q : ℝ => D / (D + q * R)) (𝓝 0) (𝓝 1) := by
    have hc : ContinuousAt (fun q : ℝ => D / (D + q * R)) 0 := by fun_prop (disch := simp [hD.ne'])
    simpa [hD.ne'] using hc.tendsto
  apply (lim.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  change 0 < q at hq
  rw [collinsKimball_rate (steady q hq) hR hD hb hq.le (boundary q hq)]
  field_simp [hq.ne', hR.ne', Real.pi_ne_zero, (by positivity : D + q * R ≠ 0)]

theorem diffusionControlled_limit (hR : 0 < R) (hD : 0 < D) (hb : 0 < bulk) :
    Tendsto (fun q => uptakeRate R D bulk (grad q)) atTop (𝓝 (4 * Real.pi * R * D)) := by
  have inf : Tendsto (fun q : ℝ => D + q * R) atTop atTop :=
    tendsto_atTop_add_const_left _ D (tendsto_id.atTop_mul_const hR)
  have lim := ((inf.const_div_atTop D).const_sub 1).const_mul (4 * Real.pi * R * D)
  apply (by simpa using lim : Tendsto _ _ (𝓝 (4 * Real.pi * R * D))).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
  rw [collinsKimball_rate (steady q hq) hR hD hb hq.le (boundary q hq)]
  field_simp [(by positivity : D + q * R ≠ 0)]
  ring

end Limits

/-- Physical parameters and a steady concentration field for a partially absorbing sphere. -/
structure ModelAssumptions where
  radius : ℝ
  diffusion : ℝ
  bulkConcentration : ℝ
  reactivity : ℝ
  concentration : ℝ → ℝ
  slope : ℝ → ℝ
  radius_pos : 0 < radius
  diffusion_pos : 0 < diffusion
  bulk_pos : 0 < bulkConcentration
  reactivity_nonneg : 0 ≤ reactivity
  exterior : SteadyExterior radius bulkConcentration concentration slope
  boundary : RadiationBoundary radius diffusion reactivity concentration slope

theorem modelAssumptions_bridge (m : ModelAssumptions) :
    uptakeRate m.radius m.diffusion m.bulkConcentration m.slope =
      (4 * Real.pi * m.radius * m.diffusion) *
        (m.reactivity * m.radius / (m.diffusion + m.reactivity * m.radius)) :=
  collinsKimball_rate m.exterior m.radius_pos m.diffusion_pos m.bulk_pos m.reactivity_nonneg m.boundary

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions := by
  refine ⟨{ radius := 1, diffusion := 1, bulkConcentration := 2, reactivity := 1
            concentration := fun x => 2 - 1 / x, slope := fun x => 1 / x ^ 2
            radius_pos := zero_lt_one, diffusion_pos := zero_lt_one
            bulk_pos := by norm_num
            reactivity_nonneg := zero_le_one
            exterior := exterior_solution_exists zero_lt_one 1
            boundary := ?_ }⟩
  norm_num [RadiationBoundary]

end
end ChemPaperLib.Kinetics.DiffusionControlled
