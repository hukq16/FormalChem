import ChemPaperLib.EnvironmentalAndGeochemistry.DarcyFlow
import ChemPaperLib.ChemicalEngineering.FickDiffusion
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Retardation of contaminants in advective-dispersive transport

Linear equilibrium sorption stores solute in both the pore water and the solid phase.
Only aqueous solute contributes to the advective and dispersive flux. The model has
constant coefficients and uses the whole real line with an initial concentration jump.
Arrival means arrival of the midpoint of this front at a positive distance.

## ModelAssumptions

The porosity and hydrodynamic dispersion are positive. Dry bulk density and the linear
distribution coefficient are nonnegative. The model assumes a saturated, homogeneous
medium with constant Darcy discharge, instantaneous linear equilibrium, and conservation
of aqueous plus sorbed mass. For positive time the concentration has a time derivative
and two spatial derivatives.

Reference: C. W. Fetter, *Contaminant Hydrogeology*, 2nd ed., Prentice Hall, 1999, Ch. 5.
-/

namespace ChemPaperLib.EnvironmentalAndGeochemistry.ContaminantTransport

open ChemPaperLib.EnvironmentalAndGeochemistry.DarcyFlow (seepageVelocity)
open ChemPaperLib.ChemicalEngineering.FickDiffusion
open Real Set MeasureTheory Filter
open scoped Topology

noncomputable section

/-- Total equilibrium storage per unit aqueous storage. -/
def retardation (θ ρ K : ℝ) : ℝ := 1 + ρ / θ * K

theorem one_le_retardation {θ ρ K : ℝ} (hθ : 0 < θ) (hρ : 0 ≤ ρ) (hK : 0 ≤ K) :
    1 ≤ retardation θ ρ K :=
  le_add_of_nonneg_right (mul_nonneg (div_nonneg hρ hθ.le) hK)

/-- For the local gradient of the transient profile, the tangent affine profile on a
unit slab has drop minus that gradient. Its Fick flux supplies the dispersive flux. -/
def aqueousFlux (θ q D : ℝ) (c : ℝ → ℝ) (x : ℝ) : ℝ :=
  θ * (seepageVelocity q θ * c x + slabFlux D 1 (-deriv c x))

/-- The negative divergence of aqueous flux gives the dispersion and advection terms. -/
theorem neg_flux_deriv {θ q D x g h : ℝ} {c : ℝ → ℝ} (hD : 0 < D)
    (hc : HasDerivAt c g x) (hg : HasDerivAt (deriv c) h x) :
    -deriv (aqueousFlux θ q D c) x = θ * D * h - θ * seepageVelocity q θ * g := by
  have hflux (y : ℝ) : slabFlux D 1 (-deriv c y) = -D * deriv c y := by
    have hs := steadyFlux_eq
      (affineSolution (a := -deriv c y) (b := 0) hD (by norm_num : (0 : ℝ) < 1))
      (x := 0) (by simp)
    simpa using hs
  rw [show aqueousFlux θ q D c = fun y => θ * (seepageVelocity q θ * c y + -D * deriv c y)
    from funext fun y => by rw [aqueousFlux, hflux]]
  have hd : HasDerivAt (fun y => θ * (seepageVelocity q θ * c y + -D * deriv c y))
      (θ * (seepageVelocity q θ * g + -D * h)) x :=
    ((hc.const_mul (seepageVelocity q θ)).add (hg.const_mul (-D))).const_mul θ
  rw [hd.deriv]
  ring

/-- Differentiate the equilibrium isotherm in time and divide the saturated mass
balance by porosity. Concentration fields take position first and time second. -/
theorem retardedADE_of_massBalance {θ ρ K q D x t ct : ℝ} {C S : ℝ → ℝ → ℝ}
    (hθ : 0 < θ) (hc : HasDerivAt (C x) ct t)
    (hs : ∀ s, S x s = K * C x s)
    (hbalance : θ * deriv (C x) t + ρ * deriv (S x) t =
      θ * D * deriv (deriv (fun y => C y t)) x -
        θ * seepageVelocity q θ * deriv (fun y => C y t) x) :
    retardation θ ρ K * ct = D * deriv (deriv (fun y => C y t)) x -
      seepageVelocity q θ * deriv (fun y => C y t) x := by
  rw [show S x = fun s => K * C x s from funext hs, (hc.const_mul K).deriv, hc.deriv] at hbalance
  unfold retardation
  field_simp [hθ.ne']
  linear_combination hbalance

/-- Local conservation and regularity in a saturated homogeneous medium. -/
structure ModelAssumptions (θ ρ K q D : ℝ) (C S : ℝ → ℝ → ℝ) : Prop where
  porosity_pos : 0 < θ
  density_nonneg : 0 ≤ ρ
  distribution_nonneg : 0 ≤ K
  dispersion_pos : 0 < D
  equilibrium : ∀ x t, S x t = K * C x t
  time_regular : ∀ x t, 0 < t → DifferentiableAt ℝ (C x) t
  space_regular : ∀ x t, 0 < t → DifferentiableAt ℝ (fun y => C y t) x
  gradient_regular : ∀ x t, 0 < t → DifferentiableAt ℝ (deriv (fun y => C y t)) x
  mass_balance : ∀ x t, 0 < t → θ * deriv (C x) t + ρ * deriv (S x) t =
    -deriv (aqueousFlux θ q D (fun y => C y t)) x

/-- Conservation in divergence form gives the retarded PDE and its storage bound. -/
theorem modelAssumptions_bridge {θ ρ K q D : ℝ} {C S : ℝ → ℝ → ℝ}
    (M : ModelAssumptions θ ρ K q D C S) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    1 ≤ retardation θ ρ K ∧ retardation θ ρ K * deriv (C x) t =
      D * deriv (deriv (fun y => C y t)) x - seepageVelocity q θ * deriv (fun y => C y t) x := by
  refine ⟨one_le_retardation M.porosity_pos M.density_nonneg M.distribution_nonneg,
    retardedADE_of_massBalance M.porosity_pos (M.time_regular x t ht).hasDerivAt
      (M.equilibrium x) ?_⟩
  exact (M.mass_balance x t ht).trans (neg_flux_deriv M.dispersion_pos
    (M.space_regular x t ht).hasDerivAt (M.gradient_regular x t ht).hasDerivAt)

/-- Speed of the advected front for pore-water velocity v. -/
def frontVelocity (v R : ℝ) : ℝ := v / R

/-- Travel time to distance L at the front speed. -/
def arrivalTime (L v θ ρ K : ℝ) : ℝ := L / frontVelocity v (retardation θ ρ K)

theorem frontVelocity_bounds {v θ ρ K : ℝ} (hv : 0 < v) (hθ : 0 < θ)
    (hρ : 0 ≤ ρ) (hK : 0 ≤ K) :
    0 < frontVelocity v (retardation θ ρ K) ∧ frontVelocity v (retardation θ ρ K) ≤ v := by
  have hR := one_le_retardation hθ hρ hK
  exact ⟨div_pos hv (lt_of_lt_of_le zero_lt_one hR), div_le_self hv.le hR⟩

theorem arrivalTime_eq (L v θ ρ K : ℝ) :
    arrivalTime L v θ ρ K = L / v * retardation θ ρ K := by
  simp [arrivalTime, frontVelocity, div_div_eq_mul_div]
  ring

theorem arrivalTime_strictMono_distribution {L v θ ρ : ℝ} (hL : 0 < L) (hv : 0 < v)
    (hθ : 0 < θ) (hρ : 0 < ρ) : StrictMono (arrivalTime L v θ ρ) := by
  intro a b hab
  simp only [arrivalTime_eq, retardation]
  exact mul_lt_mul_of_pos_left (add_lt_add_right
    (mul_lt_mul_of_pos_left hab (div_pos hρ hθ)) 1) (div_pos hL hv)

theorem arrivalTime_strictMono_density {L v θ K : ℝ} (hL : 0 < L) (hv : 0 < v)
    (hθ : 0 < θ) (hK : 0 < K) : StrictMono (fun ρ => arrivalTime L v θ ρ K) := by
  intro a b hab
  simp only [arrivalTime_eq, retardation]
  exact mul_lt_mul_of_pos_left (add_lt_add_right
    (mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hab hθ) hK) 1) (div_pos hL hv)

/-- Partial dependence on porosity at fixed pore-water velocity, with positive sorption. -/
theorem arrivalTime_strictAntiOn_porosity {L v ρ K : ℝ} (hL : 0 < L) (hv : 0 < v)
    (hρ : 0 < ρ) (hK : 0 < K) :
    StrictAntiOn (fun θ => arrivalTime L v θ ρ K) (Ioi 0) := by
  intro a ha b _ hab
  simp only [arrivalTime_eq, retardation]
  exact mul_lt_mul_of_pos_left (add_lt_add_right
    (mul_lt_mul_of_pos_right (div_lt_div_of_pos_left hρ ha hab) hK) 1) (div_pos hL hv)

/-- With fixed Darcy discharge the pore-water velocity itself varies with porosity. -/
theorem arrivalTime_fixed_discharge {θ : ℝ} (hθ : 0 < θ) (L q ρ K : ℝ) :
    arrivalTime L (seepageVelocity q θ) θ ρ K = L / q * (θ + ρ * K) := by
  rw [arrivalTime_eq, seepageVelocity, retardation, div_div_eq_mul_div]
  field_simp [hθ.ne']

private def gaussian (s : ℝ) : ℝ := exp (-(s ^ 2))

private theorem gaussian_integrable : Integrable gaussian := by
  unfold gaussian
  simpa using integrable_exp_neg_mul_sq (b := 1) zero_lt_one

private theorem gaussian_continuous : Continuous gaussian := by unfold gaussian; fun_prop

/-- Complementary error function, normalized using the whole-line Gaussian integral. -/
def erfc (u : ℝ) : ℝ := (2 / √π) * ∫ s in Ioi u, gaussian s

theorem erfc_zero : erfc 0 = 1 := by
  have hi : ∫ s in Ioi (0 : ℝ), gaussian s = √π / 2 := by
    simpa [gaussian] using integral_gaussian_Ioi 1
  rw [erfc, hi]
  field_simp [(Real.sqrt_pos.2 pi_pos).ne']

theorem erfc_hasDerivAt (u : ℝ) :
    HasDerivAt erfc (-(2 / √π) * exp (-(u ^ 2))) u := by
  have heq : erfc = fun y => (2 / √π) *
      ((∫ s in Ioi 0, gaussian s) - ∫ s in (0 : ℝ)..y, gaussian s) := by
    funext y
    unfold erfc
    congr 1
    linarith only [intervalIntegral.integral_interval_add_Ioi
      (a := 0) (b := y) gaussian_integrable.integrableOn gaussian_integrable.integrableOn]
  have hi := intervalIntegral.integral_hasDerivAt_right
    (gaussian_continuous.intervalIntegrable 0 u)
    gaussian_continuous.stronglyMeasurable.stronglyMeasurableAtFilter gaussian_continuous.continuousAt
  rw [heq]
  convert (hi.const_sub (∫ s in Ioi 0, gaussian s)).const_mul (2 / √π) using 1
  simp [gaussian]

theorem erfc_tendsto_atTop : Tendsto erfc atTop (𝓝 0) := by
  unfold erfc
  simpa using (tendsto_integral_Ioi_zero (f := gaussian) (μ := volume)
    (tendsto_id (α := ℝ) (x := atTop))).const_mul (2 / √π)

theorem erfc_tendsto_atBot : Tendsto erfc atBot (𝓝 2) := by
  have hi : ∫ s, gaussian s = √π := by simpa [gaussian] using integral_gaussian 1
  have hmass (u : ℝ) : (∫ s in Iic u, gaussian s) + (∫ s in Ioi u, gaussian s) = √π :=
    (intervalIntegral.integral_Iic_add_Ioi gaussian_integrable.integrableOn
      gaussian_integrable.integrableOn).trans hi
  have h := ((tendsto_integral_Iic_zero (f := gaussian) (μ := volume)
    (tendsto_id (α := ℝ) (x := atBot))).const_sub (√π)).const_mul (2 / √π)
  have hnorm : (2 / √π) * (√π - 0) = 2 := by
    rw [sub_zero]
    field_simp [(Real.sqrt_pos.2 pi_pos).ne']
  rw [hnorm] at h
  apply h.congr
  intro u
  change 2 / √π * (√π - ∫ s in Iic u, gaussian s) = 2 / √π * ∫ s in Ioi u, gaussian s
  rw [← hmass u]
  ring

/-- Initial concentration jump, with the midpoint convention at the discontinuity. -/
def stepDatum (C₀ x : ℝ) : ℝ := if x < 0 then C₀ else if x = 0 then C₀ / 2 else 0

private def width (b t : ℝ) : ℝ := 2 * √(b * t)

private def profile (C₀ a b x t : ℝ) : ℝ :=
  C₀ / 2 * erfc ((x - a * t) / width b t)

/-- Whole-line solution with speed v/R and dispersion D/R. Time zero is specified
separately because the similarity coordinate is singular there. -/
def stepSolution (C₀ v D R x t : ℝ) : ℝ :=
  if t = 0 then stepDatum C₀ x else profile C₀ (frontVelocity v R) (D / R) x t

theorem stepSolution_at_zero (C₀ v D R x : ℝ) :
    stepSolution C₀ v D R x 0 = stepDatum C₀ x := by simp [stepSolution]

theorem stepSolution_of_pos (C₀ v D R x : ℝ) {t : ℝ} (ht : 0 < t) :
    stepSolution C₀ v D R x t =
      C₀ / 2 * erfc ((x - v * t / R) / (2 * √(D * t / R))) := by
  simp only [stepSolution, ite_eq_right ht.ne', profile, width, frontVelocity]
  ring_nf

private theorem width_hasDerivAt {b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    HasDerivAt (width b) (2 * (b / width b t)) t := by
  have h : HasDerivAt (fun s => b * s) b t := by simpa using (hasDerivAt_id t).const_mul b
  exact (h.sqrt (mul_pos hb ht).ne').const_mul 2

/-- Chain rules for the similarity profile. The width satisfies w' = 2b/w,
which cancels the Gaussian-gradient term against the dispersion term. -/
private theorem profile_ade (C₀ a x : ℝ) {b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    deriv (profile C₀ a b x) t = b * deriv (deriv (fun y => profile C₀ a b y t)) x -
      a * deriv (fun y => profile C₀ a b y t) x := by
  let w := width b t
  let u := fun y => (y - a * t) / w
  let p := -(2 / √π)
  let A := C₀ / 2
  have hw : w ≠ 0 := by dsimp [w, width]; positivity
  have hu (y : ℝ) : HasDerivAt u (1 / w) y :=
    ((hasDerivAt_id y).sub_const (a * t)).div_const w
  have hx (y : ℝ) : HasDerivAt (fun z => profile C₀ a b z t)
      (A * ((p * exp (-(u y ^ 2))) * (1 / w))) y :=
    ((erfc_hasDerivAt (u y)).comp y (hu y)).const_mul A
  have hxx : HasDerivAt (fun y => A * ((p * exp (-(u y ^ 2))) * (1 / w)))
      (A * ((p * (exp (-(u x ^ 2)) * (-(2 * u x * (1 / w))))) * (1 / w))) x := by
    have hsq : HasDerivAt (fun y => -(u y ^ 2)) (-(2 * u x * (1 / w))) x := by
      exact ((hu x).pow 2).neg.congr_deriv (by simp)
    exact (((hsq.exp.const_mul p).mul_const (1 / w)).const_mul A)
  have hnum : HasDerivAt (fun s => x - a * s) (-a) t := by
    simpa using ((hasDerivAt_id t).const_mul a).const_sub x
  have hut : HasDerivAt (fun s => (x - a * s) / width b s)
      ((-a * w - (x - a * t) * (2 * (b / w))) / w ^ 2) t :=
    hnum.div (width_hasDerivAt hb ht) hw
  have htime : HasDerivAt (profile C₀ a b x)
      (A * ((p * exp (-(u x ^ 2))) *
        ((-a * w - (x - a * t) * (2 * (b / w))) / w ^ 2))) t :=
    by
      have hd := ((erfc_hasDerivAt ((x - a * t) / width b t)).comp t hut).const_mul A
      unfold profile
      simpa only [Function.comp_apply, u, p, w, A] using hd
  rw [htime.deriv, show deriv (fun y => profile C₀ a b y t) =
    fun y => A * ((p * exp (-(u y ^ 2))) * (1 / w)) from funext fun y => (hx y).deriv,
    hxx.deriv]
  dsimp only [u]
  field_simp [hw]
  ring

/-- The normalized step profile solves the retarded advection-dispersion equation
classically at every spatial point for positive time. -/
theorem stepSolution_retardedADE (C₀ v x : ℝ) {D R t : ℝ}
    (hD : 0 < D) (hR : 0 < R) (ht : 0 < t) :
    R * deriv (stepSolution C₀ v D R x) t =
      D * deriv (deriv (fun y => stepSolution C₀ v D R y t)) x -
      v * deriv (fun y => stepSolution C₀ v D R y t) x := by
  have he : stepSolution C₀ v D R x =ᶠ[𝓝 t] profile C₀ (frontVelocity v R) (D / R) x := by
    filter_upwards [lt_mem_nhds ht] with s hs
    simp [stepSolution, hs.ne']
  have hx : (fun y => stepSolution C₀ v D R y t) =
      fun y => profile C₀ (frontVelocity v R) (D / R) y t := by
    simp [stepSolution, ht.ne']
  rw [he.deriv_eq, hx, profile_ade C₀ _ x (div_pos hD hR) ht]
  unfold frontVelocity
  field_simp [hR.ne']

private theorem inv_width_tendsto {ι : Type*} {l : Filter ι} {z : ι → ℝ}
    (hz : Tendsto z l (𝓝 0)) (hp : ∀ᶠ i in l, 0 < z i) :
    Tendsto (fun i => (2 * √(z i))⁻¹) l atTop := by
  apply tendsto_inv_nhdsGT_zero.comp
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · simpa using (hz.sqrt.const_mul 2)
  · filter_upwards [hp] with i hi
    exact mul_pos zero_lt_two (Real.sqrt_pos.mpr hi)

private theorem scaled_erfc_left {ι : Type*} {l : Filter ι} {n z : ι → ℝ} {c : ℝ}
    (C₀ : ℝ) (hc : c < 0) (hn : Tendsto n l (𝓝 c))
    (hz : Tendsto z l (𝓝 0)) (hp : ∀ᶠ i in l, 0 < z i) :
    Tendsto (fun i => C₀ / 2 * erfc (n i / (2 * √(z i)))) l (𝓝 C₀) := by
  have h := erfc_tendsto_atBot.comp (hn.neg_mul_atTop hc (inv_width_tendsto hz hp))
  simpa [div_eq_mul_inv, Function.comp_def] using h.const_mul (C₀ / 2)

private theorem scaled_erfc_right {ι : Type*} {l : Filter ι} {n z : ι → ℝ} {c : ℝ}
    (C₀ : ℝ) (hc : 0 < c) (hn : Tendsto n l (𝓝 c))
    (hz : Tendsto z l (𝓝 0)) (hp : ∀ᶠ i in l, 0 < z i) :
    Tendsto (fun i => C₀ / 2 * erfc (n i / (2 * √(z i)))) l (𝓝 0) := by
  have h := erfc_tendsto_atTop.comp (hn.pos_mul_atTop hc (inv_width_tendsto hz hp))
  simpa [div_eq_mul_inv, Function.comp_def] using h.const_mul (C₀ / 2)

/-- Positive-time solutions attain the initial data as a right-hand limit at
every continuity point of the initial step. -/
theorem stepSolution_initial_trace (C₀ v : ℝ) {D R x : ℝ} (hD : 0 < D) (hR : 0 < R)
    (hx : x ≠ 0) : Tendsto (stepSolution C₀ v D R x) (𝓝[>] 0) (𝓝 (stepDatum C₀ x)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hn : Tendsto (fun t => x - (v / R) * t) (𝓝[>] 0) (𝓝 x) := by
    simpa using (ht.const_mul (v / R)).const_sub x
  have hz : Tendsto (fun t => (D / R) * t) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.const_mul (D / R)
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < D / R * t :=
    by
      filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
      exact mul_pos (div_pos hD hR) ht
  have he : stepSolution C₀ v D R x =ᶠ[𝓝[>] 0] profile C₀ (v / R) (D / R) x := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
    simp [stepSolution, (mem_Ioi.mp ht).ne', frontVelocity]
  apply (tendsto_congr' he).mpr
  unfold profile width
  rcases hx.lt_or_gt with h | h
  · simpa [stepDatum, h] using scaled_erfc_left C₀ h hn hz hp
  · simpa [stepDatum, h.not_gt, hx] using scaled_erfc_right C₀ h hn hz hp

/-- The moving midpoint has concentration C₀/2 for every positive time. -/
theorem stepSolution_midpoint (C₀ v D R : ℝ) {t : ℝ} (ht : 0 < t) :
    stepSolution C₀ v D R (v * t / R) t = C₀ / 2 := by
  simp [stepSolution_of_pos _ _ _ _ _ ht, erfc_zero]

/-- At the predicted arrival time a station at L measures half the input concentration. -/
theorem stepSolution_at_arrival {L v θ ρ K : ℝ} (C₀ D : ℝ) (hL : 0 < L) (hv : 0 < v)
    (hθ : 0 < θ) (hρ : 0 ≤ ρ) (hK : 0 ≤ K) :
    stepSolution C₀ v D (retardation θ ρ K) L (arrivalTime L v θ ρ K) = C₀ / 2 := by
  have hR : 0 < retardation θ ρ K := zero_lt_one.trans_le (one_le_retardation hθ hρ hK)
  have ht : 0 < arrivalTime L v θ ρ K := div_pos hL (div_pos hv hR)
  have hx : v * arrivalTime L v θ ρ K / retardation θ ρ K = L := by
    rw [arrivalTime_eq]
    field_simp [hv.ne', hR.ne']
  simpa only [hx] using stepSolution_midpoint C₀ v D (retardation θ ρ K) ht

/-- The trajectory of the half-concentration level has derivative v/R. -/
theorem midpoint_hasDerivAt (v R t : ℝ) :
    HasDerivAt (fun s => v * s / R) (frontVelocity v R) t := by
  simpa [frontVelocity] using ((hasDerivAt_id t).const_mul v).div_const R

/-- At fixed positive time, the vanishing-dispersion limit is the transported step,
including the half-concentration value exactly on the front. -/
theorem stepSolution_sharp_front (C₀ v x : ℝ) {R t : ℝ} (hR : 0 < R) (ht : 0 < t) :
    Tendsto (fun D => stepSolution C₀ v D R x t) (𝓝[>] 0)
      (𝓝 (stepDatum C₀ (x - v * t / R))) := by
  have hlim : Tendsto (fun D : ℝ => D) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hz : Tendsto (fun D => D * t / R) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hlim.mul_const t).div_const R
  have hp : ∀ᶠ D : ℝ in 𝓝[>] 0, 0 < D * t / R :=
    by
      filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with D hD
      exact div_pos (mul_pos hD ht) hR
  simp only [stepSolution_of_pos _ _ _ _ _ ht]
  rcases lt_trichotomy x (v * t / R) with h | rfl | h
  · have hn := sub_neg.mpr h
    simpa [stepDatum, hn] using scaled_erfc_left C₀ hn tendsto_const_nhds hz hp
  · simp [stepDatum, erfc_zero]
  · have hn := sub_pos.mpr h
    simpa [stepDatum, hn.not_gt, hn.ne'] using scaled_erfc_right C₀ hn tendsto_const_nhds hz hp

end

theorem modelAssumptions_nonempty :
    Nonempty (ModelAssumptions (1 / 2) 1 1 1 1 (fun _ _ => 1) (fun _ _ => 1)) := by
  refine ⟨⟨by norm_num, zero_le_one, zero_le_one, zero_lt_one, fun _ _ => by simp,
    fun _ _ _ => differentiableAt_const _, fun _ _ _ => differentiableAt_const _, ?_, ?_⟩⟩
  · intro x _ _
    simp
  · intro x _ _
    rw [neg_flux_deriv (g := 0) (h := 0) zero_lt_one (hasDerivAt_const x (1 : ℝ))
      (by simpa using hasDerivAt_const x (0 : ℝ))]
    simp

end ChemPaperLib.EnvironmentalAndGeochemistry.ContaminantTransport
