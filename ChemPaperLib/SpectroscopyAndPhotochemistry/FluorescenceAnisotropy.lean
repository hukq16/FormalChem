import ChemPaperLib.SpectroscopyAndPhotochemistry.EinsteinCoefficients
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Steady-state fluorescence anisotropy and the Perrin equation

One-photon excitation selects absorption dipoles with weight `cos² θ` in an
isotropic ensemble. The emission dipole makes a fixed angle β with the absorption
dipole and has uniform azimuth about it. Intensities below omit a common positive
normalization. Subsequent isotropic rotation of a spherical fluorophore has one
correlation time, and fluorescence has one lifetime. Energy transfer is excluded.

Reference: J. R. Lakowicz, *Principles of Fluorescence Spectroscopy*, 3rd ed.
(2006), Ch. 10.
-/

namespace ChemPaperLib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy

noncomputable section

open Real MeasureTheory Set Filter
open scoped Topology

/-- Polarization-resolved emission with two equivalent transverse directions. -/
def anisotropy (parallel perpendicular : ℝ) : ℝ :=
  (parallel - perpendicular) / (parallel + 2 * perpendicular)

theorem anisotropy_eq_zero_iff {p s : ℝ} (h : p + 2 * s ≠ 0) :
    anisotropy p s = 0 ↔ p = s := by
  simp [anisotropy, div_eq_zero_iff, h, sub_eq_zero]

theorem anisotropy_bounds {p s : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s) (h : p ≠ 0 ∨ s ≠ 0) :
    -(1 / 2) ≤ anisotropy p s ∧ anisotropy p s ≤ 1 := by
  have hd : 0 < p + 2 * s := by rcases h with h | h <;> grind
  exact ⟨(le_div_iff₀ hd).mpr (by linarith), (div_le_iff₀ hd).mpr (by linarith)⟩

/-- The mean square of one Cartesian projection in the azimuthal plane. -/
theorem azimuth_cos_sq_mean :
    (∫ φ in 0..2 * π, cos φ ^ 2) / (2 * π) = 1 / 2 := by
  rw [integral_cos_sq]
  simp [Real.sin_two_pi, field]

/-- Averaging the squared axial projection of a tilted dipole removes the cross term. -/
theorem azimuth_projection_mean (a b : ℝ) :
    (∫ φ in 0..2 * π, (a + b * cos φ) ^ 2) / (2 * π) = a ^ 2 + b ^ 2 / 2 := by
  have hsq := (div_eq_iff (by positivity : 2 * π ≠ 0)).mp azimuth_cos_sq_mean
  have hexpand (φ : ℝ) : (a + b * cos φ) ^ 2 =
      (a ^ 2 + (2 * a * b) * cos φ) + b ^ 2 * cos φ ^ 2 := by ring
  simp_rw [hexpand]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos, hsq]
  · simp [field, Real.sin_two_pi]
  all_goals apply Continuous.intervalIntegrable; fun_prop

/-- Parallel channel for collinear absorption and emission dipoles. -/
theorem parallel_polar_integral :
    (∫ θ in 0..π, cos θ ^ 4 * sin θ) = 2 / 5 := by
  have h := @integral_sin_pow_odd_mul_cos_pow 0 π 0 4
  norm_num [integral_pow, mul_comm] at h ⊢
  exact h

/-- One transverse channel after azimuthal averaging. -/
theorem perpendicular_polar_integral :
    (∫ θ in 0..π, (1 / 2) * (cos θ ^ 2 * sin θ ^ 3)) = 2 / 15 := by
  have h := @integral_sin_pow_odd_mul_cos_pow 0 π 1 2
  have he (u : ℝ) : u ^ 2 * (1 - u ^ 2) = u ^ 2 - u ^ 4 := by ring
  simp only [Nat.reduceMul, Nat.reduceAdd, pow_one, Real.cos_pi, Real.cos_zero, he] at h
  rw [intervalIntegral.integral_sub, integral_pow, integral_pow] at h
  · rw [intervalIntegral.integral_const_mul]
    simp only [mul_comm (cos _ ^ 2), h]
    norm_num
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem collinear_anisotropy :
    anisotropy (∫ θ in 0..π, cos θ ^ 4 * sin θ)
      (∫ θ in 0..π, (1 / 2) * (cos θ ^ 2 * sin θ ^ 3)) = 2 / 5 := by
  rw [parallel_polar_integral, perpendicular_polar_integral]
  norm_num [anisotropy]

/-- Axial emission, weighted by photoselection and the spherical surface element. -/
def parallelEmission (β : ℝ) : ℝ :=
  ∫ θ in 0..π, cos θ ^ 2 * sin θ *
    ((∫ φ in 0..2 * π, (cos β * cos θ + sin β * sin θ * cos φ) ^ 2) / (2 * π))

/-- The unit emission dipole distributes its remaining intensity equally over the
two transverse channels by axial symmetry. -/
def perpendicularEmission (β : ℝ) : ℝ :=
  ((∫ θ in 0..π, sin θ * cos θ ^ 2) - parallelEmission β) / 2

/-- Fundamental anisotropy before rotational relaxation. -/
def limitingAnisotropy (β : ℝ) : ℝ := anisotropy (parallelEmission β) (perpendicularEmission β)

theorem parallelEmission_eq (β : ℝ) :
    parallelEmission β = cos β ^ 2 * (2 / 5) + sin β ^ 2 * (2 / 15) := by
  unfold parallelEmission
  simp_rw [azimuth_projection_mean]
  have h (θ : ℝ) : cos θ ^ 2 * sin θ * ((cos β * cos θ) ^ 2 + (sin β * sin θ) ^ 2 / 2) =
      cos β ^ 2 * (cos θ ^ 4 * sin θ) + sin β ^ 2 * ((1 / 2) * (cos θ ^ 2 * sin θ ^ 3)) := by ring
  simp_rw [h]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, parallel_polar_integral, perpendicular_polar_integral]
  all_goals apply Continuous.intervalIntegrable; fun_prop

/-- Soleillet–Perrin angular dependence for a fixed angle between transition dipoles. -/
theorem soleillet_perrin (β : ℝ) : limitingAnisotropy β = (3 * cos β ^ 2 - 1) / 5 := by
  unfold limitingAnisotropy anisotropy perpendicularEmission
  rw [parallelEmission_eq, integral_sin_mul_cos_sq, Real.sin_sq]
  norm_num
  ring_nf

theorem limitingAnisotropy_zero_angle : limitingAnisotropy 0 = 2 / 5 := by
  norm_num [soleillet_perrin]

theorem limitingAnisotropy_right_angle : limitingAnisotropy (π / 2) = -(1 / 5) := by
  norm_num [soleillet_perrin]

theorem limitingAnisotropy_magic_angle {β : ℝ} (h : cos β ^ 2 = 1 / 3) :
    limitingAnisotropy β = 0 := by norm_num [soleillet_perrin, h]

/-- A single exponential, parameterized by its amplitude and decay time. -/
def decay (amplitude time t : ℝ) : ℝ := amplitude * exp (-t / time)

/-- The ratio of integrated polarized signal to integrated fluorescence intensity. -/
def steadyState (I r : ℝ → ℝ) : ℝ :=
  (∫ t in Ioi 0, I t * r t) / (∫ t in Ioi 0, I t)

/-- Single-exponential intensity and anisotropy laws on the observed time interval. -/
structure ModelAssumptions (I r : ℝ → ℝ) (I₀ r₀ τ θ : ℝ) : Prop where
  intensity_pos : 0 < I₀
  lifetime_pos : 0 < τ
  correlation_pos : 0 < θ
  intensity_law : EqOn I (decay I₀ τ) (Ioi 0)
  anisotropy_law : EqOn r (decay r₀ θ) (Ioi 0)

private theorem exp_rate_integral {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioi 0, exp (-a * t)) = 1 / a := by
  simpa using integral_exp_mul_Ioi (neg_lt_zero.mpr ha) 0

theorem intensity_integral (I₀ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    (∫ t in Ioi 0, decay I₀ τ t) = I₀ * τ := by
  have he (t : ℝ) : -t / τ = -τ⁻¹ * t := by ring
  simp only [decay, he, integral_const_mul, exp_rate_integral (inv_pos.mpr hτ), one_div, inv_inv]

theorem weighted_integral (I₀ r₀ : ℝ) {τ θ : ℝ} (hτ : 0 < τ) (hθ : 0 < θ) :
    (∫ t in Ioi 0, decay I₀ τ t * decay r₀ θ t) = I₀ * r₀ / (τ⁻¹ + θ⁻¹) := by
  have he (t : ℝ) : decay I₀ τ t * decay r₀ θ t =
      (I₀ * r₀) * exp (-(τ⁻¹ + θ⁻¹) * t) := by
    unfold decay
    rw [show -(τ⁻¹ + θ⁻¹) * t = -t / τ + -t / θ by ring, Real.exp_add]
    ring
  simp_rw [he]
  rw [integral_const_mul, exp_rate_integral (by positivity)]
  ring

theorem perrin_equation {I₀ τ θ : ℝ} (r₀ : ℝ) (hI : 0 < I₀) (hτ : 0 < τ) (hθ : 0 < θ) :
    steadyState (decay I₀ τ) (decay r₀ θ) = r₀ / (1 + τ / θ) := by
  rw [steadyState, intensity_integral _ hτ, weighted_integral _ _ hτ hθ]
  field_simp

theorem modelAssumptions_bridge {I r : ℝ → ℝ} {I₀ r₀ τ θ : ℝ} (m : ModelAssumptions I r I₀ r₀ τ θ) :
    steadyState I r = r₀ / (1 + τ / θ) := by
  have hn := setIntegral_congr_fun (μ := volume) measurableSet_Ioi
    (fun t ht => congrArg₂ (· * ·) (m.intensity_law ht) (m.anisotropy_law ht))
  unfold steadyState
  rw [hn, setIntegral_congr_fun measurableSet_Ioi m.intensity_law]
  exact perrin_equation r₀ m.intensity_pos m.lifetime_pos m.correlation_pos

theorem linear_perrin_plot {I₀ r₀ τ θ : ℝ} (hI : 0 < I₀) (hr : r₀ ≠ 0)
    (hτ : 0 < τ) (hθ : 0 < θ) :
    1 / steadyState (decay I₀ τ) (decay r₀ θ) = (1 / r₀) * (1 + τ / θ) := by
  rw [perrin_equation r₀ hI hτ hθ]
  field_simp

/-- Stokes–Einstein–Debye rank-two rotational correlation time of a sphere.
Use the Boltzmann constant from the spectroscopy model. -/
def correlationTime (m : EinsteinCoefficients.ModelAssumptions) (η V T : ℝ) : ℝ :=
  η * V / (m.kB * T)

/-- Intensity normalization cancels, so the rotor signal uses unit initial intensity. -/
def rotorAnisotropy (m : EinsteinCoefficients.ModelAssumptions) (r₀ τ η V T : ℝ) : ℝ :=
  steadyState (decay 1 τ) (decay r₀ (correlationTime m η V T))

variable (m : EinsteinCoefficients.ModelAssumptions)
variable {r₀ τ η V T : ℝ}

theorem rotor_perrin (r₀ : ℝ) (hτ : 0 < τ) (hη : 0 < η) (hV : 0 < V) (hT : 0 < T) :
    rotorAnisotropy m r₀ τ η V T = r₀ / (1 + τ * m.kB * T / (η * V)) := by
  have hθ : 0 < correlationTime m η V T := div_pos (mul_pos hη hV) (mul_pos m.kB_pos hT)
  rw [rotorAnisotropy, perrin_equation r₀ one_pos hτ hθ, correlationTime, div_div_eq_mul_div]
  ring

theorem viscosity_strictMonoOn (hr : 0 < r₀) (hτ : 0 < τ) (hV : 0 < V) (hT : 0 < T) :
    StrictMonoOn (fun η => rotorAnisotropy m r₀ τ η V T) (Ioi 0) := by
  intro a ha b hb hab
  dsimp only
  rw [rotor_perrin m _ hτ ha hV hT, rotor_perrin m _ hτ hb hV hT]
  have hn := mul_pos (mul_pos hτ m.kB_pos) hT
  apply div_lt_div_of_pos_left hr (add_pos one_pos (div_pos hn (mul_pos hb hV)))
  exact add_lt_add_right (div_lt_div_of_pos_left hn (mul_pos ha hV) (mul_lt_mul_of_pos_right hab hV)) 1

theorem volume_strictMonoOn (hr : 0 < r₀) (hτ : 0 < τ) (hη : 0 < η) (hT : 0 < T) :
    StrictMonoOn (fun V => rotorAnisotropy m r₀ τ η V T) (Ioi 0) := by
  intro a ha b hb hab
  dsimp only
  rw [rotor_perrin m _ hτ hη ha hT, rotor_perrin m _ hτ hη hb hT]
  have hn := mul_pos (mul_pos hτ m.kB_pos) hT
  apply div_lt_div_of_pos_left hr (add_pos one_pos (div_pos hn (mul_pos hη hb)))
  exact add_lt_add_right (div_lt_div_of_pos_left hn (mul_pos hη ha) (mul_lt_mul_of_pos_left hab hη)) 1

theorem temperature_strictAntiOn (hr : 0 < r₀) (hτ : 0 < τ) (hη : 0 < η) (hV : 0 < V) :
    StrictAntiOn (fun T => rotorAnisotropy m r₀ τ η V T) (Ioi 0) := by
  intro a ha b hb hab
  dsimp only
  rw [rotor_perrin m _ hτ hη hV hb, rotor_perrin m _ hτ hη hV ha]
  have hk := mul_pos hτ m.kB_pos
  apply div_lt_div_of_pos_left hr (add_pos one_pos (div_pos (mul_pos hk ha) (mul_pos hη hV)))
  exact add_lt_add_right (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hab hk) (mul_pos hη hV)) 1

theorem lifetime_strictAntiOn (hr : 0 < r₀) (hη : 0 < η) (hV : 0 < V) (hT : 0 < T) :
    StrictAntiOn (fun τ => rotorAnisotropy m r₀ τ η V T) (Ioi 0) := by
  intro a ha b hb hab
  dsimp only
  rw [rotor_perrin m _ hb hη hV hT, rotor_perrin m _ ha hη hV hT]
  have hd := mul_pos hη hV
  apply div_lt_div_of_pos_left hr (add_pos one_pos (div_pos (mul_pos (mul_pos ha m.kB_pos) hT) hd))
  exact add_lt_add_right (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hab m.kB_pos) hT) hd) 1

theorem rigid_limit (r₀ : ℝ) (hτ : 0 < τ) (hV : 0 < V) (hT : 0 < T) :
    Tendsto (fun η => rotorAnisotropy m r₀ τ η V T) atTop (𝓝 r₀) := by
  have hz := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (τ * m.kB * T / V)
  have hd := hz.const_add 1
  have hl := (tendsto_const_nhds (x := r₀)).div hd (by simp)
  simp only [mul_zero, add_zero, div_one] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
  rw [rotor_perrin m _ hτ hη hV hT]
  simp only [Pi.div_apply]
  ring

theorem fast_tumbling_limit (r₀ : ℝ) (hτ : 0 < τ) (hV : 0 < V) (hT : 0 < T) :
    Tendsto (fun η => rotorAnisotropy m r₀ τ η V T) (𝓝[>] 0) (𝓝 0) := by
  have hn := mul_pos (mul_pos hτ m.kB_pos) hT
  have hc : ContinuousAt (fun η : ℝ => r₀ * (η * V) / (η * V + τ * m.kB * T)) 0 := by
    fun_prop (disch := simpa using hn.ne')
  have hl := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simp only [zero_mul, mul_zero, zero_add, zero_div] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with η hη
  rw [rotor_perrin m _ hτ hη hV hT]
  have hd : 0 < η * V := mul_pos hη hV
  rw [show 1 + τ * m.kB * T / (η * V) = (η * V + τ * m.kB * T) / (η * V) by
    rw [add_div, div_self hd.ne'], div_div_eq_mul_div]

end

theorem modelAssumptions_nonempty :
    Nonempty (ModelAssumptions (decay 1 1) (decay (2 / 5) 1) 1 (2 / 5) 1 1) :=
  ⟨⟨one_pos, one_pos, one_pos, fun _ _ => rfl, fun _ _ => rfl⟩⟩

end ChemPaperLib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy
