import ChemPaperLib.StatisticalMechanics.Equipartition
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Maxwell velocities and dilute hard-sphere kinetics

Velocities are measured in the rest frame of a classical monatomic gas. The
three Cartesian quadratic degrees of freedom have the same Boltzmann weight.
Radial integration induces the speed law. Molecular chaos gives independent
incoming velocities, and elastic scattering preserves their total kinetic energy.
Collision counts below distinguish projectile and target populations.
Reference: R. D. Present, Kinetic Theory of Gases (1958), Chapters 2-3.
-/

namespace ChemPaperLib.StatisticalMechanics.KineticTheory

noncomputable section
open MeasureTheory Real Set
open ChemPaperLib.StatisticalMechanics.Equipartition (gaussZ gaussZ_eq gaussZ_pos)

abbrev Velocity := EuclideanSpace ℝ (Fin 3)

/-- Coefficient of squared speed in the Boltzmann exponent. -/
def thermalCoeff (k T m : ℝ) : ℝ := m / (2 * k * T)

/-- Inverse product of the three Cartesian partition functions. -/
def amplitude (b : ℝ) : ℝ := (gaussZ b ^ 3)⁻¹

def velocityDensity (b : ℝ) (v : Velocity) : ℝ := amplitude b * exp (-b * ‖v‖ ^ 2)

/-- Density on the physical half-line, with a smooth extension for differentiation. -/
def speedDensity (b r : ℝ) : ℝ := (4 * π * amplitude b) * (r ^ 2 * exp (-b * r ^ 2))

def speedMoment (b : ℝ) (n : ℕ) : ℝ := ∫ r in Ioi (0 : ℝ), r ^ n * speedDensity b r

def entropy (f : Velocity → ℝ) : ℝ := -(∫ v, f v * log (f v))

structure ModelAssumptions where
  k : ℝ
  T : ℝ
  m : ℝ
  density : ℝ
  diameter : ℝ
  k_pos : 0 < k
  T_pos : 0 < T
  m_pos : 0 < m
  density_pos : 0 < density
  diameter_pos : 0 < diameter

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨1, 1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos, one_pos⟩⟩

private theorem amplitude_pos {b : ℝ} (hb : 0 < b) : 0 < amplitude b :=
  inv_pos.mpr (pow_pos (gaussZ_pos hb) _)

private theorem amplitude_eq {b : ℝ} (hb : 0 < b) :
    amplitude b = (√b / √π) ^ 3 := by
  rw [amplitude, gaussZ_eq hb, sqrt_div pi_pos.le, ← inv_pow, inv_div]

/-- The speed density is the radial marginal of the full velocity density. -/
theorem radial_reduction (b : ℝ) (g : ℝ → ℝ) :
    (∫ v : Velocity, g ‖v‖ * velocityDensity b v) =
      ∫ r in Ioi (0 : ℝ), g r * speedDensity b r := by
  unfold velocityDensity
  rw [integral_fun_norm_addHaar volume (fun r => g r * (amplitude b * exp (-b * r ^ 2)))]
  simp only [finrank_euclideanSpace_fin, Measure.real, EuclideanSpace.volume_ball_fin_three,
    ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ π * 4 / 3),
    nsmul_eq_mul, smul_eq_mul]
  norm_num only [Nat.reduceSub, Nat.cast_ofNat]
  rw [← integral_const_mul, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  unfold speedDensity
  ring

private theorem moment_gamma {b : ℝ} (hb : 0 < b) (n : ℕ) :
    speedMoment b n = (4 * π * amplitude b) *
      ((√b ^ (n + 3))⁻¹ * (1 / 2) * Gamma (((n : ℝ) + 3) / 2)) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := ((n + 2 : ℕ) : ℝ))
    two_pos (by exact_mod_cast (show (-1 : ℤ) < ((n + 2 : ℕ) : ℤ) by omega)) hb
  simp_rw [Real.rpow_natCast] at h
  simp only [Real.rpow_two, Nat.cast_add, Nat.cast_ofNat] at h
  rw [show (n : ℝ) + 2 + 1 = n + 3 by ring,
      show -((n : ℝ) + 3) / 2 = -((1/2) * ((n + 3 : ℕ) : ℝ)) by push_cast; ring,
      Real.rpow_neg hb.le, Real.rpow_mul_natCast hb.le, ← sqrt_eq_rpow] at h
  rw [← h, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  simp only [speedDensity, pow_add]
  ring

private theorem moment_zero {b : ℝ} (hb : 0 < b) : speedMoment b 0 = 1 := by
  rw [moment_gamma hb, amplitude_eq hb]
  norm_num only [Nat.cast_zero, zero_add, Nat.reduceAdd]
  rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Gamma_one_half_eq]
  field_simp [(sqrt_pos.2 hb).ne', (sqrt_pos.2 pi_pos).ne']
  nlinarith [sq_sqrt pi_pos.le]

theorem speedDensity_normalized {b : ℝ} (hb : 0 < b) :
    ∫ r in Ioi (0 : ℝ), speedDensity b r = 1 := by
  simpa [speedMoment] using moment_zero hb

theorem velocityDensity_normalized {b : ℝ} (hb : 0 < b) :
    ∫ v : Velocity, velocityDensity b v = 1 := by
  simpa using (radial_reduction b (fun _ => 1)).trans (by simpa using speedDensity_normalized hb)

private theorem elastic_pair_weight (b : ℝ) (v w v' w' : Velocity)
    (h : ‖v‖ ^ 2 + ‖w‖ ^ 2 = ‖v'‖ ^ 2 + ‖w'‖ ^ 2) :
    velocityDensity b v * velocityDensity b w = velocityDensity b v' * velocityDensity b w' := by
  simp only [velocityDensity, mul_mul_mul_comm (amplitude b) _ (amplitude b), ← exp_add, ← mul_add, h]

/-- Binary Boltzmann collision term. A scattering parameter and the incoming
pair determine the outgoing velocities. The kernel includes the relative flux. -/
def collisionOperator {S : Type*} [MeasurableSpace S] (angles : Measure S)
    (scatter : Velocity → Velocity → S → Velocity × Velocity)
    (kernel : Velocity → Velocity → S → ℝ) (f : Velocity → ℝ) (v : Velocity) : ℝ :=
  ∫ w : Velocity, ∫ s, kernel v w s *
    (f (scatter v w s).1 * f (scatter v w s).2 - f v * f w) ∂angles

/-- Elastic energy conservation gives detailed balance pointwise, hence a
stationary Maxwell density for every binary collision kernel. -/
theorem maxwell_stationary {S : Type*} [MeasurableSpace S] (angles : Measure S)
    (scatter : Velocity → Velocity → S → Velocity × Velocity)
    (helastic : ∀ v w s, ‖v‖ ^ 2 + ‖w‖ ^ 2 =
      ‖(scatter v w s).1‖ ^ 2 + ‖(scatter v w s).2‖ ^ 2)
    (kernel : Velocity → Velocity → S → ℝ) (b : ℝ) (v : Velocity) :
    collisionOperator angles scatter kernel (velocityDensity b) v = 0 := by
  simp [collisionOperator, fun w s => (elastic_pair_weight b v w _ _ (helastic v w s)).symm]

private theorem first_moment {b : ℝ} (hb : 0 < b) : speedMoment b 1 = 2 / (√π * √b) := by
  rw [moment_gamma hb, amplitude_eq hb]
  norm_num only [Nat.cast_one, Nat.reduceAdd]
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Gamma_add_one one_ne_zero, Gamma_one]
  field_simp [(sqrt_pos.2 hb).ne', (sqrt_pos.2 pi_pos).ne']
  nlinarith [sq_sqrt pi_pos.le]

private theorem second_moment {b : ℝ} (hb : 0 < b) : speedMoment b 2 = 3 / (2 * b) := by
  rw [moment_gamma hb, amplitude_eq hb]
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd]
  rw [show (5 : ℝ) / 2 = (1 / 2 + 1) + 1 by norm_num,
    Gamma_add_one (by norm_num : (1/2 + 1 : ℝ) ≠ 0),
    Gamma_add_one (by norm_num : (1/2 : ℝ) ≠ 0), Gamma_one_half_eq]
  field_simp [(sqrt_pos.2 hb).ne', (sqrt_pos.2 pi_pos).ne', hb.ne']
  rw [sq_sqrt hb.le, sq_sqrt pi_pos.le]
  ring

private theorem thermal_pos {k T m : ℝ} (hk : 0 < k) (hT : 0 < T) (hm : 0 < m) :
    0 < thermalCoeff k T m := div_pos hm (by positivity)

theorem meanSpeed_eq {k T m : ℝ} (hk : 0 < k) (hT : 0 < T) (hm : 0 < m) :
    speedMoment (thermalCoeff k T m) 1 = √(8 * k * T / (π * m)) := by
  have hb := thermal_pos hk hT hm
  rw [first_moment hb, eq_comm, sqrt_eq_iff_eq_sq (by positivity) (by positivity),
    div_pow, mul_pow, sq_sqrt pi_pos.le, sq_sqrt hb.le, thermalCoeff]
  field_simp
  ring

theorem meanSquareSpeed_eq {k T m : ℝ} (hk : 0 < k) (hT : 0 < T) (hm : 0 < m) :
    speedMoment (thermalCoeff k T m) 2 = 3 * k * T / m := by
  rw [second_moment (thermal_pos hk hT hm), thermalCoeff]
  field_simp

theorem rmsSpeed_eq {k T m : ℝ} (hk : 0 < k) (hT : 0 < T) (hm : 0 < m) :
    √(speedMoment (thermalCoeff k T m) 2) = √(3 * k * T / m) :=
  congrArg sqrt (meanSquareSpeed_eq hk hT hm)

/-- The radial derivative factors into a positive prefactor and one sign change. -/
theorem speedDensity_hasDerivAt (b r : ℝ) :
    HasDerivAt (speedDensity b)
      ((4 * π * amplitude b) * (2 * r * exp (-b * r ^ 2)) * (1 - b * r ^ 2)) r := by
  have hs := (hasDerivAt_id r).pow 2
  convert (hs.mul ((hs.const_mul (-b)).exp)).const_mul (4 * π * amplitude b) using 1 <;>
    first | rfl | (simp; ring)

/-- The positive critical point is the unique global maximizer on physical speeds. -/
theorem mostProbableSpeed_unique {k T m : ℝ} (hk : 0 < k) (hT : 0 < T) (hm : 0 < m) :
    let b := thermalCoeff k T m
    let p := √(2 * k * T / m)
    HasDerivAt (speedDensity b) 0 p ∧
      ∀ r : ℝ, 0 ≤ r → r ≠ p → speedDensity b r < speedDensity b p := by
  dsimp only
  let b := thermalCoeff k T m
  let p := √(2 * k * T / m)
  have hb : 0 < b := thermal_pos hk hT hm
  have hp : 0 < p := sqrt_pos.2 (by positivity)
  have hbp : b * p ^ 2 = 1 := by
    dsimp [b, p, thermalCoeff]
    rw [sq_sqrt (by positivity)]
    field_simp
  have hA := amplitude_pos hb
  have hc : Continuous (speedDensity b) := continuous_iff_continuousAt.mpr
    (fun r => (speedDensity_hasDerivAt b r).continuousAt)
  refine ⟨?_, ?_⟩
  · simpa only [hbp, sub_self, mul_zero] using speedDensity_hasDerivAt b p
  intro r hr hne
  rcases lt_or_gt_of_ne hne with h | h
  · apply strictMonoOn_of_deriv_pos (convex_Icc 0 p) hc.continuousOn _ ⟨hr, h.le⟩ ⟨hp.le, le_rfl⟩ h
    intro x hx
    rw [interior_Icc] at hx
    rw [(speedDensity_hasDerivAt b x).deriv]
    have hsq : x ^ 2 < p ^ 2 := by nlinarith [hx.1, hx.2, sq_pos_of_pos (sub_pos.mpr hx.2)]
    have hpos : 0 < 1 - b * x ^ 2 := by linarith [mul_lt_mul_of_pos_left hsq hb]
    have hx0 := hx.1
    positivity
  · apply strictAntiOn_of_deriv_neg (convex_Ici p) hc.continuousOn _ (le_refl p) h.le h
    intro x hx
    rw [interior_Ici] at hx
    have hxp : p < x := hx
    have hx0 := hp.trans hxp
    have hsq : p ^ 2 < x ^ 2 := by nlinarith [sq_pos_of_pos (sub_pos.mpr hxp)]
    rw [(speedDensity_hasDerivAt b x).deriv]
    apply mul_neg_of_pos_of_neg (by positivity)
    linarith [mul_lt_mul_of_pos_left hsq hb]

theorem meanToMode_ratio {k T m : ℝ} (hk : 0 < k) (hT : 0 < T) (hm : 0 < m) :
    speedMoment (thermalCoeff k T m) 1 = (2 / √π) * √(2 * k * T / m) := by
  rw [meanSpeed_eq hk hT hm, sqrt_eq_iff_eq_sq (by positivity) (by positivity),
    mul_pow, div_pow, sq_sqrt pi_pos.le, sq_sqrt (by positivity)]
  ring

theorem characteristicSpeeds_ordered {k T m : ℝ} (hk : 0 < k) (hT : 0 < T) (hm : 0 < m) :
    let b := thermalCoeff k T m
    √(2 * k * T / m) < speedMoment b 1 ∧ speedMoment b 1 < √(speedMoment b 2) := by
  dsimp only
  rw [meanSpeed_eq hk hT hm, rmsSpeed_eq hk hT hm]
  constructor <;> apply sqrt_lt_sqrt (by positivity)
  · rw [div_lt_div_iff₀ hm (mul_pos pi_pos hm)]
    nlinarith [mul_pos (sub_pos.mpr pi_lt_four) (mul_pos (mul_pos hk hT) hm)]
  · rw [div_lt_div_iff₀ (mul_pos pi_pos hm) hm]
    nlinarith [mul_pos (sub_pos.mpr pi_gt_three) (mul_pos (mul_pos hk hT) hm),
      mul_pos (mul_pos hk hT) hm]

private theorem log_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * log y + x - y ≤ x * log x := by
  rcases hx.eq_or_lt with h | h
  · simp [← h, hy.le]
  have hl := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos hy h)) hx
  rw [log_div hy.ne' h.ne', sub_mul, sub_mul, div_mul_cancel₀ _ h.ne', one_mul] at hl
  linarith

private theorem cross_entropy_integral {f : Velocity → ℝ} {b : ℝ} (hb : 0 < b)
    (hf : Integrable f) (he : Integrable (fun v => ‖v‖ ^ 2 * f v)) :
    Integrable (fun v => f v * log (velocityDensity b v)) ∧
    (∫ v, f v * log (velocityDensity b v)) =
      log (amplitude b) * (∫ v, f v) - b * (∫ v, ‖v‖ ^ 2 * f v) := by
  have h : (fun v => f v * log (velocityDensity b v)) =
      fun v => log (amplitude b) * f v - b * (‖v‖ ^ 2 * f v) := by
    funext v
    rw [velocityDensity, log_mul (amplitude_pos hb).ne' (exp_pos _).ne', log_exp]
    ring
  rw [h]
  exact ⟨(hf.const_mul _).sub (he.const_mul _), by
    rw [integral_sub (hf.const_mul _) (he.const_mul _), integral_const_mul, integral_const_mul]⟩

/-- Gibbs' entropy bound for all densities with the same mass and kinetic energy. -/
theorem entropy_maximal {b : ℝ} (hb : 0 < b) (f : Velocity → ℝ)
    (hf : Integrable f) (hn : ∀ᵐ v, 0 ≤ f v) (hmass : ∫ v, f v = 1)
    (he : Integrable (fun v => ‖v‖ ^ 2 * f v))
    (henergy : (∫ v, ‖v‖ ^ 2 * f v) = 3 / (2 * b))
    (hs : Integrable (fun v => f v * log (f v))) : entropy f ≤ entropy (velocityDensity b) := by
  let M := velocityDensity b
  have hM : (∫ v, M v) = 1 := velocityDensity_normalized hb
  have hE : (∫ v, ‖v‖ ^ 2 * M v) = 3 / (2 * b) :=
    (radial_reduction b (fun r => r ^ 2)).trans (second_moment hb)
  have hMi : Integrable M := .of_integral_ne_zero (hM ▸ one_ne_zero)
  have hEi : Integrable (fun v => ‖v‖ ^ 2 * M v) :=
    .of_integral_ne_zero (hE ▸ (by positivity))
  obtain ⟨hcross, hval⟩ := cross_entropy_integral hb hf he
  have hmax := (cross_entropy_integral hb hMi hEi).2
  have hbound := integral_mono_ae ((hcross.add hf).sub hMi) hs (by
    filter_upwards [hn] with v hv
    exact log_tangent hv (mul_pos (amplitude_pos hb) (exp_pos _)))
  change (∫ v, (f v * log (M v) + f v) - M v) ≤ _ at hbound
  rw [integral_sub (f := fun v => f v * log (M v) + f v) (hcross.add hf) hMi,
    integral_add (f := fun v => f v * log (M v)) hcross hf, hmass, hM] at hbound
  unfold entropy
  change -(∫ v, f v * log (f v)) ≤ -(∫ v, M v * log (velocityDensity b v))
  rw [hmax, hM, hE]
  dsimp only [M] at hbound
  rw [hval, hmass, henergy] at hbound
  linarith

/-- Density of the difference of two independent velocities. -/
def relativeDensity (b : ℝ) (u : Velocity) : ℝ :=
  ∫ w : Velocity, velocityDensity b w * velocityDensity b (w - u)

/-- Completing the square in the collision pair gives the reduced-mass Maxwell law. -/
theorem relativeVelocityDensity_eq {b : ℝ} (hb : 0 < b) (u : Velocity) :
    relativeDensity b u = velocityDensity (b / 2) u := by
  have hc : amplitude b * amplitude b = amplitude (b / 2) * amplitude (2 * b) := by
    rw [amplitude_eq hb, amplitude_eq (half_pos hb), amplitude_eq (by positivity : 0 < 2 * b),
      sqrt_div hb.le, sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
  have hshift (w : Velocity) :
      ‖w‖ ^ 2 + ‖w - u‖ ^ 2 = 2 * ‖w - (1 / 2 : ℝ) • u‖ ^ 2 + ‖u‖ ^ 2 / 2 := by
    simp only [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))]
    ring
  calc
    _ = ∫ w : Velocity, velocityDensity (b / 2) u *
        velocityDensity (2 * b) (w - (1/2 : ℝ) • u) := by
      apply integral_congr_ae
      filter_upwards with w
      simp only [velocityDensity, mul_mul_mul_comm (amplitude _) _ (amplitude _), hc, ← exp_add]
      congr 2
      linarith [congrArg (fun s => -b * s) (hshift w)]
    _ = _ := by
      rw [integral_const_mul, integral_sub_right_eq_self (velocityDensity (2*b)),
        velocityDensity_normalized (by positivity), mul_one]

/-- Expected collisions per unit volume and time from the volume swept out by a
hard sphere per unit time. The two number densities count distinguishable populations. -/
def collisionRate (b nA nB diameter : ℝ) : ℝ :=
  let area := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) diameter)
  ∫ u : Velocity, nA * (nB * (area * ‖u‖)) * relativeDensity b u

theorem collisionFrequency_eq {b : ℝ} (hb : 0 < b) (nA nB : ℝ) {diameter : ℝ}
    (hd : 0 ≤ diameter) :
    collisionRate b nA nB diameter =
      nA * nB * (π * diameter ^ 2) * speedMoment (b / 2) 1 := by
  unfold collisionRate speedMoment
  simp only [Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hd, ENNReal.toReal_ofReal pi_pos.le]
  simp_rw [relativeVelocityDensity_eq hb]
  rw [← radial_reduction]
  simp only [pow_one]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  ring

/-- Mean distance traveled per collision for a tagged molecule in an identical gas. -/
def meanFreePath (b n diameter : ℝ) : ℝ := speedMoment b 1 / collisionRate b 1 n diameter

theorem meanFreePath_eq {b n diameter : ℝ} (hb : 0 < b) (hn : 0 < n) (hd : 0 < diameter) :
    meanFreePath b n diameter = 1 / (√2 * n * (π * diameter ^ 2)) := by
  rw [meanFreePath, collisionFrequency_eq hb _ _ hd.le, first_moment hb, first_moment (half_pos hb),
    sqrt_div hb.le]
  field_simp

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    let b := thermalCoeff M.k M.T M.m
    (∫ v : Velocity, velocityDensity b v) = 1 ∧
      meanFreePath b M.density M.diameter = 1 / (√2 * M.density * (π * M.diameter ^ 2)) ∧
      0 < meanFreePath b M.density M.diameter := by
  have hb := thermal_pos M.k_pos M.T_pos M.m_pos
  have hpath := meanFreePath_eq hb M.density_pos M.diameter_pos
  refine ⟨velocityDensity_normalized hb, hpath, ?_⟩
  rw [hpath]
  exact one_div_pos.mpr (mul_pos (mul_pos (sqrt_pos.2 two_pos) M.density_pos)
    (mul_pos pi_pos (pow_pos M.diameter_pos 2)))

end
end ChemPaperLib.StatisticalMechanics.KineticTheory
