import ChemPaperLib.Kinetics.ArrheniusLaw
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Hard-sphere collision theory and the steric factor

For two distinct species in a dilute gas, the collision frequency per unit volume is the integral
of the velocity-resolved collision flux divided by the zeroth moment of the Maxwell–Boltzmann
speed weight. Its first and zeroth moments give the mean relative speed. With a fixed hard-sphere
cross section, the resulting bimolecular rate coefficient scales with the square root of temperature.

An independent exponential energy distribution along the reaction coordinate gives the Boltzmann
tail above a nonnegative threshold. The steric factor compares observed and collision-theory
prefactors. It is at most one when the reactive cross section is bounded by the geometric cross
section. The model excludes explicit orientational dynamics, long-range forces and resonances.
-/

namespace ChemPaperLib.Kinetics.CollisionTheory

noncomputable section
open MeasureTheory

/-- Reduced mass of two structureless species. -/
def reducedMass (m1 m2 : ℝ) : ℝ := m1 * m2 / (m1 + m2)

/-- Unnormalised Maxwell-Boltzmann weight of the relative speed `v`, namely the three-dimensional
speed density with the normalisation dropped. -/
noncomputable def relativeSpeedWeight (k T mu v : ℝ) : ℝ :=
  v ^ 2 * Real.exp (-(mu * v ^ 2) / (2 * k * T))

/-- Zeroth moment of the relative-speed weight. -/
noncomputable def speedMoment0 (k T mu : ℝ) : ℝ :=
  ∫ v in Set.Ioi (0 : ℝ), relativeSpeedWeight k T mu v

/-- First moment of the relative-speed weight. -/
noncomputable def speedMoment1 (k T mu : ℝ) : ℝ :=
  ∫ v in Set.Ioi (0 : ℝ), v * relativeSpeedWeight k T mu v

/-- Mean relative speed of the Maxwell-Boltzmann distribution, the ratio of the first and zeroth
speed moments. -/
noncomputable def meanRelativeSpeed (k T mu : ℝ) : ℝ :=
  speedMoment1 k T mu / speedMoment0 k T mu

/-- Hard-sphere collision cross section of diameter `d`. -/
noncomputable def hardSphereCrossSection (d : ℝ) : ℝ := Real.pi * d ^ 2

/-- Flux of particles of density `n` through a cross section `sigma` at speed `v`. -/
def collisionFlux (n sigma v : ℝ) : ℝ := n * sigma * v

/-- Velocity-resolved microscopic collision flux: encounters per unit volume and time of two
species at relative speed `v`, weighted by the relative-speed distribution. -/
noncomputable def velocityResolvedCollisionFlux (k T mu sigma nA nB : ℝ) (v : ℝ) : ℝ :=
  nA * nB * (sigma * v) * relativeSpeedWeight k T mu v

/-- Hard-sphere encounters per unit volume and time: the velocity-resolved microscopic collision
flux integrated over the relative-speed distribution and normalised by its zeroth moment. -/
noncomputable def collisionFrequency (k T mu sigma nA nB : ℝ) : ℝ :=
  (∫ v in Set.Ioi (0 : ℝ), velocityResolvedCollisionFlux k T mu sigma nA nB v) /
    speedMoment0 k T mu

/-- Bimolecular rate coefficient predicted by hard-sphere collision theory. -/
noncomputable def rateCoefficient (k T mu sigma : ℝ) : ℝ :=
  sigma * meanRelativeSpeed k T mu

/-- Boltzmann probability that the energy available along the reactive coordinate exceeds the
threshold `Ea`. -/
noncomputable def reactionProbability (k T Ea : ℝ) : ℝ :=
  ∫ E in Set.Ioi Ea, (1 / (k * T)) * Real.exp (-(E / (k * T)))

/-- Rate coefficient of a reaction with threshold energy `Ea`, the collision rate weighted by the
Boltzmann tail above threshold. -/
noncomputable def thresholdRateCoefficient (k T mu sigma Ea : ℝ) : ℝ :=
  rateCoefficient k T mu sigma * reactionProbability k T Ea

/-- Ratio of the observed pre-exponential factor to the collision-theory prediction. -/
def stericFactor (kObs kColl : ℝ) : ℝ := kObs / kColl

/-- Data for a dilute gas of two hard-sphere species. -/
structure ModelAssumptions where
  k : ℝ
  k_pos : 0 < k
  T : ℝ
  T_pos : 0 < T
  mu : ℝ
  mu_pos : 0 < mu
  sigma : ℝ
  sigma_pos : 0 < sigma
  nA : ℝ
  nA_pos : 0 < nA
  nB : ℝ
  nB_pos : 0 < nB

theorem reducedMass_pos {m1 m2 : ℝ} (h1 : 0 < m1) (h2 : 0 < m2) :
    0 < reducedMass m1 m2 := by
  exact div_pos (mul_pos h1 h2) (add_pos h1 h2)

theorem reducedMass_symm (m1 m2 : ℝ) : reducedMass m1 m2 = reducedMass m2 m1 := by
  simp only [reducedMass, mul_comm m1 m2, add_comm m1 m2]

theorem reducedMass_lt_left {m1 m2 : ℝ} (h1 : 0 < m1) (h2 : 0 < m2) :
    reducedMass m1 m2 < m1 := by
  apply (div_lt_iff₀ (add_pos h1 h2)).2
  rw [mul_add]
  exact lt_add_of_pos_left _ (mul_pos h1 h1)

private theorem gaussianSpeedMoment (n : ℕ) {b : ℝ} (hb : 0 < b) :
    (∫ v in Set.Ioi (0 : ℝ), v ^ n * Real.exp (-b * v ^ 2)) =
      b ^ (-((n : ℝ) + 1) / 2) * (1 / 2) * Real.Gamma (((n : ℝ) + 1) / 2) := by
  simpa only [Real.rpow_natCast, Real.rpow_two] using
    integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := n) two_pos ((by norm_num : (-1 : ℝ) < 0).trans_le n.cast_nonneg) hb

theorem meanRelativeSpeed_eq_closedForm {k T mu : ℝ} (hk : 0 < k) (hT : 0 < T) (hmu : 0 < mu) :
    meanRelativeSpeed k T mu = Real.sqrt (8 * k * T / (Real.pi * mu)) := by
  let b := mu / (2 * k * T)
  have hb : 0 < b := div_pos hmu (by positivity)
  have hw (v : ℝ) : relativeSpeedWeight k T mu v = v ^ 2 * Real.exp (-b * v ^ 2) := by
    unfold relativeSpeedWeight b
    ring_nf
  -- The weight already contains a factor of v², so its two moments use powers 2 and 3.
  have h0 := gaussianSpeedMoment 2 hb
  have h1 := gaussianSpeedMoment 3 hb
  have harg : ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 := by norm_num
  have hexp : (-((2 : ℝ) + 1)) / 2 = -(1 / 2 + 1) := by norm_num
  simp only [Nat.cast_ofNat, harg, hexp, Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Real.Gamma_one_half_eq, Real.rpow_neg hb.le, Real.rpow_add_one hb.ne', ← Real.sqrt_eq_rpow] at h0
  norm_num [Real.rpow_neg hb.le] at h1
  simp only [← neg_mul] at h1
  have hweight (v : ℝ) : v * relativeSpeedWeight k T mu v = v ^ 3 * Real.exp (-b * v ^ 2) := by
    rw [hw]
    ring
  have hscale : 8 * k * T / (Real.pi * mu) = 4 / (Real.pi * b) := by
    dsimp [b]
    field_simp
    ring
  rw [meanRelativeSpeed, speedMoment0, speedMoment1]
  simp_rw [hweight, hw]
  rw [h0, h1, hscale, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_mul Real.pi_pos.le]
  norm_num
  field_simp [hb.ne', (Real.sqrt_pos.2 hb).ne', (Real.sqrt_pos.2 Real.pi_pos).ne']
  nlinarith [Real.sq_sqrt hb.le]

theorem meanRelativeSpeed_pos {k T mu : ℝ} (hk : 0 < k) (hT : 0 < T) (hmu : 0 < mu) :
    0 < meanRelativeSpeed k T mu := by
  rw [meanRelativeSpeed_eq_closedForm hk hT hmu]
  positivity

theorem meanRelativeSpeed_scaling {k T mu c : ℝ} (hk : 0 < k) (hT : 0 < T) (hmu : 0 < mu)
    (hc : 0 < c) :
    meanRelativeSpeed k (c * T) mu = Real.sqrt c * meanRelativeSpeed k T mu := by
  rw [meanRelativeSpeed_eq_closedForm hk (mul_pos hc hT) hmu, meanRelativeSpeed_eq_closedForm hk hT hmu,
    ← Real.sqrt_mul hc.le]
  congr 1
  ring

/-- Pulling the density and cross-section prefactor out of the velocity-resolved flux integral
leaves the first moment of the relative-speed weight divided by its zeroth moment. -/
theorem collisionFrequency_eq_velocityIntegral {k T mu sigma nA nB : ℝ} :
    collisionFrequency k T mu sigma nA nB =
      nA * nB * sigma * speedMoment1 k T mu / speedMoment0 k T mu := by
  have hflux (v : ℝ) : velocityResolvedCollisionFlux k T mu sigma nA nB v =
      (nA * nB * sigma) * (v * relativeSpeedWeight k T mu v) := by
    simp only [velocityResolvedCollisionFlux, mul_assoc]
  simp only [collisionFrequency, hflux, integral_const_mul, speedMoment1]

/-- The integrated collision flux collapses to number densities times cross section times mean
relative speed. -/
theorem collisionFrequency_eq_density_mul_flux (k T mu sigma nA nB : ℝ) :
    collisionFrequency k T mu sigma nA nB =
      nA * nB * sigma * meanRelativeSpeed k T mu := by
  rw [collisionFrequency_eq_velocityIntegral, meanRelativeSpeed, mul_div_assoc]

theorem collisionFrequency_symm (k T mu sigma nA nB : ℝ) :
    collisionFrequency k T mu sigma nA nB = collisionFrequency k T mu sigma nB nA := by
  simp only [collisionFrequency_eq_density_mul_flux, mul_comm nA nB]

theorem collisionFrequency_linear_in_density {k T mu sigma nA nB c : ℝ} :
    collisionFrequency k T mu sigma (c * nA) nB = c * collisionFrequency k T mu sigma nA nB := by
  simp only [collisionFrequency_eq_density_mul_flux, mul_assoc]

theorem rateCoefficient_strictMono_temperature {k mu sigma T1 T2 : ℝ} (hk : 0 < k) (hmu : 0 < mu)
    (hsigma : 0 < sigma) (hT1 : 0 < T1) (hT : T1 < T2) :
    rateCoefficient k T1 mu sigma < rateCoefficient k T2 mu sigma := by
  unfold rateCoefficient
  rw [meanRelativeSpeed_eq_closedForm hk hT1 hmu, meanRelativeSpeed_eq_closedForm hk (hT1.trans hT) hmu]
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by positivity)
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hT (by positivity)) (mul_pos Real.pi_pos hmu))) hsigma

private theorem exponentialTailIntegral {k T : ℝ} (hk : 0 < k) (hT : 0 < T) (Ea : ℝ) :
    reactionProbability k T Ea = Real.exp (-(Ea / (k * T))) := by
  let a := (k * T)⁻¹
  have ha : 0 < a := inv_pos.mpr (mul_pos hk hT)
  have hexp (E : ℝ) : -(E / (k * T)) = -a * E := by
    dsimp [a]
    ring
  simp only [reactionProbability, one_div, hexp, integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos ha)]
  change a * (-Real.exp (-a * Ea) / -a) = Real.exp (-a * Ea)
  field_simp [ha.ne']

/-- For a nonnegative threshold, the Boltzmann tail gives its exceedance probability. -/
theorem reactionProbability_eq {k T Ea : ℝ} (hk : 0 < k) (hT : 0 < T) (hEa : 0 ≤ Ea) :
    reactionProbability k T Ea = Real.exp (-(Ea / (k * T))) := by
  lift Ea to NNReal using hEa
  exact exponentialTailIntegral hk hT Ea

theorem thresholdRateCoefficient_eq {k T mu sigma Ea : ℝ} (hk : 0 < k) (hT : 0 < T)
    (hmu : 0 < mu) :
    thresholdRateCoefficient k T mu sigma Ea =
      sigma * Real.sqrt (8 * k * T / (Real.pi * mu)) * Real.exp (-(Ea / (k * T))) := by
  rw [thresholdRateCoefficient, rateCoefficient, meanRelativeSpeed_eq_closedForm hk hT hmu,
    exponentialTailIntegral hk hT]

theorem stericFactor_le_one_of_crossSection_le {k T mu sigmaReact sigmaGeom : ℝ} (hk : 0 < k)
    (hT : 0 < T) (hmu : 0 < mu) (hreact : 0 < sigmaReact) (hle : sigmaReact ≤ sigmaGeom) :
    stericFactor (rateCoefficient k T mu sigmaReact) (rateCoefficient k T mu sigmaGeom) ≤ 1 := by
  have hv := meanRelativeSpeed_pos hk hT hmu
  apply (div_le_one (mul_pos (hreact.trans_le hle) hv)).2
  exact mul_le_mul_of_nonneg_right hle hv.le

theorem stericFactor_of_arrhenius {A1 A2 Ea R T : ℝ} (h2 : A2 ≠ 0) :
    stericFactor (ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius A1 Ea R T)
        (ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius A2 Ea R T) = A1 / A2 := by
  unfold stericFactor ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius
  field_simp [h2, Real.exp_ne_zero]

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    0 < meanRelativeSpeed M.k M.T M.mu ∧
      0 < rateCoefficient M.k M.T M.mu M.sigma ∧
      0 < collisionFrequency M.k M.T M.mu M.sigma M.nA M.nB ∧
      meanRelativeSpeed M.k M.T M.mu = Real.sqrt (8 * M.k * M.T / (Real.pi * M.mu)) ∧
      thresholdRateCoefficient M.k M.T M.mu M.sigma 0 =
        M.sigma * Real.sqrt (8 * M.k * M.T / (Real.pi * M.mu)) := by
  have hv := meanRelativeSpeed_pos M.k_pos M.T_pos M.mu_pos
  refine ⟨hv, mul_pos M.sigma_pos hv, ?_, meanRelativeSpeed_eq_closedForm M.k_pos M.T_pos M.mu_pos, ?_⟩
  · rw [collisionFrequency_eq_density_mul_flux]
    exact mul_pos (mul_pos (mul_pos M.nA_pos M.nB_pos) M.sigma_pos) hv
  · simp [thresholdRateCoefficient_eq M.k_pos M.T_pos M.mu_pos]

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one,
    1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one⟩⟩

end
end ChemPaperLib.Kinetics.CollisionTheory
