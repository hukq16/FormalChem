import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import ChemPaperLib.StatisticalMechanics.Equipartition
import ChemPaperLib.StatisticalMechanics.RandomWalkDiffusion

/-!
# Stokes–Einstein diffusion

For an isolated sphere in a Newtonian fluid, the ratio of the positional variance
to the relaxation time in a harmonic trap determines the diffusion coefficient.
The trap stiffness cancels from this ratio. Isotropy gives the same mean square
displacement along each of the three Cartesian axes.

The equilibrium Boltzmann density has zero drift–diffusion flux at a point of
nonzero force precisely when the Einstein relation holds. Stokes friction then
identifies this diffusivity with the trap result. The free heat kernel realizes
the per-axis displacement as a second moment.
-/

namespace ChemPaperLib.PolymerAndSoftMatter.StokesEinstein

noncomputable section

/-- Positive thermal, hydrodynamic, and trap parameters for a Brownian sphere. -/
structure ModelAssumptions where
  k : ℝ
  k_pos : 0 < k
  T : ℝ
  T_pos : 0 < T
  eta : ℝ
  eta_pos : 0 < eta
  a : ℝ
  a_pos : 0 < a
  kappa : ℝ
  kappa_pos : 0 < kappa

/-- Stokes friction coefficient of a sphere of radius `a` in a fluid of viscosity `eta`. -/
def dragCoefficient (eta a : ℝ) : ℝ := 6 * Real.pi * eta * a

/-- Magnitude of the Stokes drag on a sphere moving at speed `v`. -/
def stokesDrag (eta a v : ℝ) : ℝ := dragCoefficient eta a * v

/-- Mechanical mobility, the terminal velocity per unit applied force. -/
def mobility (eta a : ℝ) : ℝ := 1 / dragCoefficient eta a

/-- Equilibrium positional variance along one axis in a harmonic trap of stiffness `kappa`. -/
def trapVariance (k T kappa : ℝ) : ℝ := k * T / kappa

/-- Overdamped relaxation time of the trapped particle. -/
def relaxationTime (eta a kappa : ℝ) : ℝ := dragCoefficient eta a / kappa

/-- Diffusion coefficient obtained from the ratio of stationary variance to relaxation time. -/
def diffusionCoefficient (k T eta a kappa : ℝ) : ℝ :=
  trapVariance k T kappa / relaxationTime eta a kappa

/-- Mean square displacement along one Cartesian axis after time `t`. -/
def perAxisMSD (D t : ℝ) : ℝ := 2 * D * t

/-- Mean square displacement summed over the three Cartesian axes. -/
def meanSquareDisplacement (D t : ℝ) : ℝ := ∑ _ : Fin 3, perAxisMSD D t

/-- Time at which the mean square displacement reaches `r ^ 2`. -/
def diffusionTime (D r : ℝ) : ℝ := r ^ 2 / (6 * D)

/-- Hydrodynamic radius inferred from a measured diffusion coefficient. -/
def einsteinRadius (k T eta D : ℝ) : ℝ := k * T / (6 * Real.pi * eta * D)

theorem stokesDrag_pos {eta a v : ℝ} (heta : 0 < eta) (ha : 0 < a) (hv : 0 < v) :
    0 < stokesDrag eta a v := by
  unfold stokesDrag dragCoefficient
  positivity

theorem terminalVelocity_eq_mobility_mul_force {eta a v F : ℝ} (heta : 0 < eta) (ha : 0 < a)
    (hbal : stokesDrag eta a v = F) : v = mobility eta a * F := by
  have hdrag : 0 < dragCoefficient eta a := by unfold dragCoefficient; positivity
  rw [← hbal, stokesDrag, mobility, ← mul_assoc, one_div_mul_cancel hdrag.ne', one_mul]

theorem mobility_pos {eta a : ℝ} (heta : 0 < eta) (ha : 0 < a) : 0 < mobility eta a := by
  unfold mobility dragCoefficient
  positivity

theorem diffusionCoefficient_pos {k T eta a kappa : ℝ} (hk : 0 < k) (hT : 0 < T) (heta : 0 < eta)
    (ha : 0 < a) (hkappa : 0 < kappa) : 0 < diffusionCoefficient k T eta a kappa := by
  unfold diffusionCoefficient trapVariance relaxationTime dragCoefficient
  positivity

/-- The Einstein relation follows by cancelling the trap stiffness in the fluctuation balance. -/
theorem einstein_relation {k T eta a kappa : ℝ} (hkappa : 0 < kappa) :
    diffusionCoefficient k T eta a kappa = mobility eta a * k * T := by
  unfold diffusionCoefficient trapVariance relaxationTime mobility
  rw [div_div_div_cancel_right₀ hkappa.ne', div_eq_mul_inv, one_div]
  ring

/-- The Einstein relation with the Stokes friction coefficient for a sphere. -/
theorem stokesEinstein {k T eta a kappa : ℝ} (hkappa : 0 < kappa) :
    diffusionCoefficient k T eta a kappa = k * T / (6 * Real.pi * eta * a) := by
  exact div_div_div_cancel_right₀ hkappa.ne' _ _

theorem meanSquareDisplacement_eq_six_mul_D_mul {D t : ℝ} :
    meanSquareDisplacement D t = 6 * D * t := by
  simp [meanSquareDisplacement, perAxisMSD]
  ring

theorem meanSquareDisplacement_strictMono_t {D t₁ t₂ : ℝ} (hD : 0 < D) (h : t₁ < t₂) :
    meanSquareDisplacement D t₁ < meanSquareDisplacement D t₂ := by
  simp only [meanSquareDisplacement_eq_six_mul_D_mul]
  exact mul_lt_mul_of_pos_left h (by positivity)

theorem diffusion_strictMono_T {k eta a T₁ T₂ kappa : ℝ} (hk : 0 < k) (heta : 0 < eta) (ha : 0 < a)
    (hkappa : 0 < kappa) (h : T₁ < T₂) :
    diffusionCoefficient k T₁ eta a kappa < diffusionCoefficient k T₂ eta a kappa := by
  simp only [stokesEinstein hkappa]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h hk) (by positivity)

theorem diffusion_strictAnti_radius {k T eta a₁ a₂ kappa : ℝ} (hk : 0 < k) (hT : 0 < T)
    (heta : 0 < eta) (h₁ : 0 < a₁) (h : a₁ < a₂) (hkappa : 0 < kappa) :
    diffusionCoefficient k T eta a₂ kappa < diffusionCoefficient k T eta a₁ kappa := by
  simp only [stokesEinstein hkappa]
  exact div_lt_div_of_pos_left (mul_pos hk hT) (by positivity) (mul_lt_mul_of_pos_left h (by positivity))

theorem diffusion_strictAnti_viscosity {k T eta₁ eta₂ a kappa : ℝ} (hk : 0 < k) (hT : 0 < T)
    (ha : 0 < a) (h₁ : 0 < eta₁) (h : eta₁ < eta₂) (hkappa : 0 < kappa) :
    diffusionCoefficient k T eta₂ a kappa < diffusionCoefficient k T eta₁ a kappa := by
  simp only [stokesEinstein hkappa]
  apply div_lt_div_of_pos_left (mul_pos hk hT) (by positivity)
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h (by positivity)) ha

theorem diffusionTime_pos {D r : ℝ} (hD : 0 < D) (hr : 0 < r) : 0 < diffusionTime D r := by
  unfold diffusionTime
  positivity

theorem diffusionTime_strictAnti_D {r D₁ D₂ : ℝ} (hr : 0 < r) (h₁ : 0 < D₁) (h : D₁ < D₂) :
    diffusionTime D₂ r < diffusionTime D₁ r := by
  unfold diffusionTime
  exact div_lt_div_of_pos_left (by positivity) (by positivity) (mul_lt_mul_of_pos_left h (by norm_num))

theorem einsteinRadius_identifies_radius {k T eta a kappa : ℝ} (hk : 0 < k) (hT : 0 < T)
    (heta : 0 < eta) (ha : 0 < a) (hkappa : 0 < kappa) :
    einsteinRadius k T eta (diffusionCoefficient k T eta a kappa) = a := by
  rw [einsteinRadius, stokesEinstein hkappa]
  field_simp

theorem einsteinRadius_strictAnti_D {k T eta D₁ D₂ : ℝ} (hk : 0 < k) (hT : 0 < T) (heta : 0 < eta)
    (h₁ : 0 < D₁) (h : D₁ < D₂) : einsteinRadius k T eta D₂ < einsteinRadius k T eta D₁ := by
  unfold einsteinRadius
  exact div_lt_div_of_pos_left (mul_pos hk hT) (by positivity) (mul_lt_mul_of_pos_left h (by positivity))

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    0 < mobility M.eta M.a ∧
      diffusionCoefficient M.k M.T M.eta M.a M.kappa = mobility M.eta M.a * M.k * M.T ∧
      0 < meanSquareDisplacement (diffusionCoefficient M.k M.T M.eta M.a M.kappa) 1 := by
  refine ⟨mobility_pos M.eta_pos M.a_pos, einstein_relation M.kappa_pos, ?_⟩
  rw [meanSquareDisplacement_eq_six_mul_D_mul, mul_one]
  exact mul_pos (by norm_num) (diffusionCoefficient_pos M.k_pos M.T_pos M.eta_pos M.a_pos M.kappa_pos)

open StatisticalMechanics MeasureTheory ProbabilityTheory

/-- Boltzmann equilibrium density in an external potential with amplitude `n0`. -/
def boltzmannDensity (n0 k T : ℝ) (U : ℝ → ℝ) (x : ℝ) : ℝ :=
  n0 * Real.exp (-(U x) / (k * T))

/-- One-dimensional diffusive flux plus drift under the force `-U'`. -/
def driftDiffusionFlux (D mob : ℝ) (U n : ℝ → ℝ) (x : ℝ) : ℝ :=
  -D * deriv n x - mob * deriv U x * n x

/-- The normalized Boltzmann second moment for a harmonic potential is the trap variance. -/
theorem trapVariance_of_equipartition {k T kappa : ℝ}
    (hk : 0 < k) (hT : 0 < T) (hkappa : 0 < kappa) :
    Equipartition.gaussMoment2 (kappa / (2 * k * T)) = trapVariance k T kappa := by
  rw [Equipartition.gaussMoment2_eq (by positivity), trapVariance]
  field_simp

/-- The overdamped force balance gives exponential relaxation from the initial position. -/
theorem overdampedTrap_solution_formula {eta a kappa : ℝ} {x : ℝ → ℝ}
    (heta : 0 < eta) (ha : 0 < a) (hkappa : 0 < kappa)
    (hode : ∀ t, HasDerivAt x (-(kappa / dragCoefficient eta a) * x t) t) (t : ℝ) :
    x t = x 0 * Real.exp (-t / relaxationTime eta a kappa) := by
  let τ := relaxationTime eta a kappa
  have hdrag : 0 < dragCoefficient eta a := by unfold dragCoefficient; positivity
  have hrate : 1 / τ = kappa / dragCoefficient eta a := by
    dsimp [τ, relaxationTime]
    field_simp
  have hder (s : ℝ) : HasDerivAt (fun u => x u * Real.exp (u / τ)) 0 s := by
    exact ((hode s).mul (((hasDerivAt_id s).div_const τ).exp)).congr_deriv (by
      dsimp
      rw [hrate]
      ring)
  have hconst := is_const_of_deriv_eq_zero (fun s => (hder s).differentiableAt)
    (fun s => (hder s).deriv) t 0
  simp only [zero_div, Real.exp_zero, mul_one] at hconst
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, eq_div_iff (Real.exp_pos _).ne']
  exact hconst

/-- For nonzero initial displacement the e-folding time is unique. -/
theorem overdampedTrap_relaxationTime_iff {eta a kappa t : ℝ} {x : ℝ → ℝ}
    (heta : 0 < eta) (ha : 0 < a) (hkappa : 0 < kappa) (hx0 : x 0 ≠ 0)
    (hode : ∀ s, HasDerivAt x (-(kappa / dragCoefficient eta a) * x s) s) :
    x t = x 0 * Real.exp (-1) ↔ t = relaxationTime eta a kappa := by
  have hτ : 0 < relaxationTime eta a kappa := by unfold relaxationTime dragCoefficient; positivity
  rw [overdampedTrap_solution_formula heta ha hkappa hode, mul_right_inj' hx0,
    Real.exp_injective.eq_iff, div_eq_iff hτ.ne']
  simp

/-- At a point of nonzero potential gradient the Boltzmann density has zero flux
exactly when the diffusivity and mobility satisfy the Einstein relation. -/
theorem einstein_relation_of_driftDiffusion_zeroFlux {D mob n0 k T x dU : ℝ} {U : ℝ → ℝ}
    (hn0 : 0 < n0) (hk : 0 < k) (hT : 0 < T)
    (hU : HasDerivAt U dU x) (hdU : dU ≠ 0) :
    driftDiffusionFlux D mob U (boltzmannDensity n0 k T U) x = 0 ↔ D = mob * k * T := by
  have hn : HasDerivAt (boltzmannDensity n0 k T U)
      (n0 * (Real.exp (-(U x) / (k * T)) * (-dU / (k * T)))) x :=
    ((hU.neg.div_const (k * T)).exp).const_mul n0
  have hflux : driftDiffusionFlux D mob U (boltzmannDensity n0 k T U) x =
      (D / (k * T) - mob) * dU * boltzmannDensity n0 k T U x := by
    unfold driftDiffusionFlux
    rw [hn.deriv, hU.deriv]
    unfold boltzmannDensity
    ring
  have hpos : 0 < boltzmannDensity n0 k T U x := mul_pos hn0 (Real.exp_pos _)
  rw [hflux]
  simp [hpos.ne', hdU, sub_eq_zero, div_eq_iff (mul_pos hk hT).ne', mul_assoc]

/-- Inserting the spherical Stokes mobility into the zero-flux relation identifies
the diffusivity with both the hydrodynamic formula and the trap measurement. -/
theorem stokesEinstein_of_zeroFlux_and_stokesDrag {D n0 k T eta a kappa x dU : ℝ} {U : ℝ → ℝ}
    (hn0 : 0 < n0) (hk : 0 < k) (hT : 0 < T) (heta : 0 < eta) (ha : 0 < a) (hkappa : 0 < kappa)
    (hU : HasDerivAt U dU x) (hdU : dU ≠ 0)
    (hflux : driftDiffusionFlux D (mobility eta a) U (boltzmannDensity n0 k T U) x = 0) :
    D = k * T / (6 * Real.pi * eta * a) ∧ D = diffusionCoefficient k T eta a kappa := by
  have hD := (einstein_relation_of_driftDiffusion_zeroFlux hn0 hk hT hU hdU).mp hflux
  have hstokes : D = k * T / (6 * Real.pi * eta * a) := by
    rw [hD, mobility, dragCoefficient]
    field_simp
  exact ⟨hstokes, hstokes.trans (stokesEinstein hkappa).symm⟩

/-- The free heat kernel has the per-axis MSD as its second moment and satisfies
the diffusion equation with the same diffusivity. -/
theorem perAxisMSD_of_heatKernel_variance {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    (∫ y : ℝ, y ^ 2 * RandomWalkDiffusion.heatKernel D t y) = perAxisMSD D t ∧
    deriv (fun s => RandomWalkDiffusion.heatKernel D s x) t =
      D * deriv (fun y => deriv (RandomWalkDiffusion.heatKernel D t) y) x := by
  refine ⟨?_, RandomWalkDiffusion.heatKernel_diffusionEquation hD ht x⟩
  let v := (2 * D * t).toNNReal
  have hv : v ≠ 0 := by dsimp [v]; positivity
  have hmoment := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hmoment
  simp only [integral_id_gaussianReal, sub_zero] at hmoment
  rw [integral_gaussianReal_eq_integral_smul hv] at hmoment
  rw [show (v : ℝ) = perAxisMSD D t from Real.coe_toNNReal _ (by positivity)] at hmoment
  simp_rw [RandomWalkDiffusion.heatKernel_eq_gaussianPDF hD ht]
  simpa only [smul_eq_mul, mul_comm, v] using hmoment

/-- Unit parameters and a unit potential gradient realize zero flux, unit trap variance,
and the free heat-kernel second moment at every positive time. -/
theorem firstPrinciples_stokesEinstein_witness :
    let D := 1 / (6 * Real.pi)
    (∀ x, driftDiffusionFlux D (mobility 1 1) id (boltzmannDensity 1 1 1 id) x = 0) ∧
      D = diffusionCoefficient 1 1 1 1 1 ∧
      Equipartition.gaussMoment2 (1 / 2) = 1 ∧
      ∀ t : ℝ, 0 < t → (∫ y : ℝ, y ^ 2 * RandomWalkDiffusion.heatKernel D t y) = 2 * D * t := by
  dsimp only
  refine ⟨fun x => ?_, ?_, ?_, fun t ht => (perAxisMSD_of_heatKernel_variance (by positivity) ht 0).1⟩
  · apply (einstein_relation_of_driftDiffusion_zeroFlux zero_lt_one zero_lt_one zero_lt_one
      (hasDerivAt_id x) one_ne_zero).mpr
    simp [mobility, dragCoefficient]
  · simp [stokesEinstein zero_lt_one]
  · simpa [trapVariance] using trapVariance_of_equipartition zero_lt_one zero_lt_one zero_lt_one

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨{
    k := 1
    k_pos := zero_lt_one
    T := 1
    T_pos := zero_lt_one
    eta := 1
    eta_pos := zero_lt_one
    a := 1
    a_pos := zero_lt_one
    kappa := 1
    kappa_pos := zero_lt_one }⟩

end ChemPaperLib.PolymerAndSoftMatter.StokesEinstein
