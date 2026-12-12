import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Tactic

/-!
# Born charging, generalized Born response, and ionic screening

The spherical calculation uses Gauss's law and zero potential at infinity.
Still's effective distance specifies a model potential. Its energy is obtained
by reversible charging. Two disjoint charged shells provide a finite-distance
check for which the electrostatic interaction can be integrated exactly.

The electrolyte uses number densities and physical ionic charges, so the
ionic strength here includes the square of the elementary charge. The
Poisson-Boltzmann linearization is pointwise in a homogeneous dielectric.
-/

namespace ChemPaperLib.ComputationalChemistry.ImplicitSolvationContinuum

noncomputable section

open Real Set MeasureTheory
open scoped BigOperators Laplacian

/-- Outward radial field from the charge enclosed by a Gaussian sphere. -/
def radialField (q perm r : ℝ) : ℝ := q / (4 * π * r ^ 2 * perm)

/-- Work per unit probe charge from infinity to the surface. -/
def radialPotential (q perm a : ℝ) : ℝ :=
  ∫ r in Ioi a, radialField q perm r

theorem radialField_flux_iff (q E : ℝ) {perm r : ℝ} (hp : 0 < perm) (hr : 0 < r) :
    4 * π * r ^ 2 * perm * E = q ↔ E = radialField q perm r := by
  unfold radialField
  rw [eq_div_iff (by positivity)]
  rw [mul_comm E]

theorem radialPotential_eq_coulomb (q perm : ℝ) {a : ℝ} (ha : 0 < a) :
    radialPotential q perm a = q / (4 * π * perm * a) := by
  have hpow (r : ℝ) : r ^ (-2 : ℝ) = (r ^ 2)⁻¹ := by
    exact_mod_cast Real.rpow_intCast r (-2 : ℤ)
  have hfield (r : ℝ) : radialField q perm r = (q / (4 * π * perm)) * r ^ (-2 : ℝ) := by
    rw [hpow]
    simp [radialField, div_eq_mul_inv, mul_comm, mul_left_comm]
  unfold radialPotential
  simp_rw [hfield]
  rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) ha]
  norm_num [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one, div_eq_mul_inv]
  ring

/-- The cavity interior is unchanged on transfer. Its reaction potential is
the constant shift required for continuity at the spherical interface. -/
def reactionPotential (q perm dielectric a : ℝ) : ℝ :=
  radialPotential q (perm * dielectric) a - radialPotential q perm a

theorem spherical_reaction_potential (q perm dielectric : ℝ) {a : ℝ} (ha : 0 < a) :
    reactionPotential q perm dielectric a =
      -(1 - dielectric⁻¹) * q / (4 * π * perm * a) := by
  simp only [reactionPotential, radialPotential_eq_coulomb _ _ ha, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Reversible work along the path from zero charge to q. -/
def sphericalWork (q perm dielectric a : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, q * reactionPotential (t * q) perm dielectric a

private theorem integral_linear (b : ℝ) : (∫ t in (0 : ℝ)..1, t * b) = b / 2 := by
  rw [intervalIntegral.integral_mul_const, integral_id]
  ring

theorem born_charging_work (q perm dielectric : ℝ) {a : ℝ} (ha : 0 < a) :
    sphericalWork q perm dielectric a =
      -(q ^ 2) / (8 * π * perm * a) * (1 - dielectric⁻¹) := by
  unfold sphericalWork
  simp_rw [spherical_reaction_potential _ _ _ ha]
  calc
    _ = ∫ t in (0 : ℝ)..1, t * (-(q ^ 2) / (4 * π * perm * a) * (1 - dielectric⁻¹)) := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp
      ring
    _ = _ := by rw [integral_linear]; ring

/-- Still's interpolation for the separation in the reaction potential. -/
def effectiveDistance (a b d : ℝ) : ℝ :=
  √(d ^ 2 + a * b * exp (-(d ^ 2) / (4 * a * b)))

theorem effectiveDistance_self {a : ℝ} (ha : 0 < a) : effectiveDistance a a 0 = a := by
  simp [effectiveDistance, ← sq, Real.sqrt_sq ha.le]

variable {ι : Type*} [Fintype ι]

/-- Work against a linear potential response along simultaneous charging. -/
def chargingWork (K : ι → ι → ℝ) (q : ι → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∑ i, q i * ∑ j, K i j * (t * q j)

/-- Model reaction potential at i per unit charge at j. -/
def gbKernel (perm dielectric : ℝ) (a : ι → ℝ) (d : ι → ι → ℝ) (i j : ι) : ℝ :=
  -(1 - dielectric⁻¹) / (4 * π * perm) / effectiveDistance (a i) (a j) (d i j)

private theorem chargingWork_eval (K : ι → ι → ℝ) (q : ι → ℝ) :
    chargingWork K q = (∑ i, ∑ j, q i * K i j * q j) / 2 := by
  unfold chargingWork
  rw [← integral_linear]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem gb_charging_work_pair_sum (perm dielectric : ℝ) (a q : ι → ℝ) (d : ι → ι → ℝ) :
    chargingWork (gbKernel perm dielectric a d) q =
      -(1 - dielectric⁻¹) / (8 * π * perm) *
        ∑ i, ∑ j, q i * q j / effectiveDistance (a i) (a j) (d i j) := by
  rw [chargingWork_eval, Finset.sum_div]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  unfold gbKernel
  ring

theorem gb_single_sphere_exact (q perm dielectric : ℝ) {a : ℝ} (ha : 0 < a) :
    chargingWork (ι := Unit) (gbKernel perm dielectric (fun _ => a) (fun _ _ => 0))
      (fun _ => q) = sphericalWork q perm dielectric a := by
  rw [gb_charging_work_pair_sum, born_charging_work _ _ _ ha]
  simp [effectiveDistance_self ha]
  ring

/-- Surface average about a shell of radius a, seen from a point at distance
d from its center. The polar coordinate u is the cosine of the polar angle. -/
def shellAverage (a d : ℝ) (V : ℝ → ℝ) : ℝ :=
  (∫ u in (-1 : ℝ)..1, V (√(d ^ 2 + a ^ 2 - 2 * d * a * u))) / 2

theorem shell_average_coulomb {a d : ℝ} (ha : 0 < a) (hd : a < d) :
    shellAverage a d (fun r => 1 / r) = 1 / d := by
  have hd0 := ha.trans hd
  let rad := fun u : ℝ => d ^ 2 + a ^ 2 - 2 * d * a * u
  have hpos (u : ℝ) (hu : u ∈ uIcc (-1 : ℝ) 1) : 0 < rad u := by
    rw [uIcc_of_le (by norm_num)] at hu
    dsimp [rad]
    nlinarith [mul_nonneg (mul_nonneg hd0.le ha.le) (sub_nonneg.mpr hu.2),
      sq_pos_of_pos (sub_pos.mpr hd)]
  have hdv (u : ℝ) (hu : u ∈ uIcc (-1 : ℝ) 1) :
      HasDerivAt (fun v => -√(rad v) / (d * a)) (1 / √(rad u)) u := by
    have hr : HasDerivAt rad (0 - (2 * d * a * 1)) u :=
      (hasDerivAt_const u _).sub ((hasDerivAt_id u).const_mul _)
    convert ((hr.sqrt (hpos u hu).ne').neg.div_const (d * a)) using 1
    field_simp [ha.ne', hd0.ne', (Real.sqrt_pos.mpr (hpos u hu)).ne']
    ring
  have hc : ContinuousOn (fun u => 1 / √(rad u)) (uIcc (-1 : ℝ) 1) := by
    apply continuousOn_const.div
    · fun_prop
    · exact fun u hu => (Real.sqrt_pos.mpr (hpos u hu)).ne'
  unfold shellAverage
  change (∫ u in (-1 : ℝ)..1, 1 / √(rad u)) / 2 = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdv hc.intervalIntegrable]
  have h1 : rad 1 = (d - a) ^ 2 := by dsimp [rad]; ring
  have hm : rad (-1) = (d + a) ^ 2 := by dsimp [rad]; ring
  rw [h1, hm, Real.sqrt_sq (sub_nonneg.mpr hd.le), Real.sqrt_sq (by positivity)]
  field_simp
  ring

/-- Equal-radius unit-shell response in a homogeneous medium. For disjoint
balls the entire other shell is in the exterior Gauss field. -/
def shellKernel (perm a d : ℝ) (i j : Bool) : ℝ :=
  if i = j then radialPotential 1 perm a
  else shellAverage a d (fun r => radialPotential 1 perm (max a r))

private theorem shellKernel_cross {a d : ℝ} (perm : ℝ) (ha : 0 < a) (hd : 2 * a < d)
    {i j : Bool} (hij : i ≠ j) :
    shellKernel perm a d i j = 1 / (4 * π * perm) * (1 / d) := by
  simp only [shellKernel, hij, ite_false]
  rw [← shell_average_coulomb ha (by linarith : a < d)]
  unfold shellAverage
  rw [← mul_div_assoc, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le (by norm_num)] at hu
  have hout : a < √(d ^ 2 + a ^ 2 - 2 * d * a * u) := by
    apply Real.lt_sqrt_of_sq_lt
    nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ d) ha.le) (sub_nonneg.mpr hu.2),
      mul_pos (by linarith : 0 < d) (sub_pos.mpr hd)]
  dsimp only
  rw [max_eq_right hout.le, radialPotential_eq_coulomb _ _ (ha.trans hout)]
  ring

theorem disjoint_shell_charging_work (perm : ℝ) (q : Bool → ℝ) {a d : ℝ}
    (ha : 0 < a) (hd : 2 * a < d) :
    chargingWork (shellKernel perm a d) q =
      1 / (4 * π * perm) * ((q false ^ 2 + q true ^ 2) / (2 * a) + q false * q true / d) := by
  rw [chargingWork_eval]
  simp only [Fintype.sum_bool, shellKernel_cross perm ha hd Bool.false_ne_true,
    shellKernel_cross perm ha hd (Ne.symm Bool.false_ne_true)]
  simp only [shellKernel, ite_true, radialPotential_eq_coulomb _ _ ha]
  ring

/-- Opposite unit charges indexed by the two Boolean values. -/
def shellCharge (i : Bool) : ℝ := if i then -1 else 1

def shellSeparation (d : ℝ) (i j : Bool) : ℝ := if i = j then 0 else d

private theorem effectiveDistance_gt {a d : ℝ} (ha : 0 < a) :
    d < effectiveDistance a a d := by
  unfold effectiveDistance
  apply Real.lt_sqrt_of_sq_lt
  exact lt_add_of_pos_right _ (mul_pos (mul_pos ha ha) (exp_pos _))

private theorem normalized_shell_work (e : ℝ) (q : Bool → ℝ) {a d : ℝ}
    (ha : 0 < a) (hd : 2 * a < d) :
    chargingWork (shellKernel (1 / (4 * π) * e) a d) q =
      e⁻¹ * ((q false ^ 2 + q true ^ 2) / (2 * a) + q false * q true / d) := by
  rw [disjoint_shell_charging_work _ _ ha hd]
  have hc : 4 * π * (1 / (4 * π) * e) = e := by field_simp [Real.pi_ne_zero]
  rw [hc, one_div]

private theorem normalized_gb_work (e : ℝ) (q : Bool → ℝ) {a : ℝ} (ha : 0 < a) (d : ℝ) :
    chargingWork (gbKernel (1 / (4 * π)) e (fun _ => a) (shellSeparation d)) q =
      -(1 - e⁻¹) * ((q false ^ 2 + q true ^ 2) / (2 * a) +
        q false * q true / effectiveDistance a a d) := by
  rw [gb_charging_work_pair_sum]
  have hc : 8 * π * (1 / (4 * π)) = 2 := by field_simp [Real.pi_ne_zero]; ring
  rw [hc]
  simp [shellSeparation, effectiveDistance_self ha]
  ring

/-- Exactness criterion for two disjoint equal charged shells transferred
between uniform media. Each diagonal entry is exact, fixing both Born
radii to the shell radius. With a dielectric contrast, the Still cross
term prevents exactness whenever both shells carry charge. -/
theorem gb_disjoint_shell_exact_iff (q : Bool → ℝ) {a d e : ℝ}
    (ha : 0 < a) (hd : 2 * a < d) (he : 1 < e) :
    (chargingWork (gbKernel (1 / (4 * π)) e (fun _ => a) (shellSeparation d)) q =
      chargingWork (shellKernel (1 / (4 * π) * e) a d) q -
      chargingWork (shellKernel (1 / (4 * π) * 1) a d) q) ↔ q false * q true = 0 := by
  have hd0 : 0 < d := by linarith
  have hf := effectiveDistance_gt (d := d) ha
  have hk : -(1 - e⁻¹) ≠ 0 := by
    have h := one_div_lt_one_div_of_lt zero_lt_one he
    simp only [one_div, inv_one] at h
    exact neg_ne_zero.mpr (sub_ne_zero.mpr h.ne')
  rw [normalized_gb_work _ _ ha, normalized_shell_work _ _ ha hd, normalized_shell_work _ _ ha hd]
  let self := (q false ^ 2 + q true ^ 2) / (2 * a)
  let pair := q false * q true
  change (-(1 - e⁻¹) * (self + pair / effectiveDistance a a d) =
    e⁻¹ * (self + pair / d) - 1⁻¹ * (self + pair / d)) ↔ pair = 0
  rw [show e⁻¹ * (self + pair / d) - 1⁻¹ * (self + pair / d) =
    -(1 - e⁻¹) * (self + pair / d) by ring, mul_right_inj' hk, add_right_inj]
  constructor
  · intro heq
    have hmul := (div_eq_div_iff (hd0.trans hf).ne' hd0.ne').mp heq
    exact (mul_eq_zero.mp (show pair * (d - effectiveDistance a a d) = 0 by
      rw [mul_sub, hmul, sub_self])).resolve_right (sub_ne_zero.mpr hf.ne)
  · rintro h
    rw [h, zero_div, zero_div]

/-- Radial field energy inside two disjoint unit cavities, outside the
cutoff radius 1/R. In units 4 pi perm = 1, use s = 1/r and F = r^2 E_r;
mu averages over solid angle. The radial volume factor then cancels. -/
def cutoffRadialWork {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Bool → ℝ → Ω → ℝ) (R : ℝ) : ℝ :=
  ∫ s in (1 : ℝ)..R, (∑ i, ∫ w, F i s w ^ 2 ∂μ) / 2

/-- For two disjoint equal-radius shells, subtract the exact transfer work
(vacuum to homogeneous dielectric e) from the Still GB transfer work, in
units with 4 pi perm = 1. The self terms cancel. The error is positive
for like charges, negative for opposite charges, and tends to zero as
the separation increases without bound at fixed charges, radius and e. -/
theorem gb_disjoint_shell_transfer_error (q : Bool → ℝ) {a e : ℝ}
    (ha : 0 < a) (he : 1 < e) :
    let error := fun d =>
      chargingWork (gbKernel (1 / (4 * π)) e (fun _ => a) (shellSeparation d)) q -
        (chargingWork (shellKernel (1 / (4 * π) * e) a d) q -
          chargingWork (shellKernel (1 / (4 * π) * 1) a d) q)
    (∀ d, 2 * a < d →
      error d = q false * q true * ((1 - e⁻¹) * (d⁻¹ - (effectiveDistance a a d)⁻¹)) ∧
      (0 < error d ↔ 0 < q false * q true) ∧ (error d < 0 ↔ q false * q true < 0)) ∧
    Filter.Tendsto error Filter.atTop (nhds 0) := by
  intro error
  have formula (d : ℝ) (hd : 2 * a < d) :
      error d = q false * q true * ((1 - e⁻¹) * (d⁻¹ - (effectiveDistance a a d)⁻¹)) := by
    dsimp only [error]
    rw [normalized_gb_work _ _ ha, normalized_shell_work _ _ ha hd, normalized_shell_work _ _ ha hd]
    ring
  constructor
  · intro d hd
    have hd0 : 0 < d := by linarith
    have hf := effectiveDistance_gt (d := d) ha
    have heInv : e⁻¹ < 1 := by simpa using one_div_lt_one_div_of_lt zero_lt_one he
    have hpos := mul_pos (sub_pos.mpr heInv)
      (sub_pos.mpr ((inv_lt_inv₀ (hd0.trans hf) hd0).mpr hf))
    rw [formula d hd]
    exact ⟨rfl, mul_pos_iff_of_pos_right hpos, by
      simpa only [zero_mul] using (mul_lt_mul_iff_left₀ (b := q false * q true) (c := 0) hpos)⟩
  · have hf : Filter.Tendsto (effectiveDistance a a) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun d => (effectiveDistance_gt (d := d) ha).le) Filter.tendsto_id
    have hlim := (tendsto_inv_atTop_zero.sub (tendsto_inv_atTop_zero.comp hf)).const_mul (1 - e⁻¹)
    apply Filter.Tendsto.congr' _ (by simpa using hlim.const_mul (q false * q true))
    filter_upwards [Filter.eventually_gt_atTop (2 * a)] with d hd
    exact (formula d hd).symm

/-- Charge density of mobile species in the local Boltzmann distribution. -/
def ionicCharge (n z : ι → ℝ) (beta phi : ℝ) : ℝ :=
  ∑ i, n i * z i * exp (-beta * z i * phi)

/-- Charge-weighted ionic strength in number-density units. -/
def ionicStrength (n z : ι → ℝ) : ℝ := (∑ i, n i * z i ^ 2) / 2

theorem ionicCharge_zero (n z : ι → ℝ) (beta : ℝ) :
    ionicCharge n z beta 0 = ∑ i, n i * z i := by simp [ionicCharge]

theorem ionicCharge_hasDerivAt_zero (n z : ι → ℝ) (beta : ℝ) :
    HasDerivAt (ionicCharge n z beta) (-2 * beta * ionicStrength n z) 0 := by
  have hs (i : ι) : HasDerivAt (fun x : ℝ => n i * z i * exp (-beta * z i * x))
      (-beta * (n i * z i ^ 2)) 0 := by
    have hx : HasDerivAt (fun x : ℝ => -beta * z i * x) (-beta * z i * 1) 0 :=
      (hasDerivAt_id (0 : ℝ)).const_mul _
    have h := hx.exp.const_mul (n i * z i)
    simp only [mul_zero, exp_zero, one_mul, mul_one] at h
    convert h using 1
    ring
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hs i)
  unfold ionicCharge
  convert h using 1
  unfold ionicStrength
  rw [← Finset.mul_sum]
  ring

/-- First variation of the Poisson-Boltzmann operator along a test potential.
At the spatial point in question, phi and lap are its value and Laplacian.
The site's fixed charge density is the right hand side of this operator. -/
private theorem linearization_at_values (n z : ι → ℝ) (beta phi lap : ℝ) {perm : ℝ}
    (hp : 0 < perm) (neutral : ∑ i, n i * z i = 0) :
    (fun t : ℝ => -perm * (t * lap) - ionicCharge n z beta (t * phi) -
      t * (perm * (-lap + (2 * beta * ionicStrength n z / perm) * phi)))
      =o[nhds 0] (fun t => t) := by
  have hion := ionicCharge_hasDerivAt_zero n z beta
  have h : HasDerivAt (fun t : ℝ => -perm * (t * lap) - ionicCharge n z beta (t * phi))
      (perm * (-lap + (2 * beta * ionicStrength n z / perm) * phi)) 0 := by
    have hi : HasDerivAt (fun t : ℝ => t * phi) (1 * phi) 0 :=
      (hasDerivAt_id (0 : ℝ)).mul_const phi
    have ho : HasDerivAt (ionicCharge n z beta) (-2 * beta * ionicStrength n z)
        ((fun t : ℝ => t * phi) 0) := by simpa only [zero_mul] using hion
    have hc := ho.comp (h := fun t : ℝ => t * phi) 0 hi
    have hl : HasDerivAt (fun t : ℝ => -perm * (t * lap)) (-perm * (1 * lap)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).mul_const lap).const_mul (-perm)
    have hcoef : perm * (-lap + (2 * beta * ionicStrength n z / perm) * phi) =
        -perm * (1 * lap) - (-2 * beta * ionicStrength n z) * (1 * phi) := by
      field_simp
      ring
    rw [hcoef]
    exact hl.sub hc
  simpa [ionicCharge_zero, neutral, smul_eq_mul] using h.isLittleO

/-- Along any twice differentiable trial potential, the first-order
Poisson-Boltzmann operator is the screened Poisson operator. Equating it
to the prescribed fixed charge density gives the linearized equation. -/
theorem poissonBoltzmann_linearization (n z : ι → ℝ) (beta : ℝ) {perm : ℝ}
    (hp : 0 < perm) (neutral : ∑ i, n i * z i = 0)
    (phi : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (hphi : ContDiffAt ℝ 2 phi x) :
    (fun t : ℝ => -perm * (Δ (t • phi)) x - ionicCharge n z beta ((t • phi) x) -
      t * (perm * (-((Δ phi) x) + (2 * beta * ionicStrength n z / perm) * phi x)))
      =o[nhds 0] (fun t => t) := by
  have h := linearization_at_values n z beta (phi x) ((Δ phi) x) hp neutral
  have hl (t : ℝ) : (Δ (t • phi)) x = t * (Δ phi) x :=
    InnerProductSpace.laplacian_smul t hphi
  have hv (t : ℝ) : (t • phi) x = t * phi x := rfl
  apply h.congr_left
  intro t
  rw [hl, hv]

/-- The unique positive screening length solves kappa squared times length
squared equals one. Positive ionic strength excludes the salt-free limit. -/
theorem debye_length_iff (n z : ι → ℝ) {beta perm L : ℝ} (hb : 0 < beta) (hp : 0 < perm)
    (hI : 0 < ionicStrength n z) :
    (0 < L ∧ (2 * beta * ionicStrength n z / perm) * L ^ 2 = 1) ↔
      L = √(perm / (2 * beta * ionicStrength n z)) := by
  have hk : 0 < 2 * beta * ionicStrength n z := by positivity
  have hr : 0 < perm / (2 * beta * ionicStrength n z) := div_pos hp hk
  constructor
  · rintro ⟨hL, heq⟩
    have hs : L ^ 2 = perm / (2 * beta * ionicStrength n z) := by
      apply (eq_div_iff hk.ne').mpr
      field_simp at heq
      linarith only [heq]
    rw [← hs, Real.sqrt_sq hL.le]
  · rintro rfl
    refine ⟨Real.sqrt_pos.mpr hr, ?_⟩
    rw [Real.sq_sqrt hr.le]
    field_simp

/-- Spherical charged solute and neutral bulk electrolyte at positive
temperature, with at least one populated charged species. -/
structure ModelAssumptions (ι : Type*) [Fintype ι] where
  charge : ℝ
  perm : ℝ
  dielectric : ℝ
  radius : ℝ
  beta : ℝ
  density : ι → ℝ
  ionCharge : ι → ℝ
  charge_ne : charge ≠ 0
  perm_pos : 0 < perm
  dielectric_gt_one : 1 < dielectric
  radius_pos : 0 < radius
  beta_pos : 0 < beta
  density_nonneg : ∀ i, 0 ≤ density i
  carrier : ∃ i, 0 < density i ∧ ionCharge i ≠ 0
  neutral : ∑ i, density i * ionCharge i = 0

private theorem assumptions_inhabited : Nonempty (ModelAssumptions Bool) := by
  refine ⟨⟨1, 1, 2, 1, 1, fun _ => 1, shellCharge, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, fun _ => by norm_num,
    ⟨false, by norm_num, by norm_num [shellCharge]⟩, ?_⟩⟩
  norm_num [Fintype.sum_bool, shellCharge]

theorem modelAssumptions_bridge (m : ModelAssumptions ι) :
    sphericalWork m.charge m.perm m.dielectric m.radius < 0 ∧
    ∃ L : ℝ, 0 < L ∧ L = √(m.perm * m.dielectric /
        (2 * m.beta * ionicStrength m.density m.ionCharge)) ∧
      ∀ (phi : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)),
        ContDiffAt ℝ 2 phi x →
        (fun t : ℝ => -(m.perm * m.dielectric) * (Δ (t • phi)) x -
          ionicCharge m.density m.ionCharge m.beta ((t • phi) x) -
          t * ((m.perm * m.dielectric) * (-((Δ phi) x) + (1 / L ^ 2) * phi x)))
        =o[nhds 0] (fun t => t) := by
  obtain ⟨i, hni, hzi⟩ := m.carrier
  have hI : 0 < ionicStrength m.density m.ionCharge := by
    unfold ionicStrength
    apply div_pos _ zero_lt_two
    exact Finset.sum_pos' (fun j _ => mul_nonneg (m.density_nonneg j) (sq_nonneg _))
      ⟨i, Finset.mem_univ i, mul_pos hni (sq_pos_of_ne_zero hzi)⟩
  have hp := mul_pos m.perm_pos (lt_trans zero_lt_one m.dielectric_gt_one)
  constructor
  · rw [born_charging_work _ _ _ m.radius_pos]
    apply mul_neg_of_neg_of_pos
    · exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_ne_zero m.charge_ne))
        (by have := m.perm_pos; have := m.radius_pos; positivity)
    · have := one_div_lt_one_div_of_lt zero_lt_one m.dielectric_gt_one
      simpa only [one_div, inv_one, sub_pos] using this
  · let L := √(m.perm * m.dielectric / (2 * m.beta * ionicStrength m.density m.ionCharge))
    have h := (debye_length_iff m.density m.ionCharge m.beta_pos hp hI (L := L)).mpr rfl
    refine ⟨L, h.1, rfl, fun phi x hphi => ?_⟩
    have hk : 1 / L ^ 2 = 2 * m.beta * ionicStrength m.density m.ionCharge /
        (m.perm * m.dielectric) := (div_eq_iff (pow_ne_zero 2 h.1.ne')).mpr h.2.symm
    rw [hk]
    exact poissonBoltzmann_linearization _ _ _ hp m.neutral phi x hphi

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions Bool) :=
  assumptions_inhabited

end ChemPaperLib.ComputationalChemistry.ImplicitSolvationContinuum
