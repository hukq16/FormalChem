import ChemPaperLib.PolymerAndSoftMatter.RouseDynamics
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Nat.Dist
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Zimm dynamics in dilute solution

## ModelAssumptions

The pair mobility is the Oseen tensor. Isotropy makes its equilibrium mean a
scalar matrix. The fluctuation-dissipation relation gives the bead increment
covariances. The short-time Kirkwood diffusivity counts ordered pairs and retains self drag.
For a fixed symmetric positive definite mobility, rigid translation instead
uses the total resistance. At positive thermal energy the coefficients coincide
exactly for uniform row sums. End and interior beads can have different row
sums in an open chain.
In the continuum chain a contour separation s has mean inverse distance
A / (b s^nu). The two orientations of a pair have combined weight 2 (N-s).

The normal-mode approximation treats a cosine mode of wavelength L = N/p as a
collectively moving subchain of size b L^nu. Its drag is proportional to solvent
viscosity times size, and its entropic stiffness to thermal energy over size
squared. In bead-normalized coordinates the mobility gains a factor L and
the stiffness loses the same factor. These continuum mode laws do not assert
exact simultaneous diagonalization of finite Oseen and connectivity matrices.
The Rouse reference is the discrete Gaussian, free-draining chain.

The mode rate is the product of mobility and stiffness, and the coordinate
lifetime is its inverse. Independent Maxwell stress modes decay at twice the
coordinate rate and have the common dilute equilibrium weight c N_A k_B T / M.
Their modulus integrated over positive time gives the excess solution viscosity.
The infinite positive-mode series represents the continuum spectrum.
Reference: B. H. Zimm, J. Chem. Phys. 24 (1956), 269–278.
-/

namespace ChemPaperLib.PolymerAndSoftMatter.ZimmDynamics

open Real Filter Set MeasureTheory
open scoped BigOperators Topology Matrix
noncomputable section

/-- One Cartesian entry of the Oseen tensor; q is inverse pair distance. -/
def oseen (eta q : ℝ) (u : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  q / (8 * π * eta) * ((if i = j then 1 else 0) + u i * u j)

/-- Isotropy identifies the scalar with one third of the trace. The random
distance and direction may be correlated. -/
theorem oseen_preaverage {Ω : Type*} [MeasurableSpace Ω] (law : Measure Ω)
    (q : Ω → ℝ) (u : Ω → Fin 3 → ℝ) (eta h : ℝ)
    (hunit : ∀ᵐ x ∂law, ∑ i, u x i ^ 2 = 1)
    (hi : ∀ i, Integrable (fun x => oseen eta (q x) (u x) i i) law)
    (hiso : ∀ i j, (∫ x, oseen eta (q x) (u x) i j ∂law) = if i = j then h else 0) :
    h = (∫ x, q x ∂law) / (6 * π * eta) := by
  have ht : (∫ x, ∑ i, oseen eta (q x) (u x) i i ∂law) = 3 * h := by
    rw [integral_finsetSum _ (fun i _ => hi i)]
    simp [hiso]
  have he : (∫ x, ∑ i, oseen eta (q x) (u x) i i ∂law) =
      ∫ x, q x * (4 / (8 * π * eta)) ∂law := by
    apply integral_congr_ae
    filter_upwards [hunit] with x hx
    simp only [oseen, ite_true, ← Finset.mul_sum, Finset.sum_add_distrib, ← sq, hx]
    simp
    ring
  rw [he, integral_mul_const] at ht
  calc
    h = ((∫ x, q x ∂law) * (4 / (8 * π * eta))) / 3 := by linarith
    _ = _ := by ring

def pairSum {N : ℕ} (q : Fin N → Fin N → ℝ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else q i j

/-- The pair-defined hydrodynamic radius is finite and positive for a positive
ordered-pair sum (e.g. at least two beads with positive pair terms). A single
bead has zero pair sum: Lean assigns the totalized inverse the value zero,
and the Kirkwood diffusion then comes entirely from self friction. -/
def hydrodynamicRadius {N : ℕ} (q : Fin N → Fin N → ℝ) : ℝ :=
  (pairSum q / (N : ℝ)^2)⁻¹

theorem hydrodynamicRadius_pos_of_pairSum_pos {N : ℕ} {q : Fin N → Fin N → ℝ}
    (hq : 0 < pairSum q) : 0 < hydrodynamicRadius q := by
  cases N with
  | zero => simp [pairSum] at hq
  | succ n => exact inv_pos.mpr (div_pos hq (by positivity))

def beadMobility {N : ℕ} (eta drag : ℝ) (q : Fin N → Fin N → ℝ) (i j : Fin N) : ℝ :=
  if i = j then drag⁻¹ else q i j / (6 * π * eta)

/-- Kirkwood short-time center-of-mass diffusivity of the bead model, including self friction. -/
def kirkwood {N : ℕ} (kBT eta drag : ℝ) (q : Fin N → Fin N → ℝ) : ℝ :=
  kBT / (N : ℝ)^2 * ∑ i, ∑ j, beadMobility eta drag q i j

/-- One Cartesian variance of the center-of-mass noise increment measures the
short-time Kirkwood coefficient, including the diagonal self-friction term. -/
theorem center_of_mass_variance {Ω : Type*} [MeasurableSpace Ω] (law : Measure Ω)
    [IsProbabilityMeasure law] {N : ℕ} (X : Fin N → Ω → ℝ) (hX : ∀ i, MemLp (X i) 2 law)
    (kBT eta drag dt : ℝ) (q : Fin N → Fin N → ℝ)
    (hnoise : ∀ i j, ProbabilityTheory.covariance (X i) (X j) law =
      (2 * dt * kBT) * beadMobility eta drag q i j) :
    ProbabilityTheory.variance (fun x => (N : ℝ)⁻¹ * ∑ i, X i x) law =
      2 * dt * kirkwood kBT eta drag q := by
  rw [ProbabilityTheory.variance_const_mul, ProbabilityTheory.variance_fun_sum hX]
  simp_rw [hnoise, ← Finset.mul_sum]
  unfold kirkwood
  ring

theorem kirkwood_formula {N : ℕ} (kBT eta drag : ℝ) (q : Fin N → Fin N → ℝ) :
    kirkwood kBT eta drag q = kBT / (N : ℝ)^2 *
      (N / drag + pairSum q / (6 * π * eta)) := by
  have he (i j : Fin N) : beadMobility eta drag q i j =
      (if i = j then drag⁻¹ else 0) + (if i = j then 0 else q i j) / (6 * π * eta) := by
    by_cases h : i = j <;> simp [beadMobility, h]
  simp only [kirkwood, he, Finset.sum_add_distrib, ← Finset.sum_div, pairSum]
  simp [div_eq_mul_inv]

theorem kirkwood_radius_decomposition {N : ℕ} (kBT eta drag : ℝ) (q : Fin N → Fin N → ℝ) :
    kirkwood kBT eta drag q = kBT / (N * drag) +
      kBT / (6 * π * eta * hydrodynamicRadius q) := by
  rw [kirkwood_formula]
  unfold hydrodynamicRadius
  by_cases hn : (N : ℝ) = 0
  · simp [hn]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, mul_add]
  field_simp [hn]

/-- Kirkwood short-time center-of-mass diffusivity for a mobility matrix H.
The diagonal of H contributes the self mobility. -/
def kirkwoodDiffusivity {N : ℕ} (kBT : ℝ) (H : Matrix (Fin N) (Fin N) ℝ) :=
  kBT / (N : ℝ)^2 * ((1 : Fin N → ℝ) ⬝ᵥ H *ᵥ 1)

/-- Diffusivity of rigid translation for a fixed mobility, from its total resistance. -/
def rigidDiffusivity {N : ℕ} (kBT : ℝ) (H : Matrix (Fin N) (Fin N) ℝ) :=
  kBT / ((1 : Fin N → ℝ) ⬝ᵥ H⁻¹ *ᵥ 1)

theorem kirkwoodDiffusivity_beadMobility {N : ℕ} (kBT eta drag : ℝ)
    (q : Fin N → Fin N → ℝ) :
    kirkwoodDiffusivity kBT (beadMobility eta drag q) = kirkwood kBT eta drag q := by
  simp [kirkwoodDiffusivity, kirkwood, Matrix.mulVec, dotProduct]

private theorem ones_dot_ones (N : ℕ) : (1 : Fin N → ℝ) ⬝ᵥ 1 = (N : ℝ) := by
  simp [dotProduct]

/-- Cauchy–Schwarz in the mobility metric, on the translation vector and its
inverse-mobility image. Positive definiteness includes symmetry over the reals. -/
theorem fixman_kirkwood_product {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.PosDef) :
    (N : ℝ)^2 ≤ ((1 : Fin N → ℝ) ⬝ᵥ H *ᵥ 1) * ((1 : Fin N → ℝ) ⬝ᵥ H⁻¹ *ᵥ 1) := by
  let := hH.isUnit.invertible
  have h := hH.star_dotProduct_mulVec_mul_le (1 : Fin N → ℝ) (H⁻¹ *ᵥ 1)
  simpa [Matrix.mulVec_mulVec, ones_dot_ones, dotProduct_comm (H⁻¹ *ᵥ 1), pow_two] using h

/-- For a nonempty chain the rigid translation coefficient is bounded by the
Kirkwood short-time coefficient. -/
theorem fixman_kirkwood_inequality {N : ℕ} (hN : 0 < N) {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : H.PosDef) {kBT : ℝ} (hT : 0 ≤ kBT) :
    rigidDiffusivity kBT H ≤ kirkwoodDiffusivity kBT H := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hR : 0 < (1 : Fin N → ℝ) ⬝ᵥ H⁻¹ *ᵥ 1 := by
    simpa using hH.inv.dotProduct_mulVec_pos (one_ne_zero : (1 : Fin N → ℝ) ≠ 0)
  have hn : 0 < (N : ℝ)^2 := by positivity
  unfold rigidDiffusivity kirkwoodDiffusivity
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hR hn]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (fixman_kirkwood_product hH) hT

/-- Uniform row sums, as for a translationally invariant ring, give equality. -/
theorem fixman_kirkwood_eq_of_uniform_rows {N : ℕ} (hN : 0 < N)
    {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.PosDef) {c : ℝ}
    (hrow : H *ᵥ 1 = c • (1 : Fin N → ℝ)) (kBT : ℝ) :
    rigidDiffusivity kBT H = kirkwoodDiffusivity kBT H := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let := hH.isUnit.invertible
  have hc : c ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at hrow
    exact one_ne_zero (hH.mulVec_injective (hrow.trans (Matrix.mulVec_zero H).symm))
  have hinv : H⁻¹ *ᵥ 1 = c⁻¹ • (1 : Fin N → ℝ) := by
    apply hH.mulVec_injective
    simp [Matrix.mulVec_smul, hrow, smul_smul, hc, Matrix.mulVec_mulVec]
  rw [rigidDiffusivity, kirkwoodDiffusivity, hrow, hinv]
  simp only [dotProduct_smul, ones_dot_ones, smul_eq_mul]
  have hn : (N : ℝ) ≠ 0 := by positivity
  field_simp

/-- At positive thermal energy, equality characterizes uniform row sums. -/
theorem fixman_kirkwood_eq_iff_uniform_rows {N : ℕ} (hN : 0 < N)
    {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.PosDef) {kBT : ℝ} (hT : 0 < kBT) :
    rigidDiffusivity kBT H = kirkwoodDiffusivity kBT H ↔
      ∃ c : ℝ, H *ᵥ 1 = c • (1 : Fin N → ℝ) := by
  constructor
  · intro heq
    let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    let := hH.isUnit.invertible
    let u : Fin N → ℝ := 1
    let v := H⁻¹ *ᵥ u
    let r := u ⬝ᵥ v
    have hr : 0 < r := by
      simpa [r, v, u] using hH.inv.dotProduct_mulVec_pos (one_ne_zero : (1 : Fin N → ℝ) ≠ 0)
    have hv : H *ᵥ v = u := by simp [v, Matrix.mulVec_mulVec]
    have huu : u ⬝ᵥ u = (N : ℝ) := ones_dot_ones N
    have hvu : v ⬝ᵥ (H *ᵥ u) = (N : ℝ) := by
      simpa [hv, huu] using hH.isHermitian.star_dotProduct_mulVec_comm v u
    have hvuv : v ⬝ᵥ u = r := dotProduct_comm _ _
    change kBT / r = kBT / (N : ℝ)^2 * (u ⬝ᵥ H *ᵥ u) at heq
    rw [div_mul_eq_mul_div, div_eq_div_iff hr.ne' (by positivity), mul_assoc] at heq
    have hprod := mul_left_cancel₀ hT.ne' heq
    let c := (N : ℝ) / r
    have hz : (u - c • v) ⬝ᵥ (H *ᵥ (u - c • v)) = 0 := by
      simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, hv, sub_dotProduct, dotProduct_sub,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, hvu, huu, hvuv]
      dsimp only [c]
      field_simp
      nlinarith
    have hzero := (hH.posSemidef.dotProduct_mulVec_zero_iff (x := u - c • v)).mp (by simpa using hz)
    exact ⟨c, sub_eq_zero.mp (by simpa only [Matrix.mulVec_sub, Matrix.mulVec_smul, hv] using hzero)⟩
  · rintro ⟨c, hc⟩
    exact fixman_kirkwood_eq_of_uniform_rows hN hH hc kBT

/-- Exact continuum pair count at separation s, integrated against the
inverse-distance law. A is the dimensionless inverse-distance amplitude. -/
def contourInverseRadius (A b nu n : ℝ) : ℝ :=
  2 * A / (b * n^2) * ∫ s in (0:ℝ)..n, (n-s) * s ^ (-nu)

theorem contour_radius_scaling {A b nu n : ℝ} (hn : 0 < n) (hnu : nu < 1) :
    (contourInverseRadius A b nu n)⁻¹ =
      ((1-nu)*(2-nu)/(2*A)) * (b * n^nu) := by
  have he (s : ℝ) (hs : 0 < s) : (n-s) * s ^ (-nu) =
      n * s ^ (-nu) - s ^ (1-nu) := by
    rw [Real.rpow_sub hs, Real.rpow_one, Real.rpow_neg hs.le]
    ring
  have hi : (∫ s in (0:ℝ)..n, (n-s) * s ^ (-nu)) =
      ∫ s in (0:ℝ)..n, n * s ^ (-nu) - s ^ (1-nu) := by
    rw [intervalIntegral.integral_of_le hn.le, intervalIntegral.integral_of_le hn.le]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs => he s hs.1
  have h1 : -1 < -nu := by linarith
  have h2 : -1 < 1-nu := by linarith
  rw [contourInverseRadius, hi, intervalIntegral.integral_sub
    ((intervalIntegral.intervalIntegrable_rpow' h1).const_mul _) (intervalIntegral.intervalIntegrable_rpow' h2),
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl h1), integral_rpow (Or.inl h2)]
  rw [Real.zero_rpow (by linarith : -nu + 1 ≠ 0),
    Real.zero_rpow (by linarith : 1-nu+1 ≠ 0),
    show -nu + 1 = 1-nu by ring, show 1-nu+1 = 2-nu by ring,
    Real.rpow_sub hn, Real.rpow_sub hn, Real.rpow_one, Real.rpow_two]
  have hpow := (Real.rpow_pos_of_pos hn nu).ne'
  have hd1 : 1-nu ≠ 0 := by linarith
  have hd2 : 2-nu ≠ 0 := by linarith
  by_cases ha : A = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  apply inv_eq_of_mul_eq_one_right
  field_simp
  ring

/-- The inverse-distance moment of the Gaussian end-to-end density fixes
the dimensionless amplitude A = sqrt(6/pi) for a theta subchain. -/
theorem gaussian_inverse_distance (G : GaussianChainSpring.ModelAssumptions) :
    (∫ r in Ioi (0:ℝ), r⁻¹ * (4*π*r^2 * GaussianChainSpring.density G r)) =
      √(6/π) / (G.length * √(G.segments:ℝ)) := by
  let rate := FreelyJointedChain.radialRate G.segments G.length
  have hN : 0 < (G.segments:ℝ) := by exact_mod_cast G.segments_pos
  have hb := G.length_pos
  have hr : 0 < rate := by dsimp [rate, FreelyJointedChain.radialRate]; positivity
  have he : (∫ r in Ioi (0:ℝ), r⁻¹ * (4*π*r^2 * GaussianChainSpring.density G r)) =
      ∫ r in Ioi (0:ℝ), (4*π*(rate/π)^(3/2:ℝ)) * (r * exp (-rate*r^2)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r h
    have hr' : r ≠ 0 := ne_of_gt h
    change r⁻¹ * (4*π*r^2 * ((rate/π)^(3/2:ℝ) * exp (-rate*r^2))) = _
    field_simp
  rw [he, integral_const_mul]
  have hi := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (by norm_num) (by norm_num) hr
  norm_num at hi
  simp only [neg_mul]
  rw [hi, show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add (div_pos hr pi_pos),
    Real.rpow_one, ← Real.sqrt_eq_rpow]
  calc
    _ = 2 * √(rate / π) := by
      rw [Real.rpow_neg_one]
      field_simp
      norm_num
    _ = _ := by
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow, Real.sq_sqrt (div_nonneg hr.le pi_pos.le), div_pow,
        Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hN.le]
      dsimp [rate, FreelyJointedChain.radialRate]
      ring

/-- Gaussian continuum radius in units of Rg = b sqrt(N/6). -/
theorem gaussian_radius_ratio {b n : ℝ} (hn : 0 < n) :
    (contourInverseRadius (√(6/π)) b (1/2) n)⁻¹ =
      (3 * √π / 8) * (b * √(n/6)) := by
  rw [contour_radius_scaling hn (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_div (by norm_num : 0 ≤ (6:ℝ)), Real.sqrt_div hn.le]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- Scaling limit of the short-time Kirkwood coefficient with self friction,
for a family of bead ensembles with convergent normalized radius. -/
theorem nondraining_limit {nu C : ℝ} (hnu : nu < 1) (hC : C ≠ 0)
    (kBT eta drag : ℝ) (q : (N : ℕ) → Fin N → Fin N → ℝ)
    (hr : Tendsto (fun N : ℕ => hydrodynamicRadius (q N) / (N : ℝ)^nu) atTop (𝓝 C)) :
    Tendsto (fun N : ℕ => (N : ℝ)^nu * kirkwood kBT eta drag (q N)) atTop
      (𝓝 (kBT / (6 * π * eta * C))) := by
  have hs := (tendsto_rpow_neg_atTop (show 0 < 1-nu by linarith)).comp tendsto_natCast_atTop_atTop
  have h := (hs.const_mul (kBT / drag)).add (hr.inv₀ hC |>.const_mul (kBT / (6*π*eta)))
  simp only [mul_zero, zero_add] at h
  rw [show kBT / (6*π*eta*C) = kBT / (6*π*eta) * C⁻¹ by ring]
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  dsimp only [Function.comp_apply]
  rw [kirkwood_radius_decomposition, show -(1-nu) = nu-1 by ring, Real.rpow_sub_one hn.ne']
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, mul_add]
  ring

/-- The ratio of the short-time Kirkwood diffusivity, including self friction,
to the Stokes–Einstein expression using the pair-defined radius tends to one. -/
theorem stokes_einstein_limit {nu C kBT eta : ℝ} (hnu : nu < 1) (hC : 0 < C)
    (hT : 0 < kBT) (he : 0 < eta) (drag : ℝ) (q : (N : ℕ) → Fin N → Fin N → ℝ)
    (hr : Tendsto (fun N : ℕ => hydrodynamicRadius (q N) / (N:ℝ)^nu) atTop (𝓝 C)) :
    Tendsto (fun N : ℕ => kirkwood kBT eta drag (q N) /
      (kBT / (6 * π * eta * hydrodynamicRadius (q N)))) atTop (𝓝 1) := by
  have h := (((nondraining_limit hnu hC.ne' kBT eta drag q hr).mul hr).mul_const
    (6 * π * eta / kBT))
  have heq : kBT / (6*π*eta*C) * C * (6*π*eta/kBT) = 1 := by field_simp
  rw [heq] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have hp := (Real.rpow_pos_of_pos (by exact_mod_cast hN : (0:ℝ) < N) nu).ne'
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  field_simp

/-- Counting ordered pairs with a prescribed contour separation. -/
theorem pairSum_by_separation (N : ℕ) (f : ℕ → ℝ) :
    pairSum (fun i j : Fin N => f (Nat.dist i.val j.val)) =
      2 * ∑ k ∈ Finset.range N, ((N:ℝ)-(k+1)) * f (k+1) := by
  induction N with
  | zero => simp [pairSum]
  | succ N ih =>
    unfold pairSum at ih ⊢
    simp only [Fin.sum_univ_succ (n := N), ite_true, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _),
      ite_false, Fin.val_zero, Fin.val_succ, Nat.dist_zero_left, Nat.dist_zero_right,
      Nat.dist_succ_succ, Fin.succ_inj, zero_add, Finset.sum_add_distrib]
    rw [ih, Finset.sum_range_succ]
    simp only [Nat.cast_succ, sub_self, zero_mul, add_zero]
    have he (k : ℕ) : ((N:ℝ)+1-(k+1))*f (k+1) =
        f (k+1) + ((N:ℝ)-(k+1))*f (k+1) := by ring
    simp_rw [he]
    rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun k => f (k+1))]
    ring

/-- Self-similar pair statistics at integer contour separation, with inverse
distance amplitude a (including the inverse segment length). -/
def separationLaw (a nu : ℝ) {N : ℕ} (i j : Fin N) :=
  a * (Nat.dist i.val j.val : ℝ)^(-nu)

private def pairKernel (n nu s : ℝ) := (n-s) * s^(-nu)

private theorem lattice_error {nu : ℝ} (h0 : 0 ≤ nu) (h1 : nu < 1) {N : ℕ} (hN : 1 ≤ N) :
    let F := pairKernel N nu
    let S := ∑ k ∈ Finset.range N, F (k+1)
    0 ≤ (∫ s in (0:ℝ)..N, F s) - S ∧ (∫ s in (0:ℝ)..N, F s) - S ≤ N/(1-nu) := by
  let F := pairKernel N nu
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hi (a b : ℝ) : IntervalIntegrable F volume a b :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -nu)).continuousOn_mul
      (continuous_const.sub continuous_id).continuousOn
  have hanti : AntitoneOn F (Ioc 0 (N:ℝ)) := by
    intro x hx y hy hxy
    exact mul_le_mul (by linarith : (N:ℝ)-y ≤ N-x)
      (Real.rpow_le_rpow_of_nonpos hx.1 hxy (neg_nonpos.mpr h0))
      (Real.rpow_nonneg hy.1.le _) (sub_nonneg.mpr hx.2)
  have hu := AntitoneOn.sum_le_integral_of_integrableOn (x₀ := 0) (a := N) (f := F)
    (by simpa using hanti) (by
      rw [zero_add]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by positivity)).mp (hi 0 N))
  simp only [zero_add, Nat.cast_add, Nat.cast_one] at hu
  have hl := AntitoneOn.integral_le_sum_Ico (f := F) hN (hanti.mono
    (show Icc (1:ℝ) N ⊆ Ioc 0 N from fun x hx => ⟨lt_of_lt_of_le zero_lt_one hx.1, hx.2⟩))
  have hlast : F N = 0 := by simp [F, pairKernel]
  have hsum : ∑ k ∈ Finset.Ico 1 N, F k = ∑ k ∈ Finset.range N, F (k+1) := by
    rw [← add_zero (∑ k ∈ Finset.Ico 1 N, F k), ← hlast, ← Finset.sum_Ico_succ_top hN,
      Finset.sum_Ico_eq_sum_range]
    simp [add_comm]
  rw [hsum] at hl
  have hsmall : (∫ s in (0:ℝ)..1, F s) ≤ N / (1-nu) := by
    calc
      _ ≤ ∫ s in (0:ℝ)..1, (N:ℝ) * s^(-nu) := by
        apply intervalIntegral.integral_mono_on zero_le_one (hi 0 1)
          ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -nu)).const_mul _)
        intro s hs
        exact mul_le_mul_of_nonneg_right (by linarith [hs.1] : (N:ℝ)-s ≤ N)
          (Real.rpow_nonneg hs.1 _)
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
          Real.zero_rpow (by linarith : -nu+1 ≠ 0), Real.one_rpow]
        ring
  have hj := intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 N)
  simp only [Nat.cast_one] at hl
  change 0 ≤ (∫ s in (0:ℝ)..N, F s) - _ ∧ (∫ s in (0:ℝ)..N, F s) - (∑ k ∈ Finset.range N, F (k+1)) ≤ _
  exact ⟨sub_nonneg.mpr hu, by linarith⟩

/-- The normalized discrete pair sum approaches the continuum integral.
The missing first contour interval bounds the discretization error. -/
theorem discrete_radius_scaling {a nu : ℝ} (ha : 0 < a) (h0 : 0 ≤ nu) (h1 : nu < 1) :
    Tendsto (fun N : ℕ => hydrodynamicRadius (separationLaw a nu (N := N)) / (N:ℝ)^nu)
      atTop (𝓝 ((1-nu)*(2-nu)/(2*a))) := by
  let C := (1-nu)*(2-nu)/(2*a)
  have hC : 0 < C := by dsimp [C]; exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  let scale := fun N : ℕ => 2*a*(N:ℝ)^nu / (N:ℝ)^2
  let S := fun N : ℕ => ∑ k ∈ Finset.range N, pairKernel N nu (k+1)
  have hlim : Tendsto (fun N : ℕ => scale N * S N) atTop (𝓝 C⁻¹) := by
    have hz := ((tendsto_rpow_neg_atTop (by linarith : 0 < 1-nu)).comp
      tendsto_natCast_atTop_atTop).const_mul (2*a/(1-nu))
    rw [mul_zero] at hz
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub hz)
      tendsto_const_nhds
    all_goals
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hn : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have hp := Real.rpow_pos_of_pos hn nu
      have hs : 0 < scale N := by dsimp [scale]; positivity
      obtain ⟨hlo,hhi⟩ := lattice_error h0 h1 hN
      have hc := congrArg Inv.inv (contour_radius_scaling (A := a) (b := 1) hn h1)
      simp only [inv_inv, one_mul, contourInverseRadius] at hc
      have he : scale N * (∫ s in (0:ℝ)..N, pairKernel N nu s) = C⁻¹ := by
        dsimp only [scale, pairKernel, C]
        rw [show 2*a*(N:ℝ)^nu/(N:ℝ)^2 = (N:ℝ)^nu * (2*a/(N:ℝ)^2) by ring, mul_assoc, hc,
          mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
      simp only [Function.comp_apply, S] at *
    · rw [Real.rpow_sub_one hn.ne']
      have herr : 2*a/(1-nu) * ((N:ℝ)^nu/N) = scale N * (N/(1-nu)) := by
        unfold scale
        field_simp
      rw [herr, ← he]
      nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hhi)]
    · rw [← he]
      exact mul_le_mul_of_nonneg_left (sub_nonneg.mp hlo) hs.le
  have hr := hlim.inv₀ (inv_ne_zero hC.ne')
  rw [inv_inv] at hr
  apply hr.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  dsimp only [hydrodynamicRadius, scale, S, separationLaw]
  have hpair := pairSum_by_separation N (fun k => a * (k:ℝ)^(-nu))
  change pairSum (separationLaw a nu (N := N)) = _ at hpair
  rw [hpair]
  simp only [Nat.cast_add, Nat.cast_one]
  have hterm (k : ℕ) : ((N:ℝ)-(k+1))*(a*((k:ℝ)+1)^(-nu)) = a * pairKernel N nu (k+1) := by
    unfold pairKernel
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem discrete_diffusion_scaling {a nu : ℝ} (ha : 0 < a) (h0 : 0 ≤ nu) (h1 : nu < 1)
    (kBT eta drag : ℝ) :
    Tendsto (fun N : ℕ => (N:ℝ)^nu * kirkwood kBT eta drag (separationLaw a nu (N := N)))
      atTop (𝓝 (kBT / (6*π*eta*((1-nu)*(2-nu)/(2*a))))) := by
  apply nondraining_limit h1 _ _ _ _ _ (discrete_radius_scaling ha h0 h1)
  exact (div_pos (mul_pos (by linarith) (by linarith)) (by positivity)).ne'

/-- Solvent parameters and the dimensionless constant in the subchain drag. -/
structure ModelAssumptions extends chain : GaussianChainSpring.ModelAssumptions where
  T : ℝ
  temperature_pos : 0 < T
  eta : ℝ
  viscosity_pos : 0 < eta
  dragFactor : ℝ
  dragFactor_pos : 0 < dragFactor

namespace ModelAssumptions

variable (M : ModelAssumptions)

def size (nu n : ℝ) := M.length * n^nu

/-- The bead-normalized cosine mode has L times the collective Stokes mobility. -/
def modeMobility (nu L : ℝ) := L / (M.dragFactor * M.eta * M.size nu L)

/-- A normalized mode contributes a factor 1/L to the subchain spring.
The local thermal stiffness is the Gaussian free-energy curvature. -/
def modeSpring (nu L : ℝ) :=
  RouseDynamics.spring M.chain M.T / ((L^nu)^2 * L)

def modeTime (nu n p : ℝ) := (M.modeMobility nu (n/p) * M.modeSpring nu (n/p))⁻¹

def timeFactor := M.dragFactor * M.eta * M.length^3 / (3 * M.kB * M.T)

private theorem timeFactor_pos : 0 < M.timeFactor := by
  have := M.dragFactor_pos
  have := M.viscosity_pos
  have := M.length_pos
  have := M.kB_pos
  have := M.temperature_pos
  unfold timeFactor
  positivity

/-- Galerkin drift in the Rouse cosine basis with preaveraged mode coefficients.
The division by the squared norm implements the cosine projection. -/
def cosineDrift (nu : ℝ) {N : ℕ} (x : Fin N → ℝ) : Fin N → ℝ :=
  ∑ p : Fin N, if p.val = 0 then 0 else
    let v := RouseDynamics.mode (N := N) p.val
    let L := (N:ℝ) / p.val
    ((-M.modeMobility nu L * M.modeSpring nu L) * ((v ⬝ᵥ x) / (v ⬝ᵥ v))) • v

end ModelAssumptions

/-- Continuum cosine-mode assumptions at size exponent nu. The positive
prefactors are independent of wavelength. The drift law specifies the
Galerkin approximation explicitly, including the zero translation mode. -/
structure ZimmModeAssumptions (nu : ℝ) where
  mobilityFactor : ℝ
  mobilityFactor_pos : 0 < mobilityFactor
  springFactor : ℝ
  springFactor_pos : 0 < springFactor
  mobility : ℝ → ℝ
  stiffness : ℝ → ℝ
  rate : ℝ → ℝ
  lifetime (n p : ℝ) : ℝ
  drift : {N : ℕ} → (Fin N → ℝ) → Fin N → ℝ
  subchain_mobility : ∀ L, 0 < L → mobility L = mobilityFactor * L^(1-nu)
  collective_spring : ∀ L, 0 < L → stiffness L = springFactor * L^(-(1+2*nu))
  relaxation_rate : ∀ L, 0 < L → rate L = mobility L * stiffness L
  coordinate_lifetime : ∀ n p, 0 < n → 0 < p → lifetime n p = (rate (n/p))⁻¹
  cosine_drift : ∀ {N : ℕ} (x : Fin N → ℝ), drift x =
    ∑ p : Fin N, if p.val = 0 then 0 else
      let v := RouseDynamics.mode (N := N) p.val
      (-rate ((N:ℝ) / p.val) * ((v ⬝ᵥ x) / (v ⬝ᵥ v))) • v

namespace ZimmModeAssumptions

variable {nu : ℝ} (Z : ZimmModeAssumptions nu)

/-- Lifetime at unit wavelength obtained from the two constitutive prefactors. -/
def timeFactor := (Z.mobilityFactor * Z.springFactor)⁻¹

theorem zimm_spectrum {n p : ℝ} (hn : 0 < n) (hp : 0 < p) :
    Z.lifetime n p = (Z.timeFactor * n^(3*nu)) * p^(-(3*nu)) := by
  have hL := div_pos hn hp
  rw [Z.coordinate_lifetime n p hn hp, Z.relaxation_rate _ hL,
    Z.subchain_mobility _ hL, Z.collective_spring _ hL,
    mul_mul_mul_comm, ← Real.rpow_add hL, show 1-nu + -(1+2*nu) = -(3*nu) by ring,
    Real.rpow_neg hL.le, mul_inv_rev, inv_inv, Real.div_rpow hn.le hp.le,
    Real.rpow_neg hp.le, timeFactor]
  ring

/-- Orthogonality of the cosine modes yields their individual decay rates. -/
theorem cosine_mode_rate {N : ℕ} (p : Fin N) :
    Z.drift (RouseDynamics.mode p.val) =
      if p.val = 0 then 0 else (-(Z.lifetime N p.val)⁻¹) • RouseDynamics.mode (N := N) p.val := by
  rw [Z.cosine_drift, Finset.sum_eq_single p]
  · by_cases hp : p.val = 0
    · simp [hp]
    · have hnorm : (RouseDynamics.mode (N := N) p.val ⬝ᵥ RouseDynamics.mode p.val) ≠ 0 :=
        fun hz => RouseDynamics.mode_ne_zero p (dotProduct_self_eq_zero.mp hz)
      have hn : 0 < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt p.isLt)
      have hpos : 0 < (p.val : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hp)
      simp [hp, hnorm, Z.coordinate_lifetime _ _ hn hpos]
  · intro q _ hq
    simp [RouseDynamics.cosine_orthogonal hq]
  · simp

end ZimmModeAssumptions

/-- Subchain Stokes drag and thermal spring curvature realize the continuum
mode assumptions with the physical solvent and segment parameters. -/
def canonicalZimmModeModel (M : ModelAssumptions) (nu : ℝ) : ZimmModeAssumptions nu where
  mobilityFactor := (M.dragFactor * M.eta * M.length)⁻¹
  mobilityFactor_pos := inv_pos.mpr (mul_pos (mul_pos M.dragFactor_pos M.viscosity_pos) M.length_pos)
  springFactor := RouseDynamics.spring M.chain M.T
  springFactor_pos := by
    rw [RouseDynamics.spring_eq]
    exact div_pos (mul_pos (mul_pos (by norm_num) M.kB_pos) M.temperature_pos) (sq_pos_of_pos M.length_pos)
  mobility := M.modeMobility nu
  stiffness := M.modeSpring nu
  rate := fun L => M.modeMobility nu L * M.modeSpring nu L
  lifetime := M.modeTime nu
  drift := M.cosineDrift nu
  subchain_mobility L hL := by
    rw [Real.rpow_sub hL, Real.rpow_one, ModelAssumptions.modeMobility, ModelAssumptions.size]
    ring
  collective_spring L hL := by
    rw [Real.rpow_neg hL.le, Real.rpow_add hL, Real.rpow_one,
      mul_comm 2 nu, Real.rpow_mul hL.le, Real.rpow_two, ModelAssumptions.modeSpring]
    ring
  relaxation_rate _ _ := rfl
  coordinate_lifetime _ _ _ _ := rfl
  cosine_drift x := by simp only [ModelAssumptions.cosineDrift, neg_mul]

private theorem canonical_timeFactor (M : ModelAssumptions) (nu : ℝ) :
    (canonicalZimmModeModel M nu).timeFactor = M.timeFactor := by
  simp only [ZimmModeAssumptions.timeFactor, canonicalZimmModeModel, RouseDynamics.spring_eq,
    ModelAssumptions.timeFactor, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

namespace ModelAssumptions

variable (M : ModelAssumptions)

theorem zimm_spectrum {nu n p : ℝ} (hn : 0 < n) (hp : 0 < p) :
    M.modeTime nu n p = (M.timeFactor * n^(3*nu)) * p^(-(3*nu)) := by
  rw [← canonical_timeFactor M nu]
  exact (canonicalZimmModeModel M nu).zimm_spectrum hn hp

theorem cosine_mode_rate (nu : ℝ) {N : ℕ} (p : Fin N) :
    M.cosineDrift nu (RouseDynamics.mode p.val) =
      if p.val = 0 then 0 else (-(M.modeTime nu N p.val)⁻¹) • RouseDynamics.mode (N := N) p.val := by
  exact (canonicalZimmModeModel M nu).cosine_mode_rate p

theorem longest_time_size {nu n : ℝ} (hn : 0 < n) :
    M.modeTime nu n 1 = M.dragFactor * M.eta * (M.size nu n)^3 / (3 * M.kB * M.T) := by
  rw [M.zimm_spectrum hn zero_lt_one, Real.one_rpow, mul_one, size, mul_pow,
    ← Real.rpow_mul_natCast hn.le]
  simp only [Nat.cast_ofNat, timeFactor]
  ring_nf

theorem longest_mode {nu n p : ℝ} (hnu : 0 ≤ nu) (hn : 0 < n) (hp : 1 ≤ p) :
    M.modeTime nu n p ≤ M.modeTime nu n 1 := by
  rw [M.zimm_spectrum hn (by linarith), M.zimm_spectrum hn zero_lt_one, Real.one_rpow, mul_one]
  exact mul_le_of_le_one_right (mul_nonneg (M.timeFactor_pos.le) (Real.rpow_nonneg hn.le _))
    (Real.rpow_le_one_of_one_le_of_nonpos hp (by linarith))

end ModelAssumptions

namespace ZimmModeAssumptions

variable {nu : ℝ} (Z : ZimmModeAssumptions nu) (M : ModelAssumptions)

/-- The ratio to the actual discrete first Rouse time, with its power of N
removed, has a positive finite amplitude for positive bead friction. -/
theorem rouse_ratio_scaling {friction : ℝ} (hf : 0 < friction) :
    Tendsto (fun N : ℕ => (Z.lifetime N 1 /
      RouseDynamics.relaxationTime (RouseDynamics.spring M.chain M.T)
        friction N 1) / (N : ℝ)^(3*nu-2)) atTop
      (𝓝 (Z.timeFactor / (friction * M.length^2 / (3 * π^2 * M.kB * M.T)))) := by
  have hr := RouseDynamics.longest_relaxation_limit M.chain
    M.temperature_pos friction
  have hb := M.length_pos
  have hk := M.kB_pos
  have ht := M.temperature_pos
  apply (tendsto_const_nhds.div hr (by change friction * M.length^2 / (3 * π^2 * M.kB * M.T) ≠ 0
                                       positivity)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  rw [Z.zimm_spectrum hn zero_lt_one, Real.one_rpow, mul_one, Real.rpow_sub hn, Real.rpow_two]
  have := (Real.rpow_pos_of_pos hn (3*nu)).ne'
  simp only [Pi.div_apply]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  field_simp

theorem faster_than_rouse {friction : ℝ} (hnu : 3*nu < 2) (hf : 0 < friction) :
    Tendsto (fun N : ℕ => Z.lifetime N 1 /
      RouseDynamics.relaxationTime (RouseDynamics.spring M.chain M.T)
        friction N 1) atTop (𝓝 0) := by
  have hs := (tendsto_rpow_neg_atTop (show 0 < -(3*nu-2) by linarith)).comp
    tendsto_natCast_atTop_atTop
  simp only [neg_neg] at hs
  have h := (Z.rouse_ratio_scaling M hf).mul hs
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by exact_mod_cast hN) _).ne'

end ZimmModeAssumptions

namespace ModelAssumptions

variable (M : ModelAssumptions)

/-- The ratio to the actual discrete first Rouse time, with its power of N
removed, has a positive finite amplitude for positive bead friction. -/
theorem rouse_ratio_scaling (nu : ℝ) {friction : ℝ} (hf : 0 < friction) :
    Tendsto (fun N : ℕ => (M.modeTime nu N 1 /
      RouseDynamics.relaxationTime (RouseDynamics.spring M.chain M.T)
        friction N 1) / (N : ℝ)^(3*nu-2)) atTop
      (𝓝 (M.timeFactor / (friction * M.length^2 / (3 * π^2 * M.kB * M.T)))) := by
  rw [← canonical_timeFactor M nu]
  exact (canonicalZimmModeModel M nu).rouse_ratio_scaling M hf

theorem faster_than_rouse {nu friction : ℝ} (hnu : 3*nu < 2) (hf : 0 < friction) :
    Tendsto (fun N : ℕ => M.modeTime nu N 1 /
      RouseDynamics.relaxationTime (RouseDynamics.spring M.chain M.T)
        friction N 1) atTop (𝓝 0) :=
  (canonicalZimmModeModel M nu).faster_than_rouse M hnu hf

/-- The first Rouse mode is eventually slower for every size exponent below 2/3. -/
theorem eventually_shorter {nu friction : ℝ} (hnu : 3*nu < 2) (hf : 0 < friction) :
    ∀ᶠ N : ℕ in atTop, M.modeTime nu N 1 <
      RouseDynamics.relaxationTime (RouseDynamics.spring M.chain M.T) friction N 1 := by
  have h := (M.faster_than_rouse hnu hf).eventually_lt_const zero_lt_one
  filter_upwards [h, eventually_gt_atTop (1 : ℕ)] with N hratio hN
  have hk := M.kB_pos
  have ht := M.temperature_pos
  have hs : 0 < RouseDynamics.spring M.chain M.T := by
    rw [RouseDynamics.spring_eq]
    have := M.length_pos
    change 0 < 3 * M.kB * M.T / M.length^2
    positivity
  have hr := div_pos hf (mul_pos hs (RouseDynamics.eigenvalue_pos Nat.zero_lt_one hN))
  simpa only [one_mul, RouseDynamics.relaxationTime] using (div_lt_iff₀ hr).mp hratio

end ModelAssumptions

/-- Positive modes start at p = 1; the translation mode carries no stress. -/
def modeWeight (nu : ℝ) (j : ℕ) : ℝ := ((j:ℝ)+1)^(-(3*nu))

theorem mode_weights_summable {nu : ℝ} (hnu : 1/3 < nu) : Summable (modeWeight nu) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.mpr (by linarith : -(3*nu) < -1))
  unfold modeWeight
  simpa only [Nat.cast_add, Nat.cast_one] using h

def zetaSum (nu : ℝ) : ℝ := ∑' j, modeWeight nu j

theorem zetaSum_pos {nu : ℝ} (hnu : 1/3 < nu) : 0 < zetaSum nu := by
  apply (mode_weights_summable hnu).tsum_pos (fun j => ?_) 0
  · simp [modeWeight]
  · exact Real.rpow_nonneg (by positivity : 0 ≤ (j:ℝ)+1) _

/-- Independent Maxwell stress contributions with coordinate lifetimes tau. -/
def solutionViscosity (eta c avogadro kBT mass : ℝ) (tau : ℕ → ℝ) :=
  eta + ∫ t in Ioi (0:ℝ), (c * avogadro * kBT / mass) * ∑' j, exp ((-2 / tau j) * t)

theorem integrated_stress (tau : ℕ → ℝ) (hpos : ∀ j, 0 < tau j) (hs : Summable tau) :
    (∫ t in Ioi (0:ℝ), ∑' j, exp ((-2 / tau j) * t)) = (∑' j, tau j) / 2 := by
  have hneg (j : ℕ) : -2 / tau j < 0 := div_neg_of_neg_of_pos (by norm_num) (hpos j)
  have hi (j : ℕ) : (∫ t in Ioi (0:ℝ), exp ((-2 / tau j) * t)) = tau j / 2 := by
    rw [integral_exp_mul_Ioi (hneg j)]
    simp [div_eq_mul_inv]
  have hn (j : ℕ) : (∫ t in Ioi (0:ℝ), ‖exp ((-2 / tau j) * t)‖) = tau j / 2 := by
    simpa only [Real.norm_eq_abs, abs_of_pos (exp_pos _)] using hi j
  rw [← integral_tsum_of_summable_integral_norm (fun j => integrableOn_exp_mul_Ioi (hneg j) 0)
    (by simp only [hn]; exact hs.div_const 2)]
  simp_rw [hi, div_eq_mul_inv]
  rw [tsum_mul_right]

/-- The concentration limit is taken through positive dilute concentrations. -/
theorem intrinsic_viscosity {eta : ℝ} (he : 0 < eta) (avogadro kBT mass : ℝ)
    (tau : ℕ → ℝ) (hpos : ∀ j, 0 < tau j) (hs : Summable tau) :
    Tendsto (fun c => (solutionViscosity eta c avogadro kBT mass tau - eta) / (eta*c))
      (𝓝[>] 0) (𝓝 (avogadro * kBT / (2*eta*mass) * ∑' j, tau j)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with c hc
  have hc' : 0 < c := hc
  rw [solutionViscosity, integral_const_mul, integrated_stress tau hpos hs]
  simp only [add_sub_cancel_left, div_eq_mul_inv, mul_inv_rev]
  field_simp

/-- Independent equal-weight Maxwell modes use twice the coordinate decay rate.
The modulus law is imposed at positive time; its integral gives the excess
over the solvent viscosity. The index j represents the positive mode p = j+1. -/
structure ZimmViscoelasticAssumptions {nu : ℝ} (Z : ZimmModeAssumptions nu)
    (eta avogadro kBT : ℝ) where
  modulus (n mass c t : ℝ) : ℝ
  viscosity (n mass c : ℝ) : ℝ
  maxwell_stress : ∀ n mass c t, 0 < n → 0 < t →
    modulus n mass c t = (c * avogadro * kBT / mass) *
      ∑' j : ℕ, exp ((-2 / Z.lifetime n (j+1)) * t)
  viscosity_integral : ∀ n mass c, 0 < n →
    viscosity n mass c = eta + ∫ t in Ioi (0:ℝ), modulus n mass c t

/-- Concrete dilute Maxwell modulus and solution viscosity for a given mode model. -/
def canonicalViscoelasticModel {nu : ℝ} (Z : ZimmModeAssumptions nu)
    (eta avogadro kBT : ℝ) : ZimmViscoelasticAssumptions Z eta avogadro kBT where
  modulus n mass c t := (c * avogadro * kBT / mass) *
    ∑' j : ℕ, exp ((-2 / Z.lifetime n (j+1)) * t)
  viscosity n mass c := solutionViscosity eta c avogadro kBT mass (fun j => Z.lifetime n (j+1))
  maxwell_stress _ _ _ _ _ _ := rfl
  viscosity_integral _ _ _ _ := rfl

namespace ZimmModeAssumptions

/-- The positive coordinate lifetimes are summable for nu > 1/3; their sum
sets the integrated Maxwell stress with the factor of one half. -/
theorem viscosity_mode_sum {nu : ℝ} (Z : ZimmModeAssumptions nu) {n : ℝ} (hnu : 1/3 < nu) (hn : 0 < n) :
    let tau := fun j : ℕ => Z.lifetime n (j+1)
    (∀ j, 0 < tau j) ∧ Summable tau ∧
      (∑' j, tau j) = Z.timeFactor * n^(3*nu) * zetaSum nu := by
  have he (j : ℕ) : Z.lifetime n (j+1) = (Z.timeFactor * n^(3*nu)) * modeWeight nu j :=
    Z.zimm_spectrum hn (by positivity)
  simp only [he]
  refine ⟨fun j => ?_, (mode_weights_summable hnu).mul_left _, tsum_mul_left⟩
  unfold modeWeight
  have : 0 < Z.timeFactor := inv_pos.mpr (mul_pos Z.mobilityFactor_pos Z.springFactor_pos)
  positivity

end ZimmModeAssumptions

namespace ZimmViscoelasticAssumptions

variable {nu eta avogadro kBT : ℝ} {Z : ZimmModeAssumptions nu}
  (V : ZimmViscoelasticAssumptions Z eta avogadro kBT)

/-- Integrating the specified stress kernel gives the canonical viscosity
functional for any realization of the two constitutive stress laws. -/
theorem viscosity_eq {n : ℝ} (hn : 0 < n) (mass c : ℝ) :
    V.viscosity n mass c = solutionViscosity eta c avogadro kBT mass
      (fun j => Z.lifetime n (j+1)) := by
  rw [V.viscosity_integral n mass c hn, solutionViscosity]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht => V.maxwell_stress n mass c t hn ht

/-- Dilute intrinsic viscosity with the complete positive-mode series. -/
theorem intrinsic_viscosity_limit {n : ℝ} (hn : 0 < n) (he : 0 < eta)
    (hnu : 1/3 < nu) (mass : ℝ) :
    Tendsto (fun c => (V.viscosity n mass c - eta) / (eta*c)) (𝓝[>] 0)
      (𝓝 (avogadro*kBT / (2*eta*mass) * (Z.timeFactor*n^(3*nu)*zetaSum nu))) := by
  obtain ⟨hp, hs, hsum⟩ := Z.viscosity_mode_sum hnu hn
  simp only [V.viscosity_eq hn, ← hsum]
  exact intrinsic_viscosity he avogadro kBT mass _ hp hs

/-- With positive segment mass m and n = mass/m, the intrinsic viscosity
has the Mark–Houwink exponent 3 nu - 1 and a mass-independent prefactor. -/
theorem mark_houwink {m mass : ℝ} (hm : 0 < m) (hM : 0 < mass) (he : 0 < eta)
    (hnu : 1/3 < nu) :
    Tendsto (fun c => (V.viscosity (mass/m) mass c - eta) / (eta*c)) (𝓝[>] 0)
      (𝓝 ((avogadro*kBT*Z.timeFactor*zetaSum nu / (2*eta*m^(3*nu))) * mass^(3*nu-1))) := by
  convert V.intrinsic_viscosity_limit (div_pos hM hm) he hnu mass using 2
  rw [Real.rpow_sub_one hM.ne', Real.div_rpow hM.le hm.le]
  ring

end ZimmViscoelasticAssumptions

namespace ModelAssumptions

variable (M : ModelAssumptions)

/-- Continuum Flory–Fox factor, including the sum over positive stress modes. -/
def floryFactor (avogadro nu : ℝ) := avogadro * M.dragFactor * zetaSum nu / 6

theorem floryFactor_pos {avogadro nu : ℝ} (ha : 0 < avogadro) (hnu : 1/3 < nu) :
    0 < M.floryFactor avogadro nu :=
  div_pos (mul_pos (mul_pos ha M.dragFactor_pos) (zetaSum_pos hnu)) (by norm_num)

theorem flory_fox {nu n : ℝ} (hnu : 1/3 < nu) (hn : 0 < n) (avogadro mass : ℝ) :
    Tendsto (fun c => (solutionViscosity M.eta c avogadro (M.kB*M.T) mass
      (fun j => M.modeTime nu n (j+1)) - M.eta) / (M.eta*c))
      (𝓝[>] 0) (𝓝 (M.floryFactor avogadro nu * (M.size nu n)^3 / mass)) := by
  have h := (canonicalViscoelasticModel (canonicalZimmModeModel M nu) M.eta avogadro
    (M.kB*M.T)).intrinsic_viscosity_limit hn M.viscosity_pos hnu mass
  rw [canonical_timeFactor] at h
  change Tendsto (fun c => (solutionViscosity M.eta c avogadro (M.kB*M.T) mass
    (fun j => M.modeTime nu n (j+1)) - M.eta) / (M.eta*c)) _ _ at h
  convert h using 2
  rw [size, mul_pow, ← Real.rpow_mul_natCast hn.le]
  have hk := M.kB_pos.ne'
  have ht := M.temperature_pos.ne'
  have he := M.viscosity_pos.ne'
  simp only [floryFactor, timeFactor, Nat.cast_ofNat, mul_comm nu (3:ℝ)]
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp
  ring

/-- With mass m per segment, N = M/m. The coefficient is independent of M. -/
theorem mark_houwink {nu m mass : ℝ} (hnu : 1/3 < nu) (hm : 0 < m) (hM : 0 < mass)
    (avogadro : ℝ) :
    Tendsto (fun c => (solutionViscosity M.eta c avogadro (M.kB*M.T) mass
      (fun j => M.modeTime nu (mass/m) (j+1)) - M.eta) / (M.eta*c))
      (𝓝[>] 0) (𝓝 ((M.floryFactor avogadro nu * M.length^3 / m^(3*nu)) * mass^(3*nu-1))) := by
  convert M.flory_fox hnu (div_pos hM hm) avogadro mass using 2
  rw [size, mul_pow, ← Real.rpow_mul_natCast (div_pos hM hm).le, Real.div_rpow hM.le hm.le,
    Real.rpow_sub_one hM.ne']
  simp only [Nat.cast_ofNat, mul_comm nu (3:ℝ)]
  ring

end ModelAssumptions

theorem solvent_exponents :
    (3*(1/2:ℝ) = 3/2 ∧ 3*(1/2:ℝ)-1 = 1/2 ∧ 3*(1/2:ℝ) < 2) ∧
    (3*(3/5:ℝ) = 9/5 ∧ 3*(3/5:ℝ)-1 = 4/5 ∧ 3*(3/5:ℝ) < 2) := by norm_num

/-- In unit thermal and solvent parameters, the first mode of a four-segment
theta chain has lifetime 8/3. For two beads at unit separation the finite
Kirkwood radius is 2 and the self and pair diffusion terms both survive. -/
theorem worked_example :
    let M : ModelAssumptions :=
      ⟨⟨FreelyJointedChain.unitChain, 1, zero_lt_one, 0⟩, 1, zero_lt_one,
        1, zero_lt_one, 1, zero_lt_one⟩
    let q : Fin 2 → Fin 2 → ℝ := fun _ _ => 1
    M.modeTime (1/2) 4 1 = 8/3 ∧ hydrodynamicRadius q = 2 ∧
      kirkwood 1 1 1 q = 1/2 + 1/(12*π) := by
  dsimp only
  constructor
  · rw [ModelAssumptions.longest_time_size _ (by norm_num)]
    norm_num [ModelAssumptions.size, FreelyJointedChain.unitChain, ← Real.sqrt_eq_rpow]
  · have hr : hydrodynamicRadius (fun _ _ : Fin 2 => (1:ℝ)) = 2 := by
      norm_num [hydrodynamicRadius, pairSum, Fin.sum_univ_two]
    refine ⟨hr, ?_⟩
    rw [kirkwood_radius_decomposition, hr]
    norm_num
    ring

end

/-- Unconditional realizability witness for `ModelAssumptions` using unit chain and solvent parameters. -/
theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨⟨FreelyJointedChain.unitChain, 1, zero_lt_one, 0⟩, 1, zero_lt_one,
    1, zero_lt_one, 1, zero_lt_one⟩⟩

end ChemPaperLib.PolymerAndSoftMatter.ZimmDynamics
