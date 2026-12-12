import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import ChemPaperLib.SpectroscopyAndPhotochemistry.RotationalSpectrum

/-!
# Normal modes of polyatomic molecules and the GF eigenvalue problem

At equilibrium, rigid velocities have the form t + w x r. The kernel of this
map detects the rotation about the molecular axis in the linear case.
A linear configuration must contain two distinct sites.

For harmonic coordinates with diagonal positive masses, conjugating the
force matrix by the inverse square root of the mass matrix gives a real
symmetric eigenproblem. Coordinates may describe an already reduced
vibrational space; a Cartesian Hessian can also have zero frequencies.

Reference: Wilson, Decius and Cross, Molecular Vibrations: The Theory of
Infrared and Raman Vibrational Spectra (1955), Ch. 4. The quadratic model
excludes anharmonicity, Coriolis coupling and higher-order mode mixing.
-/

namespace ChemPaperLib.SpectroscopyAndPhotochemistry.VibrationalNormalModes

noncomputable section

open Matrix Module
open scoped Matrix BigOperators

abbrev Vec3 := Fin 3 → ℝ
abbrev Cartesian (N : ℕ) := Fin N × Fin 3 → ℝ

variable {N : ℕ}

/-- Evaluate the translational and angular velocity at every nuclear site. -/
def rigidVelocity (r : Fin N → Vec3) : Vec3 × Vec3 →ₗ[ℝ] Cartesian N where
  toFun p ia := (p.1 + p.2 ⨯₃ r ia.1) ia.2
  map_add' p q := by
    funext ia
    simp [map_add, add_assoc, add_left_comm, add_comm]
  map_smul' c p := by
    funext ia
    simp [map_smul, mul_add]

def rigidSubspace (r : Fin N → Vec3) := LinearMap.range (rigidVelocity r)

/-- Two bonds from the same site span a plane. -/
def Nonlinear (r : Fin N → Vec3) : Prop :=
  ∃ a b c, (r b - r a) ⨯₃ (r c - r a) ≠ 0

/-- All sites lie on the line through two distinct nuclear positions. -/
def LinearGeometry (r : Fin N → Vec3) : Prop :=
  ∃ a b, r b - r a ≠ 0 ∧ ∀ i, ∃ s : ℝ, s • (r b - r a) = r i - r a

private theorem parallel_of_cross_zero {u v : Vec3} (hu : u ≠ 0) (h : u ⨯₃ v = 0) :
    ∃ s : ℝ, s • u = v := by
  by_contra! hn
  exact (crossProduct_ne_zero_iff_linearIndependent.mpr
    ((LinearIndependent.pair_iff' hu).mpr hn)) h

private theorem rigid_kernel_iff (r : Fin N → Vec3) (a : Fin N) (p : Vec3 × Vec3) :
    p ∈ LinearMap.ker (rigidVelocity r) ↔
      p.1 = -(p.2 ⨯₃ r a) ∧ ∀ i, p.2 ⨯₃ (r i - r a) = 0 := by
  change (rigidVelocity r p = 0) ↔ _
  constructor
  · intro h
    have hz (i : Fin N) : p.1 + p.2 ⨯₃ r i = 0 :=
      funext fun j => congrFun h (i, j)
    refine ⟨eq_neg_of_add_eq_zero_left (hz a), fun i => ?_⟩
    rw [map_sub, sub_eq_zero]
    exact add_left_cancel ((hz i).trans (hz a).symm)
  · rintro ⟨ht, hw⟩
    funext ⟨i, j⟩
    have h := hw i
    rw [map_sub, sub_eq_zero] at h
    change (p.1 + p.2 ⨯₃ r i) j = 0
    rw [ht, h, neg_add_cancel]
    rfl

private theorem parameter_dimension : finrank ℝ (Vec3 × Vec3) = 6 := by
  simp [Vec3, Module.finrank_prod]

theorem rigid_finrank_nonlinear {r : Fin N → Vec3} (hr : Nonlinear r) :
    finrank ℝ (rigidSubspace r) = 6 := by
  obtain ⟨a, b, c, hbc⟩ := hr
  have hk : LinearMap.ker (rigidVelocity r) = ⊥ := by
    apply eq_bot_iff.mpr
    intro p hp
    obtain ⟨ht, hw⟩ := (rigid_kernel_iff r a p).mp hp
    have hrot : p.2 = 0 := by
      by_contra hn
      obtain ⟨s, hs⟩ := parallel_of_cross_zero hn (hw b)
      obtain ⟨t, ht'⟩ := parallel_of_cross_zero hn (hw c)
      apply hbc
      simp [← hs, ← ht', map_smul]
    exact Prod.ext (by simpa [hrot] using ht) hrot
  have h := (rigidVelocity r).finrank_range_add_finrank_ker
  rw [hk, finrank_bot, add_zero, parameter_dimension] at h
  exact h

theorem rigid_finrank_linear {r : Fin N → Vec3} (hr : LinearGeometry r) :
    finrank ℝ (rigidSubspace r) = 5 := by
  obtain ⟨a, b, hd, hline⟩ := hr
  let d := r b - r a
  let axis : Vec3 × Vec3 := (-(d ⨯₃ r a), d)
  have haxis : axis ≠ 0 := fun h => hd (congrArg Prod.snd h)
  have hk : LinearMap.ker (rigidVelocity r) = ℝ ∙ axis := by
    ext p
    rw [rigid_kernel_iff r a, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨ht, hw⟩
      have hz : d ⨯₃ p.2 = 0 := by rw [← cross_anticomm, hw b, neg_zero]
      obtain ⟨s, hs⟩ := parallel_of_cross_zero hd hz
      change s • d = p.2 at hs
      refine ⟨s, Prod.ext ?_ hs⟩
      change s • (-(d ⨯₃ r a)) = p.1
      rw [ht, ← hs, map_smul, LinearMap.smul_apply, smul_neg]
    · rintro ⟨s, rfl⟩
      constructor
      · change s • (-(d ⨯₃ r a)) = -((s • d) ⨯₃ r a)
        rw [map_smul, LinearMap.smul_apply, smul_neg]
      · intro i
        obtain ⟨t, ht⟩ := hline i
        change (s • d) ⨯₃ (r i - r a) = 0
        rw [← ht]
        simp [d, map_smul]
  have h := (rigidVelocity r).finrank_range_add_finrank_ker
  rw [hk, finrank_span_singleton haxis, parameter_dimension] at h
  change finrank ℝ (LinearMap.range _) = 5
  exact Nat.add_right_cancel (m := 1) h

/-- The mass of a nucleus occurs on each of its three Cartesian coordinates. -/
def nuclearMass (m : Fin N → ℝ) : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ :=
  diagonal fun ia => m ia.1

def vibrationalSubspace (m : Fin N → ℝ) (r : Fin N → Vec3) :=
  (nuclearMass m).toBilin'.orthogonal (rigidSubspace r)

theorem mem_vibrationalSubspace (m : Fin N → ℝ) (r : Fin N → Vec3) (v : Cartesian N) :
    v ∈ vibrationalSubspace m r ↔
      ∀ u ∈ rigidSubspace r, u ⬝ᵥ (nuclearMass m *ᵥ v) = 0 := by
  simp only [vibrationalSubspace, LinearMap.BilinForm.mem_orthogonal_iff, Matrix.toBilin'_apply']

private theorem vibration_codimension {m : Fin N → ℝ} (hm : ∀ i, 0 < m i)
    (r : Fin N → Vec3) : finrank ℝ (vibrationalSubspace m r) =
      3 * N - finrank ℝ (rigidSubspace r) := by
  have hn : (nuclearMass m).toBilin'.Nondegenerate :=
    LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr (by
      simp [nuclearMass, det_diagonal, Finset.prod_ne_zero_iff, (hm _).ne'])
  rw [vibrationalSubspace, LinearMap.BilinForm.finrank_orthogonal hn]
  simp [Nat.mul_comm]

theorem vibrational_finrank_nonlinear {m : Fin N → ℝ} (hm : ∀ i, 0 < m i)
    {r : Fin N → Vec3} (hr : Nonlinear r) :
    finrank ℝ (vibrationalSubspace m r) = 3 * N - 6 := by
  rw [vibration_codimension hm, rigid_finrank_nonlinear hr]

theorem vibrational_finrank_linear {m : Fin N → ℝ} (hm : ∀ i, 0 < m i)
    {r : Fin N → Vec3} (hr : LinearGeometry r) :
    finrank ℝ (vibrationalSubspace m r) = 3 * N - 5 := by
  rw [vibration_codimension hm, rigid_finrank_linear hr]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Change from displacement coordinates to mass-weighted coordinates. -/
def massWeight {m : ι → ℝ} (hm : ∀ i, 0 < m i) : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) where
  toFun v i := √(m i) * v i
  invFun q i := (√(m i))⁻¹ * q i
  left_inv v := funext fun i => by simp [(Real.sqrt_pos.mpr (hm i)).ne']
  right_inv q := funext fun i => by simp [(Real.sqrt_pos.mpr (hm i)).ne']
  map_add' v w := funext fun i => by simp [mul_add]
  map_smul' c v := funext fun i => by simp [mul_left_comm]

def inverseSqrtMass (m : ι → ℝ) := diagonal fun i => (√(m i))⁻¹

def weightedHessian (m : ι → ℝ) (F : Matrix ι ι ℝ) :=
  inverseSqrtMass m * F * inverseSqrtMass m

theorem weightedHessian_isHermitian (m : ι → ℝ) {F : Matrix ι ι ℝ} (hF : F.IsHermitian) :
    (weightedHessian m F).IsHermitian := by
  have hD := isHermitian_diagonal (fun i => (√(m i))⁻¹)
  rw [weightedHessian, IsHermitian, conjTranspose_mul, conjTranspose_mul,
    show (inverseSqrtMass m)ᴴ = inverseSqrtMass m from hD.eq, hF.eq, Matrix.mul_assoc]

theorem generalized_iff_GF {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    (F : Matrix ι ι ℝ) (v : ι → ℝ) (l : ℝ) :
    F *ᵥ v = l • (diagonal m *ᵥ v) ↔ ((diagonal m)⁻¹ * F) *ᵥ v = l • v := by
  have hu : IsUnit (diagonal m).det := isUnit_iff_ne_zero.mpr (by
    simp [det_diagonal, Finset.prod_ne_zero_iff, (hm _).ne'])
  rw [← mulVec_mulVec]
  constructor
  · intro h
    rw [h, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
  · intro h
    have hh := congrArg (fun x => diagonal m *ᵥ x) h
    simpa only [mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ hu, mulVec_smul] using hh

theorem generalized_iff_weighted {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    (F : Matrix ι ι ℝ) (v : ι → ℝ) (l : ℝ) :
    F *ᵥ v = l • (diagonal m *ᵥ v) ↔
      weightedHessian m F *ᵥ massWeight hm v = l • massWeight hm v := by
  have hc : inverseSqrtMass m *ᵥ massWeight hm v = v := by
    funext i
    rw [inverseSqrtMass, mulVec_diagonal]
    change (√(m i))⁻¹ * (√(m i) * v i) = v i
    simp [(Real.sqrt_pos.mpr (hm i)).ne']
  rw [weightedHessian, ← mulVec_mulVec, ← mulVec_mulVec, hc]
  simp only [funext_iff, Pi.smul_apply, smul_eq_mul, inverseSqrtMass, mulVec_diagonal]
  apply forall_congr'
  intro i
  change _ ↔ (√(m i))⁻¹ * (F *ᵥ v) i = l * (√(m i) * v i)
  rw [inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr (hm i)).ne']
  rw [← Real.sq_sqrt (hm i).le]
  rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
  ring_nf

theorem generalized_eigenvalue_nonneg {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    {F : Matrix ι ι ℝ} (hF : F.PosSemidef) {v : ι → ℝ} (hv : v ≠ 0) {l : ℝ}
    (he : F *ᵥ v = l • (diagonal m *ᵥ v)) : 0 ≤ l := by
  have hpos : 0 < v ⬝ᵥ (diagonal m *ᵥ v) := by
    simpa using (Matrix.PosDef.diagonal hm).dotProduct_mulVec_pos hv
  have hnn : 0 ≤ v ⬝ᵥ (F *ᵥ v) := by simpa using hF.dotProduct_mulVec_nonneg v
  rw [he, dotProduct_smul, smul_eq_mul] at hnn
  exact nonneg_of_mul_nonneg_left hnn hpos

/-- Spectral basis of the weighted Hessian pulled back to displacement space. -/
def normalBasis {m : ι → ℝ} (hm : ∀ i, 0 < m i) {F : Matrix ι ι ℝ}
    (hF : F.IsHermitian) : Basis ι ℝ (ι → ℝ) :=
  (weightedHessian_isHermitian m hF).eigenvectorBasis.toBasis.map
    ((WithLp.linearEquiv 2 ℝ (ι → ℝ)).trans (massWeight hm).symm)

def normalEigenvalue (m : ι → ℝ) {F : Matrix ι ι ℝ} (hF : F.IsHermitian) :=
  (weightedHessian_isHermitian m hF).eigenvalues

private theorem weight_normalBasis {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    {F : Matrix ι ι ℝ} (hF : F.IsHermitian) (k : ι) :
    massWeight hm (normalBasis hm hF k) =
      WithLp.ofLp ((weightedHessian_isHermitian m hF).eigenvectorBasis k) := by
  simp [normalBasis]

theorem normalBasis_generalized {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    {F : Matrix ι ι ℝ} (hF : F.IsHermitian) (k : ι) :
    F *ᵥ normalBasis hm hF k =
      normalEigenvalue m hF k • (diagonal m *ᵥ normalBasis hm hF k) := by
  apply (generalized_iff_weighted hm ..).mpr
  rw [weight_normalBasis]
  exact (weightedHessian_isHermitian m hF).mulVec_eigenvectorBasis k

private theorem weighted_dot {m : ι → ℝ} (hm : ∀ i, 0 < m i) (x y : ι → ℝ) :
    x ⬝ᵥ (diagonal m *ᵥ y) = massWeight hm x ⬝ᵥ massWeight hm y := by
  apply Finset.sum_congr rfl
  intro i _
  change x i * _ = (√(m i) * x i) * (√(m i) * y i)
  rw [mulVec_diagonal]
  linear_combination -(x i * y i) * Real.sq_sqrt (hm i).le

theorem normalBasis_mass_orthogonal {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    {F : Matrix ι ι ℝ} (hF : F.IsHermitian) (j k : ι) :
    normalBasis hm hF j ⬝ᵥ (diagonal m *ᵥ normalBasis hm hF k) =
      if j = k then 1 else 0 := by
  rw [weighted_dot hm, weight_normalBasis, weight_normalBasis, dotProduct_comm]
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
    (orthonormal_iff_ite.mp (weightedHessian_isHermitian m hF).eigenvectorBasis.orthonormal j k)

theorem normalBasis_force_orthogonal {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    {F : Matrix ι ι ℝ} (hF : F.IsHermitian) (j k : ι) :
    normalBasis hm hF j ⬝ᵥ (F *ᵥ normalBasis hm hF k) =
      normalEigenvalue m hF k * (if j = k then 1 else 0) := by
  rw [normalBasis_generalized hm hF, dotProduct_smul, normalBasis_mass_orthogonal hm hF,
    smul_eq_mul]

/-- Synthesize a physical displacement or velocity from its modal components. -/
def fromModes (b : Basis ι ℝ (ι → ℝ)) (Q : ι → ℝ) : ι → ℝ := ∑ k, Q k • b k

private theorem quadratic_in_modes (A : Matrix ι ι ℝ) (b : Basis ι ℝ (ι → ℝ))
    (d Q : ι → ℝ) (h : ∀ j k, b j ⬝ᵥ (A *ᵥ b k) = d k * (if j = k then 1 else 0)) :
    fromModes b Q ⬝ᵥ (A *ᵥ fromModes b Q) = ∑ k, d k * Q k ^ 2 := by
  unfold fromModes
  rw [sum_dotProduct, mulVec_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [smul_dotProduct, dotProduct_sum, mulVec_smul, dotProduct_smul, h, smul_eq_mul]
  simp [mul_ite, sq]
  ring

theorem kinetic_energy_decoupled {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    {F : Matrix ι ι ℝ} (hF : F.IsHermitian) (P : ι → ℝ) :
    let v := fromModes (normalBasis hm hF) P
    (1 / 2 : ℝ) * (v ⬝ᵥ (diagonal m *ᵥ v)) = (1 / 2 : ℝ) * ∑ k, P k ^ 2 := by
  dsimp only
  rw [quadratic_in_modes _ _ (fun _ => 1) P (fun j k => by
    simpa using normalBasis_mass_orthogonal hm hF j k)]
  simp

theorem potential_energy_decoupled {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    {F : Matrix ι ι ℝ} (hF : F.IsHermitian) (Q : ι → ℝ) :
    let x := fromModes (normalBasis hm hF) Q
    (1 / 2 : ℝ) * (x ⬝ᵥ (F *ᵥ x)) =
      (1 / 2 : ℝ) * ∑ k, normalEigenvalue m hF k * Q k ^ 2 := by
  dsimp only
  rw [quadratic_in_modes _ _ _ Q (normalBasis_force_orthogonal hm hF)]

/-- In unit modal mass the canonical momentum equals the modal velocity. -/
theorem harmonic_hamiltonian_decoupled {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    {F : Matrix ι ι ℝ} (hF : F.PosSemidef) (P Q : ι → ℝ) :
    let b := normalBasis hm hF.isHermitian
    let v := fromModes b P
    let x := fromModes b Q
    (1 / 2 : ℝ) * (v ⬝ᵥ (diagonal m *ᵥ v)) + (1 / 2 : ℝ) * (x ⬝ᵥ (F *ᵥ x)) =
      ∑ k, (1 / 2 : ℝ) * (P k ^ 2 + (√(normalEigenvalue m hF.isHermitian k)) ^ 2 * Q k ^ 2) := by
  dsimp only
  rw [kinetic_energy_decoupled hm hF.isHermitian, potential_energy_decoupled hm hF.isHermitian,
    ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hk := generalized_eigenvalue_nonneg hm hF ((normalBasis hm hF.isHermitian).ne_zero k)
    (normalBasis_generalized hm hF.isHermitian k)
  rw [Real.sq_sqrt hk]

/-- Nuclear geometry, inertial parameters, and the Cartesian Hessian at a minimum. -/
structure ModelAssumptions (N : ℕ) where
  position : Fin N → Vec3
  mass : Fin N → ℝ
  mass_pos : ∀ i, 0 < mass i
  force : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ
  force_psd : force.PosSemidef

/-- Restrict the harmonic form to actual vibrational displacements. Its basis
has exactly the size computed by the two vibrational dimension theorems.
The eigen-equation is tested against every allowed displacement. -/
theorem modelAssumptions_bridge (model : ModelAssumptions N) :
    let V := vibrationalSubspace model.mass model.position
    let M := nuclearMass model.mass
    ∃ b : Basis (Fin (finrank ℝ V)) ℝ V, ∃ freq : Fin (finrank ℝ V) → ℝ,
      (∀ k, 0 ≤ freq k) ∧
      (∀ j k, (b j : Cartesian N) ⬝ᵥ (M *ᵥ (b k : Cartesian N)) = if j = k then 1 else 0) ∧
      ∀ k (x : V), (x : Cartesian N) ⬝ᵥ (model.force *ᵥ (b k : Cartesian N)) =
        freq k ^ 2 * ((x : Cartesian N) ⬝ᵥ (M *ᵥ (b k : Cartesian N))) := by
  let V := vibrationalSubspace model.mass model.position
  let M := nuclearMass model.mass
  have hM : M.PosDef := Matrix.PosDef.diagonal fun i => model.mass_pos i.1
  let massForm := M.toBilin'.restrict V
  let forceForm := model.force.toBilin'.restrict V
  have hmassSym : massForm.IsSymm := ⟨fun x y =>
    (Matrix.isSymm_toBilin'_iff_isSymm.mpr hM.isHermitian.isSymm).eq x y⟩
  have hforceSym : forceForm.IsSymm := ⟨fun x y =>
    (Matrix.isSymm_toBilin'_iff_isSymm.mpr model.force_psd.isHermitian.isSymm).eq x y⟩
  obtain ⟨e, he⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.mp hmassSym)
  let d := fun k => massForm (e k) (e k)
  let K := forceForm.toMatrix e
  have hd (k) : 0 < d k := by
    have hv : (e k : Cartesian N) ≠ 0 := fun h => e.ne_zero k (Subtype.ext h)
    change 0 < M.toBilin' (e k) (e k)
    rw [Matrix.toBilin'_apply']
    simpa only [star_trivial] using hM.dotProduct_mulVec_pos hv
  have hdiag : massForm.toMatrix e = diagonal d := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [d]
    · simp [diagonal, h, he h]
  let C := e.equivFun.symm
  have hmass (x y) : (C x : Cartesian N) ⬝ᵥ (M *ᵥ (C y : Cartesian N)) =
      x ⬝ᵥ (diagonal d *ᵥ y) := by
    rw [← hdiag, massForm.dotProduct_toMatrix_mulVec]
    exact (Matrix.toBilin'_apply' ..).symm
  have hforce (x y) : (C x : Cartesian N) ⬝ᵥ (model.force *ᵥ (C y : Cartesian N)) =
      x ⬝ᵥ (K *ᵥ y) := by
    rw [show K = forceForm.toMatrix e from rfl, forceForm.dotProduct_toMatrix_mulVec]
    exact (Matrix.toBilin'_apply' ..).symm
  have hK : K.IsHermitian := isHermitian_iff_isSymm.mpr
    ((LinearMap.BilinForm.isSymm_toMatrix_iff_isSymm e).mpr hforceSym)
  have hpsd : K.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hK fun x => by
    rw [star_trivial, ← hforce]
    simpa only [star_trivial] using model.force_psd.dotProduct_mulVec_nonneg (C x : Cartesian N)
  let b := normalBasis hd hK
  let l := normalEigenvalue d hK
  have heig (k) : K *ᵥ b k = l k • (diagonal d *ᵥ b k) := normalBasis_generalized hd hK k
  have hnn (k) : 0 ≤ l k := generalized_eigenvalue_nonneg hd hpsd (b.ne_zero k) (heig k)
  refine ⟨b.map C, fun k => √(l k), fun _ => Real.sqrt_nonneg _, ?_, ?_⟩
  · intro j k
    exact (hmass (b j) (b k)).trans (normalBasis_mass_orthogonal hd hK j k)
  · intro k x
    obtain ⟨u, rfl⟩ := C.surjective x
    change (C u : Cartesian N) ⬝ᵥ (model.force *ᵥ (C (b k) : Cartesian N)) =
      (√(l k)) ^ 2 * ((C u : Cartesian N) ⬝ᵥ (M *ᵥ (C (b k) : Cartesian N)))
    rw [hforce, hmass, Real.sq_sqrt (hnn k), heig, dotProduct_smul, smul_eq_mul]

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions 1) :=
  ⟨⟨fun _ => 0, fun _ => 1, fun _ => one_pos, 1, Matrix.PosSemidef.one⟩⟩

end ChemPaperLib.SpectroscopyAndPhotochemistry.VibrationalNormalModes
