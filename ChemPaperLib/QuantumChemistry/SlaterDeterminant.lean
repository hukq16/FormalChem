import ChemPaperLib.QuantumChemistry.DeterminantExpansion
import ChemPaperLib.QuantumChemistry.SpinHalf
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Finite Slater states

An occupied list gives an exterior product. In the orthonormal occupation basis its
coordinates are minors of the orbital matrix. Each coordinate uses one ordered subset,
so the Hilbert norm counts each occupation once. Evaluation on an ordered list of
one-particle probes retains the electron-exchange sign.

A repeated orbital forces the state to vanish. The general criterion is linear
dependence; repetition is an exact criterion for selections from an orthonormal pool.
Two-electron amplitudes split into the two exchange sectors. At general particle
number the fermionic sector is the corresponding exterior power.
-/

namespace ChemPaperLib.QuantumChemistry.SlaterDeterminant

noncomputable section

open scoped Matrix InnerProductSpace
open exteriorPower

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable {n d : ℕ}

/-- A Slater state in the fixed-particle sector of fermionic Fock space. -/
abbrev slater (𝕜 : Type*) [Field 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (v : Fin n → V) := ιMulti 𝕜 n v

/-- Rows evaluate individual electron coordinates; columns are occupied orbitals. -/
def amplitude (𝕜 : Type*) [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] (x v : Fin n → V) : 𝕜 :=
  (Matrix.of fun i j => inner 𝕜 (x i) (v j)).det

/-- Exterior-basis coefficients with the ordinary Euclidean inner product. -/
def occupationVector (b : OrthonormalBasis (Fin d) 𝕜 E) (w : ⋀[𝕜]^n E) :
    EuclideanSpace 𝕜 (Set.powersetCard (Fin d) n) :=
  WithLp.toLp 2 fun s => (b.toBasis.exteriorPower n).repr w s

/-- Ordered one-particle probes for an occupation basis vector. -/
def occupiedBasis (b : OrthonormalBasis (Fin d) 𝕜 E) (s : Set.powersetCard (Fin d) n) :
    Fin n → E := fun j => b (Set.powersetCard.ofFinEmbEquiv.symm s j)

/-- Each occupation coefficient is the corresponding orbital minor. -/
theorem occupation_coefficient_eq_det (b : OrthonormalBasis (Fin d) 𝕜 E)
    (v : Fin n → E) (s : Set.powersetCard (Fin d) n) :
    occupationVector b (slater 𝕜 v) s = amplitude 𝕜 (occupiedBasis b s) v := by
  change (b.toBasis.exteriorPower n).repr _ s = _
  rw [basis_repr_apply, ιMultiDual_apply_ιMulti]
  rw [← Matrix.det_transpose]
  simp only [Module.Basis.coord_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply]
  rfl

/-- A permutation of electron slots acts by its sign. -/
theorem electron_permutation (x v : Fin n → E) (p : Equiv.Perm (Fin n)) :
    amplitude 𝕜 (x ∘ p) v = p.sign • amplitude 𝕜 x v :=
  DeterminantExpansion.slaterDeterminant_antisymmetry (fun i j => inner 𝕜 (x i) (v j)) p

/-- Exchanging distinct electron slots reverses the amplitude. -/
theorem electron_exchange (x v : Fin n → E) {i j : Fin n} (hij : i ≠ j) :
    amplitude 𝕜 (x ∘ Equiv.swap i j) v = -amplitude 𝕜 x v := by
  rw [electron_permutation, Equiv.Perm.sign_swap hij]
  simp

/-- Equal occupied orbitals annihilate the whole state. -/
theorem repeated_orbitals {v : Fin n → E} {i j : Fin n} (hij : i ≠ j) (h : v i = v j) :
    slater 𝕜 v = 0 :=
  (ιMulti 𝕜 n).map_eq_zero_of_eq v h hij

private def bra (u : Fin n → E) : Module.Dual 𝕜 (⋀[𝕜]^n E) :=
  alternatingMapToDual 𝕜 E n (fun j => innerₛₗ 𝕜 (u j))

private theorem bra_slater (u v : Fin n → E) :
    bra (𝕜 := 𝕜) u (slater 𝕜 v) = amplitude 𝕜 u v := by
  rw [bra, slater, alternatingMapToDual_apply_ιMulti, ← Matrix.det_transpose]
  rfl

private theorem amplitude_adjoint (u v : Fin n → E) :
    amplitude 𝕜 v u = star (amplitude 𝕜 u v) := by
  unfold amplitude
  rw [← Matrix.det_conjTranspose]
  congr 1
  ext i j
  exact (inner_conj_symm _ _).symm

/-- The Hilbert inner product of two determinant states is the mixed overlap determinant. -/
theorem overlap_eq_det (b : OrthonormalBasis (Fin d) 𝕜 E) (u v : Fin n → E) :
    inner 𝕜 (occupationVector b (slater 𝕜 u)) (occupationVector b (slater 𝕜 v)) =
      amplitude 𝕜 u v := by
  rw [← bra_slater, PiLp.inner_apply]
  conv_rhs => rw [← (b.toBasis.exteriorPower n).sum_repr (slater 𝕜 v)]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_smul, RCLike.inner_apply, occupation_coefficient_eq_det b u]
  rw [smul_eq_mul, basis_apply, ιMulti_family, OrthonormalBasis.coe_toBasis]
  change _ = _ * bra (𝕜 := 𝕜) u (slater 𝕜 (occupiedBasis b s))
  rw [bra_slater, amplitude_adjoint (occupiedBasis b s) u]
  rfl

/-- The squared norm, expressed as a self-overlap, is the Gram determinant. -/
theorem self_overlap_eq_gram_det (b : OrthonormalBasis (Fin d) 𝕜 E) (v : Fin n → E) :
    inner 𝕜 (occupationVector b (slater 𝕜 v)) (occupationVector b (slater 𝕜 v)) =
      (Matrix.gram 𝕜 v).det :=
  overlap_eq_det b v v

/-- Orthonormal occupied orbitals yield a normalized many-electron vector. -/
theorem orthonormal_normalized (b : OrthonormalBasis (Fin d) 𝕜 E) {v : Fin n → E}
    (h : Orthonormal 𝕜 v) : ‖occupationVector b (slater 𝕜 v)‖ = 1 := by
  rw [@norm_eq_sqrt_re_inner 𝕜, self_overlap_eq_gram_det b v,
    Matrix.gram_eq_one_iff_orthonormal.mpr h, Matrix.det_one]
  simp

/-- Over arbitrary orbitals, linear dependence is the exact vanishing criterion. -/
theorem zero_iff_dependent (v : Fin n → E) :
    slater 𝕜 v = 0 ↔ ¬LinearIndependent 𝕜 v := by
  constructor
  · intro hz hli
    apply Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hli
    change amplitude 𝕜 v v = 0
    rw [← bra_slater, hz, map_zero]
  · exact (ιMulti 𝕜 n).map_linearDependent v

/-- Within an orthonormal pool, vanishing is equivalent to a repeated occupation. -/
theorem pauli_iff_repeated {I : Type*} {v : I → E} (h : Orthonormal 𝕜 v) (a : Fin n → I) :
    slater 𝕜 (v ∘ a) = 0 ↔ ∃ i j, i ≠ j ∧ a i = a j := by
  constructor
  · intro hz
    by_contra! hne
    exact (zero_iff_dependent (v ∘ a)).mp hz
      ((h.comp a (fun i j heq => by_contra fun hij => hne i j hij heq)).linearIndependent)
  · rintro ⟨i, j, hij, heq⟩
    exact repeated_orbitals hij (congrArg v heq)

/-- Change the occupied columns by a square matrix, leaving the ambient space fixed. -/
def mixOrbitals (v : Fin n → E) (U : Matrix (Fin n) (Fin n) 𝕜) : Fin n → E :=
  fun j => ∑ k, U k j • v k

/-- Mixing occupied orbitals multiplies their exterior product by the determinant. -/
theorem orbital_transform (b : OrthonormalBasis (Fin d) 𝕜 E) (v : Fin n → E)
    (U : Matrix (Fin n) (Fin n) 𝕜) :
    slater 𝕜 (mixOrbitals v U) = U.det • slater 𝕜 v := by
  apply (b.toBasis.exteriorPower n).ext_elem
  intro s
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  change occupationVector b (slater 𝕜 (mixOrbitals v U)) s =
    U.det * occupationVector b (slater 𝕜 v) s
  rw [occupation_coefficient_eq_det, occupation_coefficient_eq_det, mul_comm, amplitude,
    amplitude, ← Matrix.det_mul]
  congr 1
  ext i j
  simp [mixOrbitals, Matrix.mul_apply, inner_sum, inner_smul_right, mul_comm]

/-- A unitary occupied-orbital change contributes only a unit-modulus phase. -/
theorem unitary_phase (b : OrthonormalBasis (Fin d) 𝕜 E) (v : Fin n → E)
    {U : Matrix (Fin n) (Fin n) 𝕜} (hU : U ∈ Matrix.unitaryGroup (Fin n) 𝕜) :
    slater 𝕜 (mixOrbitals v U) = U.det • slater 𝕜 v ∧ ‖U.det‖ = 1 :=
  ⟨orbital_transform b v U, CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary hU)⟩

/-- For a real orthogonal change the determinant phase is a sign. -/
theorem orthogonal_sign {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : OrthonormalBasis (Fin d) ℝ V) (v : Fin n → V) {O : Matrix (Fin n) (Fin n) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    slater ℝ (mixOrbitals v O) = O.det • slater ℝ v ∧ (O.det = 1 ∨ O.det = -1) := by
  refine ⟨orbital_transform b v O, ?_⟩
  rw [← sq_eq_one_iff]
  simpa [unitary, sq] using! Matrix.det_of_mem_unitary hO

/-- Every two-electron amplitude has unique symmetric and antisymmetric parts. -/
theorem two_electron_exchange_decomposition {X : Type*} (f : X → X → ℂ) :
    ∃! p : (X → X → ℂ) × (X → X → ℂ), ∀ x y,
      p.1 x y = p.1 y x ∧ p.2 x y = -p.2 y x ∧ f x y = p.1 x y + p.2 x y := by
  refine ⟨(fun x y => (f x y + f y x) / 2, fun x y => (f x y - f y x) / 2), ?_, ?_⟩
  · intro x y
    exact ⟨by dsimp; ring, by dsimp; ring, by dsimp; ring⟩
  · intro p hp
    apply Prod.ext <;> funext x y
    · dsimp
      linear_combination ((hp x y).2.2 + (hp y x).2.2 -
        (hp x y).1 + (hp x y).2.1) * (-1 / 2 : ℂ)
    · dsimp
      linear_combination ((hp x y).2.2 - (hp y x).2.2 +
        (hp x y).1 - (hp x y).2.1) * (-1 / 2 : ℂ)

/-- The entire fixed-number fermionic sector is spanned by Slater states. -/
theorem antisymmetric_sector_span (n : ℕ) :
    Submodule.span 𝕜 (Set.range (slater 𝕜 (V := E) (n := n))) = ⊤ :=
  ιMulti_span 𝕜 n E

/-- A single spatial orbital has only two independent spin states. -/
theorem spin_shell_overfilled (v : Fin n → (Fin 2 → ℂ)) (h : 2 < n) : slater ℂ v = 0 := by
  apply (ιMulti ℂ n).map_linearDependent
  intro hli
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, SpinHalf.spin_state_dimension] at hle
  exact (Nat.not_lt_of_ge hle) h

/-- Finite orthonormal one-particle coordinates and occupied orbitals. -/
structure ModelAssumptions (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (d n : ℕ) where
  basis : OrthonormalBasis (Fin d) 𝕜 E
  orbitals : Fin n → E
  orthonormal : Orthonormal 𝕜 orbitals

/-- Physical hypotheses give a unit state and its overlap with any other Slater state. -/
theorem modelAssumptions_bridge (M : ModelAssumptions 𝕜 E d n) :
    ‖occupationVector M.basis (slater 𝕜 M.orbitals)‖ = 1 ∧
      ∀ w : Fin n → E, inner 𝕜 (occupationVector M.basis (slater 𝕜 M.orbitals))
        (occupationVector M.basis (slater 𝕜 w)) = amplitude 𝕜 M.orbitals w :=
  ⟨orthonormal_normalized M.basis M.orthonormal, overlap_eq_det M.basis M.orbitals⟩

end

theorem modelAssumptions_nonempty :
    Nonempty (ModelAssumptions ℂ (EuclideanSpace ℂ (Fin 2)) 2 2) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  exact ⟨⟨b, b, b.orthonormal⟩⟩

end ChemPaperLib.QuantumChemistry.SlaterDeterminant
