import ChemPaperLib.QuantumChemistry.SlaterDeterminant
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Brillouin theorem for the Hartree-Fock reference

Real orthonormal spin orbitals, with the occupied slot retained on substitution
to fix the excitation phase. The Hamiltonian is a symmetric bilinear form on
the exterior power. The single-substitution Slater–Condon rule identifies its
coupling with the usual one-electron plus antisymmetrized two-electron Fock
entry. Vanishing is derived separately by differentiating the determinant
energy on a normalized orbital rotation.

Reference: Szabo and Ostlund, *Modern Quantum Chemistry* (1996), Ch. 3.
-/

namespace ChemPaperLib.QuantumChemistry.BrillouinTheorem

noncomputable section

open SlaterDeterminant exteriorPower
open scoped Matrix
variable {n m : ℕ}

abbrev Orb (n m : ℕ) := Fin n ⊕ Fin m
abbrev Space (n m : ℕ) := EuclideanSpace ℝ (Orb n m)
abbrev State (n m : ℕ) := ⋀[ℝ]^n (Space n m)
abbrev Hamiltonian (n m : ℕ) := State n m →ₗ[ℝ] State n m →ₗ[ℝ] ℝ

def orbital (p : Orb n m) : Space n m := EuclideanSpace.basisFun _ ℝ p
def occupied (a : Fin n) : Space n m := orbital (.inl a)
def reference (n m : ℕ) : State n m := slater ℝ occupied
def single (a : Fin n) (r : Fin m) : State n m :=
  slater ℝ (Function.update occupied a (orbital (.inr r)))
def rotation (a : Fin n) (r : Fin m) (t : ℝ) : State n m :=
  slater ℝ (Function.update occupied a
    (Real.cos t • occupied a + Real.sin t • orbital (.inr r)))

theorem reference_normalized : ‖occupationVector (EuclideanSpace.basisFun (Orb n m) ℝ
    |>.reindex (Fintype.equivFin _)) (reference n m)‖ = 1 :=
  orthonormal_normalized _ ((EuclideanSpace.basisFun (Orb n m) ℝ).orthonormal.comp
    Sum.inl Sum.inl_injective)

theorem rotation_expansion (a : Fin n) (r : Fin m) (t : ℝ) :
    rotation a r t = Real.cos t • reference n m + Real.sin t • single a r := by
  unfold rotation reference single slater
  rw [AlternatingMap.map_update_add, AlternatingMap.map_update_smul,
    AlternatingMap.map_update_smul, Function.update_eq_self]

theorem rotation_zero (a : Fin n) (r : Fin m) : rotation a r 0 = reference n m := by
  simp [rotation_expansion]

def energy (H : Hamiltonian n m) (a : Fin n) (r : Fin m) (t : ℝ) :=
  H (rotation a r t) (rotation a r t)

def coupling (H : Hamiltonian n m) (a : Fin n) (r : Fin m) :=
  H (reference n m) (single a r)

theorem energy_expansion (H : Hamiltonian n m) (sym : ∀ x y, H x y = H y x)
    (a : Fin n) (r : Fin m) (t : ℝ) :
    energy H a r t = Real.cos t ^ 2 * H (reference n m) (reference n m) +
      2 * (Real.cos t * Real.sin t) * coupling H a r +
      Real.sin t ^ 2 * H (single a r) (single a r) := by
  simp [energy, rotation_expansion, coupling, sym (single a r) (reference n m)]
  ring

theorem energy_derivative (H : Hamiltonian n m) (sym : ∀ x y, H x y = H y x)
    (a : Fin n) (r : Fin m) : HasDerivAt (energy H a r) (2 * coupling H a r) 0 := by
  rw [show energy H a r = _ from funext (energy_expansion H sym a r)]
  convert ((((Real.hasDerivAt_cos 0).pow 2).mul_const (H (reference n m) (reference n m))).add
    ((((Real.hasDerivAt_cos 0).mul (Real.hasDerivAt_sin 0)).const_mul 2).mul_const
      (coupling H a r)) |>.add (((Real.hasDerivAt_sin 0).pow 2).mul_const
        (H (single a r) (single a r)))) using 1
  simp

theorem stationary_iff_coupling_zero (H : Hamiltonian n m) (sym : ∀ x y, H x y = H y x)
    (a : Fin n) (r : Fin m) : HasDerivAt (energy H a r) 0 0 ↔ coupling H a r = 0 := by
  have d := energy_derivative H sym a r
  constructor
  · intro h
    linarith [d.unique h]
  · intro h
    simpa [h] using d

def fock (h : Matrix (Orb n m) (Orb n m) ℝ)
    (g : Orb n m → Orb n m → Orb n m → Orb n m → ℝ) : Matrix (Orb n m) (Orb n m) ℝ :=
  fun p q => h p q + ∑ b : Fin n, g p (.inl b) q (.inl b)

/-- The integrals use the antisymmetrized convention for g. The single-substitution
rule and real Fock symmetry specify the relation to the many-electron Hamiltonian. -/
structure ModelAssumptions (n m : ℕ) where
  H : Hamiltonian n m
  symmetric : ∀ x y, H x y = H y x
  h : Matrix (Orb n m) (Orb n m) ℝ
  g : Orb n m → Orb n m → Orb n m → Orb n m → ℝ
  rule : ∀ a r, coupling H a r = fock h g (.inl a) (.inr r)
  hermitian : Matrix.IsHermitian (fock h g)
  stationary : ∀ a r, HasDerivAt (energy H a r) 0 0

variable (M : ModelAssumptions n m)

theorem brillouin (a : Fin n) (r : Fin m) : M.H (reference n m) (single a r) = 0 :=
  (stationary_iff_coupling_zero M.H M.symmetric a r).mp (M.stationary a r)

theorem fock_entry_zero (a : Fin n) (r : Fin m) : fock M.h M.g (.inl a) (.inr r) = 0 :=
  (M.rule a r).symm.trans (brillouin M a r)

theorem couplings_iff_zero_block :
    (∀ a r, coupling M.H a r = 0) ↔
      (Matrix.submatrix (fock M.h M.g) Sum.inl Sum.inr = 0) := by
  constructor
  · intro h
    ext a r
    exact (M.rule a r).symm.trans (h a r)
  · intro h a r
    exact (M.rule a r).trans (congrFun (congrFun h a) r)

theorem reverse_fock_entry_zero (a : Fin n) (r : Fin m) :
    fock M.h M.g (.inr r) (.inl a) = 0 := by
  simpa using (M.hermitian.apply (.inl a) (.inr r)).trans (fock_entry_zero M a r)

theorem fock_block_diagonal : fock M.h M.g =
    Matrix.fromBlocks ((fock M.h M.g).submatrix Sum.inl Sum.inl) 0 0
      ((fock M.h M.g).submatrix Sum.inr Sum.inr) := by
  ext (a | r) (b | s)
  · rfl
  · exact fock_entry_zero M a s
  · exact reverse_fock_entry_zero M b r
  · rfl

/-- Applied to either injection, this gives canonical orbitals inside that block. -/
theorem canonical_block_basis {k : ℕ} (ι : Fin k → Orb n m) :
    ∃ (b : OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin k))) (ε : Fin k → ℝ),
      ∀ j, ((fock M.h M.g).submatrix ι ι) *ᵥ ⇑(b j) = ε j • ⇑(b j) := by
  have h := M.hermitian.submatrix ι
  exact ⟨h.eigenvectorBasis, h.eigenvalues, h.mulVec_eigenvectorBasis⟩

theorem stationary_energy_change (a : Fin n) (r : Fin m) (t : ℝ) :
    energy M.H a r t - energy M.H a r 0 = Real.sin t ^ 2 *
      (M.H (single a r) (single a r) - M.H (reference n m) (reference n m)) := by
  rw [energy_expansion M.H M.symmetric, show coupling M.H a r = 0 from brillouin M a r]
  simp only [energy, rotation_zero]
  linear_combination (M.H (reference n m) (reference n m)) * (Real.sin_sq_add_cos_sq t)

theorem singles_linear_contribution (c : Fin n → Fin m → ℝ) :
    M.H (reference n m) (∑ a, ∑ r, c a r • single a r) = 0 := by
  simp [brillouin]

/-- The usual nondegenerate perturbation denominators are supplied as energy gaps. -/
theorem singles_second_order (gap : Fin n → Fin m → ℝ) :
    (∑ a, ∑ r, (coupling M.H a r)^2 / gap a r) = 0 := by
  simp [coupling, brillouin]

theorem model_nonempty (n m : ℕ) : Nonempty (ModelAssumptions n m) := by
  refine ⟨⟨0, by simp, 0, fun _ _ _ _ => 0, by simp [coupling, fock],
    ?_, ?_⟩⟩
  · ext
    simp [Matrix.conjTranspose_apply, fock]
  · intro a r
    exact hasDerivAt_const 0 0

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions 1 1) :=
  model_nonempty 1 1

end ChemPaperLib.QuantumChemistry.BrillouinTheorem
