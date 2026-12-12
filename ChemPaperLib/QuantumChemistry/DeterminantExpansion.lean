import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Slater determinants, Laplace expansion and cofactor identities

Rows of the finite square coefficient matrix represent occupied spin-orbitals in a common
basis. Its unnormalised Slater determinant is alternating in the rows. Row and column
expansions use signed minors, and triangular spin blocks factor over any commutative ring.

The overlap matrix uses the bilinear pairing of coefficient rows. Complex conjugation,
wave-function normalisation, infinite bases, Pfaffians and numerical evaluation lie outside
this algebraic model.
-/

namespace ChemPaperLib.QuantumChemistry.DeterminantExpansion

noncomputable section
open Matrix

variable {R : Type*} [CommRing R]

/-- Slater determinant of `n` occupied spin-orbitals expanded in `n` basis functions. -/
def slaterDeterminant {n : ℕ} (psi : Fin n → Fin n → R) : R := (Matrix.of psi).det

/-- Cofactor of the entry in row `i` and column `j` of a square matrix of size `n + 1`. -/
def cofactor {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i j : Fin (n + 1)) : R :=
  (-1 : R) ^ ((i : ℕ) + (j : ℕ)) * (A.submatrix i.succAbove j.succAbove).det

/-- The overlap matrix between two sets of occupied spin-orbitals. -/
def overlapMatrix {n : ℕ} (psi phi : Fin n → Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => ∑ k, psi i k * phi j k

/-- Data for an antisymmetrised product of occupied spin-orbitals. -/
structure ModelAssumptions (n : ℕ) where
  psi : Fin n → Fin n → R
  occupied : Fin n

theorem slaterDeterminant_permutation_expansion {n : ℕ} (psi : Fin n → Fin n → R) :
    slaterDeterminant psi = ∑ sigma : Equiv.Perm (Fin n), sigma.sign • ∏ i, psi (sigma i) i := by
  exact Matrix.det_apply (Matrix.of psi)

theorem slaterDeterminant_antisymmetry {n : ℕ} (psi : Fin n → Fin n → R)
    (sigma : Equiv.Perm (Fin n)) :
    (Matrix.of fun i j => psi (sigma i) j).det = sigma.sign • slaterDeterminant psi := by
  exact (Matrix.detRowAlternating (R := R)).map_perm psi sigma

theorem slaterDeterminant_transposition_flips_sign {n : ℕ} (psi : Fin n → Fin n → R)
    (sigma : Equiv.Perm (Fin n)) (hodd : sigma.sign = -1) :
    (Matrix.of fun i j => psi (sigma i) j).det = -slaterDeterminant psi := by
  rw [slaterDeterminant_antisymmetry, hodd]
  simp [Units.smul_def]

theorem slaterDeterminant_duplicate_orbitals {n : ℕ} {psi : Fin n → Fin n → R} {i j : Fin n}
    (hij : i ≠ j) (h : psi i = psi j) :
    slaterDeterminant psi = 0 := by
  exact Matrix.det_zero_of_row_eq (M := Matrix.of psi) hij h

theorem slaterDeterminant_zero_row {n : ℕ} {psi : Fin n → Fin n → R} (i : Fin n)
    (h : ∀ j, psi i j = 0) :
    slaterDeterminant psi = 0 := by
  exact Matrix.det_eq_zero_of_row_eq_zero (A := Matrix.of psi) i h

theorem slaterDeterminant_transpose {n : ℕ} (psi : Fin n → Fin n → R) :
    slaterDeterminant (fun i j => psi j i) = slaterDeterminant psi := by
  exact Matrix.det_transpose (Matrix.of psi)

theorem slaterDeterminant_identity {n : ℕ} :
    slaterDeterminant (fun i j : Fin n => if i = j then (1 : R) else 0) = 1 := by
  change (1 : Matrix (Fin n) (Fin n) R).det = 1
  exact Matrix.det_one

theorem slaterDeterminant_mul {n : ℕ} (psi phi : Fin n → Fin n → R) :
    (Matrix.of psi * Matrix.of phi).det = slaterDeterminant psi * slaterDeterminant phi := by
  exact Matrix.det_mul (Matrix.of psi) (Matrix.of phi)

theorem slaterDeterminant_scale_orbital {n : ℕ} (psi : Fin n → Fin n → R) (i : Fin n) (c : R) :
    slaterDeterminant (Function.update psi i (fun j => c * psi i j)) =
      c * slaterDeterminant psi := by
  change ((Matrix.of psi).updateRow i (c • (Matrix.of psi) i)).det = c * (Matrix.of psi).det
  rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]

theorem slaterDeterminant_row_expansion {n : ℕ} (psi : Fin (n + 1) → Fin (n + 1) → R)
    (i : Fin (n + 1)) :
    slaterDeterminant psi = ∑ j, psi i j * cofactor (Matrix.of psi) i j := by
  simpa only [slaterDeterminant, cofactor, Matrix.of_apply, mul_assoc, mul_left_comm] using
    Matrix.det_succ_row (Matrix.of psi) i

theorem cofactor_column_expansion {n : ℕ} (psi : Fin (n + 1) → Fin (n + 1) → R)
    (j : Fin (n + 1)) :
    slaterDeterminant psi = ∑ i, psi i j * cofactor (Matrix.of psi) i j := by
  simpa only [slaterDeterminant, cofactor, Matrix.of_apply, mul_assoc, mul_left_comm] using
    Matrix.det_succ_column (Matrix.of psi) j

theorem slaterDeterminant_block_triangular {m n : ℕ} (A : Matrix (Fin m) (Fin m) R)
    (B : Matrix (Fin m) (Fin n) R) (D : Matrix (Fin n) (Fin n) R) :
    (Matrix.fromBlocks A B 0 D).det = A.det * D.det := by
  exact Matrix.det_fromBlocks_zero₂₁ A B D

theorem slaterDeterminant_spin_blocks {m n : ℕ} (A : Matrix (Fin m) (Fin m) R)
    (C : Matrix (Fin n) (Fin m) R) (D : Matrix (Fin n) (Fin n) R) :
    (Matrix.fromBlocks A 0 C D).det = A.det * D.det := by
  exact Matrix.det_fromBlocks_zero₁₂ A C D

theorem overlapMatrix_det_eq {n : ℕ} (psi phi : Fin n → Fin n → R) :
    (overlapMatrix psi phi).det = (Matrix.of psi * (Matrix.of phi)ᵀ).det := by
  rfl

theorem slaterDeterminant_linear_dependent_orbitals {n : ℕ} {psi : Fin n → Fin n → R}
    (h : ∃ i, ∃ coeff : Fin n → R, (∀ j, psi i j = ∑ k, coeff k * psi k j) ∧ coeff i = 0) :
    slaterDeterminant psi = 0 := by
  obtain ⟨i, coeff, hrow, hcoeff⟩ := h
  have row_eq : (Matrix.of psi) i = ∑ k, coeff k • (Matrix.of psi) k := by
    funext j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply] using hrow j
  have hdet := Matrix.det_updateRow_sum (Matrix.of psi) i coeff
  rwa [← row_eq, Matrix.updateRow_eq_self, hcoeff, zero_smul] at hdet

theorem modelAssumptions_bridge {n : ℕ} (M : ModelAssumptions (R := R) n) :
    slaterDeterminant M.psi =
        ∑ sigma : Equiv.Perm (Fin n), sigma.sign • ∏ i, M.psi (sigma i) i ∧
      slaterDeterminant (fun i j => M.psi j i) = slaterDeterminant M.psi ∧
      slaterDeterminant (Function.update M.psi M.occupied (fun j => 2 * M.psi M.occupied j)) =
        2 * slaterDeterminant M.psi := by
  exact ⟨slaterDeterminant_permutation_expansion M.psi, slaterDeterminant_transpose M.psi,
    slaterDeterminant_scale_orbital M.psi M.occupied 2⟩

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions (R := ℤ) 1) :=
  ⟨⟨fun _ _ => 1, 0⟩⟩

end ChemPaperLib.QuantumChemistry.DeterminantExpansion
