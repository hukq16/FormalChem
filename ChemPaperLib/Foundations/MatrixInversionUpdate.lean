import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Inverses and determinants under finite-rank updates

Block elimination gives the Schur formulas. An augmented block matrix then
gives the determinant update, including the singular-denominator case.
Vectors in the second factor of an outer product represent rows. The pairing over the
complex numbers is bilinear.
-/

namespace ChemPaperLib.Foundations.MatrixInversionUpdate

open Matrix
open scoped Matrix

variable {K m n : Type*} [Field K] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

section Blocks

variable (A : Matrix m m K) (B : Matrix m n K) (C : Matrix n m K) (D : Matrix n n K)

/-- Elimination at the first diagonal block gives a block LDU factorization. -/
theorem block_ldu (hA : A.det ≠ 0) :
    fromBlocks A B C D =
      fromBlocks 1 0 (C * A⁻¹) 1 * fromBlocks A 0 0 (D - C * A⁻¹ * B) *
        fromBlocks 1 (A⁻¹ * B) 0 1 := by
  simp [fromBlocks_multiply, A.nonsing_inv_mul_cancel_right C (isUnit_iff_ne_zero.mpr hA),
    A.mul_nonsing_inv_cancel_left B (isUnit_iff_ne_zero.mpr hA)]
  rw [← Matrix.mul_assoc, add_sub_cancel]

/-- The first pivot separates the determinant into two smaller determinants. -/
theorem det_block_top (hA : A.det ≠ 0) :
    (fromBlocks A B C D).det = A.det * (D - C * A⁻¹ * B).det := by
  rw [block_ldu A B C D hA, det_mul, det_mul, det_fromBlocks_zero₂₁,
    det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂]
  simp

/-- Pivoting on the other diagonal block gives the complementary expansion. -/
theorem det_block_bottom (hD : D.det ≠ 0) :
    (fromBlocks A B C D).det = D.det * (A - B * D⁻¹ * C).det := by
  let e := Equiv.sumComm m n
  calc
    (fromBlocks A B C D).det = ((fromBlocks D C B A).submatrix e e).det :=
      congrArg det (fromBlocks_submatrix_sum_swap_sum_swap D C B A).symm
    _ = _ := (det_submatrix_equiv_self e _).trans (det_block_top D C B A hD)

/-- With an invertible pivot the Schur complement detects invertibility. -/
theorem block_isUnit_iff (hA : A.det ≠ 0) :
    IsUnit (fromBlocks A B C D) ↔ IsUnit (D - C * A⁻¹ * B) := by
  simp [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_block_top A B C D hA, hA]

/-- Two right elimination steps give all four blocks of the inverse. -/
theorem inv_block_top (hA : A.det ≠ 0) (hS : (D - C * A⁻¹ * B).det ≠ 0) :
    let S := D - C * A⁻¹ * B
    (fromBlocks A B C D)⁻¹ =
      fromBlocks (A⁻¹ + A⁻¹ * B * S⁻¹ * (C * A⁻¹)) (-(A⁻¹ * B * S⁻¹))
        (-(S⁻¹ * (C * A⁻¹))) S⁻¹ := by
  let S := D - C * A⁻¹ * B
  let E := fromBlocks A⁻¹ (-(A⁻¹ * B)) (0 : Matrix n m K) 1
  let F := fromBlocks 1 (0 : Matrix m n K) (-(S⁻¹ * (C * A⁻¹))) S⁻¹
  have he : fromBlocks A B C D * E = fromBlocks 1 0 (C * A⁻¹) S := by
    simp [E, S, fromBlocks_multiply, Matrix.mul_neg, ← Matrix.mul_assoc,
      A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hA), sub_eq_neg_add]
  have hf : fromBlocks (1 : Matrix m m K) 0 (C * A⁻¹) S * F = 1 := by
    simp [F, fromBlocks_multiply, Matrix.mul_neg, ← Matrix.mul_assoc,
      S.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hS), fromBlocks_one]
  calc
    _ = E * F := inv_eq_right_inv (by rw [← Matrix.mul_assoc, he, hf])
    _ = _ := by simp [E, F, S, fromBlocks_multiply, Matrix.mul_assoc]

/-- Interchanging the blocks gives the inverse using the second pivot. -/
theorem inv_block_bottom (hD : D.det ≠ 0) (hT : (A - B * D⁻¹ * C).det ≠ 0) :
    let T := A - B * D⁻¹ * C
    (fromBlocks A B C D)⁻¹ =
      fromBlocks T⁻¹ (-(T⁻¹ * (B * D⁻¹))) (-(D⁻¹ * C * T⁻¹))
        (D⁻¹ + D⁻¹ * C * T⁻¹ * (B * D⁻¹)) := by
  let e := Equiv.sumComm m n
  calc
    _ = ((fromBlocks D C B A).submatrix e e)⁻¹ := by
      rw [show (fromBlocks D C B A).submatrix e e = _ from
        fromBlocks_submatrix_sum_swap_sum_swap D C B A]
    _ = _ := by
      rw [inv_submatrix_equiv, inv_block_top D C B A hD hT]
      exact fromBlocks_submatrix_sum_swap_sum_swap _ _ _ _

end Blocks

section Updates

variable (A : Matrix m m K) (U : Matrix m n K) (V : Matrix n m K)

/-- Two determinant expansions of the same augmented matrix. -/
theorem det_lowRank_update (hA : A.det ≠ 0) :
    (A + U * V).det = A.det * (1 + V * A⁻¹ * U).det := by
  have ht := det_block_top A U (-V) 1 hA
  have hb := det_block_bottom A U (-V) 1 (by simp)
  simpa using hb.symm.trans ht

/-- The Woodbury correction uses the inverse on the update index space. -/
theorem woodbury (hA : A.det ≠ 0) (hS : (1 + V * A⁻¹ * U).det ≠ 0) :
    (A + U * V)⁻¹ = A⁻¹ - A⁻¹ * U * (1 + V * A⁻¹ * U)⁻¹ * (V * A⁻¹) := by
  have hT : (A + U * V).det ≠ 0 := by
    rw [det_lowRank_update A U V hA]
    exact mul_ne_zero hA hS
  have ht := inv_block_top A U (-V) 1 hA (by simpa using hS)
  have hb := inv_block_bottom A U (-V) 1 (by simp) (by simpa using hT)
  simpa [sub_eq_add_neg] using congrArg toBlocks₁₁ (hb.symm.trans ht)

end Updates

section RankOne

variable (A : Matrix m m K) (u v : m → K)

omit [DecidableEq m] in
/-- The action of the update on a column uses one scalar pairing. -/
theorem rankOne_mulVec (x : m → K) :
    (A + vecMulVec u v) *ᵥ x = A *ᵥ x + (v ⬝ᵥ x) • u := by
  rw [add_mulVec, vecMulVec_mulVec]
  congr 1
  ext i
  exact mul_comm _ _

/-- The scalar determinant formula holds even when the updated matrix is singular. -/
theorem det_rankOne_update (hA : A.det ≠ 0) :
    (A + vecMulVec u v).det = A.det * (1 + v ⬝ᵥ (A⁻¹ *ᵥ u)) := by
  rw [vecMulVec_eq Unit, det_lowRank_update _ _ _ hA, det_unique (n := Unit),
    Matrix.mul_assoc, ← replicateCol_mulVec]
  simp

/-- The determinant of an outer product perturbation of the identity. -/
theorem det_one_add_rankOne :
    (1 + vecMulVec u v).det = 1 + v ⬝ᵥ u := by
  simpa using det_rankOne_update (1 : Matrix m m K) u v (by simp)

/-- The scalar denominator is the exact invertibility criterion. -/
theorem rankOne_isUnit_iff (hA : A.det ≠ 0) :
    IsUnit (A + vecMulVec u v) ↔ 1 + v ⬝ᵥ (A⁻¹ *ᵥ u) ≠ 0 := by
  simp [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_rankOne_update A u v hA, hA]

/-- The updated matrix acts on the base solution column by the denominator. -/
private theorem update_base_column (hA : A.det ≠ 0) :
    (A + vecMulVec u v) *ᵥ (A⁻¹ *ᵥ u) = (1 + v ⬝ᵥ (A⁻¹ *ᵥ u)) • u := by
  rw [rankOne_mulVec, mulVec_mulVec, A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hA),
    one_mulVec, add_smul, one_smul]

/-- A vanishing denominator supplies an explicit nonzero kernel vector. -/
theorem rankOne_kernel_of_zero (hA : A.det ≠ 0) (hz : 1 + v ⬝ᵥ (A⁻¹ *ᵥ u) = 0) :
    A⁻¹ *ᵥ u ≠ 0 ∧ (A + vecMulVec u v) *ᵥ (A⁻¹ *ᵥ u) = 0 := by
  constructor
  · intro h
    simp [h] at hz
  · rw [update_base_column A u v hA, hz, zero_smul]

/-- Multiplying the Sherman-Morrison correction by the update gives the identity. -/
theorem sherman_morrison (hA : A.det ≠ 0) (hd : 1 + v ⬝ᵥ (A⁻¹ *ᵥ u) ≠ 0) :
    (A + vecMulVec u v)⁻¹ =
      A⁻¹ - (1 + v ⬝ᵥ (A⁻¹ *ᵥ u))⁻¹ • vecMulVec (A⁻¹ *ᵥ u) (v ᵥ* A⁻¹) := by
  apply inv_eq_right_inv
  rw [Matrix.mul_sub, Matrix.mul_smul, mul_vecMulVec, update_base_column A u v hA,
    smul_vecMulVec, smul_smul, inv_mul_cancel₀ hd, one_smul, Matrix.add_mul,
    A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hA), vecMulVec_mul, add_sub_cancel_right]

/-- Applying the inverse update gives the solution for any right-hand side. -/
theorem rankOne_solve (b : m → K) (hA : A.det ≠ 0) (hd : 1 + v ⬝ᵥ (A⁻¹ *ᵥ u) ≠ 0) :
    (A + vecMulVec u v)⁻¹ *ᵥ b =
      A⁻¹ *ᵥ b - ((v ⬝ᵥ (A⁻¹ *ᵥ b)) / (1 + v ⬝ᵥ (A⁻¹ *ᵥ u))) • (A⁻¹ *ᵥ u) := by
  rw [sherman_morrison A u v hA hd, sub_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_mulVec]
  congr 1
  ext i
  simp [dotProduct_mulVec, div_eq_mul_inv, mul_comm, mul_assoc]

/-- Data required for a nonsingular rank-one update. -/
structure ModelAssumptions (A : Matrix m m K) (u v : m → K) : Prop where
  base_det_ne : A.det ≠ 0
  denominator_ne : 1 + v ⬝ᵥ (A⁻¹ *ᵥ u) ≠ 0

private theorem identity_model :
    ModelAssumptions (1 : Matrix Unit Unit ℚ) (fun _ => 1) (fun _ => 1) :=
  ⟨by simp, by norm_num [dotProduct]⟩

/-- Under the model assumptions the determinant and inverse formulas hold together. -/
theorem modelAssumptions_bridge (h : ModelAssumptions A u v) :
    (A + vecMulVec u v).det = A.det * (1 + v ⬝ᵥ (A⁻¹ *ᵥ u)) ∧
    (A + vecMulVec u v)⁻¹ =
      A⁻¹ - (1 + v ⬝ᵥ (A⁻¹ *ᵥ u))⁻¹ • vecMulVec (A⁻¹ *ᵥ u) (v ᵥ* A⁻¹) :=
  ⟨det_rankOne_update A u v h.base_det_ne, sherman_morrison A u v h.base_det_ne h.denominator_ne⟩

end RankOne

end ChemPaperLib.Foundations.MatrixInversionUpdate

namespace ChemPaperLib.Foundations.MatrixInversionUpdate

theorem modelAssumptions_nonempty :
    Nonempty (ModelAssumptions (1 : Matrix Unit Unit ℚ) (fun _ => 1) (fun _ => 1)) :=
  ⟨identity_model⟩

end ChemPaperLib.Foundations.MatrixInversionUpdate
