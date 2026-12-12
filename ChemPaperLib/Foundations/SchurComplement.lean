import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Schur complements and the constrained Hessian

A block elimination gives both the determinant and the Hermitian square
completion. For a real Hessian with constraint Jacobian [P Q], group the
multipliers with the dependent coordinates selected by the nonsingular minor P.
Eliminating this bordered pivot leaves exactly the Hessian on feasible directions.
-/

namespace ChemPaperLib.Foundations.SchurComplement

noncomputable section

open Matrix
open scoped Matrix ComplexOrder

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

section Algebra

variable {K : Type*} [CommRing K]
variable (A : Matrix m m K) (B : Matrix m n K) (C : Matrix n m K) (D : Matrix n n K)

/-- The trailing block after elimination of the leading coordinates. -/
def schur : Matrix n n K := D - C * A⁻¹ * B

/-- Block Gaussian elimination with unit triangular outer factors. -/
theorem block_ldu (hA : IsUnit A) :
    fromBlocks A B C D =
      fromBlocks 1 0 (C * A⁻¹) 1 * fromBlocks A 0 0 (schur A B C D) *
        fromBlocks 1 (A⁻¹ * B) 0 1 := by
  let := hA.invertible
  simp [fromBlocks_multiply, schur, Matrix.mul_assoc]

/-- The two elimination factors have determinant one. -/
theorem block_det_factorization (hA : IsUnit A) :
    (fromBlocks A B C D).det = A.det * (schur A B C D).det := by
  rw [block_ldu A B C D hA, det_mul, det_mul, det_fromBlocks_zero₁₂,
    det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁]
  simp

/-- With a nonsingular pivot, singularity is detected by the trailing block. -/
theorem block_isUnit_iff (hA : IsUnit A) :
    IsUnit (fromBlocks A B C D) ↔ IsUnit (schur A B C D) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det (schur A B C D),
    block_det_factorization A B C D hA]
  exact ⟨isUnit_of_mul_isUnit_right, ((isUnit_iff_isUnit_det A).mp hA).mul⟩

end Algebra

section Hermitian

variable {K : Type*} [RCLike K]
variable (A : Matrix m m K) (B : Matrix m n K) (C : Matrix n m K) (D : Matrix n n K)

omit [DecidableEq n] in
/-- The shift by the eliminated variables completes the Hermitian square. -/
theorem block_complete_square (hA : IsUnit A) (hs : A.IsHermitian)
    (x : m → K) (y : n → K) :
    star (x ⊕ᵥ y) ⬝ᵥ ((fromBlocks A B Bᴴ D) *ᵥ (x ⊕ᵥ y)) =
      star (x + (A⁻¹ * B) *ᵥ y) ⬝ᵥ (A *ᵥ (x + (A⁻¹ * B) *ᵥ y)) +
        star y ⬝ᵥ (schur A B Bᴴ D *ᵥ y) := by
  let := hA.invertible
  simp [schur, Function.star_sumElim, dotProduct_mulVec, vecMul_fromBlocks, add_vecMul,
    vecMul_sub, Matrix.mul_assoc, hs.eq, conjTranspose_nonsing_inv, star_mulVec]
  abel

omit [DecidableEq n] in
/-- Exact criterion including the compatibility of the two off-diagonal blocks. -/
theorem block_posSemidef_iff (hA : IsUnit A) :
    (fromBlocks A B C D).PosSemidef ↔
      C = Bᴴ ∧ A.PosSemidef ∧ (schur A B C D).PosSemidef := by
  have hsSchur (ha : A.IsHermitian) :
      (fromBlocks A B Bᴴ D).IsHermitian ↔ (schur A B Bᴴ D).IsHermitian :=
    Matrix.IsHermitian.fromBlocks₁₁ B D ha
  constructor
  · intro h
    obtain rfl := (Matrix.isHermitian_fromBlocks_iff.mp h.isHermitian).2.1.symm
    have ha : A.PosSemidef := h.submatrix Sum.inl
    refine ⟨rfl, ha, .of_dotProduct_mulVec_nonneg
      ((hsSchur ha.isHermitian).mp h.isHermitian) fun y => ?_⟩
    have hh := h.dotProduct_mulVec_nonneg (-((A⁻¹ * B) *ᵥ y) ⊕ᵥ y)
    simpa [block_complete_square A B D hA ha.isHermitian] using hh
  · rintro ⟨rfl, ha, hs⟩
    refine .of_dotProduct_mulVec_nonneg ((hsSchur ha.isHermitian).mpr hs.isHermitian) fun v => ?_
    rw [← Sum.elim_comp_inl_inr v, block_complete_square A B D hA ha.isHermitian]
    exact add_nonneg (ha.dotProduct_mulVec_nonneg _) (hs.dotProduct_mulVec_nonneg _)

/-- Strict positivity also requires a nonsingular Schur complement. -/
theorem block_posDef_iff (hA : IsUnit A) :
    (fromBlocks A B C D).PosDef ↔
      C = Bᴴ ∧ A.PosDef ∧ (schur A B C D).PosDef := by
  constructor
  · intro h
    obtain ⟨hc, ha, hs⟩ := (block_posSemidef_iff A B C D hA).mp h.posSemidef
    exact ⟨hc, ha.posDef_iff_isUnit.mpr hA,
      hs.posDef_iff_isUnit.mpr ((block_isUnit_iff A B C D hA).mp h.isUnit)⟩
  · rintro ⟨hc, ha, hs⟩
    exact ((block_posSemidef_iff A B C D hA).mpr
      ⟨hc, ha.posSemidef, hs.posSemidef⟩).posDef_iff_isUnit.mpr
      ((block_isUnit_iff A B C D hA).mpr hs.isUnit)

/-- The upper unit shear has positive diagonal blocks and complement but is not PSD. -/
theorem offDiagonal_counterexample :
    let I : Matrix (Fin 1) (Fin 1) ℝ := 1
    IsUnit I ∧ I.PosDef ∧ (schur I I 0 I).PosDef ∧ ¬ (fromBlocks I I 0 I).PosSemidef := by
  dsimp only
  refine ⟨isUnit_one, .one, ?_, ?_⟩
  · simpa [schur] using (Matrix.PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef)
  · intro h
    have hc := (Matrix.isHermitian_fromBlocks_iff.mp h.isHermitian).2.1
    simpa using congrFun (congrFun hc 0) 0

end Hermitian

section Bordered

variable (P E : Matrix m m ℝ) (Q F : Matrix m n ℝ) (D : Matrix n n ℝ)

/-- Multiplier and dependent-coordinate block of the bordered Hessian. -/
def borderedPivot : Matrix (m ⊕ m) (m ⊕ m) ℝ := fromBlocks 0 P Pᵀ E

/-- The columns of this matrix lift free coordinates to feasible directions. -/
def tangentLift : Matrix (m ⊕ n) n ℝ := fromRows (-(P⁻¹ * Q)) (1 : Matrix n n ℝ)

/-- Strict negativity of the Hessian quadratic form on nonzero vectors in the kernel of J. -/
def NegativeOnKernel (J : Matrix m (m ⊕ n) ℝ) (H : Matrix (m ⊕ n) (m ⊕ n) ℝ) : Prop :=
  ∀ v, J *ᵥ v = 0 → v ≠ 0 → v ⬝ᵥ (H *ᵥ v) < 0

/-- Schur complement in the actual bordered Hessian, ordered by multiplier,
dependent coordinate, then free coordinate. -/
def borderedSchur : Matrix n n ℝ :=
  schur (borderedPivot P E) (fromRows Q F) (fromCols Qᵀ Fᵀ) D

/-- An explicit right inverse certifies the bordered pivot is nonsingular. -/
theorem borderedPivot_isUnit (hP : IsUnit P) : IsUnit (borderedPivot P E) := by
  let := hP.invertible
  let V := fromBlocks (-(Pᵀ)⁻¹ * E * P⁻¹) (Pᵀ)⁻¹ P⁻¹ (0 : Matrix m m ℝ)
  have hv : borderedPivot P E * V = 1 := by
    simp [borderedPivot, V, fromBlocks_multiply, Matrix.mul_assoc, fromBlocks_one]
  let := invertibleOfRightInverse _ _ hv
  exact isUnit_of_invertible _

/-- The free-coordinate rows form an identity matrix. -/
theorem tangentLift_injective : Function.Injective (tangentLift P Q).mulVec := by
  intro x y h
  simpa [tangentLift, fromRows_mulVec] using congrArg (fun v => v ∘ Sum.inr) h

/-- The constraint equations uniquely reconstruct the dependent coordinates. -/
theorem constraint_iff_tangentLift (hP : IsUnit P) (v : m ⊕ n → ℝ) :
    fromCols P Q *ᵥ v = 0 ↔ v = tangentLift P Q *ᵥ (v ∘ Sum.inr) := by
  let := hP.invertible
  rw [fromCols_mulVec]
  have solve : P *ᵥ (v ∘ Sum.inl) + Q *ᵥ (v ∘ Sum.inr) = 0 ↔
      v ∘ Sum.inl = -(P⁻¹ * Q) *ᵥ (v ∘ Sum.inr) := by
    rw [add_eq_zero_iff_eq_neg]
    constructor
    · intro h
      simpa [mulVec_mulVec, neg_mulVec, mulVec_neg] using congrArg P⁻¹.mulVec h
    · intro h
      simpa [mulVec_mulVec, neg_mulVec, mulVec_neg] using congrArg P.mulVec h
  rw [solve]
  simp only [tangentLift, fromRows_mulVec, one_mulVec]
  constructor
  · intro h
    rw [← h, Sum.elim_comp_inl_inr]
  · intro h
    exact congrArg (fun w => w ∘ Sum.inl) h

/-- The correction in the bordered elimination equals the pullback of the primal Hessian. -/
theorem borderedSchur_eq_pullback (hP : IsUnit P) :
    borderedSchur P E Q F D = (tangentLift P Q)ᵀ * fromBlocks E F Fᵀ D * tangentLift P Q := by
  let R := P⁻¹ * Q
  let L := (Pᵀ)⁻¹ * (F - E * R)
  let := hP.invertible
  let := (borderedPivot_isUnit P E hP).invertible
  have solve : borderedPivot P E * fromRows L R = fromRows Q F := by
    simp [borderedPivot, fromBlocks_mul_fromRows, L, R]
  have solve' : (borderedPivot P E)⁻¹ * fromRows Q F = fromRows L R := by
    rw [← solve, Matrix.nonsing_inv_mul_cancel_left]
    exact isUnit_det_of_invertible _
  have adj : Qᵀ * (Pᵀ)⁻¹ = Rᵀ := by simp [R, transpose_mul, transpose_nonsing_inv]
  simp only [borderedSchur, schur, Matrix.mul_assoc, solve', fromCols_mul_fromRows,
    tangentLift, transpose_fromRows, transpose_neg, transpose_one, fromBlocks_mul_fromRows,
    Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, Matrix.one_mul]
  change D - (Qᵀ * L + Fᵀ * R) = -(Rᵀ * (-(E * R) + F)) + (-(Fᵀ * R) + D)
  rw [show Qᵀ * L = Rᵀ * (F - E * R) by rw [← adj, Matrix.mul_assoc]]
  rw [show F - E * R = -(E * R) + F by abel]
  abel

/-- The bordered determinant is the pivot determinant times the tangent determinant. -/
theorem bordered_det_factorization (hP : IsUnit P) :
    (fromBlocks (borderedPivot P E) (fromRows Q F) (fromCols Qᵀ Fᵀ) D).det =
      (borderedPivot P E).det * ((tangentLift P Q)ᵀ * fromBlocks E F Fᵀ D * tangentLift P Q).det := by
  rw [← borderedSchur_eq_pullback P E Q F D hP]
  exact block_det_factorization _ _ _ _ (borderedPivot_isUnit P E hP)

/-- The two quadratic forms agree at every lifted tangent vector. -/
theorem tangent_quadratic_eq (hP : IsUnit P) (y : n → ℝ) :
    (tangentLift P Q *ᵥ y) ⬝ᵥ (fromBlocks E F Fᵀ D *ᵥ (tangentLift P Q *ᵥ y)) =
      y ⬝ᵥ (borderedSchur P E Q F D *ᵥ y) := by
  rw [borderedSchur_eq_pullback P E Q F D hP, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec y, vecMul_transpose]

private theorem borderedHermitian (hP : IsUnit P) (hE : E.IsHermitian) (hD : D.IsHermitian) :
    (borderedSchur P E Q F D).IsHermitian := by
  rw [borderedSchur_eq_pullback P E Q F D hP, ← conjTranspose_eq_transpose_of_trivial]
  exact isHermitian_conjTranspose_mul_mul _ (hE.fromBlocks (conjTranspose_eq_transpose_of_trivial F) hD)

/-- Strict constrained negativity is equivalent to positive definiteness after negation. -/
theorem constrained_negative_iff (hP : IsUnit P) (hE : E.IsHermitian) (hD : D.IsHermitian) :
    NegativeOnKernel (fromCols P Q) (fromBlocks E F Fᵀ D) ↔
      (-(borderedSchur P E Q F D)).PosDef := by
  have tail (y : n → ℝ) : (tangentLift P Q *ᵥ y) ∘ Sum.inr = y := by
    simp [tangentLift, fromRows_mulVec]
  constructor
  · intro h
    refine .of_dotProduct_mulVec_pos (borderedHermitian P E Q F D hP hE hD).neg fun y hy => ?_
    have hz : tangentLift P Q *ᵥ y ≠ 0 := fun e => hy <| tangentLift_injective P Q <| by simpa using e
    have hv := h _ ((constraint_iff_tangentLift P Q hP _).mpr (by rw [tail])) hz
    rw [tangent_quadratic_eq P E Q F D hP] at hv
    simpa [neg_mulVec] using hv
  · intro h v hc hv
    have lift := (constraint_iff_tangentLift P Q hP v).mp hc
    have hy : v ∘ Sum.inr ≠ 0 := fun e => hv (by simpa [e] using lift)
    have hh := h.dotProduct_mulVec_pos hy
    rw [lift, tangent_quadratic_eq P E Q F D hP]
    simpa [neg_mulVec] using hh

open Polynomial in
private theorem negative_iff_coefficients {S : Matrix n n ℝ} (hS : S.IsHermitian) :
    (-S).PosDef ↔ 0 < S.charpoly.coeff 0 ∧
      ∀ k ∈ Finset.range (Fintype.card n + 1), 0 ≤ S.charpoly.coeff k := by
  have spec : (-S).PosDef ↔ ∀ i, hS.eigenvalues i < 0 := by
    conv_lhs => rw [hS.spectral_theorem, ← map_neg, diagonal_neg]
    simp [Unitary.conjStarAlgAut_apply, Unitary.isUnit_coe.posDef_star_right_conjugate_iff,
      posDef_diagonal_iff]
  rw [spec]
  constructor
  · intro he
    have coeffs (s : Finset n) :
        let p : ℝ[X] := ∏ i ∈ s, (X - C (hS.eigenvalues i))
        0 < p.coeff 0 ∧ ∀ k, 0 ≤ p.coeff k := by
      induction s using Finset.induction_on with
      | empty => simp [coeff_one, apply_ite]
      | insert i s hi ih =>
        dsimp only at ih ⊢
        rw [Finset.prod_insert hi]
        have hzero : 0 < -hS.eigenvalues i * (∏ j ∈ s, (X - C (hS.eigenvalues j))).coeff 0 :=
          mul_pos (neg_pos.mpr (he i)) ih.1
        constructor
        · simpa [mul_coeff_zero, coeff_sub] using hzero
        · intro k
          cases k with
          | zero => simpa [mul_coeff_zero, coeff_sub] using hzero.le
          | succ k =>
            rw [coeff_X_sub_C_mul]
            exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg (he i).le (ih.2 _)).trans (ih.2 _))
    rw [hS.charpoly_eq]
    exact ⟨(coeffs .univ).1, fun k _ => (coeffs .univ).2 k⟩
  · rintro ⟨hzero, hc⟩ i
    by_contra! hi
    have hp : 0 < S.charpoly.eval (hS.eigenvalues i) := by
      rw [eval_eq_sum_range, Matrix.charpoly_natDegree_eq_dim]
      apply Finset.sum_pos'
      · exact fun k hk => mul_nonneg (hc k hk) (pow_nonneg hi _)
      · exact ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _), by simpa using hzero⟩
    have hr : S.charpoly.eval (hS.eigenvalues i) = 0 := by
      rw [hS.charpoly_eq, eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp
    exact hp.ne' hr

/-- The constant coefficient must be positive and the other coefficients nonnegative.
All tests use only the characteristic polynomial of the computed Schur complement. -/
theorem constrained_negative_iff_finite (hP : IsUnit P) (hE : E.IsHermitian) (hD : D.IsHermitian) :
    NegativeOnKernel (fromCols P Q) (fromBlocks E F Fᵀ D) ↔
      0 < (borderedSchur P E Q F D).charpoly.coeff 0 ∧
        ∀ k ∈ Finset.range (Fintype.card n + 1), 0 ≤ (borderedSchur P E Q F D).charpoly.coeff k := by
  rw [constrained_negative_iff P E Q F D hP hE hD]
  exact negative_iff_coefficients (borderedHermitian P E Q F D hP hE hD)

/-- Independent hypotheses on a chart for the constrained Hessian. -/
structure ModelAssumptions (P E : Matrix m m ℝ) (D : Matrix n n ℝ) : Prop where
  independent : IsUnit P
  dependentSymmetry : E.IsHermitian
  freeSymmetry : D.IsHermitian

omit [Fintype n] in
private theorem identity_model : ModelAssumptions (1 : Matrix m m ℝ) 1 (-1 : Matrix n n ℝ) :=
  ⟨isUnit_one, isHermitian_one, isHermitian_one.neg⟩

/-- Under the model hypotheses, the bordered determinant and the finite sign
test follow from the same elimination. -/
theorem modelAssumptions_bridge (h : ModelAssumptions P E D) :
    (fromBlocks (borderedPivot P E) (fromRows Q F) (fromCols Qᵀ Fᵀ) D).det =
        (borderedPivot P E).det * (borderedSchur P E Q F D).det ∧
      (NegativeOnKernel (fromCols P Q) (fromBlocks E F Fᵀ D) ↔
        0 < (borderedSchur P E Q F D).charpoly.coeff 0 ∧
          ∀ k ∈ Finset.range (Fintype.card n + 1), 0 ≤ (borderedSchur P E Q F D).charpoly.coeff k) :=
  ⟨block_det_factorization _ _ _ _ (borderedPivot_isUnit P E h.independent),
    constrained_negative_iff_finite P E Q F D h.independent h.dependentSymmetry h.freeSymmetry⟩

end Bordered
end

theorem modelAssumptions_nonempty :
    Nonempty (ModelAssumptions (1 : Matrix Unit Unit ℝ) 1 (-1 : Matrix Unit Unit ℝ)) :=
  ⟨identity_model⟩

end ChemPaperLib.Foundations.SchurComplement
