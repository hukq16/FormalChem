import Mathlib

/-!
# Cauchy-Binet, Gram determinants, and parallelepiped volumes

Expanding the exterior product of the rows in the standard exterior basis
gives one term per subset of columns. For a family of k vectors its k-volume
is the normalized Hausdorff measure of its parallelepiped; in dimension k
this is Lebesgue measure. An arbitrary coordinate basis contributes its own
Gram matrix to the coordinate formula.

Reference: Horn, R.A. and Johnson, C.R., Matrix Analysis (2nd ed., 2013), Ch. 0.
-/

namespace ChemPaperLib.Foundations.CauchyBinet

open Matrix Module MeasureTheory
open scoped BigOperators Matrix

noncomputable section

section Minors

variable {m n : ℕ} {R : Type*} [CommRing R]

/-- Increasing enumeration of the selected indices, shared by both minors. -/
def minorIndex (s : Set.powersetCard (Fin n) m) : Fin m ↪o Fin n :=
  Set.powersetCard.ofFinEmbEquiv.symm s

/-- Rectangular Cauchy-Binet, with each subset counted once. -/
theorem cauchyBinet (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin m) R) :
    (A * B).det = ∑ s : Set.powersetCard (Fin n) m,
      (A.submatrix id (minorIndex s)).det * (B.submatrix (minorIndex s) id).det := by
  classical
  let b := Pi.basisFun R (Fin n)
  let form := (detRowAlternating (n := Fin m) (R := R)).compLinearMap B.vecMulLinear
  let L := exteriorPower.alternatingMapLinearEquiv form
  let w := exteriorPower.ιMulti R m A
  have hprod : L w = (A * B).det := by
    rw [show L w = form A from exteriorPower.alternatingMapLinearEquiv_apply_ιMulti form A]
    rfl
  have hminor (s : Set.powersetCard (Fin n) m) :
      L (b.exteriorPower m s) = (B.submatrix (minorIndex s) id).det := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    change exteriorPower.alternatingMapLinearEquiv form _ = _
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    change det (of fun i j => ((b (minorIndex s i)) ᵥ* B) j) = _
    simp only [b, Pi.basisFun_apply, single_one_vecMul]
    rfl
  have hcoord (s : Set.powersetCard (Fin n) m) :
      (b.exteriorPower m).repr w s = (A.submatrix id (minorIndex s)).det := by
    rw [exteriorPower.basis_repr_apply]
    exact (exteriorPower.ιMultiDual_apply_ιMulti R m b s (fun i j => A i j)).trans (by
      simp only [b, Basis.coord_apply, Pi.basisFun_repr]
      rfl)
  have h := congrArg L ((b.exteriorPower m).sum_repr w)
  simpa only [map_sum, map_smul, hcoord, hminor, smul_eq_mul, hprod] using h.symm

/-- The row Gram determinant is the sum of squares of maximal column minors. -/
theorem det_mul_transpose_eq_sum_sq (A : Matrix (Fin m) (Fin n) R) :
    (A * Aᵀ).det = ∑ s : Set.powersetCard (Fin n) m, (A.submatrix id (minorIndex s)).det ^ 2 := by
  rw [cauchyBinet]
  simp only [← transpose_submatrix, det_transpose, pow_two]

/-- The column Gram determinant is the sum of squares of maximal row minors. -/
theorem det_transpose_mul_eq_sum_sq (A : Matrix (Fin n) (Fin m) R) :
    (Aᵀ * A).det = ∑ s : Set.powersetCard (Fin n) m, (A.submatrix (minorIndex s) id).det ^ 2 := by
  simpa only [transpose_transpose, ← transpose_submatrix, det_transpose] using
    det_mul_transpose_eq_sum_sq Aᵀ

variable (A : Matrix (Fin m) (Fin n) ℝ)

theorem det_mul_transpose_nonneg : 0 ≤ (A * Aᵀ).det := by
  rw [det_mul_transpose_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem det_mul_transpose_pos_iff_exists_minor :
    0 < (A * Aᵀ).det ↔ ∃ s : Set.powersetCard (Fin n) m, (A.submatrix id (minorIndex s)).det ≠ 0 := by
  rw [det_mul_transpose_eq_sum_sq, Finset.sum_pos_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [Finset.mem_univ, true_and, sq_pos_iff]

theorem det_mul_transpose_eq_zero_iff_minors :
    (A * Aᵀ).det = 0 ↔ ∀ s : Set.powersetCard (Fin n) m, (A.submatrix id (minorIndex s)).det = 0 := by
  have h := not_congr (det_mul_transpose_pos_iff_exists_minor A)
  simpa only [not_lt, le_antisymm_iff, det_mul_transpose_nonneg A, and_true,
    not_exists, not_not] using h

end Minors

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m n : ℕ}

/-- The basis metric converts arbitrary basis coordinates into Euclidean inner products. -/
theorem gram_in_basis (b : Basis (Fin n) ℝ E) (v : Fin m → E) :
    gram ℝ v = (b.toMatrix v)ᵀ * gram ℝ b * b.toMatrix v := by
  apply Matrix.ext
  intro i j
  rw [gram_apply, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, transpose_apply, gram_apply, Finset.sum_mul]
  conv_lhs => rw [← b.sum_toMatrix_smul_self v i, ← b.sum_toMatrix_smul_self v j]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem gram_det_nonneg (v : Fin m → E) : 0 ≤ (gram ℝ v).det :=
  (posSemidef_gram ℝ v).det_nonneg

theorem linearIndependent_iff_gram_det_pos (v : Fin m → E) :
    LinearIndependent ℝ v ↔ 0 < (gram ℝ v).det := by
  rw [(gram_det_nonneg v).lt_iff_ne', det_gram_ne_zero_iff_linearIndependent]

theorem gram_det_zero_iff_dependent (v : Fin m → E) :
    (gram ℝ v).det = 0 ↔ ¬ LinearIndependent ℝ v := by
  rw [← det_gram_ne_zero_iff_linearIndependent]
  simp

/-- For a square coordinate matrix, the metric determinant contributes a basis factor. -/
theorem gram_det_in_basis (b : Basis (Fin n) ℝ E) (v : Fin n → E) :
    (gram ℝ v).det = (b.toMatrix v).det ^ 2 * (gram ℝ b).det := by
  rw [gram_in_basis b v, det_mul, det_mul, det_transpose]
  ring

/-- A coordinate description of an independent family in a specified basis. -/
structure ModelAssumptions (b : Basis (Fin n) ℝ E) (v : Fin m → E)
    (C : Matrix (Fin n) (Fin m) ℝ) : Prop where
  coordinates : b.toMatrix v = C
  independent : LinearIndependent ℝ v

private theorem basis_model (b : Basis (Fin n) ℝ E) :
    ModelAssumptions b b 1 := ⟨b.toMatrix_self, b.linearIndependent⟩

variable [MeasurableSpace E] [BorelSpace E]

/-- Intrinsic m-volume, including families in ambient dimension different from m. -/
theorem parallelepiped_volume_sq (v : Fin m → E) :
    (μHE[m].real (parallelepiped v)) ^ 2 = (gram ℝ v).det := by
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  let f := b.toBasis.constr ℝ v
  have hv : f ∘ b = v := funext fun i => b.toBasis.constr_basis ℝ v i
  have h := f.euclideanHausdorffMeasure_image_eq_normDet_mul_volume (parallelepiped b)
  rw [finrank_euclideanSpace_fin, image_parallelepiped, hv, b.volume_parallelepiped, mul_one] at h
  rw [measureReal_def, h, ENNReal.toReal_ofReal f.normDet_nonneg]
  simpa only [← hv, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using f.normDet_sq_eq_det_gram b

/-- Squared volume from coordinates in a possibly nonorthogonal basis. -/
theorem parallelepiped_volume_sq_in_basis (b : Basis (Fin n) ℝ E) (v : Fin m → E) :
    (μHE[m].real (parallelepiped v)) ^ 2 =
      ((b.toMatrix v)ᵀ * gram ℝ b * b.toMatrix v).det := by
  rw [parallelepiped_volume_sq, ← gram_in_basis]

/-- Positive intrinsic volume detects independent spanning vectors. -/
theorem parallelepiped_volume_pos_iff (v : Fin m → E) :
    0 < μHE[m].real (parallelepiped v) ↔ LinearIndependent ℝ v := by
  rw [linearIndependent_iff_gram_det_pos, ← parallelepiped_volume_sq]
  have := measureReal_nonneg (μ := μHE[m]) (s := parallelepiped v)
  constructor <;> intro h <;> nlinarith

/-- In full dimension the same coordinate expression gives squared Lebesgue volume. -/
theorem lebesgue_volume_sq_in_basis [FiniteDimensional ℝ E]
    (b : Basis (Fin n) ℝ E) (v : Fin n → E) :
    (volume.real (parallelepiped v)) ^ 2 = ((b.toMatrix v)ᵀ * gram ℝ b * b.toMatrix v).det := by
  have hd : finrank ℝ E = n := by simpa using finrank_eq_card_basis b
  rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume, hd]
  exact parallelepiped_volume_sq_in_basis b v

/-- Coordinates of an independent family determine its strictly positive squared volume. -/
theorem modelAssumptions_bridge {b : Basis (Fin n) ℝ E} {v : Fin m → E}
    {C : Matrix (Fin n) (Fin m) ℝ} (h : ModelAssumptions b v C) :
    (μHE[m].real (parallelepiped v)) ^ 2 = (Cᵀ * gram ℝ b * C).det ∧
      0 < (Cᵀ * gram ℝ b * C).det := by
  rw [← h.coordinates, ← gram_in_basis]
  exact ⟨parallelepiped_volume_sq v, (linearIndependent_iff_gram_det_pos v).mp h.independent⟩

end Geometry

end

theorem modelAssumptions_nonempty :
    ∃ b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)), Nonempty (ModelAssumptions b b 1) :=
  ⟨_, ⟨basis_model (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis⟩⟩

end ChemPaperLib.Foundations.CauchyBinet
