import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-! # Sylvester inertia for finite real symmetric matrices

The indices measure the maximal dimensions of definite subspaces and the
dimension of the radical. Orthogonal diagonalization identifies them with
spectral multiplicities. At a stationary point of a potential these indices
describe the curvature of its Hessian in any invertible tangent coordinates.
-/

namespace ChemPaperLib.Foundations.SylvesterInertia

open Matrix QuadraticMap
open scoped Matrix

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A B P : Matrix ι ι ℝ}

/-- Positive index, negative index, and nullity, in that order. -/
def inertia (A : Matrix ι ι ℝ) : ℕ × ℕ × ℕ :=
  (sigPos A.toQuadraticForm', sigNeg A.toQuadraticForm', Module.finrank ℝ A.toQuadraticForm'.radical)

/-- Counts with multiplicity for a real list of diagonal entries or eigenvalues. -/
def signCounts (w : ι → ℝ) : ℕ × ℕ × ℕ :=
  ({i | 0 < w i}.ncard, {i | w i < 0}.ncard, {i | w i = 0}.ncard)

/-- The Hessian Morse index counts independent downhill directions. -/
def morseIndex (A : Matrix ι ι ℝ) : ℕ := sigNeg A.toQuadraticForm'

/-- Evaluating the pulled-back form amounts to changing the displacement vector. -/
theorem quadraticForm_congruence (A P : Matrix ι ι ℝ) (x : ι → ℝ) :
    (Pᵀ * A * P).toQuadraticForm' x = A.toQuadraticForm' (P *ᵥ x) := by
  simp only [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    toLinearMap₂'_apply', ← mulVec_mulVec]
  rw [dotProduct_mulVec, vecMul_transpose]

private theorem congruence_equivalent (A : Matrix ι ι ℝ) (hP : IsUnit P) :
    Equivalent (Pᵀ * A * P).toQuadraticForm' A.toQuadraticForm' :=
  ⟨⟨P.toLinearEquiv' hP.invertible, fun x => (quadraticForm_congruence A P x).symm⟩⟩

/-- A positive subspace attains the positive index and all others have smaller or equal dimension. -/
theorem positiveIndex_isGreatest (A : Matrix ι ι ℝ) :
    IsGreatest {r | ∃ V : Submodule ℝ (ι → ℝ), Module.finrank ℝ V = r ∧
      (A.toQuadraticForm'.restrict V).PosDef} (inertia A).1 :=
  sigPos_isGreatest _

/-- The negative index has the corresponding maximal-subspace characterization. -/
theorem negativeIndex_isGreatest (A : Matrix ι ι ℝ) :
    IsGreatest {r | ∃ V : Submodule ℝ (ι → ℝ), Module.finrank ℝ V = r ∧
      ((-A.toQuadraticForm').restrict V).PosDef} (inertia A).2.1 :=
  sigNeg_isGreatest _

/-- An invertible congruence preserves both definite indices and the radical dimension. -/
theorem inertia_congruence (A : Matrix ι ι ℝ) (hP : IsUnit P) :
    inertia (Pᵀ * A * P) = inertia A := by
  have e := congruence_equivalent A hP
  exact Prod.ext e.sigPos_eq (Prod.ext e.sigNeg_eq e.rank_radical_eq)

/-- The three indices exhaust the dimension, including in the singular case. -/
theorem inertia_dimension (A : Matrix ι ι ℝ) :
    (inertia A).1 + (inertia A).2.1 + (inertia A).2.2 = Fintype.card ι := by
  simpa [inertia] using QuadraticForm.sigPos_add_sigNeg_add_radical (Q := A.toQuadraticForm')

private theorem diagonal_form (w : ι → ℝ) :
    (diagonal w).toQuadraticForm' = weightedSumSquares ℝ w := by
  ext x
  simp [Matrix.toQuadraticForm', toLinearMap₂'_apply', dotProduct, mulVec_diagonal,
    mul_left_comm]

/-- The coordinate subspaces of a diagonal form compute its inertia. -/
theorem inertia_diagonal (w : ι → ℝ) : inertia (diagonal w) = signCounts w := by
  have e : Equivalent (diagonal w).toQuadraticForm' (weightedSumSquares ℝ w) := by
    rw [diagonal_form]
    exact ⟨QuadraticMap.IsometryEquiv.refl _⟩
  exact Prod.ext (QuadraticForm.sigPos_of_equiv_weightedSumSquares e)
    (Prod.ext (QuadraticForm.sigNeg_of_equiv_weightedSumSquares e)
      (QuadraticForm.finrank_radical_of_equiv_weightedSumSquares e))

private theorem eigenbasis_congruence (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ * A * hA.eigenvectorUnitary =
      diagonal hA.eigenvalues := by
  simpa [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, Function.comp_def] using
    hA.conjStarAlgAut_star_eigenvectorUnitary

private theorem inertia_spectral (hA : A.IsHermitian) :
    inertia A = signCounts hA.eigenvalues := by
  rw [← inertia_diagonal, ← eigenbasis_congruence hA]
  exact (inertia_congruence A Unitary.isUnit_coe).symm

/-- Positive eigenvalues are counted with multiplicity by the maximal positive dimension. -/
theorem positiveIndex_eq_eigenvalueCount (hA : A.IsHermitian) :
    (inertia A).1 = {i | 0 < hA.eigenvalues i}.ncard :=
  congrArg Prod.fst (inertia_spectral hA)

/-- Negative eigenvalues are counted with multiplicity by the maximal negative dimension. -/
theorem negativeIndex_eq_eigenvalueCount (hA : A.IsHermitian) :
    (inertia A).2.1 = {i | hA.eigenvalues i < 0}.ncard :=
  congrArg (fun t => t.2.1) (inertia_spectral hA)

/-- The radical dimension equals the multiplicity of the zero eigenvalue. -/
theorem nullity_eq_zeroEigenvalueCount (hA : A.IsHermitian) :
    (inertia A).2.2 = {i | hA.eigenvalues i = 0}.ncard :=
  congrArg (fun t => t.2.2) (inertia_spectral hA)

omit [DecidableEq ι] in
private theorem hermitian_congruence (hA : A.IsHermitian) (P : Matrix ι ι ℝ) :
    (Pᵀ * A * P).IsHermitian := by
  simpa [conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_mul P hA

/-- All three eigenvalue sign multiplicities survive a nonsingular change of coordinates. -/
theorem eigenvalueCounts_congruence (hA : A.IsHermitian) (hP : IsUnit P)
    (hB : (Pᵀ * A * P).IsHermitian) :
    signCounts hB.eigenvalues = signCounts hA.eigenvalues := by
  rw [← inertia_spectral, ← inertia_spectral, inertia_congruence A hP]

private def scale (x : ℝ) : ℝ := if x = 0 then 1 else (Real.sqrt |x|)⁻¹

private theorem scale_ne_zero (x : ℝ) : scale x ≠ 0 := by
  by_cases h : x = 0
  · simp [scale, h]
  · simp [scale, h, Real.sqrt_ne_zero'.mpr (abs_pos.mpr h)]

private theorem scaled_entry (x : ℝ) :
    scale x * x * scale x = -1 ∨ scale x * x * scale x = 0 ∨ scale x * x * scale x = 1 := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · left
    have hs := Real.sq_sqrt (neg_nonneg.mpr h.le)
    have hn := (Real.sqrt_pos.2 (neg_pos.mpr h)).ne'
    simp [scale, h.ne, abs_of_neg h]
    field_simp [hn]
    nlinarith
  · simp
  · refine Or.inr (Or.inr ?_)
    have hs := Real.sq_sqrt h.le
    have hn := (Real.sqrt_pos.2 h).ne'
    simp [scale, h.ne', abs_of_pos h]
    field_simp [hn]
    nlinarith

/-- A real symmetric matrix has a sign diagonal representative; every such diagonal
has the same counts, given by the inertia of the original matrix. -/
theorem exists_signDiagonal (hA : A.IsHermitian) :
    (∃ (P : Matrix ι ι ℝ) (w : ι → ℝ), IsUnit P ∧ Pᵀ * A * P = diagonal w ∧
      ∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1) ∧
    (∀ (P : Matrix ι ι ℝ) (w : ι → ℝ), IsUnit P → Pᵀ * A * P = diagonal w →
      signCounts w = inertia A) := by
  constructor
  · let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
    let s := fun i => scale (hA.eigenvalues i)
    let D := diagonal s
    have hD : IsUnit D := isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i =>
      isUnit_iff_ne_zero.mpr (scale_ne_zero _))
    refine ⟨U * D, fun i => s i * hA.eigenvalues i * s i,
      (Unitary.isUnit_coe (U := hA.eigenvectorUnitary)).mul hD, ?_, fun i => scaled_entry _⟩
    calc
      (U * D)ᵀ * A * (U * D) = Dᵀ * (Uᵀ * A * U) * D := by simp [transpose_mul, mul_assoc]
      _ = _ := by rw [eigenbasis_congruence hA]; simp [D, diagonal_mul_diagonal]
  · intro P w hP h
    rw [← inertia_diagonal, ← h, inertia_congruence A hP]

/-- Determinant of the leading block of order k in the given coordinate order. -/
def leadingMinor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (hk : k ≤ n) : ℝ :=
  (A.submatrix (Fin.castLE hk) (Fin.castLE hk)).det

private theorem bordered_posDef {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hM : M.IsHermitian) (hL : (M.submatrix Fin.castSucc Fin.castSucc).PosDef)
    (hd : 0 < M.det) : M.PosDef := by
  let L := M.submatrix Fin.castSucc Fin.castSucc
  let C : Matrix (Fin n) (Fin 1) ℝ := fun i _ => M i.castSucc (Fin.last n)
  let D : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => M (Fin.last n) (Fin.last n)
  let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
  have block : M.submatrix e e = fromBlocks L C Cᴴ D := by
    ext (i | i) (j | j)
    · rfl
    · rw [Subsingleton.elim j 0]
      rfl
    · rw [Subsingleton.elim i 0]
      exact (hM.apply _ _).symm
    · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      rfl
  let _ : Invertible L := hL.isUnit.invertible
  let S := D - Cᴴ * L⁻¹ * C
  have hdet : 0 < (fromBlocks L C Cᴴ D).det := by
    rwa [← block, det_submatrix_equiv_self]
  have hp : 0 < L.det * S.det := by
    simpa only [det_fromBlocks₁₁, invOf_eq_nonsing_inv, S] using hdet
  have hs : 0 < S 0 0 := by
    rw [← det_fin_one S]
    exact pos_of_mul_pos_right hp hL.det_pos.le
  have hS : S.PosSemidef := by
    have he : S = diagonal (fun _ => S 0 0) := by
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0, diagonal_apply_eq]
    rw [he, posSemidef_diagonal_iff]
    exact fun _ => hs.le
  have hblock := (PosDef.fromBlocks₁₁ C D hL).mpr hS
  rw [← block, posSemidef_submatrix_equiv] at hblock
  exact hblock.posDef_iff_det_ne_zero.mpr hd.ne'

private theorem matrixPosDef_iff_leadingMinors {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) : M.PosDef ↔ ∀ k (hk : k ≤ n), 0 < leadingMinor M k hk := by
  constructor
  · exact fun h _ hk => (h.submatrix (Fin.castLE_injective hk)).det_pos
  · induction n with
    | zero =>
      intro _
      have he : M = 1 := Subsingleton.elim _ _
      rw [he]
      exact PosDef.one
    | succ n ih =>
      intro h
      apply bordered_posDef hM
      · apply (ih (hM.submatrix Fin.castSucc))
        intro k hk
        exact h k (Nat.le_succ_of_le hk)
      · exact h (n + 1) le_rfl

/-- Sylvester's criterion for the quadratic form in the prescribed coordinate order. -/
theorem posDef_iff_leadingMinors {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) : M.toQuadraticForm'.PosDef ↔
      ∀ k (hk : k ≤ n), 0 < leadingMinor M k hk :=
  (Iff.intro (PosDef.of_toQuadraticForm' hM.isSymm) PosDef.toQuadraticForm').trans
    (matrixPosDef_iff_leadingMinors hM)

/-- At a stationary point, invertible tangent coordinate changes preserve the Morse index. -/
theorem morseIndex_congruence (H : Matrix ι ι ℝ) (hP : IsUnit P) :
    morseIndex (Pᵀ * H * P) = morseIndex H :=
  congrArg (fun t => t.2.1) (inertia_congruence H hP)

/-- The positive-curvature test for a nondegenerate minimum is coordinate invariant. -/
theorem minimumCurvature_congruence (H : Matrix ι ι ℝ) (hP : IsUnit P) :
    (Pᵀ * H * P).PosDef ↔ H.PosDef := by
  simpa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    (Matrix.IsUnit.posDef_star_left_conjugate_iff (x := H) hP)

/-- The matrix of the second Frechet derivative in the standard coordinate basis. -/
def hessian (V : (ι → ℝ) → ℝ) (x : ι → ℝ) : Matrix ι ι ℝ :=
  LinearMap.toMatrix₂' ℝ (fderiv ℝ (fderiv ℝ V) x).toBilinForm

/-- The second derivative chain rule at a critical point gives matrix congruence,
hence the same inertia, Morse index, and positive-curvature minimum criterion
after a smooth coordinate change with nonsingular derivative. -/
theorem stationaryHessian_coordinateChange (V : (ι → ℝ) → ℝ) (g : (ι → ℝ) → (ι → ℝ))
    (x : ι → ℝ) (hV : ContDiff ℝ 2 V) (hg : ContDiff ℝ 2 g)
    (hcrit : fderiv ℝ V (g x) = 0)
    (hJ : IsUnit (LinearMap.toMatrix' (fderiv ℝ g x).toLinearMap)) :
    let J := LinearMap.toMatrix' (fderiv ℝ g x).toLinearMap
    let H := hessian V (g x)
    let K := hessian (V ∘ g) x
    K = Jᵀ * H * J ∧ inertia K = inertia H ∧ morseIndex K = morseIndex H ∧
      (K.PosDef ↔ H.PosDef) := by
  dsimp only
  have dV := hV.differentiable (by norm_num)
  have dg := hg.differentiable (by norm_num)
  have dDV := (hV.fderiv_right (m := 1) (by norm_num)).differentiable_one
  have dDg := (hg.fderiv_right (m := 1) (by norm_num)).differentiable_one
  have chain : fderiv ℝ (V ∘ g) = fun y => (fderiv ℝ V (g y)).comp (fderiv ℝ g y) :=
    funext fun y => fderiv_comp y (dV _) (dg _)
  have hs : hessian (V ∘ g) x =
      (LinearMap.toMatrix' (fderiv ℝ g x).toLinearMap)ᵀ * hessian V (g x) *
        LinearMap.toMatrix' (fderiv ℝ g x).toLinearMap := by
    unfold hessian
    rw [← LinearMap.toMatrix₂'_compl₁₂]
    apply congrArg (LinearMap.toMatrix₂' ℝ)
    apply LinearMap.ext₂
    intro u v
    change fderiv ℝ (fderiv ℝ (V ∘ g)) x u v =
      fderiv ℝ (fderiv ℝ V) (g x) (fderiv ℝ g x u) (fderiv ℝ g x v)
    rw [chain]
    have outer := (dDV (g x)).hasFDerivAt.comp x (dg x).hasFDerivAt
    have product := (outer.clm_comp (dDg x).hasFDerivAt).fderiv
    change fderiv ℝ (fun y => ((fderiv ℝ V ∘ g) y).comp (fderiv ℝ g y)) x u v = _
    rw [product]
    simp [hcrit, ContinuousLinearMap.compL_apply]
  exact ⟨hs, hs ▸ inertia_congruence _ hJ, hs ▸ morseIndex_congruence _ hJ,
    hs ▸ minimumCurvature_congruence _ hJ⟩

/-- Two Hessian matrices at a stationary point in invertibly related tangent coordinates. -/
structure ModelAssumptions (A B P : Matrix ι ι ℝ) : Prop where
  symmetric : A.IsHermitian
  invertibleChange : IsUnit P
  pullback : B = Pᵀ * A * P

/-- The coordinate data yield a symmetric Hessian with identical spectral counts and Morse index. -/
theorem modelAssumptions_bridge (h : ModelAssumptions A B P) :
    ∃ hB : B.IsHermitian, signCounts hB.eigenvalues = signCounts h.symmetric.eigenvalues ∧
      morseIndex B = morseIndex A := by
  obtain ⟨hA, hP, rfl⟩ := h
  exact ⟨hermitian_congruence hA P, eigenvalueCounts_congruence hA hP _,
    morseIndex_congruence A hP⟩

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions (1 : Matrix Unit Unit ℝ) 1 1) :=
  ⟨⟨Matrix.isHermitian_one, isUnit_one, by simp⟩⟩

end ChemPaperLib.Foundations.SylvesterInertia
