import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Courant-Fischer and Cauchy interlacing

The variational formulas use Mathlib's decreasing spectral order, with indices
starting at zero. The interlacing inequalities use increasing spectral order.
The derivative in a complex vector space is taken along real lines.

Reference: Horn and Johnson, Matrix Analysis, 2nd ed. (2013), Chapter 4.
-/

noncomputable section

namespace ChemPaperLib.Foundations.CourantFischer

open Matrix Module Set
open scoped InnerProductSpace

variable {K n m : Type*} [RCLike K] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m]

local notation "E" => EuclideanSpace K

/-- The real Rayleigh quotient of a matrix acting in the Euclidean norm. -/
def rayleigh (A : Matrix n n K) (x : E n) : ℝ :=
  A.toEuclideanLin.toContinuousLinearMap.rayleighQuotient x

/-- The basis in the same decreasing order as the eigenvalues indexed by Fin. -/
def sortedBasis {A : Matrix n n K} (hA : A.IsHermitian) :
    OrthonormalBasis (Fin (Fintype.card n)) K (E n) :=
  (isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace

/-- The span of a selected subset of the ordered basis. -/
def spectralSpan {A : Matrix n n K} (hA : A.IsHermitian)
    (s : Finset (Fin (Fintype.card n))) : Submodule K (E n) :=
  Submodule.span K (sortedBasis hA '' (s : Set _))

/-- All quotient values on the punctured subspace. -/
def values (A : Matrix n n K) (W : Submodule K (E n)) : Set ℝ :=
  {r | ∃ x ∈ W, x ≠ 0 ∧ rayleigh A x = r}

variable {A : Matrix n n K} (hA : A.IsHermitian)

/-- An eigenvector has Rayleigh quotient equal to its eigenvalue. -/
theorem rayleigh_at_eigenvector {x : E n} (hx : x ≠ 0) {r : ℝ}
    (he : A.toEuclideanLin x = (r : K) • x) : rayleigh A x = r := by
  change RCLike.re (inner K (A.toEuclideanLin x) x) / ‖x‖ ^ 2 = r
  rw [he, inner_smul_real_left, RCLike.smul_re, inner_self_eq_norm_sq_to_K]
  simp [hx]

private theorem basis_eigen (k : Fin (Fintype.card n)) :
    A.toEuclideanLin (sortedBasis hA k) = (hA.eigenvalues₀ k : K) • sortedBasis hA k :=
  (isSymmetric_toEuclideanLin_iff.mpr hA).apply_eigenvectorBasis finrank_euclideanSpace k

/-- The quadratic form is the eigenvalue-weighted sum of squared coordinates. -/
private theorem spectral_expansion (x : E n) :
    RCLike.re (inner K (A.toEuclideanLin x) x) =
      ∑ i, hA.eigenvalues₀ i * ‖(sortedBasis hA).repr x i‖ ^ 2 := by
  let b := sortedBasis hA
  rw [← b.sum_inner_mul_inner (A.toEuclideanLin x) x, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [(isSymmetric_toEuclideanLin_iff.mpr hA) x (b i), basis_eigen hA,
    inner_smul_right, mul_assoc, RCLike.re_ofReal_mul, inner_mul_symm_re_eq_norm,
    norm_mul, ← inner_conj_symm x, RCLike.norm_conj]
  simp [OrthonormalBasis.repr_apply_apply, sq]

private theorem span_dimension (s : Finset (Fin (Fintype.card n))) :
    finrank K (spectralSpan hA s) = s.card := by
  classical
  rw [spectralSpan, Set.image_eq_range]
  simpa [Function.comp_def] using finrank_span_eq_card ((sortedBasis hA).orthonormal.linearIndependent.comp
    (fun i : (s : Set _) => i.val) Subtype.val_injective)

private theorem coord_zero {s : Finset (Fin (Fintype.card n))} {x : E n}
    (hx : x ∈ spectralSpan hA s) {i : Fin (Fintype.card n)} (hi : i ∉ s) :
    (sortedBasis hA).repr x i = 0 := by
  let b := sortedBasis hA
  have hb : x ∈ Submodule.span K (b.toBasis '' (s : Set _)) := by
    simpa only [OrthonormalBasis.coe_toBasis, b, spectralSpan] using hx
  have ht := b.toBasis.repr_support_subset_of_mem_span (s : Set _) hb
  by_contra h
  exact hi (ht (Finsupp.mem_support_iff.mpr (by simpa only [OrthonormalBasis.coe_toBasis_repr_apply] using h)))

private theorem norm_expansion (x : E n) :
    ∑ i, ‖(sortedBasis hA).repr x i‖ ^ 2 = ‖x‖ ^ 2 := by
  simpa [OrthonormalBasis.repr_apply_apply] using (sortedBasis hA).sum_sq_norm_inner_right x

private theorem basis_value_mem {s : Finset (Fin (Fintype.card n))}
    {k : Fin (Fintype.card n)} (hk : k ∈ s) : hA.eigenvalues₀ k ∈ values A (spectralSpan hA s) :=
  ⟨sortedBasis hA k, Submodule.subset_span ⟨k, hk, rfl⟩,
    (sortedBasis hA).orthonormal.ne_zero k,
    rayleigh_at_eigenvector ((sortedBasis hA).orthonormal.ne_zero k) (basis_eigen hA k)⟩

/-- The largest quotient on the spectral tail is attained at its first index. -/
theorem spectral_tail_maximum (k : Fin (Fintype.card n)) :
    IsGreatest (values A (spectralSpan hA (Finset.Ici k))) (hA.eigenvalues₀ k) := by
  refine ⟨basis_value_mem hA (Finset.mem_Ici.mpr le_rfl), ?_⟩
  rintro _ ⟨x, hx, hx0, rfl⟩
  change RCLike.re (inner K (A.toEuclideanLin x) x) / ‖x‖ ^ 2 ≤ _
  rw [div_le_iff₀ (by positivity), spectral_expansion, ← norm_expansion hA, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i ∈ Finset.Ici k
  · exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone (Finset.mem_Ici.mp hi)) (by positivity)
  · simp [coord_zero hA hx hi]

/-- The smallest quotient on the spectral head is attained at its last index. -/
theorem spectral_head_minimum (k : Fin (Fintype.card n)) :
    IsLeast (values A (spectralSpan hA (Finset.Iic k))) (hA.eigenvalues₀ k) := by
  refine ⟨basis_value_mem hA (Finset.mem_Iic.mpr le_rfl), ?_⟩
  rintro _ ⟨x, hx, hx0, rfl⟩
  change _ ≤ RCLike.re (inner K (A.toEuclideanLin x) x) / ‖x‖ ^ 2
  rw [le_div_iff₀ (by positivity), spectral_expansion, ← norm_expansion hA, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i ∈ Finset.Iic k
  · exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone (Finset.mem_Iic.mp hi)) (by positivity)
  · simp [coord_zero hA hx hi]

omit [DecidableEq n] in
private theorem intersection_vector (U W : Submodule K (E n))
    (h : Fintype.card n < finrank K U + finrank K W) :
    ∃ x ∈ U, x ∈ W ∧ x ≠ 0 := by
  by_contra! he
  have hd : Disjoint U W := Submodule.disjoint_def.mpr fun x hu hw => he x hu hw
  have := Submodule.finrank_add_finrank_le_of_disjoint hd
  rw [finrank_euclideanSpace] at this
  omega

/-- Every sufficiently large subspace meets the spectral head. -/
theorem exists_rayleigh_ge (k : Fin (Fintype.card n)) (W : Submodule K (E n))
    (hW : Fintype.card n - k.val ≤ finrank K W) :
    ∃ r ∈ values A W, hA.eigenvalues₀ k ≤ r := by
  obtain ⟨x, hx, hxW, hx0⟩ := intersection_vector (spectralSpan hA (Finset.Iic k)) W (by
    rw [span_dimension, Fin.card_Iic]; omega)
  exact ⟨_, ⟨x, hxW, hx0, rfl⟩, (spectral_head_minimum hA k).2 ⟨x, hx, hx0, rfl⟩⟩

/-- Every subspace of dimension greater than k meets the spectral tail. -/
theorem exists_rayleigh_le (k : Fin (Fintype.card n)) (W : Submodule K (E n))
    (hW : k.val + 1 ≤ finrank K W) :
    ∃ r ∈ values A W, r ≤ hA.eigenvalues₀ k := by
  obtain ⟨x, hx, hxW, hx0⟩ := intersection_vector (spectralSpan hA (Finset.Ici k)) W (by
    rw [span_dimension, Fin.card_Ici]; omega)
  exact ⟨_, ⟨x, hxW, hx0, rfl⟩, (spectral_tail_maximum hA k).2 ⟨x, hx, hx0, rfl⟩⟩

/-- Both inner extrema are attained on every nonzero subspace. -/
theorem subspace_extrema (W : Submodule K (E n)) (hW : W ≠ ⊥) :
    IsGreatest (values A W) (sSup (values A W)) ∧ IsLeast (values A W) (sInf (values A W)) := by
  let T := A.toEuclideanLin.toContinuousLinearMap
  let S := (W : Set (E n)) ∩ Metric.sphere 0 1
  have hset : values A W = T.reApplyInnerSelf '' S := by
    ext r
    constructor
    · rintro ⟨x, hx, hx0, rfl⟩
      let c : K := (‖x‖ : K)⁻¹
      have hc : c ≠ 0 := by simp [c, hx0]
      have hn : ‖c • x‖ = 1 := by simp [c, norm_smul, hx0]
      refine ⟨c • x, ⟨W.smul_mem c hx, by simpa using hn⟩, ?_⟩
      change T.reApplyInnerSelf (c • x) = T.rayleighQuotient x
      simpa only [ContinuousLinearMap.rayleighQuotient, hn, one_pow, div_one] using
        T.rayleigh_smul x hc
    · rintro ⟨x, ⟨hx, hs⟩, rfl⟩
      have hn : ‖x‖ = 1 := by simpa using hs
      refine ⟨x, hx, fun h => by simp [h] at hn, ?_⟩
      change T.reApplyInnerSelf x / ‖x‖ ^ 2 = T.reApplyInnerSelf x
      simp [hn]
  have := FiniteDimensional.proper_rclike K (E n)
  have hcompact : IsCompact (values A W) := by
    rw [hset]
    exact ((isCompact_sphere _ _).inter_left W.isClosed_of_finiteDimensional).image
      T.reApplyInnerSelf_continuous
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  have hne : (values A W).Nonempty := ⟨_, x, hx, hx0, rfl⟩
  exact ⟨hcompact.isGreatest_sSup hne, hcompact.isLeast_sInf hne⟩

/-- Courant-Fischer: the minimum of the subspace suprema is attained. -/
theorem courant_fischer_min_max (k : Fin (Fintype.card n)) :
    IsLeast {r | ∃ W : Submodule K (E n), finrank K W = Fintype.card n - k.val ∧
      sSup (values A W) = r} (hA.eigenvalues₀ k) := by
  refine ⟨⟨_, (span_dimension hA _).trans (Fin.card_Ici k), (spectral_tail_maximum hA k).csSup_eq⟩, ?_⟩
  rintro _ ⟨W, hW, rfl⟩
  obtain ⟨r, hr, hle⟩ := exists_rayleigh_ge hA k W hW.ge
  exact hle.trans ((subspace_extrema W (by rintro rfl; simp_all [values])).1.2 hr)

/-- Courant-Fischer: the maximum of the subspace infima is attained. -/
theorem courant_fischer_max_min (k : Fin (Fintype.card n)) :
    IsGreatest {r | ∃ W : Submodule K (E n), finrank K W = k.val + 1 ∧
      sInf (values A W) = r} (hA.eigenvalues₀ k) := by
  refine ⟨⟨_, (span_dimension hA _).trans (Fin.card_Iic k), (spectral_head_minimum hA k).csInf_eq⟩, ?_⟩
  rintro _ ⟨W, hW, rfl⟩
  obtain ⟨r, hr, hle⟩ := exists_rayleigh_le hA k W hW.ge
  exact ((subspace_extrema W (by rintro rfl; simp_all)).2.2 hr).trans hle

/-- Eigenvalues in increasing order for the compression inequalities. -/
def ascendingEigenvalue (k : Fin (Fintype.card n)) : ℝ := hA.eigenvalues₀ k.rev

private theorem column_isometry (P : Matrix n m K) (hP : Pᴴ * P = 1) :
    ∀ x, ‖P.toEuclideanLin x‖ = ‖x‖ := by
  apply (LinearMap.norm_map_iff_inner_map_map P.toEuclideanLin).2
  intro x y
  have h : P.toEuclideanLin.adjoint (P.toEuclideanLin x) = x := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    change (Matrix.toLpLin 2 2 Pᴴ ∘ₗ Matrix.toLpLin 2 2 P) x = x
    rw [← Matrix.toLpLin_mul_same, hP, Matrix.toLpLin_one, LinearMap.id_apply]
  rw [← LinearMap.adjoint_inner_left, h]

/-- An isometric matrix compression preserves the quotient under inclusion. -/
theorem compression_rayleigh (P : Matrix n m K) (hP : Pᴴ * P = 1) (x : E m) :
    rayleigh (Pᴴ * A * P) x = rayleigh A (P.toEuclideanLin x) := by
  change RCLike.re (inner K (Matrix.toLpLin 2 2 (Pᴴ * A * P) x) x) / _ = _
  rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
  change RCLike.re (inner K (Pᴴ.toEuclideanLin (A.toEuclideanLin (P.toEuclideanLin x))) x) /
    ‖x‖ ^ 2 = RCLike.re (inner K (A.toEuclideanLin (P.toEuclideanLin x)) (P.toEuclideanLin x)) /
    ‖P.toEuclideanLin x‖ ^ 2
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left,
    column_isometry P hP]

/-- Cauchy interlacing for an isometric compression of codimension d. -/
theorem compression_interlacing (P : Matrix n m K) (hP : Pᴴ * P = 1) {d : ℕ}
    (hd : Fintype.card n = Fintype.card m + d) (k : Fin (Fintype.card m)) :
    ascendingEigenvalue hA ⟨k.val, by omega⟩ ≤
      ascendingEigenvalue (isHermitian_conjTranspose_mul_mul P hA) k ∧
    ascendingEigenvalue (isHermitian_conjTranspose_mul_mul P hA) k ≤
      ascendingEigenvalue hA ⟨k.val + d, by omega⟩ := by
  let hB := isHermitian_conjTranspose_mul_mul P hA
  let f := P.toEuclideanLin
  have hf : Function.Injective f :=
    (show E m →ₗᵢ[K] E n from ⟨f, column_isometry P hP⟩).injective
  have dim (W : Submodule K (E m)) : finrank K (W.map f) = finrank K W :=
    (Submodule.equivMapOfInjective f hf W).finrank_eq.symm
  have pull (W : Submodule K (E m)) : values A (W.map f) ⊆ values (Pᴴ * A * P) W := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, hx0, rfl⟩
    exact ⟨x, hx, fun he => hx0 (he ▸ f.map_zero), compression_rayleigh P hP x⟩
  constructor
  · let i : Fin (Fintype.card n) := ⟨k.val, by omega⟩
    let W := spectralSpan hB (Finset.Ici k.rev)
    obtain ⟨r, hr, hle⟩ := exists_rayleigh_ge hA i.rev (W.map f) (by
      rw [dim, span_dimension, Fin.card_Ici]; simp only [Fin.val_rev]; dsimp [i]; omega)
    exact hle.trans ((spectral_tail_maximum hB k.rev).2 (pull W hr))
  · let j : Fin (Fintype.card n) := ⟨k.val + d, by omega⟩
    let W := spectralSpan hB (Finset.Iic k.rev)
    obtain ⟨r, hr, hle⟩ := exists_rayleigh_le hA j.rev (W.map f) (by
      rw [dim, span_dimension, Fin.card_Iic]; simp only [Fin.val_rev]; dsimp [j]; omega)
    exact ((spectral_head_minimum hB k.rev).2 (pull W hr)).trans hle

/-- An arbitrary principal submatrix interlaces the original matrix. -/
theorem principal_interlacing (e : m ↪ n) {d : ℕ} (hd : Fintype.card n = Fintype.card m + d)
    (k : Fin (Fintype.card m)) :
    ascendingEigenvalue hA ⟨k.val, by omega⟩ ≤ ascendingEigenvalue (hA.submatrix e) k ∧
    ascendingEigenvalue (hA.submatrix e) k ≤ ascendingEigenvalue hA ⟨k.val + d, by omega⟩ := by
  let P := (1 : Matrix n n K).submatrix (Equiv.refl n) e
  have hp (C : Matrix n n K) : Pᴴ * C * P = C.submatrix e e := by
    rw [show Pᴴ = (1 : Matrix n n K).submatrix e (Equiv.refl n) by
      simp [P, conjTranspose_submatrix]]
    rw [Matrix.one_submatrix_mul, Matrix.mul_submatrix_one (Equiv.refl n) e]
    rfl
  have hP : Pᴴ * P = 1 := by
    simpa [Matrix.submatrix_one _ e.injective] using hp 1
  have H := compression_interlacing hA P hP hd k
  simpa only [hp] using H

/-- Removing any single coordinate brackets each eigenvalue by consecutive ones. -/
theorem principal_interlacing_codim_one (e : m ↪ n) (hd : Fintype.card n = Fintype.card m + 1)
    (k : Fin (Fintype.card m)) :
    ascendingEigenvalue hA ⟨k.val, by omega⟩ ≤ ascendingEigenvalue (hA.submatrix e) k ∧
    ascendingEigenvalue (hA.submatrix e) k ≤ ascendingEigenvalue hA ⟨k.val + 1, by omega⟩ :=
  principal_interlacing hA e hd k

omit [DecidableEq n] in
private theorem quadratic_line_derivative (T : E n →ₗ[K] E n) (hs : T.IsSymmetric) (x v : E n) :
    HasDerivAt (fun t : ℝ => RCLike.re (inner K (T (x + (t : K) • v)) (x + (t : K) • v)))
      (2 * RCLike.re (inner K (T x) v)) 0 := by
  let a := RCLike.re (inner K (T x) x)
  let b := 2 * RCLike.re (inner K (T x) v)
  let c := RCLike.re (inner K (T v) v)
  have hpoly (t : ℝ) : RCLike.re (inner K (T (x + (t : K) • v)) (x + (t : K) • v)) =
      a + t * b + t ^ 2 * c := by
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_real_left,
      inner_smul_real_right, RCLike.smul_re, hs v x, inner_re_symm v (T x)]
    dsimp [a, b, c]
    ring
  simp_rw [hpoly]
  simpa [b, Pi.add_def] using HasDerivAt.add
    (HasDerivAt.add (hasDerivAt_const (0 : ℝ) a) ((hasDerivAt_id' (0 : ℝ)).mul_const b))
    (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const c)

include hA in
/-- The real directional derivative pairs the direction with the eigenvector residual. -/
theorem rayleigh_directional_derivative {x : E n} (hx : x ≠ 0) (v : E n) :
    HasDerivAt (fun t : ℝ => rayleigh A (x + (t : K) • v))
      (2 * RCLike.re (inner K (A.toEuclideanLin x - (rayleigh A x : K) • x) v) / ‖x‖ ^ 2) 0 := by
  let T := A.toEuclideanLin
  let path := fun t : ℝ => x + (t : K) • v
  have hn := quadratic_line_derivative T (isSymmetric_toEuclideanLin_iff.mpr hA) x v
  have hd : HasDerivAt (fun t => ‖path t‖ ^ 2) (2 * RCLike.re (inner K x v)) 0 := by
    simpa only [LinearMap.id_apply, ← @norm_sq_eq_re_inner K] using
      quadratic_line_derivative (LinearMap.id : E n →ₗ[K] E n) (fun _ _ => rfl) x v
  have H := hn.fun_div hd (by simp [path, hx])
  change HasDerivAt (fun t => RCLike.re (inner K (T (path t)) (path t)) / ‖path t‖ ^ 2) _ 0
  convert H using 1
  change 2 * RCLike.re (inner K (T x - (rayleigh A x : K) • x) v) / ‖x‖ ^ 2 =
    ((2 * RCLike.re (inner K (T x) v)) * ‖path 0‖ ^ 2 -
      RCLike.re (inner K (T (path 0)) (path 0)) * (2 * RCLike.re (inner K x v))) / (‖path 0‖ ^ 2) ^ 2
  rw [show path 0 = x by simp [path], inner_sub_left, map_sub, inner_smul_real_left, RCLike.smul_re]
  change 2 * (RCLike.re (inner K (T x) v) - (RCLike.re (inner K (T x) x) / ‖x‖ ^ 2) *
    RCLike.re (inner K x v)) / ‖x‖ ^ 2 = _
  field_simp

include hA in
/-- Stationarity along every real direction is equivalent to being an eigenvector. -/
theorem rayleigh_stationary_iff {x : E n} (hx : x ≠ 0) :
    (∀ v : E n, HasDerivAt (fun t : ℝ => rayleigh A (x + (t : K) • v)) 0 0) ↔
    ∃ r : ℝ, A.toEuclideanLin x = (r : K) • x := by
  let y := A.toEuclideanLin x - (rayleigh A x : K) • x
  constructor
  · intro h
    have hz := (rayleigh_directional_derivative hA hx y).unique (h y)
    change 2 * RCLike.re (inner K y y) / ‖x‖ ^ 2 = 0 at hz
    rw [← @norm_sq_eq_re_inner K] at hz
    have hy : y = 0 := by
      by_contra hy
      have : 0 < 2 * ‖y‖ ^ 2 / ‖x‖ ^ 2 := by positivity
      linarith
    exact ⟨_, sub_eq_zero.mp hy⟩
  · rintro ⟨r, hr⟩ v
    simpa only [rayleigh_at_eigenvector hx hr, hr, sub_self, inner_zero_left, map_zero,
      mul_zero, zero_div] using rayleigh_directional_derivative hA hx v

/-- The attained stationary values are exactly the sorted matrix eigenvalues. -/
theorem stationary_values_eq_spectrum :
    {r | ∃ x : E n, x ≠ 0 ∧ rayleigh A x = r ∧
      ∀ v : E n, HasDerivAt (fun t : ℝ => rayleigh A (x + (t : K) • v)) 0 0} =
    Set.range hA.eigenvalues₀ := by
  ext r
  constructor
  · rintro ⟨x, hx, rfl, h⟩
    obtain ⟨r, hr⟩ := (rayleigh_stationary_iff hA hx).mp h
    rw [rayleigh_at_eigenvector hx hr]
    have he : Module.End.HasEigenvalue A.toEuclideanLin (r : K) :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hr, hx⟩
    have hm : r ∈ spectrum ℝ A := spectrum.of_algebraMap_mem K (by
      rw [← Matrix.spectrum_toLpLin 2]
      exact he.mem_spectrum)
    rw [hA.spectrum_real_eq_range_eigenvalues] at hm
    obtain ⟨i, hi⟩ := hm
    exact ⟨_, hi⟩
  · rintro ⟨k, rfl⟩
    have hx := (sortedBasis hA).orthonormal.ne_zero k
    have hr := basis_eigen hA k
    exact ⟨_, hx, rayleigh_at_eigenvector hx hr, (rayleigh_stationary_iff hA hx).mpr ⟨_, hr⟩⟩

/-- Data for a finite Hermitian problem with a specified nonzero state. -/
structure ModelAssumptions (K n : Type*) [RCLike K] [Fintype n] where
  matrix : Matrix n n K
  hermitian : matrix.IsHermitian
  state : EuclideanSpace K n
  nonzero : state ≠ 0

/-- Specialize the stationary-point characterization to the supplied model. -/
theorem modelAssumptions_bridge (M : ModelAssumptions K n) :
    (∀ v : E n, HasDerivAt (fun t : ℝ => rayleigh M.matrix (M.state + (t : K) • v)) 0 0) ↔
    ∃ r : ℝ, M.matrix.toEuclideanLin M.state = (r : K) • M.state :=
  rayleigh_stationary_iff M.hermitian M.nonzero

end ChemPaperLib.Foundations.CourantFischer

namespace ChemPaperLib.Foundations.CourantFischer

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions ℝ Unit) := by
  refine ⟨⟨1, Matrix.isHermitian_one, PiLp.single 2 () (1 : ℝ), ?_⟩⟩
  exact fun h => one_ne_zero ((PiLp.single_eq_zero_iff 2 ()).mp h)

end ChemPaperLib.Foundations.CourantFischer
