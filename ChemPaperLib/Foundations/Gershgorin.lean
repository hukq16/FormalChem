import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

/-!
# Gershgorin circle theorem and eigenvalue localization

Scaling the off-diagonal entries keeps each row disc inside its original disc.
On the compact space of ordered root tuples along this path, the number of
coordinates in a separated union of discs is continuous. It therefore descends
to a constant on the unit interval, including at collisions of roots.

Reference: Horn and Johnson, Matrix Analysis, second edition, Chapter 6.
-/

namespace ChemPaperLib.Foundations.Gershgorin

noncomputable section

open Matrix Polynomial
open scoped Classical

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## Gershgorin discs -/

/-- Sum of the moduli of the off-diagonal entries of row `i`. -/
def rowRadius {K : Type*} [Norm K] (A : Matrix n n K) (i : n) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, ‖A i j‖

/-- Sum of the moduli of the off-diagonal entries of column `j`. -/
def colRadius {K : Type*} [Norm K] (A : Matrix n n K) (j : n) : ℝ :=
  ∑ i ∈ Finset.univ.erase j, ‖A i j‖

/-- The quadratic form `x^T A x` of a real square matrix, written as a double sum. -/
def quadForm (A : Matrix n n ℝ) (x : n → ℝ) : ℝ := ∑ i, ∑ j, x i * A i j * x j

/-! ## The row disc bound from a maximal component -/

/-- Core estimate: choose an index at which a nonzero eigenvector has maximal modulus. The row of
the eigenvector equation at that index separates the diagonal term, and the remaining sum is
bounded by the absolute row sum times the maximal modulus, which then cancels. -/
private theorem row_radius_bound_of_eigen {A : Matrix n n ℂ} {v : n → ℂ} {μ : ℂ}
    (hv : ∀ k, ∑ j, A k j * v j = μ * v k) (hne : v ≠ 0) :
    ∃ i, ‖μ - A i i‖ ≤ rowRadius A i := by
  rcases isEmpty_or_nonempty n with h | h
  · exact absurd (funext fun i => (h.false i).elim) hne
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => ‖v i‖)
    have hle : ∀ j, ‖v j‖ ≤ ‖v i‖ := fun j =>
      hi ▸ Finset.le_sup' (fun i => ‖v i‖) (Finset.mem_univ j)
    have hpos : 0 < ‖v i‖ := by
      rcases lt_or_eq_of_le (norm_nonneg (v i)) with hlt | heq
      · exact hlt
      · exfalso
        apply hne
        funext j
        exact norm_eq_zero.mp (le_antisymm (by linarith [hle j]) (norm_nonneg _))
    refine ⟨i, ?_⟩
    have hkey : (μ - A i i) * v i = ∑ j ∈ Finset.univ.erase i, A i j * v j := by
      have h1 : A i i * v i + ∑ j ∈ Finset.univ.erase i, A i j * v j = μ * v i := by
        rw [Finset.add_sum_erase _ (fun j => A i j * v j) (Finset.mem_univ i), hv i]
      calc (μ - A i i) * v i = μ * v i - A i i * v i := by ring
        _ = ∑ j ∈ Finset.univ.erase i, A i j * v j := by rw [← h1]; ring
    have hbound : ‖μ - A i i‖ * ‖v i‖ ≤ (∑ j ∈ Finset.univ.erase i, ‖A i j‖) * ‖v i‖ := by
      have h1 : ‖μ - A i i‖ * ‖v i‖ = ‖∑ j ∈ Finset.univ.erase i, A i j * v j‖ := by
        rw [← norm_mul, hkey]
      rw [h1, Finset.sum_mul]
      refine (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hle j) (norm_nonneg _)
    exact le_of_mul_le_mul_right hbound hpos

/-- **Gershgorin's circle theorem, row form.** For an eigenvalue `mu` of a square complex matrix
`A` with nonzero eigenvector `v`, some index `i` has modulus of `mu - A i i` at most the sum of
the moduli of the off-diagonal entries of row `i`. -/
theorem gershgorin_row {A : Matrix n n ℂ} {v : n → ℂ} {μ : ℂ}
    (hv : A.mulVec v = μ • v) (hne : v ≠ 0) :
    ∃ i, ‖μ - A i i‖ ≤ rowRadius A i := by
  refine row_radius_bound_of_eigen (A := A) (μ := μ) ?_ hne
  intro k
  have h := congrFun hv k
  rwa [Matrix.mulVec_apply_eq_sum, Pi.smul_apply, smul_eq_mul] at h


private theorem charpoly_isRoot_iff_eigenpair {A : Matrix n n ℂ} {μ : ℂ} :
    A.charpoly.IsRoot μ ↔ ∃ v : n → ℂ, A.mulVec v = μ • v ∧ v ≠ 0 := by
  rw [← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  constructor
  · intro h
    obtain ⟨v, hv, hne⟩ := h.exists_hasEigenvector
    exact ⟨v, Module.End.mem_eigenspace_iff.mp hv, hne⟩
  · rintro ⟨v, hv, hne⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (show Module.End.HasEigenvector A.toLin' μ v from ⟨Module.End.mem_eigenspace_iff.mpr hv, hne⟩)

/-- Row discs indexed by a chosen subset. -/
def rowDiscs (A : Matrix n n ℂ) (S : Finset n) : Set ℂ :=
  ⋃ i ∈ S, Metric.closedBall (A i i) (rowRadius A i)

/-- Every characteristic root lies in a row disc. -/
theorem root_mem_row_disc {A : Matrix n n ℂ} {μ : ℂ} (h : A.charpoly.IsRoot μ) :
    ∃ i, μ ∈ Metric.closedBall (A i i) (rowRadius A i) := by
  obtain ⟨v, hv, hne⟩ := charpoly_isRoot_iff_eigenpair.mp h
  simpa [Metric.mem_closedBall, dist_eq_norm] using gershgorin_row hv hne

/-- Transposition preserves the characteristic polynomial and exchanges the two disc families. -/
theorem root_mem_col_disc {A : Matrix n n ℂ} {μ : ℂ} (h : A.charpoly.IsRoot μ) :
    ∃ j, μ ∈ Metric.closedBall (A j j) (colRadius A j) :=
  root_mem_row_disc (A := Aᵀ) (by simpa using h)

/-- A right eigenpair also satisfies the column bound. -/
theorem eigenvalue_mem_col_disc {A : Matrix n n ℂ} {v : n → ℂ} {μ : ℂ}
    (hv : A.mulVec v = μ • v) (hne : v ≠ 0) : ∃ j, ‖μ - A j j‖ ≤ colRadius A j := by
  simpa [Metric.mem_closedBall, dist_eq_norm] using
    root_mem_col_disc (charpoly_isRoot_iff_eigenpair.mpr ⟨v, hv, hne⟩)

/-- Keep the diagonal fixed and scale every off-diagonal entry by the real parameter. -/
def discHomotopy (A : Matrix n n ℂ) (t : unitInterval) : Matrix n n ℂ :=
  Matrix.of fun i j => if i = j then A i i else (t : ℝ) * A i j

/-- Each moving row disc stays inside the corresponding original disc. -/
theorem homotopy_disc_subset (A : Matrix n n ℂ) (t : unitInterval) (i : n) :
    Metric.closedBall (discHomotopy A t i i) (rowRadius (discHomotopy A t) i) ⊆
      Metric.closedBall (A i i) (rowRadius A i) := by
  have hr : rowRadius (discHomotopy A t) i ≤ rowRadius A i := by
    apply Finset.sum_le_sum
    intro j hj
    simp only [discHomotopy, Matrix.of_apply, ite_eq_right (Finset.ne_of_mem_erase hj).symm,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.property.1]
    exact mul_le_of_le_one_left (norm_nonneg _) t.property.2
  simpa [discHomotopy] using Metric.closedBall_subset_closedBall (x := A i i) hr

private theorem enumerate_roots {m : ℕ} (s : Multiset ℂ) (h : s.card = m) :
    ∃ f : Fin m → ℂ, Finset.univ.val.map f = s := by
  obtain ⟨l, rfl⟩ := Quotient.exists_rep s
  change l.length = m at h
  subst m
  exact ⟨l.get, by rw [Fin.univ_val_map, List.ofFn_get]; rfl⟩

private theorem roots_linear_product {m : ℕ} (f : Fin m → ℂ) :
    (∏ i, (X - C (f i))).roots = Finset.univ.val.map f := by
  rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _)]
  simp only [roots_X_sub_C, Multiset.bind_singleton]

/-- Integer counts on two disjoint compact sets containing all roots of a monic family. -/
private theorem continuous_root_count {m : ℕ} (p : unitInterval → ℂ[X])
    (hm : ∀ t, (p t).Monic) (hd : ∀ t, (p t).natDegree = m)
    (hp : ∀ z, Continuous fun t => (p t).eval z)
    {U V : Set ℂ} (hU : IsCompact U) (hV : IsCompact V) (hdis : Disjoint U V)
    (hloc : ∀ t z, z ∈ (p t).roots → z ∈ U ∪ V) :
    Continuous fun t => ((p t).roots.filter (· ∈ U)).card := by
  let K := ↥(U ∪ V)
  let : CompactSpace K := isCompact_iff_compactSpace.mp (hU.union hV)
  let E : Set (unitInterval × (Fin m → K)) :=
    {q | ∀ z : ℂ, (p q.1).eval z = ∏ i, (z - (q.2 i : ℂ))}
  have hE : IsClosed E := by
    simp only [E, Set.ofPred_forall]
    apply isClosed_iInter
    intro z
    apply isClosed_eq ((hp z).comp continuous_fst)
    apply continuous_finsetProd
    intro i _
    exact continuous_const.sub
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))
  let : CompactSpace E := isCompact_iff_compactSpace.mp hE.isCompact
  let proj : E → unitInterval := fun e => e.val.1
  have heq (e : E) : p (proj e) = ∏ i, (X - C (e.val.2 i : ℂ)) := by
    apply Polynomial.funext
    intro z
    simpa [proj, Polynomial.eval_prod] using e.property z
  have hsurj : Function.Surjective proj := by
    intro t
    obtain ⟨f, hf⟩ := enumerate_roots (p t).roots
      (((IsAlgClosed.splits (p t)).natDegree_eq_card_roots).symm.trans (hd t))
    have hfK (i : Fin m) : f i ∈ U ∪ V := by
      apply hloc t
      rw [← hf]
      exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    refine ⟨⟨(t, fun i => ⟨f i, hfK i⟩), ?_⟩, rfl⟩
    intro z
    rw [(IsAlgClosed.splits (p t)).eval_eq_prod_roots_of_monic (hm t), ← hf]
    rw [Multiset.map_map]
    rfl
  have hquot := Topology.IsQuotientMap.of_surjective_continuous hsurj
    (show Continuous proj from continuous_fst.comp continuous_subtype_val)
  let W : Set K := Subtype.val ⁻¹' U
  have hw : IsClopen W := by
    refine ⟨hU.isClosed.preimage continuous_subtype_val, ?_⟩
    have hc : Wᶜ = Subtype.val ⁻¹' V := by
      ext x
      exact ⟨fun hx => x.property.resolve_left hx, fun hx hu => Set.disjoint_left.mp hdis hu hx⟩
    rw [← isClosed_compl_iff, hc]
    exact hV.isClosed.preimage continuous_subtype_val
  apply hquot.continuous_iff.mpr
  have he (e : E) : ((p (proj e)).roots.filter (· ∈ U)).card =
      ∑ i, LocallyConstant.charFn ℕ hw (e.val.2 i) := by
    rw [heq, roots_linear_product, Multiset.filter_map, Multiset.card_map]
    simp only [LocallyConstant.coe_charFn, Set.indicator_apply, Pi.one_apply, Finset.sum_boole]
    rfl
  change Continuous (fun e : E => ((p (proj e)).roots.filter (· ∈ U)).card)
  simp_rw [he]
  exact continuous_finsetSum _ fun i _ =>
    (LocallyConstant.charFn ℕ hw).continuous.comp
      ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val))

private theorem center_mem_disc (A : Matrix n n ℂ) (i : n) :
    A i i ∈ Metric.closedBall (A i i) (rowRadius A i) :=
  Metric.mem_closedBall_self (Finset.sum_nonneg fun _ _ => norm_nonneg _)

/-- A separated union of row discs contains one characteristic root per selected
index, with roots counted at their full algebraic multiplicities. -/
theorem separated_row_discs_count {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (S : Finset (Fin m))
    (hdis : Disjoint (rowDiscs A S) (rowDiscs A Sᶜ)) :
    (A.charpoly.roots.filter (· ∈ rowDiscs A S)).card = S.card := by
  let p := fun t => (discHomotopy A t).charpoly
  have hc (T : Finset (Fin m)) : IsCompact (rowDiscs A T) :=
    T.isCompact_biUnion fun i _ => isCompact_closedBall _ _
  have hp (z : ℂ) : Continuous fun t => (p t).eval z := by
    simp only [p, Matrix.eval_charpoly]
    apply Continuous.matrix_det
    apply continuous_const.sub
    apply continuous_matrix
    intro i j
    by_cases hij : i = j <;> simp [discHomotopy, hij] <;> fun_prop
  have hl (t : unitInterval) (z : ℂ) (hz : z ∈ (p t).roots) :
      z ∈ rowDiscs A S ∪ rowDiscs A Sᶜ := by
    obtain ⟨i, hi⟩ := root_mem_row_disc (A := discHomotopy A t) (Polynomial.isRoot_of_mem_roots hz)
    have hi' := homotopy_disc_subset A t i hi
    by_cases h : i ∈ S
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨i, h, hi'⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_compl.mpr h, hi'⟩)
  have hcont := continuous_root_count (m := m) p (fun t => (discHomotopy A t).charpoly_monic)
    (fun t => by simp [p]) hp (hc S) (hc Sᶜ) hdis hl
  have he := TotallyDisconnectedSpace.eq_of_continuous _ hcont 1 0
  have hone : discHomotopy A 1 = A := by
    ext i j
    by_cases h : i = j <;> simp [discHomotopy, h]
  have hzero : discHomotopy A 0 = diagonal (fun i => A i i) := by
    ext i j
    by_cases h : i = j <;> simp [discHomotopy, diagonal, h]
  change ((discHomotopy A 1).charpoly.roots.filter _).card =
    ((discHomotopy A 0).charpoly.roots.filter _).card at he
  rw [hone, hzero, Matrix.charpoly_diagonal, roots_linear_product,
    Multiset.filter_map, Multiset.card_map] at he
  rw [he]
  change (Finset.univ.filter (fun i => A i i ∈ rowDiscs A S)).card = S.card
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    by_contra hn
    exact Set.disjoint_left.mp hdis h (Set.mem_iUnion₂.mpr
      ⟨i, Finset.mem_compl.mpr hn, center_mem_disc A i⟩)
  · exact fun hi => Set.mem_iUnion₂.mpr ⟨i, hi, center_mem_disc A i⟩

/-- The same multiplicity count for the column discs, viewed as row discs of the transpose. -/
theorem separated_col_discs_count {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (S : Finset (Fin m))
    (hdis : Disjoint (rowDiscs Aᵀ S) (rowDiscs Aᵀ Sᶜ)) :
    (A.charpoly.roots.filter (· ∈ rowDiscs Aᵀ S)).card = S.card := by
  simpa using separated_row_discs_count Aᵀ S hdis

/-! ## Strict diagonal dominance and nonsingularity -/

/-- **Levy-Desplanques theorem, row form.** A square complex matrix whose diagonal entries exceed
in modulus the absolute off-diagonal row sums has nonzero determinant. -/
theorem strictDominant_det_ne_zero_row {A : Matrix n n ℂ}
    (h : ∀ i, rowRadius A i < ‖A i i‖) : A.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hv : A.mulVec v = (0 : ℂ) • v := by simpa using hv0
  obtain ⟨i, hi⟩ := gershgorin_row hv hne
  have hii : ‖A i i‖ ≤ rowRadius A i := by simpa using hi
  linarith [h i]

/-- **Levy-Desplanques theorem, column form.** A square complex matrix whose diagonal entries
exceed in modulus the absolute off-diagonal column sums has nonzero determinant. -/
theorem strictDominant_det_ne_zero_col {A : Matrix n n ℂ}
    (h : ∀ j, colRadius A j < ‖A j j‖) : A.det ≠ 0 := by
  rw [← Matrix.det_transpose]
  refine strictDominant_det_ne_zero_row (A := Aᵀ) ?_
  intro j
  simpa [rowRadius, colRadius, Matrix.transpose_apply] using h j

/-- A strictly row diagonally dominant complex matrix is invertible. -/
theorem strictDominant_isUnit_row {A : Matrix n n ℂ}
    (h : ∀ i, rowRadius A i < ‖A i i‖) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact isUnit_iff_ne_zero.mpr (strictDominant_det_ne_zero_row h)

/-- A strictly column diagonally dominant complex matrix is invertible. -/
theorem strictDominant_isUnit_col {A : Matrix n n ℂ}
    (h : ∀ j, colRadius A j < ‖A j j‖) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact isUnit_iff_ne_zero.mpr (strictDominant_det_ne_zero_col h)

/-! ## Positive definiteness from strict dominance -/

/-- Pointwise bound behind the diagonal dominance criterion: twice a mixed term is bounded below
by minus the absolute value times the sum of squares. -/
private theorem pair_bound (a xi xj : ℝ) :
    -(|a| * xi ^ 2 + |a| * xj ^ 2) ≤ 2 * (xi * a * xj) := by
  have h1 : -( |a| * |xi| * |xj|) ≤ xi * a * xj := by
    have habs : |xi * a * xj| = |a| * |xi| * |xj| := by rw [abs_mul, abs_mul]; ring
    calc -( |a| * |xi| * |xj|) = -|xi * a * xj| := by rw [habs]
      _ ≤ xi * a * xj := neg_abs_le _
  have h2 : 2 * |xi| * |xj| ≤ xi ^ 2 + xj ^ 2 := by
    nlinarith [sq_nonneg (|xi| - |xj|), sq_abs xi, sq_abs xj, abs_nonneg xi, abs_nonneg xj]
  have h3 : |a| * (2 * |xi| * |xj|) ≤ |a| * (xi ^ 2 + xj ^ 2) :=
    mul_le_mul_of_nonneg_left h2 (abs_nonneg a)
  nlinarith [h1, h3]

/-- Summation form of the pointwise bound over the off-diagonal pairs of row `i`. -/
private theorem offdiag_row_bound (A : Matrix n n ℝ) (x : n → ℝ) (i : n) :
    -((∑ j ∈ Finset.univ.erase i, (|A i j| * x i ^ 2 + |A i j| * x j ^ 2)) / 2) ≤
      ∑ j ∈ Finset.univ.erase i, x i * A i j * x j := by
  have hsum : ∑ j ∈ Finset.univ.erase i,
        -((|A i j| * x i ^ 2 + |A i j| * x j ^ 2) / 2) ≤
      ∑ j ∈ Finset.univ.erase i, x i * A i j * x j := by
    refine Finset.sum_le_sum fun j _ => ?_
    have h := pair_bound (A i j) (x i) (x j)
    linarith
  have hc : ∑ j ∈ Finset.univ.erase i,
        -((|A i j| * x i ^ 2 + |A i j| * x j ^ 2) / 2)
      = -((∑ j ∈ Finset.univ.erase i, (|A i j| * x i ^ 2 + |A i j| * x j ^ 2)) / 2) := by
    rw [Finset.sum_neg_distrib, ← Finset.sum_div]
  linarith [hsum, hc]

/-- The pairwise absolute values summed over the off-diagonal positions collapse to twice the
row-radius weighted squares when the matrix is symmetric. -/
private theorem offdiag_abs_sum {A : Matrix n n ℝ} (hsymm : ∀ i j, A i j = A j i) (x : n → ℝ) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, (|A i j| * x i ^ 2 + |A i j| * x j ^ 2)
      = 2 * ∑ i, (∑ j ∈ Finset.univ.erase i, |A i j|) * x i ^ 2 := by
  have h1 : ∀ i : n, ∑ j ∈ Finset.univ.erase i, (|A i j| * x i ^ 2 + |A i j| * x j ^ 2)
      = (∑ j, |A i j| * x i ^ 2) + (∑ j, |A i j| * x j ^ 2) - 2 * (|A i i| * x i ^ 2) := by
    intro i
    rw [Finset.sum_add_distrib, Finset.sum_erase_eq_sub (Finset.mem_univ i),
      Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    ring
  have h2 : ∑ i, ∑ j, |A i j| * x i ^ 2 = ∑ i, (∑ j, |A i j|) * x i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
  have h3 : ∑ i, ∑ j, |A i j| * x j ^ 2 = ∑ i, (∑ j, |A i j|) * x i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul]
    refine congrArg (· * x j ^ 2) ?_
    exact Finset.sum_congr rfl fun i _ => by rw [hsymm i j]
  have hR : ∑ i, (∑ j ∈ Finset.univ.erase i, |A i j|) * x i ^ 2
      = ∑ i, (∑ j, |A i j|) * x i ^ 2 - ∑ i, |A i i| * x i ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    ring
  calc ∑ i, ∑ j ∈ Finset.univ.erase i, (|A i j| * x i ^ 2 + |A i j| * x j ^ 2)
      = ∑ i, ((∑ j, |A i j| * x i ^ 2) + (∑ j, |A i j| * x j ^ 2)
          - 2 * (|A i i| * x i ^ 2)) := Finset.sum_congr rfl fun i _ => h1 i
    _ = ∑ i, (∑ j, |A i j| * x i ^ 2) + ∑ i, (∑ j, |A i j| * x j ^ 2)
          - ∑ i, 2 * (|A i i| * x i ^ 2) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ = (∑ i, (∑ j, |A i j|) * x i ^ 2) + (∑ i, (∑ j, |A i j|) * x i ^ 2)
          - 2 * ∑ i, |A i i| * x i ^ 2 := by
        rw [h2, h3, ← Finset.mul_sum]
    _ = 2 * ∑ i, (∑ j ∈ Finset.univ.erase i, |A i j|) * x i ^ 2 := by
        rw [hR]
        ring

/-- **Lower bound for the quadratic form of a symmetric matrix.** The off-diagonal contribution
is bounded below by the negative of the absolute row sums, so the quadratic form dominates the
diagonal minus the row radius times the square of each coordinate. -/
theorem real_symm_quadForm_lower_bound {A : Matrix n n ℝ} (hsymm : ∀ i j, A i j = A j i)
    (x : n → ℝ) :
    ∑ i, (A i i - ∑ j ∈ Finset.univ.erase i, |A i j|) * x i ^ 2 ≤ quadForm A x := by
  have hQ : quadForm A x =
      ∑ i, (A i i * x i ^ 2 + ∑ j ∈ Finset.univ.erase i, x i * A i j * x j) := by
    rw [quadForm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := Finset.add_sum_erase _ (fun j => x i * A i j * x j) (Finset.mem_univ i)
    rw [← h]
    ring
  have hstep : ∑ i, (A i i * x i ^ 2
        - (∑ j ∈ Finset.univ.erase i, (|A i j| * x i ^ 2 + |A i j| * x j ^ 2)) / 2) ≤
      ∑ i, (A i i * x i ^ 2 + ∑ j ∈ Finset.univ.erase i, x i * A i j * x j) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have := offdiag_row_bound A x i
    linarith
  have hD := offdiag_abs_sum hsymm x
  have hfinal : ∑ i, (A i i * x i ^ 2
      - (∑ j ∈ Finset.univ.erase i, (|A i j| * x i ^ 2 + |A i j| * x j ^ 2)) / 2) =
      ∑ i, (A i i - ∑ j ∈ Finset.univ.erase i, |A i j|) * x i ^ 2 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, hD]
    rw [show (2 * ∑ i, (∑ j ∈ Finset.univ.erase i, |A i j|) * x i ^ 2) / 2
        = ∑ i, (∑ j ∈ Finset.univ.erase i, |A i j|) * x i ^ 2 from by ring]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hQ, ← hfinal]
  exact hstep

/-- **Positive definiteness of a symmetric strictly diagonally dominant real matrix.** If every
diagonal entry exceeds the absolute sum of its row, the quadratic form is strictly positive on
every nonzero vector. -/
theorem real_symm_posDef_of_strict_dominant {A : Matrix n n ℝ}
    (hsymm : ∀ i j, A i j = A j i)
    (hdom : ∀ i, ∑ j ∈ Finset.univ.erase i, |A i j| < A i i) : A.PosDef := by
  refine ⟨?_, ?_⟩
  · exact Matrix.IsHermitian.ext fun i j => by rw [star_trivial, hsymm j i]
  · intro x hx
    set xf : n → ℝ := (x : n → ℝ) with hxf
    have hzero : ∀ i, i ∉ x.support → xf i = 0 := fun i hi => Finsupp.notMem_support_iff.mp hi
    have hcoef : ∀ i, 0 < A i i - ∑ j ∈ Finset.univ.erase i, |A i j| := fun i => by
      have := hdom i
      linarith
    obtain ⟨i0, hi0⟩ := Finsupp.support_nonempty_iff.mpr hx
    have hx0 : xf i0 ≠ 0 := by
      rw [hxf]
      exact Finsupp.mem_support_iff.mp hi0
    have hterm : 0 < (A i0 i0 - ∑ j ∈ Finset.univ.erase i0, |A i0 j|) * xf i0 ^ 2 :=
      mul_pos (hcoef i0) (sq_pos_of_ne_zero hx0)
    have hnonneg : ∀ i ∈ x.support,
        0 ≤ (A i i - ∑ j ∈ Finset.univ.erase i, |A i j|) * xf i ^ 2 :=
      fun i _ => mul_nonneg (le_of_lt (hcoef i)) (sq_nonneg _)
    have hlow : 0 < ∑ i ∈ x.support, (A i i - ∑ j ∈ Finset.univ.erase i, |A i j|) * xf i ^ 2 :=
      lt_of_lt_of_le hterm (Finset.single_le_sum hnonneg hi0)
    have htoF : x.sum (fun i xi => x.sum fun j xj => star xi * A i j * xj) =
        ∑ i ∈ x.support, ∑ j ∈ x.support, xf i * A i j * xf j := by
      rw [Finsupp.sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finsupp.sum]
      exact Finset.sum_congr rfl fun j _ => by rw [star_trivial]
    have hQ : quadForm A xf = ∑ i ∈ x.support, ∑ j ∈ x.support, xf i * A i j * xf j := by
      rw [quadForm]
      rw [(Finset.sum_subset (s₁ := x.support) (s₂ := Finset.univ) (Finset.subset_univ _)
        fun i _ hi => by rw [hzero i hi]; simp).symm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(Finset.sum_subset (s₁ := x.support) (s₂ := Finset.univ) (Finset.subset_univ _)
        fun j _ hj => by rw [hzero j hj]; simp).symm]
    have hcollapse : ∑ i, (A i i - ∑ j ∈ Finset.univ.erase i, |A i j|) * xf i ^ 2 =
        ∑ i ∈ x.support, (A i i - ∑ j ∈ Finset.univ.erase i, |A i j|) * xf i ^ 2 :=
      (Finset.sum_subset (s₁ := x.support) (s₂ := Finset.univ) (Finset.subset_univ _)
        fun i _ hi => by rw [hzero i hi]; simp).symm
    have hbound := real_symm_quadForm_lower_bound hsymm xf
    rw [htoF, ← hQ]
    linarith [hbound, hcollapse ▸ hlow]

/-- A nonpositive rightmost real coordinate in every row disc confines all roots
to the closed left half-plane. -/
theorem root_re_nonpos {A : Matrix n n ℂ} (h : ∀ i, (A i i).re ≤ -rowRadius A i)
    {μ : ℂ} (hμ : A.charpoly.IsRoot μ) : μ.re ≤ 0 := by
  obtain ⟨i, hi⟩ := root_mem_row_disc hμ
  rw [Metric.mem_closedBall, dist_eq_norm] at hi
  have hr := (le_abs_self (μ - A i i).re).trans (Complex.abs_re_le_norm _)
  rw [Complex.sub_re] at hr
  linarith [h i]

/-! ## Compartmental kinetics -/

/-- In a compartmental matrix with nonnegative off-diagonal entries and nonpositive column sums,
every diagonal entry is nonpositive: the column sum is the diagonal entry plus a nonnegative
transfer sum. -/
private theorem compartment_diag_nonpos {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hoff : ∀ i j : Fin m, i ≠ j → 0 ≤ A i j)
    (hcol : ∀ j : Fin m, ∑ i, A i j ≤ 0) (j : Fin m) : A j j ≤ 0 := by
  have hsplit : ∑ i, A i j = A j j + ∑ i ∈ Finset.univ.erase j, A i j := by
    rw [Finset.add_sum_erase _ (fun i => A i j) (Finset.mem_univ j)]
  have hnonneg : 0 ≤ ∑ i ∈ Finset.univ.erase j, A i j :=
    Finset.sum_nonneg fun i hi => hoff i j (Finset.ne_of_mem_erase hi)
  linarith [hcol j]

/-- **Left half-plane spectrum of a compartmental matrix.** If the off-diagonal entries are
nonnegative and every column sum is nonpositive, then every eigenvalue of the rate matrix, seen
as a complex matrix, has nonpositive real part. -/
theorem compartment_eigenvalue_re_nonpos {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hoff : ∀ i j : Fin m, i ≠ j → 0 ≤ A i j)
    (hcol : ∀ j : Fin m, ∑ i, A i j ≤ 0)
    {v : Fin m → ℂ} {μ : ℂ} (hv : (A.map Complex.ofReal).mulVec v = μ • v) (hne : v ≠ 0) :
    μ.re ≤ 0 := by
  obtain ⟨j, hj⟩ := eigenvalue_mem_col_disc hv hne
  have hjj : (A.map Complex.ofReal) j j = (A j j : ℂ) := rfl
  have hrad : colRadius (A.map Complex.ofReal) j = ∑ i ∈ Finset.univ.erase j, A i j := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hoff i j (Finset.ne_of_mem_erase hi))]
  rw [hjj, hrad] at hj
  have h1 : μ.re - A j j ≤ ‖μ - (A j j : ℂ)‖ := by
    calc μ.re - A j j = (μ - (A j j : ℂ)).re := by simp
      _ ≤ |(μ - (A j j : ℂ)).re| := le_abs_self _
      _ ≤ ‖μ - (A j j : ℂ)‖ := Complex.abs_re_le_norm _
  have h2 : ∑ i ∈ Finset.univ.erase j, A i j ≤ -A j j := by
    have hsplit : ∑ i, A i j = A j j + ∑ i ∈ Finset.univ.erase j, A i j := by
      rw [Finset.add_sum_erase _ (fun i => A i j) (Finset.mem_univ j)]
    linarith [hcol j]
  linarith

/-! ## Model assumptions -/

/-- Data of a compartmental kinetic network: a real rate matrix with nonnegative off-diagonal
transfer rates and nonpositive column sums, expressing that no compartment produces net mass. -/
structure ModelAssumptions where
  /-- The dimension of the state space. -/
  n : ℕ
  /-- The real rate matrix of the linearized kinetics. -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- Off-diagonal entries are nonnegative transfer rates. -/
  offdiag_nonneg : ∀ i j : Fin n, i ≠ j → 0 ≤ A i j
  /-- Column sums are nonpositive, so no compartment produces net mass. -/
  col_sum_nonpos : ∀ j : Fin n, ∑ i : Fin n, A i j ≤ 0

/-- The localization data pins the diagonal entries below zero and confines the spectrum of the
rate matrix to the closed left half-plane. -/
theorem modelAssumptions_bridge (M : ModelAssumptions) :
    (∀ j, M.A j j ≤ 0) ∧
      ∀ μ : ℂ, (∃ v : Fin M.n → ℂ, v ≠ 0 ∧ (M.A.map Complex.ofReal).mulVec v = μ • v) →
        μ.re ≤ 0 := by
  refine ⟨fun j => compartment_diag_nonpos M.offdiag_nonneg M.col_sum_nonpos j, ?_⟩
  rintro μ ⟨v, hne, hv⟩
  exact compartment_eigenvalue_re_nonpos M.offdiag_nonneg M.col_sum_nonpos hv hne

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨2, 0, fun _ _ _ => le_rfl, fun _ => by simp⟩⟩

end ChemPaperLib.Foundations.Gershgorin
