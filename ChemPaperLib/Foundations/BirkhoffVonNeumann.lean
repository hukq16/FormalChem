/-
Parts of the support and extreme-point arguments are adapted from
Mathlib.Analysis.Convex.Birkhoff, copyright (c) 2024 Bhavik Mehta,
licensed under the Apache License, Version 2.0.
-/
import Mathlib.Analysis.Convex.DoublyStochasticMatrix
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Combinatorics.Hall.Basic

/-! # The Birkhoff-von Neumann theorem

Hall's theorem supplies a matching in the support. Subtracting its smallest
entry leaves equal row and column sums and strictly fewer nonzero entries.
Reference: G. Birkhoff, Tres observaciones sobre el algebra lineal (1946).
-/

namespace ChemPaperLib.Foundations.BirkhoffVonNeumann

open Finset Matrix
open scoped BigOperators

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Nonnegative entries and a prescribed common row and column sum. -/
def HasMargins (M : Matrix n n ℝ) (s : ℝ) : Prop :=
  (∀ i j, 0 ≤ M i j) ∧ (∀ i, ∑ j, M i j = s) ∧ ∀ j, ∑ i, M i j = s

/-- The assumptions on an input matrix use only its entries and margins. -/
structure ModelAssumptions (n : Type*) [Fintype n] where
  matrix : Matrix n n ℝ
  nonnegative : ∀ i j, 0 ≤ matrix i j
  rowSum : ∀ i, ∑ j, matrix i j = 1
  columnSum : ∀ j, ∑ i, matrix i j = 1

/-- The columns available to a row of a nonnegative matrix. -/
noncomputable def neighbors (M : Matrix n n ℝ) (i : n) : Finset n :=
  univ.filter fun j => M i j ≠ 0

/-- The number of nonzero entries controls the matching subtraction. -/
noncomputable def supportSize (M : Matrix n n ℝ) : ℕ :=
  (univ.filter fun p : n × n => M p.1 p.2 ≠ 0).card

set_option backward.isDefEq.respectTransparency.types false in
/-- Summing the row masses over a subset and bounding by the masses of its
neighboring columns gives Hall's cardinality inequality. -/
theorem hallCondition {M : Matrix n n ℝ} {s : ℝ} (hs : 0 < s)
    (hM : HasMargins M s) (A : Finset n) : A.card ≤ (A.biUnion (neighbors M)).card := by
  have row (i : n) : ∑ j ∈ neighbors M i, M i j = s := by
    simp [neighbors, sum_subset (filter_subset _ _), hM.2.1]
  have lower : ∑ i ∈ A, ∑ j ∈ neighbors M i, M i j = A.card * s := by simp [row]
  have upper : ∑ i, ∑ j ∈ A.biUnion (neighbors M), M i j =
      (A.biUnion (neighbors M)).card * s := by
    simp [sum_comm (t := A.biUnion (neighbors M)), hM.2.2]
  suffices h : (A.card : ℝ) * s ≤ (A.biUnion (neighbors M)).card * s by
    exact_mod_cast le_of_mul_le_mul_right h hs
  rw [← lower, ← upper]
  calc
    _ ≤ ∑ i ∈ A, ∑ j ∈ A.biUnion (neighbors M), M i j := by
      exact sum_le_sum fun i hi => sum_le_sum_of_subset_of_nonneg
        (subset_biUnion_of_mem _ hi) (fun j _ _ => hM.1 i j)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ A)
      (fun i _ _ => sum_nonneg fun j _ => hM.1 i j)

/-- A finite matching saturating every row is a permutation. -/
theorem existsPositivePermutation {M : Matrix n n ℝ} {s : ℝ} (hs : 0 < s)
    (hM : HasMargins M s) : ∃ σ : Equiv.Perm n, ∀ i, 0 < M i (σ i) := by
  obtain ⟨g, hg, hmem⟩ := (all_card_le_biUnion_card_iff_exists_injective (neighbors M)).1
    (hallCondition hs hM)
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg), fun i => ?_⟩
  exact lt_of_le_of_ne (hM.1 _ _) (Ne.symm (mem_filter.mp (hmem i)).2)

/-- Subtract the smallest matched entry. All margins decrease by that
amount and at least one formerly positive entry disappears. -/
theorem existsMatchingSubtraction [Nonempty n] {M : Matrix n n ℝ} {s : ℝ}
    (hs : 0 < s) (hM : HasMargins M s) :
    ∃ (σ : Equiv.Perm n) (t : ℝ), 0 < t ∧ t ≤ s ∧
      HasMargins (M - t • σ.permMatrix ℝ) (s - t) ∧
      supportSize (M - t • σ.permMatrix ℝ) < supportSize M := by
  obtain ⟨σ, hσ⟩ := existsPositivePermutation hs hM
  obtain ⟨k, _, hk⟩ := exists_min_image univ (fun i => M i (σ i)) univ_nonempty
  let t := M k (σ k)
  have ht : t ≤ s := (single_le_sum (fun j _ => hM.1 k j) (mem_univ (σ k))).trans_eq (hM.2.1 k)
  refine ⟨σ, t, hσ k, ht, ?_, ?_⟩
  · simp only [HasMargins, Matrix.sub_apply, Matrix.smul_apply, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, smul_eq_mul, mul_ite, mul_one,
      mul_zero, sub_nonneg, sum_sub_distrib]
    refine ⟨fun i j => ?_, by simp [hM.2.1], by simp [← σ.eq_symm_apply, hM.2.2]⟩
    split
    next h => exact (hk i (mem_univ i)).trans_eq (by rw [h])
    next => exact hM.1 _ _
  · apply card_lt_card
    apply ssubset_iff_of_subset (monotone_filter_right _ _) |>.2
    · simp only [mem_filter_univ, not_not, Prod.exists]
      exact ⟨k, σ k, (hσ k).ne', by simp [t, Equiv.toPEquiv_apply]⟩
    · rintro ⟨i, j⟩ _ hres hzero
      have hij : σ i ≠ j := fun e => (hσ i).ne' (e ▸ hzero)
      exact hres (by simp [hzero, hij, Equiv.toPEquiv_apply])

/-- Decompose a matrix with equal margins, recording the total coefficient
mass even when the index type is empty. -/
theorem scaledPermutationDecomposition (M : Matrix n n ℝ) (s : ℝ)
    (hs : 0 ≤ s) (hM : HasMargins M s) :
    ∃ w : Equiv.Perm n → ℝ, (∀ σ, 0 ≤ w σ) ∧ ∑ σ, w σ = s ∧
      ∑ σ, w σ • σ.permMatrix ℝ = M := by
  classical
  rcases isEmpty_or_nonempty n with hempty | hn
  · exact ⟨fun _ => s, fun _ => hs, by simp, Subsingleton.elim _ _⟩
  rcases hs.eq_or_lt with rfl | hpos
  · have hzero : M = 0 := by
      ext i j
      exact (sum_eq_zero_iff_of_nonneg (fun k _ => hM.1 i k)).mp (hM.2.1 i) j (mem_univ j)
    exact ⟨0, by simp, by simp, by simp [hzero]⟩
  obtain ⟨σ, t, ht, hts, hres, hsize⟩ := existsMatchingSubtraction hpos hM
  obtain ⟨w, hw, hsum, hrepr⟩ := scaledPermutationDecomposition
    (M - t • σ.permMatrix ℝ) (s - t) (sub_nonneg.mpr hts) hres
  refine ⟨fun τ => w τ + if τ = σ then t else 0, fun τ => add_nonneg (hw τ) ?_, ?_, ?_⟩
  · split <;> positivity
  · simp [sum_add_distrib, hsum]
  · simp [add_smul, sum_add_distrib, ite_smul, hrepr]
termination_by supportSize M

/-- A doubly stochastic matrix is a convex combination indexed by permutations. -/
theorem convexCombination {M : Matrix n n ℝ} (hM : M ∈ doublyStochastic ℝ n) :
    ∃ w : Equiv.Perm n → ℝ, (∀ σ, 0 ≤ w σ) ∧ ∑ σ, w σ = 1 ∧
      ∑ σ, w σ • σ.permMatrix ℝ = M :=
  scaledPermutationDecomposition M 1 zero_le_one (mem_doublyStochastic_iff_sum.mp hM)

/-- Input data with unit row and column sums give explicit convex weights. -/
theorem modelAssumptions_bridge (data : ModelAssumptions n) :
    ∃ w : Equiv.Perm n → ℝ, (∀ σ, 0 ≤ w σ) ∧ ∑ σ, w σ = 1 ∧
      ∑ σ, w σ • σ.permMatrix ℝ = data.matrix :=
  scaledPermutationDecomposition _ 1 zero_le_one ⟨data.nonnegative, data.rowSum, data.columnSum⟩

/-- The polytope is the convex hull of the finite permutation family. -/
theorem polytope_eq_convexHull :
    (doublyStochastic ℝ n : Set (Matrix n n ℝ)) =
      convexHull ℝ (Set.range fun σ : Equiv.Perm n => σ.permMatrix ℝ) := by
  apply Set.Subset.antisymm
  · intro M hM
    obtain ⟨w, hw, hs, hrepr⟩ := convexCombination hM
    exact mem_convexHull_of_exists_fintype w (·.permMatrix ℝ) hw hs (by simp) hrepr
  · apply convexHull_min _ convex_doublyStochastic
    rintro _ ⟨σ, rfl⟩
    exact permMatrix_mem_doublyStochastic

/-- Entrywise bounds follow from nonnegativity and the unit row sums. -/
theorem entry_mem_unitInterval {M : Matrix n n ℝ} (hM : M ∈ doublyStochastic ℝ n)
    (i j : n) : M i j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨nonneg_of_mem_doublyStochastic hM, le_one_of_mem_doublyStochastic hM⟩

/-- A zero or one entry cannot lie strictly between distinct feasible entries. -/
theorem permutation_extreme (σ : Equiv.Perm n) :
    σ.permMatrix ℝ ∈ Set.extremePoints ℝ (doublyStochastic ℝ n) := by
  refine ⟨permMatrix_mem_doublyStochastic, fun X hX Y hY hseg => ?_⟩
  suffices h : X = Y by subst X; simpa [eq_comm] using hseg
  ext i j
  have he : σ.permMatrix ℝ i j ∈ openSegment ℝ (X i j) (Y i j) :=
    image_openSegment _ (entryLinearMap ℝ ℝ i j).toAffineMap X Y ▸ ⟨_, hseg, rfl⟩
  by_contra hne
  have hXij := entry_mem_unitInterval hX i j
  have hYij := entry_mem_unitInterval hY i j
  have hin : openSegment ℝ (X i j) (Y i j) ⊆ Set.Ioo 0 1 := by
    rw [openSegment_eq_Ioo' hne]
    exact Set.Ioo_subset_Ioo (le_min hXij.1 hYij.1) (max_le hXij.2 hYij.2)
  have h := hin he
  by_cases hij : σ i = j <;> simp [Equiv.toPEquiv_apply, hij] at h

/-- The extreme points are precisely the permutation matrices. -/
theorem extremePoints_eq_permutations :
    Set.extremePoints ℝ (doublyStochastic ℝ n) =
      Set.range (fun σ : Equiv.Perm n => σ.permMatrix ℝ) := by
  apply Set.Subset.antisymm
  · rw [polytope_eq_convexHull]
    exact extremePoints_convexHull_subset
  · rintro _ ⟨σ, rfl⟩
    exact permutation_extreme σ

/-- Conversely, any normalized nonnegative permutation sum is feasible. -/
theorem weightedPermutations_mem (w : Equiv.Perm n → ℝ) (hw : ∀ σ, 0 ≤ w σ)
    (hs : ∑ σ, w σ = 1) : ∑ σ, w σ • σ.permMatrix ℝ ∈ doublyStochastic ℝ n := by
  rw [← SetLike.mem_coe, polytope_eq_convexHull]
  exact mem_convexHull_of_exists_fintype w (·.permMatrix ℝ) hw hs (by simp) rfl

/-- A feasible objective value is an average of permutation values. -/
theorem linearValue_eq_average (L : Matrix n n ℝ →ₗ[ℝ] ℝ)
    {M : Matrix n n ℝ} (hM : M ∈ doublyStochastic ℝ n) :
    ∃ w : Equiv.Perm n → ℝ, (∀ σ, 0 ≤ w σ) ∧ ∑ σ, w σ = 1 ∧
      L M = ∑ σ, w σ * L (σ.permMatrix ℝ) := by
  obtain ⟨w, hw, hs, hrepr⟩ := convexCombination hM
  exact ⟨w, hw, hs, by rw [← hrepr]; simp⟩

/-- An upper bound on all permutation values bounds the entire polytope. -/
theorem linearUpperBound_iff (L : Matrix n n ℝ →ₗ[ℝ] ℝ) (b : ℝ) :
    (∀ M ∈ doublyStochastic ℝ n, L M ≤ b) ↔ ∀ σ : Equiv.Perm n, L (σ.permMatrix ℝ) ≤ b := by
  refine ⟨fun h σ => h _ permMatrix_mem_doublyStochastic, ?_⟩
  intro h M hM
  obtain ⟨w, hw, hs, hL⟩ := linearValue_eq_average L hM
  rw [hL]
  calc
    _ ≤ ∑ σ, w σ * b := sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (h σ) (hw σ)
    _ = b := by rw [← sum_mul, hs, one_mul]

/-- Some permutation maximizes the linear functional over all feasible matrices. -/
theorem linearMaximum (L : Matrix n n ℝ →ₗ[ℝ] ℝ) :
    ∃ σ : Equiv.Perm n, ∀ M ∈ doublyStochastic ℝ n, L M ≤ L (σ.permMatrix ℝ) := by
  obtain ⟨σ, _, hσ⟩ := exists_max_image univ (fun τ : Equiv.Perm n => L (τ.permMatrix ℝ))
    univ_nonempty
  exact ⟨σ, (linearUpperBound_iff L _).2 fun τ => hσ τ (mem_univ τ)⟩

/-- Some permutation minimizes the linear functional over all feasible matrices. -/
theorem linearMinimum (L : Matrix n n ℝ →ₗ[ℝ] ℝ) :
    ∃ σ : Equiv.Perm n, ∀ M ∈ doublyStochastic ℝ n, L (σ.permMatrix ℝ) ≤ L M := by
  obtain ⟨σ, hσ⟩ := linearMaximum (-L)
  exact ⟨σ, fun M hM => neg_le_neg_iff.mp (hσ M hM)⟩

/-- Equality in an objective bound forces each positive-weight permutation
in a convex representation to attain the bound. -/
theorem average_eq_bound_iff (L : Matrix n n ℝ →ₗ[ℝ] ℝ) {b : ℝ}
    (hb : ∀ σ : Equiv.Perm n, L (σ.permMatrix ℝ) ≤ b)
    (w : Equiv.Perm n → ℝ) (hw : ∀ σ, 0 ≤ w σ) (hs : ∑ σ, w σ = 1) :
    L (∑ σ, w σ • σ.permMatrix ℝ) = b ↔
      ∀ σ, 0 < w σ → L (σ.permMatrix ℝ) = b := by
  have gap : ∑ σ, w σ * (b - L (σ.permMatrix ℝ)) = b - L (∑ σ, w σ • σ.permMatrix ℝ) := by
    simp [mul_sub, sum_sub_distrib, ← sum_mul, hs]
  constructor
  · intro heq σ hpos
    have hz := (sum_eq_zero_iff_of_nonneg
      (fun τ _ => mul_nonneg (hw τ) (sub_nonneg.mpr (hb τ)))).mp
      (gap.trans (by rw [heq, sub_self])) σ (mem_univ σ)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hpos.ne')).symm
  · intro h
    apply Eq.symm
    apply sub_eq_zero.mp
    rw [← gap]
    apply sum_eq_zero
    intro σ _
    rcases (hw σ).eq_or_lt with hz | hpos
    · simp [← hz]
    · simp [h σ hpos]

end ChemPaperLib.Foundations.BirkhoffVonNeumann

namespace ChemPaperLib.Foundations.BirkhoffVonNeumann

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions Unit) :=
  ⟨⟨fun _ _ => 1, fun _ _ => zero_le_one, fun _ => by simp, fun _ => by simp⟩⟩

end ChemPaperLib.Foundations.BirkhoffVonNeumann
