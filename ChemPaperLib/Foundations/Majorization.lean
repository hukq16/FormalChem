import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.Convex.Function
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic

/-!
# Finite majorization and Robin Hood transfers

Majorization compares descending prefix sums at fixed total mass. A transfer
mixes a pair with its transposition. The closed weight interval includes the
transposition itself, so coordinate labels can be permuted by transfers.

To construct a chain, sort both vectors, find the first deficient coordinate
and move mass from an earlier surplus. Each step fixes at least one coordinate.
For the converse, sums of positive parts bound every sorted prefix, with
equality at the appropriate threshold.
-/

namespace ChemPaperLib.Foundations.Majorization

noncomputable section

open Finset

variable {n : ℕ}

private def first (n k : ℕ) : Finset (Fin n) := univ.filter (fun i => i.val < k)

/-- Sum of the first k coordinates in the given order. -/
def prefixSum (x : Fin n → ℝ) (k : ℕ) : ℝ := ∑ i ∈ first n k, x i

/-- The decreasing rearrangement of a finite real vector. -/
def descending (x : Fin n → ℝ) : Fin n → ℝ := x ∘ Tuple.sortDesc x

/-- Equal total sums and domination of all decreasing prefix sums. -/
def Majorizes (x y : Fin n → ℝ) : Prop :=
  (∑ i, x i) = ∑ i, y i ∧ ∀ k, prefixSum (descending y) k ≤ prefixSum (descending x) k

/-- Pairwise mixing at weight t, with all other coordinates fixed. -/
def mix (x : Fin n → ℝ) (i j : Fin n) (t : ℝ) : Fin n → ℝ :=
  (1 - t) • x + t • (x ∘ Equiv.swap i j)

/-- One Robin Hood transfer (also called a T-transform). -/
def Transfer (x y : Fin n → ℝ) : Prop :=
  ∃ i j t, 0 ≤ t ∧ t ≤ 1 ∧ y = mix x i j t

/-- A finite, possibly empty, chain of pairwise transfers. -/
abbrev Reachable (x y : Fin n → ℝ) := Relation.ReflTransGen Transfer x y

/-- Invariance under all permutations of the coordinates. -/
def Symmetric (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x (p : Equiv.Perm (Fin n)), f (x ∘ p) = f x

/-- Every vector majorizes itself. -/
theorem majorizes_refl (x : Fin n → ℝ) : Majorizes x x :=
  ⟨rfl, fun _ => le_rfl⟩

/-- Prefix domination is transitive. -/
theorem majorizes_trans {x y z : Fin n → ℝ} (h : Majorizes x y) (g : Majorizes y z) :
    Majorizes x z := ⟨h.1.trans g.1, fun k => (g.2 k).trans (h.2 k)⟩

/-- Relabeling coordinates preserves the majorization class. -/
theorem majorizes_perm (x : Fin n → ℝ) (p : Equiv.Perm (Fin n)) : Majorizes x (x ∘ p) := by
  refine ⟨(Equiv.sum_comp p x).symm, fun k => ?_⟩
  simp only [descending, Tuple.comp_perm_comp_sortDesc_eq_comp_sortDesc, le_refl]

/-- The donor and recipient exchange equal amounts. -/
theorem transfer_preserves_sum {x y : Fin n → ℝ} (h : Transfer x y) :
    (∑ i, x i) = ∑ i, y i := by
  obtain ⟨i, j, t, _, _, rfl⟩ := h
  simp only [mix, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
    sum_add_distrib, ← mul_sum, Equiv.sum_comp (Equiv.swap i j) x]
  ring

private theorem swap_step (x : Fin n → ℝ) (i j : Fin n) :
    Transfer x (x ∘ Equiv.swap i j) :=
  ⟨i, j, 1, by norm_num, le_rfl, by simp [mix]⟩

/-- Every permutation is realized by a chain of full pair exchanges. -/
theorem reachable_perm (x : Fin n → ℝ) (p : Equiv.Perm (Fin n)) : Reachable x (x ∘ p) := by
  induction p using Equiv.Perm.swap_induction_on' with
  | one => exact .refl
  | mul_swap p i j _ ih => exact ih.tail (swap_step (x ∘ p) i j)

private theorem sum_desc (x : Fin n → ℝ) : (∑ i, descending x i) = ∑ i, x i :=
  Equiv.sum_comp (Tuple.sortDesc x) x

private theorem sum_delta (s : Finset (Fin n)) (x : Fin n → ℝ) (i j : Fin n) (d : ℝ) :
    (∑ a ∈ s, (x a - (if a = i then d else 0) + (if a = j then d else 0))) =
      (∑ a ∈ s, x a) - (if i ∈ s then d else 0) + (if j ∈ s then d else 0) := by
  simp [sum_add_distrib, sum_sub_distrib]

private theorem fill_step {x y : Fin n → ℝ} (hy : Antitone y) {i j : Fin n}
    (hij : i < j) (hi : y i < x i) (hj : x j < y j) :
    let d := min (x i - y i) (y j - x j)
    Transfer x (fun a => x a - (if a = i then d else 0) + (if a = j then d else 0)) := by
  dsimp only
  let d := min (x i - y i) (y j - x j)
  have hmid := hy hij.le
  have hgap : 0 < x i - x j := by linarith
  have hdi : d ≤ x i - y i := min_le_left _ _
  have hd : 0 ≤ d := le_min (by linarith) (by linarith)
  refine ⟨i, j, d / (x i - x j), div_nonneg hd hgap.le, (div_le_one hgap).2 (by linarith), ?_⟩
  funext a
  change x a - (if a = i then d else 0) + (if a = j then d else 0) =
    (1 - d / (x i - x j)) * x a + (d / (x i - x j)) * x (Equiv.swap i j a)
  by_cases hai : a = i
  · subst a
    simp [hij.ne]
    field_simp
    ring
  by_cases haj : a = j
  · subst a
    simp [hij.ne']
    field_simp
    ring
  simp [hai, haj, Equiv.swap_apply_of_ne_of_ne hai haj]
  ring

private def mismatch (x y : Fin n → ℝ) : Finset (Fin n) := univ.filter (fun a => x a ≠ y a)

private theorem aligned_chain (x y : Fin n → ℝ) (hy : Antitone y)
    (hs : (∑ a, x a) = ∑ a, y a) (hp : ∀ k, prefixSum y k ≤ prefixSum x k) :
    Reachable x y := by
  classical
  by_cases hn : (univ.filter (fun a => x a < y a)).Nonempty
  · let j := (univ.filter (fun a => x a < y a)).min' hn
    have hj : x j < y j := (mem_filter.mp (min'_mem _ hn)).2
    have he (a : Fin n) (ha : a < j) : y a ≤ x a := by
      by_contra! h
      exact (not_le_of_gt ha) (min'_le (univ.filter (fun b => x b < y b)) a
        (mem_filter.mpr ⟨mem_univ _, h⟩))
    have hex : ∃ i, i < j ∧ y i < x i := by
      by_contra! h
      have hlt : prefixSum x (j.val + 1) < prefixSum y (j.val + 1) := by
        apply sum_lt_sum
        · intro a ha
          have hav : a.val < j.val + 1 := (mem_filter.mp ha).2
          rcases lt_or_eq_of_le (show a ≤ j by omega) with h' | rfl
          · exact h a h'
          · exact hj.le
        · exact ⟨j, by simp [first], hj⟩
      exact (hp _).not_gt hlt
    obtain ⟨i, hij, hi⟩ := hex
    let d := min (x i - y i) (y j - x j)
    let z (a : Fin n) := x a - (if a = i then d else 0) + (if a = j then d else 0)
    have hdi : d ≤ x i - y i := min_le_left _ _
    have hzs : (∑ a, z a) = ∑ a, y a := by simpa [z, sum_delta] using hs
    have hzp (k : ℕ) : prefixSum y k ≤ prefixSum z k := by
      unfold prefixSum
      simp only [z, sum_delta, first, mem_filter, mem_univ, true_and]
      by_cases hi' : i.val < k <;> by_cases hj' : j.val < k
      · simpa [hi', hj', first, prefixSum] using hp k
      · simp only [hi', hj', ite_true, ite_false, add_zero]
        have hdom : (∑ a ∈ first n k, (if a = i then d else 0)) ≤
            ∑ a ∈ first n k, (x a - y a) := by
          apply sum_le_sum
          intro a ha
          by_cases h : a = i
          · simpa [h] using hdi
          · have hav : a.val < k := (mem_filter.mp ha).2
            have hal : a < j := by change a.val < j.val; omega
            simpa [h] using sub_nonneg.mpr (he a hal)
        simp [first, hi', sum_sub_distrib] at hdom
        linarith
      · exact False.elim (hi' (lt_trans hij hj'))
      · simpa [hi', hj', prefixSum, first] using hp k
    have hsmall : (mismatch z y).card < (mismatch x y).card := by
      apply card_lt_card
      apply Finset.ssubset_iff_subset_ne.mpr
      constructor
      · intro a ha
        simp only [mismatch, mem_filter, mem_univ, true_and] at ha ⊢
        by_cases h : a = i
        · simpa [h] using hi.ne'
        by_cases h' : a = j
        · simpa [h'] using hj.ne
        simpa [z, h, h'] using ha
      · intro eq
        rcases le_total (x i - y i) (y j - x j) with h | h
        · have hi' : i ∈ mismatch x y := by simpa [mismatch] using hi.ne'
          rw [← eq] at hi'
          simp [mismatch, z, hij.ne, d, min_eq_left h] at hi'
        · have hj' : j ∈ mismatch x y := by simpa [mismatch] using hj.ne
          rw [← eq] at hj'
          simp [mismatch, z, hij.ne', d, min_eq_right h] at hj'
    exact Relation.ReflTransGen.head (fill_step hy hij hi hj) (aligned_chain z y hy hzs hzp)
  · have hall (a : Fin n) : y a ≤ x a := by
      by_contra! h
      exact hn ⟨a, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    have eq : x = y := by
      funext a
      apply le_antisymm _ (hall a)
      by_contra! h
      exact (ne_of_lt (sum_lt_sum (fun i _ => hall i) ⟨a, mem_univ _, h⟩)) hs.symm
    subst y
    exact .refl
termination_by (mismatch x y).card

/-- Construct a finite transfer chain from the sorted partial-sum inequalities. -/
theorem reachable_of_majorizes {x y : Fin n → ℝ} (h : Majorizes x y) : Reachable x y := by
  have hs := (sum_desc x).trans (h.1.trans (sum_desc y).symm)
  have hmid := aligned_chain (descending x) (descending y) (Tuple.antitone_sortDesc y) hs h.2
  have hback := reachable_perm (descending y) (Tuple.sortDesc y).symm
  have he : descending y ∘ (Tuple.sortDesc y).symm = y := by
    funext a
    simp [descending]
  rw [he] at hback
  exact ((reachable_perm x (Tuple.sortDesc x)).trans hmid).trans hback

/-- Pairwise mixing decreases every convex symmetric functional. -/
theorem transfer_convex_le {f : (Fin n → ℝ) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hs : Symmetric f) {x y : Fin n → ℝ} (h : Transfer x y) : f y ≤ f x := by
  obtain ⟨i, j, t, ht, ht', rfl⟩ := h
  have hb := hf.2 (Set.mem_univ x) (Set.mem_univ (x ∘ Equiv.swap i j))
    (sub_nonneg.mpr ht') ht (sub_add_cancel 1 t)
  simpa [mix, hs x (Equiv.swap i j), smul_eq_mul, sub_mul] using hb

/-- Schur convexity of a symmetric convex function on the whole vector space. -/
theorem schur_convex {f : (Fin n → ℝ) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hs : Symmetric f) {x y : Fin n → ℝ} (h : Majorizes x y) : f y ≤ f x := by
  have chain := reachable_of_majorizes h
  clear h
  induction chain with
  | refl => exact le_rfl
  | tail _ step ih => exact (transfer_convex_le hf hs step).trans ih

private theorem separable_convex {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) :
    ConvexOn ℝ Set.univ (fun x : Fin n → ℝ => ∑ a, g (x a)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => hg.2 (Set.mem_univ (x i)) (Set.mem_univ (y i)) ha hb hab

private theorem separable_symmetric (g : ℝ → ℝ) :
    Symmetric (fun x : Fin n → ℝ => ∑ a, g (x a)) :=
  fun x p => Equiv.sum_comp p (fun i => g (x i))

/-- Karamata's inequality for arbitrary real convex summands. -/
theorem karamata {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) {x y : Fin n → ℝ}
    (h : Majorizes x y) : (∑ a, g (y a)) ≤ ∑ a, g (x a) :=
  schur_convex (separable_convex hg) (separable_symmetric g) h

/-- Total excess above the scalar threshold c. -/
def excess (x : Fin n → ℝ) (c : ℝ) : ℝ := ∑ a, max (x a - c) 0

private theorem hinge_convex (c : ℝ) : ConvexOn ℝ Set.univ (fun v : ℝ => max (v - c) 0) := by
  have ha : ConvexOn ℝ Set.univ (fun v : ℝ => v - c) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b _ _ hab
    simp only [smul_eq_mul]
    nlinarith [congrArg (fun t : ℝ => t * c) hab]
  exact ha.sup (convexOn_const 0 convex_univ)

private theorem majorizes_of_excess {x y : Fin n → ℝ} (hs : (∑ a, x a) = ∑ a, y a)
    (he : ∀ c, excess y c ≤ excess x c) : Majorizes x y := by
  refine ⟨hs, fun k => ?_⟩
  by_cases hk : k < n
  · let b : Fin n := ⟨k, hk⟩
    let c := descending x b
    have hy : (∑ a ∈ first n k, (descending y a - c)) ≤ excess y c := by
      calc
        _ ≤ ∑ a ∈ first n k, max (descending y a - c) 0 :=
          sum_le_sum fun _ _ => le_max_left _ _
        _ ≤ ∑ a, max (descending y a - c) 0 :=
          sum_le_univ_sum_of_nonneg fun _ => le_max_right _ _
        _ = _ := Equiv.sum_comp (Tuple.sortDesc y) (fun a => max (y a - c) 0)
    have hx : excess x c = ∑ a ∈ first n k, (descending x a - c) := by
      calc
        _ = ∑ a, max (descending x a - c) 0 :=
          (Equiv.sum_comp (Tuple.sortDesc x) (fun a => max (x a - c) 0)).symm
        _ = ∑ a ∈ first n k, max (descending x a - c) 0 := by
          symm
          apply sum_subset (subset_univ _)
          intro a _ ha
          have hav : k ≤ a.val := by simpa [first] using ha
          exact max_eq_right (sub_nonpos.mpr (Tuple.antitone_sortDesc x (show b ≤ a from hav)))
        _ = _ := by
          apply sum_congr rfl
          intro a ha
          have hav : a.val < k := (mem_filter.mp ha).2
          exact max_eq_left (sub_nonneg.mpr (Tuple.antitone_sortDesc x (show a ≤ b from hav.le)))
    have hh := (hy.trans (he c)).trans_eq hx
    simpa only [sum_sub_distrib, sub_le_sub_iff_right, prefixSum] using hh
  · have hfull : first n k = univ := by
      ext a
      simp [first, show a.val < k by have := a.isLt; omega]
    simp only [prefixSum, hfull, sum_desc, hs, le_refl]

/-- The positive-part criterion, equivalent to the descending prefix criterion. -/
theorem majorizes_iff_excess {x y : Fin n → ℝ} : Majorizes x y ↔
    (∑ a, x a) = ∑ a, y a ∧ ∀ c, excess y c ≤ excess x c :=
  ⟨fun h => ⟨h.1, fun c => karamata (hinge_convex c) h⟩, fun h => majorizes_of_excess h.1 h.2⟩

/-- A single transfer is dominated by its starting vector. -/
theorem transfer_majorizes {x y : Fin n → ℝ} (h : Transfer x y) : Majorizes x y :=
  majorizes_of_excess (transfer_preserves_sum h) fun c =>
    transfer_convex_le (separable_convex (hinge_convex c))
      (separable_symmetric (fun v => max (v - c) 0)) h

/-- The finite Robin Hood transfer characterization. -/
theorem majorizes_iff_reachable {x y : Fin n → ℝ} : Majorizes x y ↔ Reachable x y := by
  refine ⟨reachable_of_majorizes, fun h => ?_⟩
  induction h with
  | refl => exact majorizes_refl _
  | tail _ step ih => exact majorizes_trans ih (transfer_majorizes step)

/-- A transfer that also preserves the relative order of the two selected entries. -/
def NoncrossingTransfer (x y : Fin n → ℝ) : Prop :=
  ∃ i j t, 0 ≤ t ∧ t ≤ 1 / 2 ∧ y = mix x i j t

/-- If crossings and separate permutations are both excluded, a transposed
two-coordinate vector need not be reachable, even though it is majorized. -/
theorem noncrossing_counterexample :
    let x : Fin 2 → ℝ := ![1, 0]
    let y := x ∘ Equiv.swap 0 1
    Majorizes x y ∧ ¬ Relation.ReflTransGen NoncrossingTransfer x y := by
  dsimp only
  refine ⟨majorizes_perm _ _, fun chain => ?_⟩
  have ordered {z : Fin 2 → ℝ} (h : Relation.ReflTransGen NoncrossingTransfer ![1, 0] z) :
      z 1 ≤ z 0 := by
    induction h with
    | refl => norm_num
    | @tail u v _ step ih =>
      obtain ⟨i, j, t, _, ht, rfl⟩ := step
      have hprod := mul_nonneg (show 0 ≤ 1 - 2 * t by linarith) (sub_nonneg.mpr ih)
      fin_cases i <;> fin_cases j <;>
        norm_num [mix, Function.comp_apply, Equiv.swap_apply_def] at * <;> nlinarith
  have hbad := ordered chain
  norm_num [Function.comp_apply] at hbad

/-- The equal-coordinate vector is minimal at its total mass, including in dimension zero. -/
theorem majorizes_constant (x : Fin n → ℝ) (m : ℝ) (hs : (∑ a, x a) = n * m) :
    Majorizes x (fun _ => m) := by
  apply majorizes_of_excess
  · simpa using hs
  intro c
  by_cases h : c ≤ m
  · simp only [excess, max_eq_left (sub_nonneg.mpr h), sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    calc
      _ = ∑ a, (x a - c) := by simp [sum_sub_distrib, hs, mul_sub]
      _ ≤ _ := sum_le_sum fun _ _ => le_max_left _ _
  · simp only [excess, max_eq_right (sub_nonpos.mpr (le_of_not_ge h)), sum_const_zero]
    exact sum_nonneg fun _ _ => le_max_right _ _

/-- Every vector majorizes its coordinatewise mean vector. -/
theorem majorizes_mean (x : Fin n → ℝ) : Majorizes x (fun _ => (∑ a, x a) / n) := by
  apply majorizes_constant
  cases n with
  | zero => simp
  | succ n => field_simp

/-- A vector, a specified common mean, and a convex symmetric observable. -/
structure ModelAssumptions (n : ℕ) where
  x : Fin n → ℝ
  mean : ℝ
  total : (∑ a, x a) = n * mean
  observable : (Fin n → ℝ) → ℝ
  convex : ConvexOn ℝ Set.univ observable
  symmetric : Symmetric observable

/-- Equalization is reachable and decreases the specified observable. -/
theorem modelAssumptions_bridge (h : ModelAssumptions n) :
    Reachable h.x (fun _ => h.mean) ∧ h.observable (fun _ => h.mean) ≤ h.observable h.x := by
  have hm := majorizes_constant h.x h.mean h.total
  exact ⟨reachable_of_majorizes hm, schur_convex h.convex h.symmetric hm⟩

private theorem assumptions_nonempty (n : ℕ) : Nonempty (ModelAssumptions n) :=
  ⟨⟨fun _ => 0, 0, by simp, fun _ => 0, convexOn_const 0 convex_univ, fun _ _ => rfl⟩⟩

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions 2) :=
  assumptions_nonempty 2

end ChemPaperLib.Foundations.Majorization
