import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Russell–Saunders terms of equivalent p and d electrons

An occupation is a subset of spin orbitals. Characters here are multisets of
projection pairs. Character equality compares the multiplicity of every weight.
Spin projections, total spin and angular momentum J use doubled units.
Orbital projections and L use ordinary units.

## ModelAssumptions

For an isolated atom or free ion in LS coupling, Hund's discrete term choice
prioritizes spin and then orbital angular momentum. Within that term a
first-order Landé splitting has an arbitrary common energy origin and an
effective coefficient positive below half filling and negative above it.
This is the perturbative LS regime of an isolated shell without ligand-field
quenching. The character identities depend only on Pauli counting.

Reference: F. A. Cotton, *Chemical Applications of Group Theory*, 3rd ed.
(1990), §9.2, “Electronic Structures of Free Atoms and Ions.”
-/

namespace ChemPaperLib.OrganicAndInorganic.HundsRulesTermSymbols

abbrev Orbital (l : ℕ) := Fin (2 * l + 1) × Fin 2
abbrev Weight := ℤ × ℤ
/-- A pair (L, 2S). Repeated pairs denote distinct copies of a term. -/
abbrev Term := ℕ × ℕ

def capacity (l : ℕ) := 2 * (2 * l + 1)

def microstates (l n : ℕ) : Finset (Finset (Orbital l)) := Finset.univ.powersetCard n

def orbitalWeight {l : ℕ} (i : Orbital l) : Weight :=
  ((i.1.val : ℤ) - l, 2 * (i.2.val : ℤ) - 1)

def projection {l : ℕ} (s : Finset (Orbital l)) : Weight := ∑ i ∈ s, orbitalWeight i

def weights (l n : ℕ) : Multiset Weight := (microstates l n).val.map projection

private theorem shellCard (l : ℕ) : Fintype.card (Orbital l) = capacity l := by
  simp [capacity, Nat.mul_comm]

theorem microstate_count (l n : ℕ) : (microstates l n).card = (capacity l).choose n := by
  simp only [microstates, Finset.card_powersetCard, Finset.card_univ, shellCard]

/-- The generating function has an electron-count variable z and multiplicative
weight monomials χ. Its degree-n coefficient is the complete projection character. -/
theorem shell_generating_function {R : Type*} [CommSemiring R] (l : ℕ)
    (z : R) (χ : Multiplicative Weight →* R) :
    ∏ i : Orbital l, (1 + z * χ (Multiplicative.ofAdd (orbitalWeight i))) =
      ∑ n ∈ Finset.range (capacity l + 1),
        z ^ n * ((weights l n).map fun w => χ (Multiplicative.ofAdd w)).sum := by
  rw [Finset.prod_one_add, Finset.sum_powerset]
  simp only [Finset.card_univ, shellCard, weights, Multiset.map_map, Finset.sum_map_val,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hs).2]
  simp only [Function.comp_apply, projection, ofAdd_sum, map_prod]

/-- The rectangular LS character consists of one copy of each (M_L, 2M_S). -/
def termCharacter (t : Term) : Multiset Weight :=
  (((List.range (2 * t.1 + 1)).flatMap fun (k : ℕ) =>
    (List.range (t.2 + 1)).map fun (j : ℕ) => ((k : ℤ) - t.1, 2 * (j : ℤ) - t.2)) : List Weight)

def character (ts : List Term) : Multiset Weight := (ts.map termCharacter).sum

theorem term_dimension (t : Term) : (termCharacter t).card = (2 * t.1 + 1) * (t.2 + 1) := by
  simp [termCharacter, List.length_flatMap, List.map_const', Nat.mul_comm]

/-- LS spectra up to half filling, ordered by decreasing spin and then L. -/
private def lowTerms : ℕ → ℕ → List Term
  | _, 0 => [(0, 0)]
  | 1, 1 => [(1, 1)]
  | 1, 2 => [(1, 2), (2, 0), (0, 0)]
  | 1, 3 => [(0, 3), (2, 1), (1, 1)]
  | 2, 1 => [(2, 1)]
  | 2, 2 => [(3, 2), (1, 2), (4, 0), (2, 0), (0, 0)]
  | 2, 3 => [(3, 3), (1, 3), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1)]
  | 2, 4 => [(2, 4), (5, 2), (4, 2), (3, 2), (3, 2), (2, 2), (1, 2), (1, 2),
              (6, 0), (4, 0), (4, 0), (3, 0), (2, 0), (2, 0), (0, 0), (0, 0)]
  | 2, 5 => [(0, 5), (4, 3), (3, 3), (2, 3), (1, 3), (6, 1), (5, 1), (4, 1),
              (4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]
  | _, _ => []

/-- Term list for a physical p or d configuration (n ≤ capacity l). -/
def shellTerms (l n : ℕ) : List Term := lowTerms l (min n (capacity l - n))

set_option maxHeartbeats 8000000 in
private theorem low_decomposition (l n : ℕ) (hl : l = 1 ∨ l = 2) (hn : n ≤ 2 * l + 1) :
    weights l n = character (lowTerms l n) := by
  rcases hl with rfl | rfl <;> interval_cases n <;> decide +kernel

private def reverseOrbital (l : ℕ) : Orbital l ≃ Orbital l :=
  Equiv.prodCongr Fin.revPerm Fin.revPerm

private theorem reversed_weight {l : ℕ} (i : Orbital l) :
    orbitalWeight (reverseOrbital l i) = -orbitalWeight i := by
  rcases i with ⟨⟨k, hk⟩, ⟨j, hj⟩⟩
  apply Prod.ext <;> simp [orbitalWeight, reverseOrbital, Fin.rev] <;> omega

private theorem reversed_projection {l : ℕ} (s : Finset (Orbital l)) :
    projection (s.map (reverseOrbital l).toEmbedding) = -projection s := by
  simp [projection, Finset.sum_map, reversed_weight]

private theorem full_projection (l : ℕ) : projection (Finset.univ : Finset (Orbital l)) = 0 := by
  have h := reversed_projection (Finset.univ : Finset (Orbital l))
  rw [Finset.map_univ_equiv] at h
  apply Prod.ext
  · have := congrArg Prod.fst h
    change _ = -_ at this
    change _ = (0 : ℤ)
    omega
  · have := congrArg Prod.snd h
    change _ = -_ at this
    change _ = (0 : ℤ)
    omega

private def holes {l : ℕ} (s : Finset (Orbital l)) : Finset (Orbital l) :=
  sᶜ.map (reverseOrbital l).toEmbedding

private theorem holes_twice {l : ℕ} (s : Finset (Orbital l)) : holes (holes s) = s := by
  ext i
  obtain ⟨_, _⟩ := i
  simp [holes, Finset.mem_map_equiv, reverseOrbital]

private theorem holes_weight {l : ℕ} (s : Finset (Orbital l)) : projection (holes s) = projection s := by
  rw [holes, reversed_projection]
  have h := Finset.sum_compl_add_sum s orbitalWeight
  change projection sᶜ + projection s = projection Finset.univ at h
  rw [full_projection] at h
  exact neg_eq_iff_add_eq_zero.mpr h

/-- Time reversal after taking the complement preserves both projections. -/
theorem particle_hole_weights (l n : ℕ) (hn : n ≤ capacity l) :
    weights l n = weights l (capacity l - n) := by
  apply Multiset.ext.mpr
  intro w
  simp only [weights, Multiset.count_map, ← Finset.filter_val]
  apply Finset.card_nbij' holes holes
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, microstates, Finset.mem_powersetCard,
      Finset.subset_univ, true_and] at hs ⊢
    exact ⟨by simp only [holes, Finset.card_map, Finset.card_compl, shellCard, hs.1],
      hs.2.trans (holes_weight s).symm⟩
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, microstates, Finset.mem_powersetCard,
      Finset.subset_univ, true_and] at hs ⊢
    exact ⟨by simp only [holes, Finset.card_map, Finset.card_compl, shellCard, hs.1]; omega,
      hs.2.trans (holes_weight s).symm⟩
  · exact fun s _ => holes_twice s
  · exact fun s _ => holes_twice s

/-- Every LS decomposition with its repeated terms transfers in both directions,
for arbitrary shell angular momentum. -/
theorem particle_hole_terms (l n : ℕ) (hn : n ≤ capacity l) (ts : List Term) :
    weights l n = character ts ↔ weights l (capacity l - n) = character ts := by
  rw [particle_hole_weights l n hn]

theorem russell_saunders_decomposition (l n : ℕ) (hl : l = 1 ∨ l = 2) (hn : n ≤ capacity l) :
    weights l n = character (shellTerms l n) := by
  unfold shellTerms
  by_cases h : n ≤ capacity l - n
  · rw [min_eq_left h]
    exact low_decomposition _ _ hl (by unfold capacity at *; omega)
  · rw [min_eq_right (by omega), particle_hole_weights l n hn]
    exact low_decomposition _ _ hl (by unfold capacity at *; omega)

private theorem character_card (ts : List Term) :
    (character ts).card = (ts.map fun t => (2 * t.1 + 1) * (t.2 + 1)).sum := by
  induction ts with
  | nil => rfl
  | cons a ts ih => simpa [character, term_dimension] using congrArg ((2 * a.1 + 1) * (a.2 + 1) + ·) ih

theorem total_term_dimension (l n : ℕ) (hl : l = 1 ∨ l = 2) (hn : n ≤ capacity l) :
    ((shellTerms l n).map fun t => (2 * t.1 + 1) * (t.2 + 1)).sum = (capacity l).choose n := by
  rw [← character_card, ← russell_saunders_decomposition l n hl hn]
  simpa only [weights, Multiset.card_map, Finset.card_val] using microstate_count l n

/-- For r electrons or holes with parallel spins, the r largest distinct
orbital projections sum to r(2l + 1 - r) / 2. -/
def hundTerm (l n : ℕ) : Term :=
  let r := min n (capacity l - n)
  (r * (2 * l + 1 - r) / 2, r)

private theorem hund_bounds (l n : ℕ) (hl : l = 1 ∨ l = 2) (hn : n ≤ capacity l) :
    hundTerm l n ∈ shellTerms l n ∧
      ∀ t ∈ shellTerms l n, t.2 ≤ (hundTerm l n).2 ∧
        (t.2 = (hundTerm l n).2 → t.1 ≤ (hundTerm l n).1) := by
  rcases hl with rfl | rfl <;> unfold capacity at hn <;> interval_cases n <;> decide

theorem hund_term_occurs (l n : ℕ) (hl : l = 1 ∨ l = 2) (hn : n ≤ capacity l) :
    hundTerm l n ∈ shellTerms l n := (hund_bounds l n hl hn).1

theorem hund_first_rule (l n : ℕ) (hl : l = 1 ∨ l = 2) (hn : n ≤ capacity l)
    (t : Term) (ht : t ∈ shellTerms l n) : t.2 ≤ (hundTerm l n).2 :=
  ((hund_bounds l n hl hn).2 t ht).1

theorem hund_second_rule (l n : ℕ) (hl : l = 1 ∨ l = 2) (hn : n ≤ capacity l)
    (t : Term) (ht : t ∈ shellTerms l n) (hs : t.2 = (hundTerm l n).2) :
    t.1 ≤ (hundTerm l n).1 := ((hund_bounds l n hl hn).2 t ht).2 hs

def lowerJ (t : Term) := Nat.dist (2 * t.1) t.2
def upperJ (t : Term) := 2 * t.1 + t.2

/-- Clebsch–Gordan range in doubled units, with step two. -/
def AllowedJ (t : Term) (j : ℕ) : Prop :=
  lowerJ t ≤ j ∧ j ≤ upperJ t ∧ j % 2 = upperJ t % 2

private theorem endpoints (t : Term) : AllowedJ t (lowerJ t) ∧ AllowedJ t (upperJ t) := by
  unfold AllowedJ lowerJ upperJ Nat.dist
  omega

/-- Landé energy shift (a/2)[J(J+1) − L(L+1) − S(S+1)]. -/
noncomputable def landeShift (a : ℝ) (t : Term) (j : ℕ) : ℝ :=
  a / 8 * ((j : ℝ) * (j + 2) - 4 * (t.1 : ℝ) * (t.1 + 1) - (t.2 : ℝ) * (t.2 + 2))

theorem lande_interval_rule (a : ℝ) (t : Term) (j : ℕ) :
    landeShift a t (j + 2) - landeShift a t j = a * ((j : ℝ) + 2) / 2 := by
  unfold landeShift
  push_cast
  ring

/-- The empirical sign change and first-order spectrum in the selected LS term.
Only allowed levels constrain the supplied energy function. -/
structure ModelAssumptions (l n : ℕ) (a origin : ℝ) (energy : ℕ → ℝ) : Prop where
  below : n < 2 * l + 1 → 0 < a
  above : 2 * l + 1 < n → a < 0
  spectrum : ∀ j, AllowedJ (hundTerm l n) j →
    energy j = origin + landeShift a (hundTerm l n) j

def IsGroundLevel (t : Term) (energy : ℕ → ℝ) (j : ℕ) : Prop :=
  AllowedJ t j ∧ ∀ k, AllowedJ t k → k ≠ j → energy j < energy k

private theorem angular_factor_increases (t : Term) {j k : ℕ} (h : j < k) :
    (j : ℝ) * (j + 2) - 4 * (t.1 : ℝ) * (t.1 + 1) - (t.2 : ℝ) * (t.2 + 2) <
    (k : ℝ) * (k + 2) - 4 * (t.1 : ℝ) * (t.1 + 1) - (t.2 : ℝ) * (t.2 + 2) := by
  have h' : (j : ℝ) < k := by exact_mod_cast h
  nlinarith [mul_self_lt_mul_self (Nat.cast_nonneg j) h']

theorem hund_third_below {l n : ℕ} {a origin : ℝ} {energy : ℕ → ℝ}
    (h : ModelAssumptions l n a origin energy) (hn : n < 2 * l + 1) :
    IsGroundLevel (hundTerm l n) energy (lowerJ (hundTerm l n)) := by
  obtain ⟨hl, _⟩ := endpoints (hundTerm l n)
  refine ⟨hl, fun k hk hne => ?_⟩
  rw [h.spectrum _ hl, h.spectrum _ hk, add_lt_add_iff_left]
  exact mul_lt_mul_of_pos_left (angular_factor_increases _ (lt_of_le_of_ne hk.1 (Ne.symm hne)))
    (div_pos (h.below hn) (by norm_num))

theorem hund_third_above {l n : ℕ} {a origin : ℝ} {energy : ℕ → ℝ}
    (h : ModelAssumptions l n a origin energy) (hn : 2 * l + 1 < n) :
    IsGroundLevel (hundTerm l n) energy (upperJ (hundTerm l n)) := by
  obtain ⟨_, hu⟩ := endpoints (hundTerm l n)
  refine ⟨hu, fun k hk hne => ?_⟩
  rw [h.spectrum _ hu, h.spectrum _ hk, add_lt_add_iff_left]
  exact mul_lt_mul_of_neg_left (angular_factor_increases _ (lt_of_le_of_ne hk.2.1 hne))
    (div_neg_of_neg_of_pos (h.above hn) (by norm_num))

/-- At half filling the high-spin term has L = 0 and only J = S is allowed. -/
theorem half_filled_level (l : ℕ) (hl : l = 1 ∨ l = 2) (j : ℕ) :
    AllowedJ (hundTerm l (2 * l + 1)) j ↔ j = 2 * l + 1 := by
  rcases hl with rfl | rfl <;> norm_num [AllowedJ, lowerJ, upperJ, Nat.dist, hundTerm, capacity] <;> omega

theorem modelAssumptions_satisfiable (l n : ℕ) :
    ∃ (a origin : ℝ) (energy : ℕ → ℝ), ModelAssumptions l n a origin energy := by
  let a : ℝ := if n < 2 * l + 1 then 1 else -1
  refine ⟨a, 0, landeShift a (hundTerm l n), ?_, ?_, ?_⟩
  · intro hn
    simp [a, hn]
  · intro hn
    simp [a, not_lt.mpr hn.le]
  · simp

/-- The reconstructed term occurs, attains both Hund maxima, and has the
unique lowest allowed fine-structure level for the assumed energy law. -/
theorem modelAssumptions_bridge {l n : ℕ} {a origin : ℝ} {energy : ℕ → ℝ}
    (hl : l = 1 ∨ l = 2) (hn : n ≤ capacity l) (h : ModelAssumptions l n a origin energy) :
    hundTerm l n ∈ shellTerms l n ∧
    (∀ t ∈ shellTerms l n, t.2 ≤ (hundTerm l n).2 ∧
      (t.2 = (hundTerm l n).2 → t.1 ≤ (hundTerm l n).1)) ∧
    IsGroundLevel (hundTerm l n) energy
      (if n ≤ 2 * l + 1 then lowerJ (hundTerm l n) else upperJ (hundTerm l n)) := by
  obtain ⟨hm, hb⟩ := hund_bounds l n hl hn
  refine ⟨hm, hb, ?_⟩
  rcases lt_trichotomy n (2 * l + 1) with hlt | rfl | hgt
  · simpa [hlt.le] using hund_third_below h hlt
  · simp only [le_refl, ite_true]
    have he := (endpoints (hundTerm l (2 * l + 1))).1
    exact ⟨he, fun k hk hne => (hne (((half_filled_level l hl k).mp hk).trans
      ((half_filled_level l hl _).mp he).symm)).elim⟩
  · simpa [not_le.mpr hgt] using hund_third_above h hgt

theorem modelAssumptions_nonempty :
    ∃ a origin energy, Nonempty (ModelAssumptions 1 1 a origin energy) := by
  obtain ⟨a, origin, energy, h⟩ := modelAssumptions_satisfiable 1 1
  exact ⟨a, origin, energy, ⟨h⟩⟩

end ChemPaperLib.OrganicAndInorganic.HundsRulesTermSymbols
