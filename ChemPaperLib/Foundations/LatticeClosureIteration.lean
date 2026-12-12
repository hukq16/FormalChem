import ChemPaperLib.Kinetics.Network
import Mathlib.Data.Set.Card
import Mathlib.Order.FixedPoints
import Mathlib.Order.Iterate
import Mathlib.Order.RelSeries

/-!
# Finite-height fixed points and reaction supports

Height counts strict inequalities, so a singleton lattice has height zero.
Qualitative reachability enables a reaction when every reactant is available.
Siphon contraction checks each reaction producing a retained species.
-/

namespace ChemPaperLib.Foundations.LatticeClosureIteration

open Function ChemPaperLib.Kinetics

/-- Every finite strictly ascending chain has at most this many strict steps. -/
def HeightBound (α : Type*) [Preorder α] (h : ℕ) : Prop :=
  ∀ p : LTSeries α, p.length ≤ h

section Iteration

variable {α : Type*} [PartialOrder α] {h : ℕ}

/-- The strict prefix of any orbit is bounded by the height. -/
theorem strict_orbit_length_le (bound : HeightBound α h) (f : α → α) (x : α) (n : ℕ)
    (steps : ∀ i < n, f^[i] x < f^[i + 1] x) : n ≤ h :=
  bound ⟨n, fun i => f^[i.val] x, fun i => steps i.val i.isLt⟩

/-- An ascending orbit is stationary after at most the height in updates. -/
theorem iterate_fixed_of_height (bound : HeightBound α h) (f : α →o α) (x : α)
    (hx : x ≤ f x) : f (f^[h] x) = f^[h] x := by
  by_contra moving
  have mono := f.monotone.monotone_iterate_of_le_map hx
  have tooLong := strict_orbit_length_le bound f x (h + 1) (by
    intro i hi
    apply lt_of_le_of_ne (mono (Nat.le_succ i))
    intro eq
    have fixed : f (f^[i] x) = f^[i] x := (iterate_succ_apply' f i x).symm.trans eq.symm
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ hi)
    have tail : f^[h] x = f^[i] x := by
      rw [hk, Nat.add_comm i k, iterate_add_apply, iterate_fixed fixed]
    exact moving (tail ▸ fixed))
  omega

private theorem heightBound_dual (bound : HeightBound α h) : HeightBound αᵒᵈ h :=
  fun p => bound p.reverse

end Iteration

section FixedPoints

variable {α : Type*} [CompleteLattice α] {h : ℕ}

/-- Iterating a monotone self-map from bottom computes its least fixed point. -/
theorem iterate_bot_eq_lfp (bound : HeightBound α h) (f : α →o α) :
    f^[h] ⊥ = f.lfp := by
  apply le_antisymm
  · calc
      f^[h] ⊥ ≤ f^[h] f.lfp := f.monotone.iterate h bot_le
      _ = f.lfp := iterate_fixed f.map_lfp h
  · exact f.lfp_le_fixed (iterate_fixed_of_height bound f ⊥ bot_le)

/-- Reversing the order gives the same bound from top. -/
theorem iterate_top_eq_gfp (bound : HeightBound α h) (f : α →o α) :
    f^[h] ⊤ = f.gfp :=
  iterate_bot_eq_lfp (heightBound_dual bound) f.dual

/-- Hypotheses for applying the finite-height model to an unbundled update. -/
structure ModelAssumptions (f : α → α) (h : ℕ) : Prop where
  monotone : Monotone f
  heightBound : HeightBound α h

/-- Both endpoints of the fixed-point set are obtained with the supplied budget. -/
theorem modelAssumptions_bridge {f : α → α} (model : ModelAssumptions f h) :
    IsLeast (fixedPoints f) (f^[h] ⊥) ∧ IsGreatest (fixedPoints f) (f^[h] ⊤) := by
  let F : α →o α := ⟨f, model.monotone⟩
  change IsLeast (fixedPoints F) (F^[h] ⊥) ∧ IsGreatest (fixedPoints F) (F^[h] ⊤)
  rw [iterate_bot_eq_lfp model.heightBound, iterate_top_eq_gfp model.heightBound]
  exact ⟨F.isLeast_lfp, F.isGreatest_gfp⟩

end FixedPoints

/-- Each strict inclusion in a chain adds at least one species. -/
theorem powerset_height_bound (S : Type*) [Finite S] : HeightBound (Set S) (Nat.card S) := by
  intro p
  let q := p.map Set.ncard Set.ncard_strictMono
  have steps := q.head_add_length_le_nat
  have last : q.last ≤ Nat.card S := p.last.ncard_le_card
  change q.head + p.length ≤ q.last at steps
  omega

section Network

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R] (N : ReactionNetwork S C R)

/-- Species with positive multiplicity in a complex. -/
def support (c : C) : Set S := {i | 0 < N.complexVec c i}

/-- Retain available species and add the products of every enabled reaction. -/
def reachStep : Set S →o Set S where
  toFun X := X ∪ {i | ∃ r, support N (N.source r) ⊆ X ∧ i ∈ support N (N.target r)}
  monotone' _ _ incl _ := fun
    | Or.inl hi => Or.inl (incl hi)
    | Or.inr ⟨r, hr, hi⟩ => Or.inr ⟨r, hr.trans incl, hi⟩

/-- A support is fixed precisely when it contains the products of each enabled reaction. -/
theorem reachStep_fixed_iff (X : Set S) : reachStep N X = X ↔
    ∀ r, support N (N.source r) ⊆ X → support N (N.target r) ⊆ X := by
  constructor
  · intro eq r hr i hi
    exact eq.subset (Or.inr ⟨r, hr, hi⟩)
  · intro closed
    exact Set.Subset.antisymm (fun _ hx => hx.elim id fun ⟨r, hr, hi⟩ => closed r hr hi)
      (fun _ => Or.inl)

/-- Starting at the seeds gives the least reaction-closed superset within the species bound. -/
theorem reach_iterate_isLeast (seed : Set S) :
    IsLeast {X : Set S | seed ⊆ X ∧
      ∀ r, support N (N.source r) ⊆ X → support N (N.target r) ⊆ X}
      ((reachStep N)^[Nat.card S] seed) := by
  let f := reachStep N
  have grows : seed ≤ f seed := fun _ => Or.inl
  have mono := f.monotone.monotone_iterate_of_le_map grows
  refine ⟨⟨mono (Nat.zero_le _), (reachStep_fixed_iff N _).mp
    (iterate_fixed_of_height (powerset_height_bound S) f seed grows)⟩, ?_⟩
  intro X hX
  exact (f.monotone.iterate _ hX.1).trans_eq
    (iterate_fixed ((reachStep_fixed_iff N X).mpr hX.2) _)

/-- The network's finite-support siphon predicate on the species power set. -/
def Siphon (X : Set S) : Prop := N.IsSiphon X.toFinite.toFinset

private theorem siphon_iff (X : Set S) : Siphon N X ↔
    ∀ r, (∃ i ∈ X, i ∈ support N (N.target r)) → ∃ j ∈ X, j ∈ support N (N.source r) := by
  simp only [Siphon, ReactionNetwork.IsSiphon, Set.Finite.mem_toFinset, support, Set.mem_ofPred_eq]

/-- An arbitrary union of siphons is a siphon, including the empty union. -/
theorem siphon_sUnion (A : Set (Set S)) (allSiphons : ∀ X ∈ A, Siphon N X) :
    Siphon N (⋃₀ A) := by
  apply (siphon_iff N _).mpr
  rintro r ⟨i, ⟨X, hX, hi⟩, prod⟩
  obtain ⟨j, hj, react⟩ := (siphon_iff N X).mp (allSiphons X hX) r ⟨i, hi, prod⟩
  exact ⟨j, ⟨X, hX, hj⟩, react⟩

/-- Remove species outside W and species with an unsupported producing reaction. -/
def siphonStep (W : Set S) : Set S →o Set S where
  toFun X := {i | i ∈ W ∧ i ∈ X ∧ ∀ r, i ∈ support N (N.target r) →
    ∃ j ∈ X, j ∈ support N (N.source r)}
  monotone' _ _ incl _ hi := ⟨hi.1, incl hi.2.1, fun r hr => by
    obtain ⟨j, hj, react⟩ := hi.2.2 r hr
    exact ⟨j, incl hj, react⟩⟩

/-- Fixed points of the contraction are precisely the siphons contained in W. -/
theorem siphonStep_fixed_iff (W X : Set S) :
    siphonStep N W X = X ↔ X ⊆ W ∧ Siphon N X := by
  constructor
  · intro eq
    have keep := eq.symm.subset
    exact ⟨fun _ hi => (keep hi).1, (siphon_iff N X).mpr fun r ⟨_, hi, prod⟩ =>
      (keep hi).2.2 r prod⟩
  · rintro ⟨incl, siph⟩
    exact Set.Subset.antisymm (fun _ hi => hi.2.1) fun i hi =>
      ⟨incl hi, hi, fun r prod => (siphon_iff N X).mp siph r ⟨i, hi, prod⟩⟩

/-- The greatest fixed point contains every siphon inside W and is itself such a siphon. -/
theorem siphon_gfp_isGreatest (W : Set S) :
    IsGreatest {X : Set S | X ⊆ W ∧ Siphon N X} (siphonStep N W).gfp :=
  ⟨(siphonStep_fixed_iff N W _).mp (siphonStep N W).map_gfp,
   fun X hX => (siphonStep N W).le_gfp ((siphonStep_fixed_iff N W X).mpr hX).ge⟩

/-- Inclusion-maximal siphons inside a specified set exist uniquely. -/
theorem existsUnique_maximal_siphon (W : Set S) :
    ∃! X, Maximal (fun Y => Y ⊆ W ∧ Siphon N Y) X := by
  have greatest := siphon_gfp_isGreatest N W
  exact ⟨_, greatest.maximal, fun _ hX => (greatest.maximal_iff.mp hX)⟩

/-- Starting the contraction at W computes its greatest fixed point. -/
theorem siphon_iterate_eq_gfp (W : Set S) :
    (siphonStep N W)^[Nat.card S] W = (siphonStep N W).gfp := by
  let f := siphonStep N W
  have shrinks : f W ≤ W := fun _ hi => hi.1
  have fixed : f (f^[Nat.card S] W) = f^[Nat.card S] W :=
    iterate_fixed_of_height (heightBound_dual (powerset_height_bound S)) f.dual W shrinks
  apply le_antisymm (f.le_gfp fixed.ge)
  calc
    f.gfp = f^[Nat.card S] f.gfp := (iterate_fixed f.map_gfp _).symm
    _ ≤ f^[Nat.card S] W := f.monotone.iterate _ (siphon_gfp_isGreatest N W).1.1

end Network

section Polarity

variable {S R : Type*} {l : Set S → (Set R)ᵒᵈ} {u : (Set R)ᵒᵈ → Set S}
  (gc : GaloisConnection l u)
include gc

/-- Species closure from a polarity is extensive, monotone, and idempotent. -/
theorem species_closure_laws : (∀ X, X ≤ u (l X)) ∧ Monotone (u ∘ l) ∧
    (∀ X, u (l (u (l X))) = u (l X)) :=
  ⟨gc.le_u_l, gc.monotone_u.comp gc.monotone_l, fun X => gc.u_l_u_eq_u (l X)⟩

/-- Reaction closure has the same three laws in the ordinary inclusion order. -/
theorem reaction_closure_laws :
    (∀ Y : Set R, Y ⊆ l (u Y)) ∧
    Monotone (fun Y : Set R => OrderDual.ofDual (l (u (OrderDual.toDual Y)))) ∧
    (∀ Y : Set R, l (u (l (u Y))) = l (u Y)) :=
  ⟨gc.l_u_le, (gc.monotone_l.comp gc.monotone_u).dual, fun Y => gc.l_u_l_eq_l (u Y)⟩

/-- The polarity restricts to inverse order-reversing bijections of the two closed families. -/
theorem closed_sets_dual_iso :
    ∃ e : {X : Set S // u (l X) = X} ≃o ({Y : Set R // l (u Y) = Y})ᵒᵈ,
      (∀ X, (e X).val = l X.val) ∧ (∀ Y, (e.symm Y).val = u Y.val) := by
  refine ⟨{
    toFun := fun X => ⟨l X.val, gc.l_u_l_eq_l X.val⟩
    invFun := fun Y => ⟨u Y.val, gc.u_l_u_eq_u Y.val⟩
    left_inv := fun X => Subtype.ext X.property
    right_inv := fun Y => Subtype.ext Y.property
    map_rel_iff' := ?_ }, fun _ => rfl, fun _ => rfl⟩
  intro X Z
  change l X.val ≤ l Z.val ↔ X.val ≤ Z.val
  exact ⟨fun h => X.property ▸ Z.property ▸ gc.monotone_u h, fun h => gc.monotone_l h⟩

end Polarity

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions (id : Set Unit → Set Unit) 1) :=
  ⟨⟨monotone_id, by simpa using powerset_height_bound Unit⟩⟩

end ChemPaperLib.Foundations.LatticeClosureIteration
