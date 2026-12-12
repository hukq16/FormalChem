import ChemPaperLib.Kinetics.Network
import Mathlib.Data.Matrix.Mul

/-!
# Finite Petri nets for reaction networks

A firing consumes its input multiset and produces its output multiset while
preserving the remaining tokens. The signed state equation is derived from
this rule along executable lists of transitions.
-/

namespace ChemPaperLib.Composition.PetriNet

open Matrix
open ChemPaperLib.Kinetics

abbrev Marking (P : Type*) := P → ℕ

structure Net (P T : Type*) [Fintype P] [Fintype T] where
  input : Matrix P T ℕ
  output : Matrix P T ℕ

variable {P T : Type*} [Fintype P] [Fintype T]

/-- The same residual marking survives consumption and production. -/
def Fire (N : Net P T) (m : Marking P) (t : T) (n : Marking P) : Prop :=
  ∃ rest : Marking P, m = N.input.col t + rest ∧ n = N.output.col t + rest

def Enabled (N : Net P T) (m : Marking P) (t : T) : Prop := ∃ n, Fire N m t n

def incidence (N : Net P T) : Matrix P T ℤ :=
  fun p t => (N.output p t : ℤ) - N.input p t

def signedMarking (m : Marking P) : P → ℤ := fun p => m p

inductive Fires (N : Net P T) : Marking P → List T → Marking P → Prop where
  | nil (m : Marking P) : Fires N m [] m
  | cons {m k n : Marking P} {t : T} {ts : List T} :
      Fire N m t k → Fires N k ts n → Fires N m (t :: ts) n

def Reachable (N : Net P T) (m n : Marking P) : Prop := ∃ ts, Fires N m ts n

variable {N : Net P T} {m k n : Marking P} {t : T} {ts us : List T}

theorem enabled_iff_input_le : Enabled N m t ↔ N.input.col t ≤ m := by
  constructor
  · rintro ⟨_, rest, rfl, _⟩ p
    exact Nat.le_add_right _ _
  · intro h
    let rest := m - N.input.col t
    refine ⟨N.output.col t + rest, rest, ?_, rfl⟩
    funext p
    exact (Nat.add_sub_of_le (h p)).symm

theorem fire_state (h : Fire N m t n) :
    signedMarking n = signedMarking m + (incidence N).col t := by
  obtain ⟨rest, rfl, rfl⟩ := h
  funext p
  simp only [signedMarking, Pi.add_apply, Matrix.col_apply, Nat.cast_add, incidence]
  ring

theorem fire_deterministic (hk : Fire N m t k) (hn : Fire N m t n) : k = n := by
  have h := (fire_state hk).trans (fire_state hn).symm
  funext p
  exact Int.ofNat.inj (congrFun h p)

theorem fire_add (h : Fire N m t n) (d : Marking P) : Fire N (m + d) t (n + d) := by
  obtain ⟨rest, rfl, rfl⟩ := h
  exact ⟨rest + d, add_assoc _ _ _, add_assoc _ _ _⟩

theorem fires_append (h : Fires N m ts k) (g : Fires N k us n) : Fires N m (ts ++ us) n := by
  induction h with
  | nil => exact g
  | cons step _ ih => exact .cons step (ih g)

theorem reachable_trans (h : Reachable N m k) (g : Reachable N k n) : Reachable N m n := by
  obtain ⟨xs, hx⟩ := h
  obtain ⟨ys, hy⟩ := g
  exact ⟨xs ++ ys, fires_append hx hy⟩

theorem fires_add (h : Fires N m ts n) (d : Marking P) : Fires N (m + d) ts (n + d) := by
  induction h with
  | nil => exact .nil _
  | cons step _ ih => exact .cons (fire_add step d) ih

theorem reachable_add (h : Reachable N m n) (d : Marking P) : Reachable N (m + d) (n + d) := by
  obtain ⟨xs, hx⟩ := h
  exact ⟨xs, fires_add hx d⟩

def IsPInvariant (N : Net P T) (w : P → ℤ) : Prop := vecMul w (incidence N) = 0

def IsTInvariant (N : Net P T) (v : T → ℤ) : Prop := (incidence N).mulVec v = 0

section Counts

variable [DecidableEq T]

/-- The nonnegative multiplicities of a word, embedded in the integer lattice. -/
def firingCount (xs : List T) : T → ℤ := fun u => xs.count u

omit [Fintype T] in
private theorem firingCount_cons (t : T) (xs : List T) :
    firingCount (t :: xs) = Pi.single t 1 + firingCount xs := by
  funext u
  by_cases h : t = u
  · subst u
    simp [firingCount, add_comm]
  · simp [firingCount, h, Ne.symm h]

theorem fires_stateEquation (h : Fires N m ts n) :
    signedMarking n = signedMarking m + (incidence N).mulVec (firingCount ts) := by
  induction h with
  | nil =>
    have hz : firingCount ([] : List T) = 0 := by funext u; simp [firingCount]
    simp [hz]
  | cons step _ ih =>
    rw [firingCount_cons, Matrix.mulVec_add, Matrix.mulVec_single_one, ih, fire_state step,
      add_assoc]

/-- Displacement belongs to the integer image of the stoichiometric matrix. -/
theorem reachable_mem_stoichCoset (h : Reachable N m n) :
    signedMarking n - signedMarking m ∈ Set.range (incidence N).mulVec := by
  obtain ⟨xs, hx⟩ := h
  exact ⟨firingCount xs, by rw [fires_stateEquation hx, add_sub_cancel_left]⟩

theorem pInvariant_conserved {w : P → ℤ} (hw : IsPInvariant N w) (h : Reachable N m n) :
    dotProduct w (signedMarking n) = dotProduct w (signedMarking m) := by
  obtain ⟨xs, hx⟩ := h
  rw [fires_stateEquation hx, dotProduct_add, Matrix.dotProduct_mulVec, hw, zero_dotProduct,
    add_zero]

theorem fires_cycle_iff_tInvariant (h : Fires N m ts n) :
    n = m ↔ IsTInvariant N (firingCount ts) := by
  have heq := fires_stateEquation h
  constructor
  · rintro rfl
    exact (add_eq_left.mp heq.symm)
  · intro hz
    rw [show (incidence N).mulVec (firingCount ts) = 0 from hz, add_zero] at heq
    funext p
    exact Int.ofNat.inj (congrFun heq p)

end Counts

section ReactionNetworks

variable {C : Type*} [Fintype C] [DecidableEq P] [DecidableEq C] [DecidableEq T]

def ofReactionNetwork (R : ReactionNetwork P C T) : Net P T where
  input p t := R.complexVec (R.source t) p
  output p t := R.complexVec (R.target t) p

theorem reaction_enabled_iff (R : ReactionNetwork P C T) :
    Enabled (ofReactionNetwork R) m t ↔ R.complexVec (R.source t) ≤ m :=
  enabled_iff_input_le

/-- Species stoichiometry factors through the complex incidence column. -/
theorem reaction_incidence_column (R : ReactionNetwork P C T) (t : T) (p : P) :
    ((incidence (ofReactionNetwork R) p t : ℤ) : ℝ) = R.complexMap (R.incidenceColumn t) p := by
  rw [R.complexMap_incidenceColumn]
  simp [ReactionNetwork.rxnVec, incidence, ofReactionNetwork]

theorem reaction_reachable_mem_stoichSubspace (R : ReactionNetwork P C T)
    (h : Reachable (ofReactionNetwork R) m n) :
    (fun p => (n p : ℝ) - m p) ∈ R.stoichSubspace := by
  obtain ⟨xs, hx⟩ := h
  induction hx with
  | nil =>
    simp only [sub_self]
    exact R.stoichSubspace.zero_mem
  | @cons a b c u us step _ ih =>
    have hstep (p : P) : (b p : ℝ) - a p = R.rxnVec u p := by
      have hInt := congrFun (fire_state step) p
      change (b p : ℤ) = a p + incidence (ofReactionNetwork R) p u at hInt
      rw [← R.complexMap_incidenceColumn u, ← reaction_incidence_column]
      exact_mod_cast (sub_eq_iff_eq_add.mpr (hInt.trans (add_comm _ _)))
    have hsum : (fun p => (c p : ℝ) - a p) = (fun p => (c p : ℝ) - b p) + R.rxnVec u := by
      funext p
      rw [Pi.add_apply, ← hstep]
      ring
    exact hsum ▸ R.stoichSubspace.add_mem ih (Submodule.subset_span ⟨u, rfl⟩)

end ReactionNetworks

structure ModelAssumptions (P T : Type*) [Fintype P] [Fintype T] where
  net : Net P T
  initial : Marking P
  finalMarking : Marking P
  sequence : List T
  execution : Fires net initial sequence finalMarking
  weight : P → ℤ
  invariant : IsPInvariant net weight

theorem modelAssumptions_bridge [DecidableEq T] (A : ModelAssumptions P T) :
    signedMarking A.finalMarking =
        signedMarking A.initial + (incidence A.net).mulVec (firingCount A.sequence) ∧
      dotProduct A.weight (signedMarking A.finalMarking) =
        dotProduct A.weight (signedMarking A.initial) :=
  ⟨fires_stateEquation A.execution, pInvariant_conserved A.invariant ⟨A.sequence, A.execution⟩⟩

end ChemPaperLib.Composition.PetriNet

namespace ChemPaperLib.Composition.PetriNet

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions Unit Unit) :=
  ⟨⟨⟨0, 0⟩, 0, 0, [], .nil _, 0, by simp [IsPInvariant]⟩⟩

end ChemPaperLib.Composition.PetriNet
