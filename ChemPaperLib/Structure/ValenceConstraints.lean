import ChemPaperLib.Structure.DegreeSequences
import ChemPaperLib.Structure.MolecularGraph

/-! # Coordination number, degree bounds and molecular formula constraints

Reference: N. Trinajstić, *Chemical Graph Theory*, 2nd ed. (1992), Ch. 2.

## ModelAssumptions

A finite simple graph records the heavy atoms and their σ bonds. Each vertex
has a prescribed neutral valence. For single bonds its coordination number is
its degree, bounded by that valence. Implicit hydrogens fill the unused valences.
The carbon specialization uses valence four. For the organic formula the labels
C, N, O and X have valences 4, 3, 2 and 1. Each additional bond order consumes
one valence at each endpoint. The cycle and DBE formulas assume connectivity.
-/

namespace ChemPaperLib.Structure.ValenceConstraints

open Finset DegreeSequences
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Local coordination bounds in a single-bonded skeleton. -/
structure ModelAssumptions (valence : V → ℕ) : Prop where
  degree_le : ∀ v, degreeSequence G v ≤ valence v

/-- Complete each heavy atom to its assigned valence with hydrogen. -/
def implicitHydrogens (valence : V → ℕ) : ℕ :=
  ∑ v, (valence v - degreeSequence G v)

theorem handshaking : ∑ v, degreeSequence G v = 2 * G.edgeFinset.card :=
  degreeSum_eq_twice_edges G

theorem carbon_maxDegree_le_four (h : ModelAssumptions G (fun _ => 4)) :
    G.maxDegree ≤ 4 :=
  G.maxDegree_le_of_forall_degree_le 4 h.degree_le

/-- Every single bond uses two units of valence, one at each endpoint. -/
theorem valence_balance {valence : V → ℕ} (h : ModelAssumptions G valence) :
    implicitHydrogens G valence + 2 * G.edgeFinset.card = ∑ v, valence v := by
  rw [implicitHydrogens, ← handshaking, ← sum_add_distrib]
  exact sum_congr rfl fun v _ => Nat.sub_add_cancel (h.degree_le v)

theorem implicitHydrogens_eq {valence : V → ℕ} (h : ModelAssumptions G valence) :
    implicitHydrogens G valence = (∑ v, valence v) - 2 * G.edgeFinset.card := by
  have := valence_balance G h
  omega

private theorem carbon_balance (h : ModelAssumptions G (fun _ => 4)) :
    implicitHydrogens G (fun _ => 4) + 2 * G.edgeFinset.card = 4 * Fintype.card V := by
  simpa [mul_comm] using valence_balance G h

theorem carbon_edge_bound (h : ModelAssumptions G (fun _ => 4)) :
    G.edgeFinset.card ≤ 2 * Fintype.card V := by
  have := carbon_balance G h
  omega

theorem carbon_hydrogens_even (h : ModelAssumptions G (fun _ => 4)) :
    Even (implicitHydrogens G (fun _ => 4)) := by
  have := carbon_balance G h
  rw [Nat.even_iff]
  omega

theorem tree_edge_count (h : G.IsTree) : G.edgeFinset.card + 1 = Fintype.card V :=
  h.card_edgeFinset

theorem alkane_formula (h : ModelAssumptions G (fun _ => 4)) (ht : G.IsTree) :
    implicitHydrogens G (fun _ => 4) = 2 * Fintype.card V + 2 := by
  have := tree_edge_count G ht
  have := carbon_balance G h
  omega

/-- The number of independent cycles in a connected skeleton. -/
def connectedCycleRank : ℕ := G.edgeFinset.card + 1 - Fintype.card V

theorem connected_vertex_bound (hc : G.Connected) :
    Fintype.card V ≤ G.edgeFinset.card + 1 := by
  simpa only [Nat.card_eq_fintype_card, G.edgeFinset_card] using
    hc.card_vert_le_card_edgeSet_add_one

theorem connectedCycleRank_eq_cycleRank (hc : G.Connected) :
    (connectedCycleRank G : ℤ) = MolecularGraph.cycleRank G := by
  have hcomp := G.card_connectedComponent_eq_one_iff.mpr hc
  rw [Nat.card_eq_fintype_card] at hcomp
  rw [connectedCycleRank, Nat.cast_sub (connected_vertex_bound G hc),
    MolecularGraph.cycleRank, hcomp]
  push_cast
  omega

theorem connectedCycleRank_zero_iff_tree (hc : G.Connected) :
    connectedCycleRank G = 0 ↔ G.IsTree := by
  unfold connectedCycleRank
  have := connected_vertex_bound G hc
  constructor
  · intro hz
    apply MolecularGraph.isTree_of_connected_and_card G hc
    simpa only [Nat.card_eq_fintype_card, ← G.edgeFinset_card] using
      (show G.edgeFinset.card + 1 = Fintype.card V by omega)
  · intro ht
    rw [tree_edge_count G ht, Nat.sub_self]

theorem carbon_hydrogens_add_twice_rank (h : ModelAssumptions G (fun _ => 4))
    (hc : G.Connected) :
    implicitHydrogens G (fun _ => 4) + 2 * connectedCycleRank G = 2 * Fintype.card V + 2 := by
  have := carbon_balance G h
  have := connected_vertex_bound G hc
  unfold connectedCycleRank
  omega

theorem carbon_hydrogens_of_rank (h : ModelAssumptions G (fun _ => 4)) (hc : G.Connected) :
    implicitHydrogens G (fun _ => 4) = 2 * Fintype.card V + 2 - 2 * connectedCycleRank G := by
  have := carbon_hydrogens_add_twice_rank G h hc
  omega

/-- Heavy-atom labels in the neutral, closed-shell organic valence model. -/
inductive OrganicAtom
  | carbon | nitrogen | oxygen | halogen
  deriving DecidableEq

def OrganicAtom.valence : OrganicAtom → ℕ
  | .carbon => 4
  | .nitrogen => 3
  | .oxygen => 2
  | .halogen => 1

def atomCount (atom : V → OrganicAtom) (kind : OrganicAtom) : ℕ :=
  (univ.filter fun v => atom v = kind).card

/-- Additional bond orders incident at a vertex, above the σ skeleton. -/
def incidentExcess (extra : Sym2 V → ℕ) (v : V) : ℕ :=
  ∑ e ∈ G.edgeFinset, if v ∈ e.toFinset then extra e else 0

theorem sum_incidentExcess (extra : Sym2 V → ℕ) :
    ∑ v, incidentExcess G extra v = 2 * ∑ e ∈ G.edgeFinset, extra e := by
  unfold incidentExcess
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro e he
  have endpoints : univ.filter (fun v => v ∈ e.toFinset) = e.toFinset := by
    ext v
    exact mem_filter.trans (and_iff_right (mem_univ v))
  rw [← sum_filter, endpoints, sum_const, smul_eq_mul, G.card_toFinset_mem_edgeFinset ⟨e, he⟩]

/-- Each atom has enough valence for all its heavy-atom bond orders. -/
structure OrganicModelAssumptions (atom : V → OrganicAtom) (extra : Sym2 V → ℕ) : Prop where
  bondOrder_le : ∀ v, degreeSequence G v + incidentExcess G extra v ≤ (atom v).valence

def organicHydrogens (atom : V → OrganicAtom) (extra : Sym2 V → ℕ) : ℕ :=
  ∑ v, ((atom v).valence - (degreeSequence G v + incidentExcess G extra v))

/-- DBE counts independent rings plus units of bond order beyond single bonds. -/
def degreeOfUnsaturation (extra : Sym2 V → ℕ) : ℕ :=
  connectedCycleRank G + ∑ e ∈ G.edgeFinset, extra e

private theorem organic_valence_sum (atom : V → OrganicAtom) :
    (∑ v, (atom v).valence) + atomCount atom .halogen =
      2 * Fintype.card V + 2 * atomCount atom .carbon + atomCount atom .nitrogen := by
  have localCount (v : V) : (atom v).valence + (if atom v = .halogen then 1 else 0) =
      2 + (if atom v = .carbon then 2 else 0) + (if atom v = .nitrogen then 1 else 0) := by
    cases atom v <;> decide
  simpa [sum_add_distrib, sum_ite, atomCount, mul_comm] using
    (sum_congr rfl fun v (_ : v ∈ univ) => localCount v)

theorem organic_formula_balance (atom : V → OrganicAtom) (extra : Sym2 V → ℕ)
    (h : OrganicModelAssumptions G atom extra) (hc : G.Connected) :
    2 * degreeOfUnsaturation G extra + organicHydrogens G atom extra + atomCount atom .halogen =
      2 * atomCount atom .carbon + 2 + atomCount atom .nitrogen := by
  have hv : organicHydrogens G atom extra + (∑ v, (degreeSequence G v + incidentExcess G extra v)) =
      ∑ v, (atom v).valence := by
    rw [organicHydrogens, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => Nat.sub_add_cancel (h.bondOrder_le v)
  rw [sum_add_distrib, handshaking, sum_incidentExcess] at hv
  have := organic_valence_sum atom
  have := connected_vertex_bound G hc
  unfold degreeOfUnsaturation connectedCycleRank
  omega

theorem twice_dbe_eq (atom : V → OrganicAtom) (extra : Sym2 V → ℕ)
    (h : OrganicModelAssumptions G atom extra) (hc : G.Connected) :
    2 * degreeOfUnsaturation G extra = 2 * atomCount atom .carbon + 2 + atomCount atom .nitrogen
      - organicHydrogens G atom extra - atomCount atom .halogen := by
  have := organic_formula_balance G atom extra h hc
  omega

theorem nitrogen_rule (atom : V → OrganicAtom) (extra : Sym2 V → ℕ)
    (h : OrganicModelAssumptions G atom extra) (hc : G.Connected) :
    Odd (atomCount atom .nitrogen) ↔ Odd (organicHydrogens G atom extra + atomCount atom .halogen) := by
  have := organic_formula_balance G atom extra h hc
  simp only [Nat.odd_iff]
  omega

end

theorem modelAssumptions_nonempty :
    Nonempty (ModelAssumptions (⊥ : SimpleGraph (Fin 1)) (fun _ => 4)) :=
  ⟨⟨fun v => by simp [degreeSequence]⟩⟩

end ChemPaperLib.Structure.ValenceConstraints
