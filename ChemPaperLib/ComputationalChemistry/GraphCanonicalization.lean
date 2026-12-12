import ChemPaperLib.Structure.MolecularGraph
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Encodable.Basic
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.Ring
import Std.Data.String.ToNat

/-! # Molecular graph canonicalisation and colour refinement

Atom labels and positive bond labels are natural numbers; zero denotes a missing
bond. The exhaustive canonical string and the polynomial refinement procedure
serve different purposes. Cross-graph colours are compared on a disjoint union.
-/

namespace ChemPaperLib.ComputationalChemistry.GraphCanonicalization

open Finset

variable {V W : Type*} {n m : Nat}

/-- The diagonal and symmetry laws describe a labelled simple skeleton. -/
structure Molecule (V : Type*) where
  atom : V → Nat
  bond : V → V → Nat
  symm : ∀ x y, bond x y = bond y x
  loop : ∀ x, bond x x = 0

def Molecule.skeleton (G : Molecule V) : SimpleGraph V where
  Adj x y := G.bond x y ≠ 0
  symm := ⟨fun x y h => by rwa [← G.symm x y]⟩
  loopless := ⟨fun x => not_not_intro (G.loop x)⟩

/-- An isomorphism preserves every atom and bond label. -/
structure Iso (G : Molecule V) (H : Molecule W) extends V ≃ W where
  atom_eq : ∀ x, G.atom x = H.atom (toEquiv x)
  bond_eq : ∀ x y, G.bond x y = H.bond (toEquiv x) (toEquiv y)

def Isomorphic (G : Molecule V) (H : Molecule W) := Nonempty (Iso G H)

private def rows (G : Molecule (Fin n)) (p : Equiv.Perm (Fin n)) :=
  List.ofFn fun i => (G.atom (p i), List.ofFn fun j => G.bond (p i) (p j))

private def codes (G : Molecule (Fin n)) : Finset Nat :=
  univ.image fun p => Encodable.encode (rows G p)

private theorem codes_nonempty (G : Molecule (Fin n)) : (codes G).Nonempty :=
  ⟨_, mem_image.mpr ⟨Equiv.refl _, mem_univ _, rfl⟩⟩

/-- Write the least of the encoded labelled adjacency tables in decimal. -/
def canonicalString (G : Molecule (Fin n)) : String :=
  ((codes G).min' (codes_nonempty G)).repr

private theorem rows_match {G : Molecule (Fin n)} {H : Molecule (Fin m)}
    {p : Equiv.Perm (Fin n)} {q : Equiv.Perm (Fin m)} (h : rows G p = rows H q) :
    Isomorphic G H := by
  obtain rfl : n = m := by simpa [rows] using congrArg List.length h
  have ht := List.ofFn_injective h
  refine ⟨{ toEquiv := p.symm.trans q, atom_eq := ?_, bond_eq := ?_ }⟩
  · intro x
    simpa using congrArg Prod.fst (congrFun ht (p.symm x))
  · intro x y
    have hr := congrArg Prod.snd (congrFun ht (p.symm x))
    simpa using congrFun (List.ofFn_injective hr) (p.symm y)

theorem canonicalString_invariant {G : Molecule (Fin n)} {H : Molecule (Fin m)}
    (e : Iso G H) : canonicalString G = canonicalString H := by
  obtain rfl : n = m := by simpa using Fintype.card_congr e.toEquiv
  have hr (p : Equiv.Perm (Fin n)) : rows G p = rows H (p.trans e.toEquiv) := by
    simp [rows, ← e.atom_eq, ← e.bond_eq]
  have h : codes G = codes H := by
    ext k
    simp only [codes, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, congrArg Encodable.encode (hr p).symm⟩
    · rintro ⟨q, rfl⟩
      have hq : (q.trans e.toEquiv.symm).trans e.toEquiv = q := Equiv.ext (by simp)
      exact ⟨_, congrArg Encodable.encode ((hr _).trans (congrArg (rows H) hq))⟩
  simp [canonicalString, h]

theorem canonicalString_eq_iff {G : Molecule (Fin n)} {H : Molecule (Fin m)} :
    canonicalString G = canonicalString H ↔ Isomorphic G H := by
  constructor
  · intro h
    have he := Nat.repr_injective h
    obtain ⟨p, _, hp⟩ := mem_image.mp ((codes G).min'_mem (codes_nonempty G))
    obtain ⟨q, _, hq⟩ := mem_image.mp ((codes H).min'_mem (codes_nonempty H))
    exact rows_match (Encodable.encode_injective (hp.trans (he.trans hq.symm)))
  · rintro ⟨e⟩
    exact canonicalString_invariant e

def isomorphic? (G : Molecule (Fin n)) (H : Molecule (Fin m)) : Bool :=
  canonicalString G == canonicalString H

theorem isomorphism_decision_correct (G : Molecule (Fin n)) (H : Molecule (Fin m)) :
    isomorphic? G H = true ↔ Isomorphic G H := by simp [isomorphic?, canonicalString_eq_iff]

/-- The two components retain their labels and have no cross bonds. -/
def joint (G : Molecule V) (H : Molecule W) : Molecule (V ⊕ W) where
  atom := Sum.elim G.atom H.atom
  bond
    | .inl x, .inl y => G.bond x y
    | .inr x, .inr y => H.bond x y
    | _, _ => 0
  symm x y := by cases x <;> cases y <;> simp [G.symm, H.symm]
  loop x := by cases x <;> simp [G.loop, H.loop]

variable [Fintype V] [DecidableEq V]

/-- One cell of a neighbour histogram, indexed by a bond and an old colour representative. -/
def neighbours (G : Molecule V) (R : Finset (V × V)) (x : V) (b : Nat) (z : V) :=
  univ.filter fun y => G.bond x y ≠ 0 ∧ G.bond x y = b ∧ (y,z) ∈ R

/-- Value and work in a full scan with indexed bond and colour tables. -/
private structure Charged (A : Type) where
  result : A
  work : Nat

private def every (f : V → Charged Bool) : Charged Bool :=
  ⟨decide (∀ i, (f i).result = true), 1 + ∑ i, (1 + (f i).work)⟩

/-- One counter initialisation and one loop step and accumulation per entry. -/
private def tally (f : V → Charged Bool) : Charged Nat :=
  ⟨∑ i, if (f i).result then 1 else 0, 1 + ∑ i, (2 + (f i).work)⟩

private def countCell (G : Molecule V) (old : V → V → Bool) (x : V) (label : Nat) (z : V) :=
  tally fun i =>
    let b := G.bond x i
    -- Two reads, two equality tests and two Boolean conjunctions.
    ⟨(b != 0) && (b == label) && old i z, 6⟩

private def cellCompare (G : Molecule V) (old : V → V → Bool) (x y a b z : V) : Charged Bool :=
  let label := G.bond a b
  let left := countCell G old x label z
  let right := countCell G old y label z
  ⟨left.result == right.result, 2 + left.work + right.work⟩

private def comparePair (G : Molecule V) (old : V → V → Bool) (x y : V) : Charged Bool :=
  let checks := every fun a => every fun b => every fun z => cellCompare G old x y a b z
  ⟨old x y && checks.result, 2 + checks.work⟩

def refine (G : Molecule V) (R : Finset (V × V)) : Finset (V × V) :=
  univ.filter fun p => (comparePair G (fun i j => decide ((i,j) ∈ R)) p.1 p.2).result

def colours (G : Molecule V) : Nat → Finset (V × V)
  | 0 => univ.filter fun p => G.atom p.1 = G.atom p.2
  | k+1 => refine G (colours G k)

private theorem countCell_result (G : Molecule V) (R : Finset (V × V)) (x : V) (b : Nat) (z : V) :
    (countCell G (fun i j => decide ((i,j) ∈ R)) x b z).result = (neighbours G R x b z).card := by
  simp [countCell, tally, neighbours, Finset.sum_boole, and_assoc]

/-- Materialise each previous relation once for constant-time indexed lookup. -/
def denseColours (G : Molecule (Fin n)) : Nat → Vector (Vector Bool n) n
  | 0 => Vector.ofFn fun i => Vector.ofFn fun j => decide (G.atom i = G.atom j)
  | k+1 =>
    let table := denseColours G k
    Vector.ofFn fun i => Vector.ofFn fun j =>
      (comparePair G (fun x y => table[x.val][y.val]) i j).result

theorem denseColours_correct (G : Molecule (Fin n)) (k : Nat) (i j : Fin n) :
    (denseColours G k)[i.val][j.val] = decide ((i,j) ∈ colours G k) := by
  induction k generalizing i j with
  | zero => simp [colours, denseColours]
  | succ k ih =>
    simp only [denseColours, Vector.getElem_ofFn]
    simp only [ih, colours, refine, mem_filter, mem_univ, true_and, Bool.decide_eq_true]

private theorem refine_iff {G : Molecule V} {R : Finset (V × V)} {x y : V} :
    (x,y) ∈ refine G R ↔ (x,y) ∈ R ∧ ∀ a b z,
      (neighbours G R x (G.bond a b) z).card = (neighbours G R y (G.bond a b) z).card := by
  simp [refine, comparePair, every, cellCompare, countCell_result]

theorem colours_refine (G : Molecule V) (k : Nat) : colours G (k+1) ⊆ colours G k :=
  fun _ h => (refine_iff.mp h).1

theorem colours_equivalence (G : Molecule V) (k : Nat) :
    Equivalence (fun x y => (x,y) ∈ colours G k) := by
  induction k with
  | zero => simpa [colours, Equivalence] using
              (show Equivalence (fun x y => G.atom x = G.atom y) from
                ⟨fun _ => rfl, Eq.symm, Eq.trans⟩)
  | succ k ih =>
    exact ⟨fun x => refine_iff.mpr ⟨ih.refl x, fun _ _ _ => rfl⟩,
      fun h => refine_iff.mpr ⟨ih.symm (refine_iff.mp h).1,
        fun a b z => ((refine_iff.mp h).2 a b z).symm⟩,
      fun h j => refine_iff.mpr ⟨ih.trans (refine_iff.mp h).1 (refine_iff.mp j).1,
        fun a b z => ((refine_iff.mp h).2 a b z).trans ((refine_iff.mp j).2 a b z)⟩⟩

private theorem fixed_later (G : Molecule V) {k : Nat} (h : colours G (k+1) = colours G k)
    (d : Nat) : colours G (k+d) = colours G k := by
  induction d with
  | zero => rfl
  | succ d ih => exact (congrArg (refine G) ih).trans h

/-- A strict refinement removes at least one ordered pair. -/
theorem colours_stabilize (G : Molecule V) (d : Nat) :
    colours G (Fintype.card V ^ 2 + d) = colours G (Fintype.card V ^ 2) := by
  let N := Fintype.card V ^ 2
  obtain ⟨k, hk, he⟩ : ∃ k ≤ N, colours G (k+1) = colours G k := by
    by_contra! hf
    have drop (k : Nat) (hk : k ≤ N+1) : (colours G k).card + k ≤ N := by
      induction k with
      | zero =>
        simpa [N, pow_two] using card_le_univ (colours G 0)
      | succ k ih =>
        have := card_lt_card (ssubset_of_subset_of_ne (colours_refine G k) (hf k (by omega)))
        have := ih (by omega)
        omega
    have := drop (N+1) le_rfl
    omega
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hk
  change colours G (N+d) = colours G N
  rw [hl, Nat.add_assoc, fixed_later G he, fixed_later G he]

def stable (G : Molecule V) := colours G (Fintype.card V ^ 2)

private theorem stable_fixed (G : Molecule V) : refine G (stable G) = stable G :=
  colours_stabilize G 1

/-- Cost of initial atom comparisons and of writing every entry of each successive table. -/
def refinementWork (G : Molecule V) : Nat → Nat
  | 0 => ∑ _p : V × V, (4 : Nat)
  | k+1 => refinementWork G k + ∑ p : V × V,
      (1 + (comparePair G (fun i j => decide ((i,j) ∈ colours G k)) p.1 p.2).work)

theorem refinement_polynomial_work (G : Molecule V) :
    let N := Fintype.card V
    refinementWork G (N^2) =
      4*N^2 + N^4 * (4 + N*(2 + N*(2 + N*(5 + 16*N)))) := by
  let N := Fintype.card V
  have h (k : Nat) : refinementWork G k =
      4*N^2 + k*N^2*(4 + N*(2 + N*(2 + N*(5 + 16*N)))) := by
    induction k with
    | zero => simp [refinementWork, N]; ring
    | succ k ih =>
      simp [refinementWork, comparePair, every, cellCompare, countCell, tally, ih, N]
      ring
  dsimp only
  rw [h]
  dsimp [N]
  ring

theorem automorphism_same_colour (G : Molecule V) (e : Iso G G) (k : Nat) (x : V) :
    (x, e.toEquiv x) ∈ colours G k := by
  induction k generalizing x with
  | zero => simpa [colours] using e.atom_eq x
  | succ k ih =>
    refine refine_iff.mpr ⟨ih x, fun a b z => card_equiv e.toEquiv fun i => ?_⟩
    have eqv := colours_equivalence G k
    have hi : (i,z) ∈ colours G k ↔ (e.toEquiv i,z) ∈ colours G k :=
      ⟨eqv.trans (eqv.symm (ih i)), fun h => eqv.trans (ih i) h⟩
    simp [neighbours, e.bond_eq x i, hi]

variable [Fintype W] [DecidableEq W]

private def exchange {G : Molecule V} {H : Molecule W} (e : Iso G H) :
    Iso (joint G H) (joint G H) where
  toEquiv := (Equiv.sumCongr e.toEquiv e.symm).trans (Equiv.sumComm _ _)
  atom_eq x := by cases x <;> simp [joint, e.atom_eq]
  bond_eq x y := by cases x <;> cases y <;> simp [joint, e.bond_eq]

def colourClass (R : Finset (V × V)) (x : V) : Finset V := univ.filter fun y => (x,y) ∈ R

private theorem class_eq {R : Finset (V × V)} (h : Equivalence (fun x y => (x,y) ∈ R))
    {x y : V} : colourClass R x = colourClass R y ↔ (x,y) ∈ R := by
  constructor
  · intro he
    have hy : y ∈ colourClass R y := by simp [colourClass, h.refl y]
    rw [← he] at hy
    simpa [colourClass] using hy
  · intro hxy
    ext z
    simp only [colourClass, mem_filter, mem_univ, true_and]
    exact ⟨h.trans (h.symm hxy), h.trans hxy⟩

/-- Compare multiplicities of joint colour classes across the two components. -/
def HistAgree (G : Molecule V) (H : Molecule W) (k : Nat) : Prop :=
  let c := colourClass (colours (joint G H) k)
  ∀ C, (univ.filter fun x : V => c (.inl x) = C).card =
       (univ.filter fun y : W => c (.inr y) = C).card

theorem histogram_invariant {G : Molecule V} {H : Molecule W} (e : Iso G H) (k : Nat) :
    HistAgree G H k := by
  intro C
  apply card_equiv e.toEquiv
  intro i
  have hc := (class_eq (colours_equivalence (joint G H) k)).mpr
    (automorphism_same_colour _ (exchange e) k (.inl i))
  change colourClass (colours (joint G H) k) (.inl i) =
    colourClass (colours (joint G H) k) (.inr (e.toEquiv i)) at hc
  simp [hc]

theorem histogram_mismatch_not_isomorphic {G : Molecule V} {H : Molecule W} {k : Nat}
    (h : ¬HistAgree G H k) : ¬Isomorphic G H :=
  fun ⟨e⟩ => h (histogram_invariant e k)

private theorem exists_matching {G : Molecule V} {H : Molecule W} {k : Nat}
    (h : HistAgree G H k) :
    ∃ e : V ≃ W, ∀ v, (Sum.inl v, Sum.inr (e v)) ∈ colours (joint G H) k := by
  classical
  let c := colourClass (colours (joint G H) k)
  have fibres (C) : Nonempty ({x : V // c (.inl x) = C} ≃ {y : W // c (.inr y) = C}) := by
    apply Fintype.card_eq.mp
    simpa [Fintype.card_subtype] using h C
  let f := fun C => (fibres C).some
  exact ⟨Equiv.ofFiberEquiv f, fun v => (class_eq (colours_equivalence _ _)).mp
    (Equiv.ofFiberEquiv_map f v).symm⟩

omit [Fintype V] [DecidableEq V] in
private theorem closed_walk {T : SimpleGraph V} {s : Finset V}
    (closed : ∀ x ∈ s, ∀ y, T.Adj x y → y ∈ s) {x y : V} (p : T.Walk x y) :
    x ∈ s → y ∈ s := by
  induction p with
  | nil => exact id
  | cons h _ ih => exact fun hx => ih (closed _ hx _ h)

omit [Fintype W] [DecidableEq W] in
/-- An outside vertex cannot attach twice to an embedded connected subtree. -/
private theorem unique_attachment {U : Type*} {T : SimpleGraph U} {K : SimpleGraph W}
    (hc : T.Connected) (ha : K.IsAcyclic) (f : T →g K) (hf : Function.Injective f)
    {v : W} (out : ∀ i, f i ≠ v) {i j : U} (hi : K.Adj (f i) v) (hj : K.Adj (f j) v) :
    i = j := by
  classical
  by_contra ne
  obtain ⟨p, hp⟩ := hc.exists_isPath i j
  let q : K.Walk (f i) (f j) := .cons hi (.cons hj.symm .nil)
  have hq : q.IsPath := by
    simp [q, SimpleGraph.Walk.cons_isPath_iff, hi.ne, hj.ne.symm, hf.ne ne]
  have he := congrArg Subtype.val
    ((ha.subsingleton_path (f i) (f j)).elim ⟨p.map f, hp.map hf⟩ ⟨q, hq⟩)
  change p.map f = q at he
  have hv : v ∈ (p.map f).support := by rw [he]; simp [q]
  simp [SimpleGraph.Walk.support_map, out] at hv

private theorem left_cell (G : Molecule V) (H : Molecule W) (R : Finset ((V ⊕ W) × (V ⊕ W)))
    (u : V) (b : Nat) (z : V ⊕ W) :
    (neighbours (joint G H) R (.inl u) b z).card =
    (univ.filter fun i : V => G.bond u i ≠ 0 ∧ G.bond u i = b ∧ (Sum.inl i,z) ∈ R).card := by
  rw [← card_map (Function.Embedding.inl : V ↪ V ⊕ W)]
  congr 1
  apply Finset.ext
  intro i
  unfold neighbours
  rw [Finset.mem_filter]
  cases i <;> simp [joint]

private theorem right_cell (G : Molecule V) (H : Molecule W) (R : Finset ((V ⊕ W) × (V ⊕ W)))
    (u : W) (b : Nat) (z : V ⊕ W) :
    (neighbours (joint G H) R (.inr u) b z).card =
    (univ.filter fun i : W => H.bond u i ≠ 0 ∧ H.bond u i = b ∧ (Sum.inr i,z) ∈ R).card := by
  rw [← card_map (Function.Embedding.inr : W ↪ V ⊕ W)]
  congr 1
  apply Finset.ext
  intro i
  unfold neighbours
  rw [Finset.mem_filter]
  cases i <;> simp [joint]

private def Matches (G : Molecule V) (H : Molecule W) (e : V ≃ W) :=
  ∀ i, (Sum.inl i, Sum.inr (e i)) ∈ stable (joint G H)

private def AgreesOn (G : Molecule V) (H : Molecule W) (e : V ≃ W) (s : Finset V) :=
  ∀ x ∈ s, ∀ y ∈ s, G.bond x y = H.bond (e x) (e y)

/-- Subtract already used neighbours from two equal histogram cells. -/
private theorem free_neighbour {G : Molecule V} {H : Molecule W} {e : V ≃ W} {s : Finset V}
    (hm : Matches G H e) (hs : AgreesOn G H e s) {u v : V} (hu : u ∈ s) (hv : v ∉ s)
    (edge : G.bond u v ≠ 0) :
    ∃ w ∉ s, G.bond u v = H.bond (e u) (e w) ∧
      (Sum.inl v, Sum.inr (e w)) ∈ stable (joint G H) := by
  let J := joint G H
  let R := stable J
  have eqv := colours_equivalence J (Fintype.card (V ⊕ W)^2)
  change Equivalence (fun x y => (x,y) ∈ R) at eqv
  have step : (Sum.inl u, Sum.inr (e u)) ∈ refine J R := by
    rw [stable_fixed]; exact hm u
  have counts := (refine_iff.mp step).2 (.inl u) (.inl v) (.inl v)
  rw [left_cell, right_cell] at counts
  let A := univ.filter fun i : V => G.bond u i ≠ 0 ∧ G.bond u i = G.bond u v ∧
    (Sum.inl i, Sum.inl v) ∈ R
  let B := univ.filter fun i : V => H.bond (e u) (e i) ≠ 0 ∧ H.bond (e u) (e i) = G.bond u v ∧
    (Sum.inr (e i), Sum.inl v) ∈ R
  have hcard : A.card = B.card := counts.trans (card_equiv e.symm (by simp [B, J, joint]))
  have hvA : v ∈ A := by simp [A, edge, eqv.refl]
  obtain ⟨w, hw, hout⟩ : ∃ w ∈ B, w ∉ s := by
    by_contra! h
    have sub : B ⊆ A.erase v := by
      intro i hi
      have his := h i hi
      have facts := (mem_filter.mp hi).2
      refine mem_erase.mpr ⟨ne_of_mem_of_not_mem his hv, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      exact ⟨hs u hu i his ▸ facts.1, (hs u hu i his).trans facts.2.1,
        eqv.trans (hm i) facts.2.2⟩
    have := card_le_card sub
    have := card_erase_lt_of_mem hvA
    omega
  exact ⟨w, hout, (mem_filter.mp hw).2.2.1.symm, eqv.symm (mem_filter.mp hw).2.2.2⟩

/-- Extend an isomorphism of induced subtrees by one matched boundary bond. -/
private theorem grow {G : Molecule V} {H : Molecule W} (tg : G.skeleton.IsTree)
    (th : H.skeleton.IsTree) {e : V ≃ W} {s : Finset V} (hc : (G.skeleton.induce (s : Set V)).Connected)
    (hm : Matches G H e) (hs : AgreesOn G H e s) (hne : s ≠ univ) :
    ∃ v ∉ s, (G.skeleton.induce ((insert v s : Finset V) : Set V)).Connected ∧
      ∃ e' : V ≃ W, Matches G H e' ∧ AgreesOn G H e' (insert v s) := by
  obtain ⟨u, hu, v, edge, hv⟩ : ∃ u ∈ s, ∃ v, G.skeleton.Adj u v ∧ v ∉ s := by
    by_contra! h
    obtain ⟨⟨r, hr⟩⟩ := hc.nonempty
    exact hne (eq_univ_of_forall fun i => closed_walk h (tg.connected r i).some hr)
  obtain ⟨w, hw, hb, heq⟩ := free_neighbour hm hs hu hv edge
  let f : V ≃ W := (Equiv.swap v w).trans e
  have fs (x) (hx : x ∈ s) : f x = e x := by
    simp [f, Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hx hv) (ne_of_mem_of_not_mem hx hw)]
  have fv : f v = e w := by simp [f]
  have eqv := colours_equivalence (joint G H) (Fintype.card (V ⊕ W)^2)
  refine ⟨v, hv, ?_, f, ?_, ?_⟩
  · have hc1 : (G.skeleton.induce ({v} : Set V)).Preconnected := .of_subsingleton
    have key : ((insert v s : Finset V) : Set V) = (s : Set V) ∪ {v} := by ext; simp
    rw [key]
    exact G.skeleton.connected_induce_union hc.preconnected hc1 hu
      (Set.mem_singleton v) edge
  · intro x
    by_cases hx : x = v
    · simpa [hx, fv] using heq
    by_cases hw' : x = w
    · subst x
      have h' := eqv.trans (hm w) (eqv.trans (eqv.symm heq) (hm v))
      simpa only [stable, f, Equiv.trans_apply, Equiv.swap_apply_right] using h'
    · simpa [f, Equiv.swap_apply_of_ne_of_ne hx hw'] using hm x
  · let g := SimpleGraph.Embedding.induce (G := G.skeleton) (s : Set V)
    let j : G.skeleton.induce (s : Set V) →g H.skeleton :=
      ⟨fun i => e i, fun {i k} hik => by
        change H.bond (e i) (e k) ≠ 0
        rw [← hs i i.property k k.property]
        exact hik⟩
    have fresh (x) (hx : x ∈ s) : G.bond x v = H.bond (e x) (e w) := by
      by_cases hxu : x = u
      · simpa [hxu] using hb
      have hxg : ¬G.skeleton.Adj x v := fun hadj =>
        hxu (congrArg Subtype.val (unique_attachment hc tg.isAcyclic g.toHom Subtype.val_injective
          (fun i => ne_of_mem_of_not_mem i.property hv) (i := ⟨x,hx⟩) (j := ⟨u,hu⟩) hadj edge))
      have edge' : H.skeleton.Adj (e u) (e w) := by
        change H.bond (e u) (e w) ≠ 0
        rwa [← hb]
      have hxh : ¬H.skeleton.Adj (e x) (e w) := fun hadj =>
        hxu (congrArg Subtype.val (unique_attachment hc th.isAcyclic j
          (e.injective.comp Subtype.val_injective) (fun i => e.injective.ne (ne_of_mem_of_not_mem i.property hw))
          (i := ⟨x,hx⟩) (j := ⟨u,hu⟩) hadj edge'))
      exact (not_not.mp hxg).trans (not_not.mp hxh).symm
    intro x hx y hy
    rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
    · simp [G.loop, H.loop]
    · rw [G.symm, H.symm, fs y hy', fv]; exact fresh y hy'
    · rw [fs x hx', fv]; exact fresh x hx'
    · rw [fs x hx', fs y hy']; exact hs x hx' y hy'

private theorem colours_preserve_atoms (G : Molecule V) (k : Nat) {x y : V} (h : (x,y) ∈ colours G k) :
    G.atom x = G.atom y := by
  induction k with
  | zero => simpa [colours] using h
  | succ k ih => exact ih (colours_refine G k h)

/-- In trees, stable colour multiplicities suffice to reconstruct a labelled isomorphism. -/
theorem tree_histogram_iff {G : Molecule V} {H : Molecule W} (tg : G.skeleton.IsTree)
    (th : H.skeleton.IsTree) :
    HistAgree G H (Fintype.card (V ⊕ W)^2) ↔ Isomorphic G H := by
  classical
  refine ⟨fun h => ?_, fun ⟨e⟩ => histogram_invariant e _⟩
  obtain ⟨e, he⟩ := exists_matching h
  let good (s : Finset V) : Prop := (G.skeleton.induce (s : Set V)).Connected ∧
    ∃ f : V ≃ W, Matches G H f ∧ AgreesOn G H f s
  let r := tg.connected.nonempty.some
  have one : good {r} := by
    refine ⟨?_, e, he, ?_⟩
    · rw [Finset.coe_singleton]
      exact .of_subsingleton
    · intro x hx y hy
      obtain rfl := mem_singleton.mp hx
      obtain rfl := mem_singleton.mp hy
      rw [G.loop, H.loop]
  obtain ⟨s, hs, hmax⟩ := exists_max_image (univ.filter good) Finset.card
    ⟨_, mem_filter.mpr ⟨mem_univ _, one⟩⟩
  obtain ⟨hc, f, hm, hag⟩ := (mem_filter.mp hs).2
  obtain rfl : s = univ := by
    by_contra ne
    obtain ⟨v, hv, hcon, f', hm', hag'⟩ := grow tg th hc hm hag ne
    have le := hmax (insert v s) (mem_filter.mpr ⟨mem_univ _, hcon, f', hm', hag'⟩)
    simp [card_insert_of_notMem hv] at le
  exact ⟨{ toEquiv := f, atom_eq := fun i => colours_preserve_atoms _ _ (hm i),
           bond_eq := fun x y => hag x (mem_univ _) y (mem_univ _) }⟩

/-- Uniformly labelled graphs of a common degree have no colour split at any depth. -/
theorem regular_colours_uniform (G : Molecule V) (atom bond degree : Nat)
    (ha : ∀ i, G.atom i = atom) (hb : ∀ i j, G.bond i j = 0 ∨ G.bond i j = bond)
    (hd : ∀ i, (univ.filter fun j => G.bond i j ≠ 0).card = degree) (k : Nat) :
    colours G k = univ := by
  induction k with
  | zero => simp [colours, ha]
  | succ k ih =>
    apply eq_univ_of_forall
    rintro ⟨x,y⟩
    apply refine_iff.mpr
    rw [ih]
    refine ⟨mem_univ _, fun a b z => ?_⟩
    by_cases he : G.bond a b = 0
    · simp [neighbours, he]
    · have he' := (hb a b).resolve_left he
      have cell (u : V) : neighbours G univ u (G.bond a b) z =
          univ.filter fun j => G.bond u j ≠ 0 := by
        ext j
        simp only [neighbours, mem_filter, mem_univ, true_and, and_true, and_iff_left_iff_imp]
        exact fun h => ((hb u j).resolve_left h).trans he'.symm
      rw [cell, cell, hd, hd]

/-- Two cubic graphs on an eight-cycle. The first has a triangle at vertex zero. -/
private def fixture (triangle : Bool) : Molecule (Fin 8) where
  atom _ := 6
  bond i j :=
    if i = j then 0 else if (i.val + 1) % 8 = j.val ∨ (j.val + 1) % 8 = i.val ∨
      (if triangle then (min i j, max i j) ∈ ([(0,2),(1,5),(3,6),(4,7)] : List (Fin 8 × Fin 8))
       else (i.val + 4) % 8 = j.val ∨ (j.val + 4) % 8 = i.val) then 1 else 0
  symm := by cases triangle <;> decide
  loop := by simp

private theorem fixture_connected (t : Bool) : (fixture t).skeleton.Connected := by
  apply (SimpleGraph.connected_pathGraph_add_one 7).mono
  intro i j h
  have sub : ∀ (t : Bool) (i j : Fin 8), (i.val+1 = j.val ∨ j.val+1 = i.val) →
      (fixture t).bond i j ≠ 0 := by decide
  exact sub t i j (SimpleGraph.pathGraph_adj.mp h)

private def TriangleAt (G : Molecule V) (x : V) : Prop :=
  ∃ y z, G.bond x y ≠ 0 ∧ G.bond y z ≠ 0 ∧ G.bond z x ≠ 0

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
private theorem triangle_transport {G : Molecule V} {H : Molecule W} (e : Iso G H) {x : V}
    (h : TriangleAt G x) : TriangleAt H (e.toEquiv x) := by
  obtain ⟨y,z,hxy,hyz,hzx⟩ := h
  exact ⟨e.toEquiv y, e.toEquiv z, by rwa [← e.bond_eq], by rwa [← e.bond_eq],
    by rwa [← e.bond_eq]⟩

private theorem example_uniform (k : Nat) : colours (fixture true) k = univ :=
  regular_colours_uniform _ 6 1 3 (by decide) (by decide) (by decide) k

/-- A connected example where the orbit partition strictly refines the stable colours. -/
theorem stable_colour_strictly_coarser_than_orbits :
    ∃ (G : Molecule (Fin 8)) (x y : Fin 8), G.skeleton.Connected ∧
      (x,y) ∈ stable G ∧ ¬∃ e : Iso G G, e.toEquiv x = y := by
  refine ⟨fixture true, 0, 7, fixture_connected _, by simp [stable, example_uniform], ?_⟩
  rintro ⟨e, he⟩
  have ht := triangle_transport e (x := 0) (by unfold TriangleAt; decide)
  rw [he] at ht
  exact (by unfold TriangleAt; decide : ¬ TriangleAt (fixture true) 7) ht

/-- Non-isomorphic connected regular skeletons can agree in every joint histogram. -/
theorem regular_graphs_indistinguishable :
    ∃ G H : Molecule (Fin 8), G.skeleton.Connected ∧ H.skeleton.Connected ∧
      (∀ k, HistAgree G H k) ∧ ¬Isomorphic G H := by
  refine ⟨fixture true, fixture false, fixture_connected _, fixture_connected _, ?_, ?_⟩
  · intro k C
    let J := joint (fixture true) (fixture false)
    have uniform := regular_colours_uniform J 6 1 3 (by decide) (by decide) (by decide) k
    change (univ.filter fun i : Fin 8 => colourClass (colours J k) (.inl i) = C).card =
           (univ.filter fun i : Fin 8 => colourClass (colours J k) (.inr i) = C).card
    simp [uniform, colourClass]
  · rintro ⟨e⟩
    have ht := triangle_transport e (x := 0) (by unfold TriangleAt; decide)
    exact (by unfold TriangleAt; decide : ∀ x, ¬TriangleAt (fixture false) x) _ ht

/-- Connected skeletons with one fewer bond than atoms. -/
structure ModelAssumptions (G : Molecule V) (H : Molecule W) : Prop where
  connectedLeft : G.skeleton.Connected
  bondsLeft : Nat.card G.skeleton.edgeSet + 1 = Nat.card V
  connectedRight : H.skeleton.Connected
  bondsRight : Nat.card H.skeleton.edgeSet + 1 = Nat.card W

theorem modelAssumptions_bridge {G : Molecule (Fin n)} {H : Molecule (Fin m)}
    (h : ModelAssumptions G H) :
    HistAgree G H (Fintype.card (Fin n ⊕ Fin m)^2) ↔ canonicalString G = canonicalString H := by
  classical
  have tg := ChemPaperLib.Structure.MolecularGraph.isTree_of_connected_and_card
    G.skeleton h.connectedLeft h.bondsLeft
  have th := ChemPaperLib.Structure.MolecularGraph.isTree_of_connected_and_card
    H.skeleton h.connectedRight h.bondsRight
  exact (tree_histogram_iff tg th).trans canonicalString_eq_iff.symm

private theorem assumptions_realised :
    ∃ G : Molecule (Fin 2), ModelAssumptions G G ∧ G.bond 0 1 = 2 := by
  let G : Molecule (Fin 2) :=
    ⟨fun i => 6 + i.val, fun i j => if i = j then 0 else 2, by decide, by decide⟩
  have hc : G.skeleton.Connected := by
    apply (SimpleGraph.connected_pathGraph_add_one 1).mono
    intro i j h
    change (if i = j then 0 else 2) ≠ 0
    simp [h.ne]
  have ht : G.skeleton.IsTree := ⟨hc, .of_card_le_two (by simp)⟩
  have hb := ht.ncard_edgeSet_add_one
  exact ⟨G, ⟨hc, hb, hc, hb⟩, rfl⟩

end ChemPaperLib.ComputationalChemistry.GraphCanonicalization

namespace ChemPaperLib.ComputationalChemistry.GraphCanonicalization

theorem modelAssumptions_nonempty : ∃ G : Molecule (Fin 2), Nonempty (ModelAssumptions G G) := by
  obtain ⟨G, hG, _⟩ := assumptions_realised
  exact ⟨G, ⟨hG⟩⟩

end ChemPaperLib.ComputationalChemistry.GraphCanonicalization
