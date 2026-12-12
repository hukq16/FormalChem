import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Tactic

/-!
# Labelled trees and Prufer words

Pruning records the unique neighbour of the least leaf. In reverse, the least
label missing from the remaining word is attached to its first letter.
The recursion ends at the unique edge on two labels. Extracting coefficients
of the word generating polynomial then counts trees with prescribed degrees.

Reference: A. Cayley, "A theorem on trees", Quarterly Journal of Mathematics
23 (1889), 376-378.
-/

namespace ChemPaperLib.Structure.CayleyPrufer

open SimpleGraph Finset
noncomputable section

attribute [local instance] Classical.propDecidable

private abbrev Rest {V : Type} (l : V) := {v : V // v ≠ l}

private theorem rest_card {V : Type} [Fintype V] [DecidableEq V] (l : V) :
    Fintype.card (Rest l) = Fintype.card V - 1 := by
  rw [Fintype.card_subtype_compl (· = l), Fintype.card_subtype_eq]

private def graft {V : Type} {l : V} (p : Rest l) (H : SimpleGraph (Rest l)) :
    SimpleGraph V := H.map (Function.Embedding.subtype _) ⊔ edge l p.val

private theorem graft_leaf {V : Type} {l x : V} (p : Rest l) (H : SimpleGraph (Rest l)) :
    (graft p H).Adj l x ↔ x = p.val := by
  simp [graft, sup_adj, edge_adj, Ne.symm p.property]
  grind

private theorem graft_rest {V : Type} {l : V} (p a b : Rest l) (H : SimpleGraph (Rest l)) :
    (graft p H).Adj a.val b.val ↔ H.Adj a b := by
  have h := map_adj_apply (G := H) (f := Function.Embedding.subtype (· ≠ l)) (a := a) (b := b)
  simpa [graft, sup_adj, edge_adj, a.property, b.property] using h

private theorem degree_leaf {V : Type} [Fintype V] {l : V}
    (p : Rest l) (H : SimpleGraph (Rest l)) : (graft p H).degree l = 1 :=
  degree_eq_one_iff_existsUnique_adj.mpr ⟨p, (graft_leaf p H).2 rfl,
    fun _ h => (graft_leaf p H).1 h⟩

private theorem degree_rest {V : Type} [Fintype V] [DecidableEq V] {l : V}
    (p x : Rest l) (H : SimpleGraph (Rest l)) :
    (graft p H).degree x.val = H.degree x + if x = p then 1 else 0 := by
  let s := (H.neighborFinset x).map (Function.Embedding.subtype _)
  have hl : l ∉ s := by simp [s]
  have h : (graft p H).neighborFinset x.val = if x = p then insert l s else s := by
    ext y
    by_cases hy : y = l
    · subst y
      rw [mem_neighborFinset, adj_comm, graft_leaf]
      split <;> simp_all [Subtype.ext_iff]
    · let z : Rest l := ⟨y, hy⟩
      rw [mem_neighborFinset, show y = z.val from rfl, graft_rest]
      have hz : z.val ∈ s ↔ H.Adj x z := by simp [s, z.property]
      split <;> simp_all [z]
  change ((graft p H).neighborFinset x.val).card = _
  rw [h]
  split <;> simp [*, s, card_neighborFinset_eq_degree]

private theorem graft_tree {V : Type} [Fintype V] [DecidableEq V] {l : V}
    (p : Rest l) {H : SimpleGraph (Rest l)} (ht : H.IsTree) : (graft p H).IsTree := by
  apply isTree_iff_connected_and_card.mpr
  constructor
  · apply ((graft p H).connected_iff_exists_forall_reachable).mpr
    refine ⟨p.val, fun x => ?_⟩
    by_cases hx : x = l
    · subst x
      exact ((graft_leaf p H).2 rfl).symm.reachable
    · let f : H →g graft p H := ⟨Subtype.val, fun {a b} h => (graft_rest p a b H).2 h⟩
      exact (ht.connected p ⟨x, hx⟩).map f
  · have hn : ¬ (H.map (Function.Embedding.subtype (· ≠ l))).Adj l p.val := by
      rw [map_adj]
      aesop
    have hc := ht.card_edgeFinset
    have hr := rest_card l
    have hv : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨l⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card,
      graft]
    have hs := card_edgeFinset_sup_edge _ hn p.property.symm
    have hm := card_edgeFinset_map (Function.Embedding.subtype (· ≠ l)) H
    calc
      _ = H.edgeFinset.card + 1 + 1 := by
        convert! congrArg (· + 1) (hs.trans (congrArg (· + 1) hm)) using 1
        congr!
      _ = _ := by omega

private theorem prune_graft {V : Type} {l : V} (p : Rest l) (G : SimpleGraph V)
    (hp : ∀ x, G.Adj l x ↔ x = p.val) :
    graft p (G.comap (Subtype.val : Rest l → V)) = G := by
  ext x y
  by_cases hx : x = l
  · subst x
    rw [graft_leaf, hp]
  by_cases hy : y = l
  · subst y
    rw [adj_comm, graft_leaf, adj_comm, hp]
  exact graft_rest p ⟨x, hx⟩ ⟨y, hy⟩ _

private theorem two_top {V : Type} [Fintype V] [DecidableEq V] (hc : Fintype.card V = 2) :
    (⊤ : SimpleGraph V).IsTree := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  apply isTree_iff_connected_and_card.mpr
  refine ⟨connected_top, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card,
    card_edgeFinset_top_eq_card_choose_two, hc]
  decide

private theorem two_unique {V : Type} [Fintype V] [DecidableEq V] (hc : Fintype.card V = 2)
    {G : SimpleGraph V} (ht : G.IsTree) : G = ⊤ := by
  apply edgeFinset_inj.mp
  apply eq_of_subset_of_card_le (edgeFinset_mono le_top)
  have := ht.card_edgeFinset
  rw [card_edgeFinset_top_eq_card_choose_two, hc, Nat.choose_self]
  omega

private def FirstMissing {V : Type} [LinearOrder V] (l : V) (w : List V) : Prop :=
  IsLeast {v | v ∉ w} l

/-- One step adjoins the least missing label to the recorded neighbour.
The shorter trace lives on the remaining labels, in their inherited order. -/
private def Trace : (k : ℕ) → {V : Type} → [LinearOrder V] →
    SimpleGraph V → List V → Prop
  | 0, _, _, G, w => G = ⊤ ∧ w = []
  | k + 1, V, _, G, w => ∃ (l : V) (p : Rest l) (H : SimpleGraph (Rest l)) (t : List (Rest l)),
      G = graft p H ∧ w = p.val :: t.map Subtype.val ∧ FirstMissing l w ∧ Trace k H t

private theorem count_agree {V : Type} [DecidableEq V] {a b : BEq V}
    [@LawfulBEq V a] [@LawfulBEq V b] (x : V) (w : List V) :
    @List.count V a x w = @List.count V b x w := by
  simp only [List.count_eq_countP, Bool.beq_eq_decide_eq]

private theorem trace_facts (k : ℕ) {V : Type} [LinearOrder V] [Fintype V]
    (hc : Fintype.card V = k + 2) {G : SimpleGraph V} {w : List V} (h : Trace k G w) :
    G.IsTree ∧ w.length = k ∧ ∀ x, G.degree x = w.count x + 1 := by
  induction k generalizing V with
  | zero =>
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨two_top hc, rfl, fun x => ?_⟩
    calc
      _ = Fintype.card V - 1 := by
        convert! complete_graph_degree x using 1
        congr!
      _ = _ := by simp [hc]
  | succ k ih =>
    obtain ⟨l, p, H, t, rfl, rfl, hm, ht⟩ := h
    obtain ⟨hT, hlen, hd⟩ := ih (by rw [rest_card, hc]; omega) ht
    refine ⟨graft_tree p hT, by simp [hlen], fun x => ?_⟩
    by_cases hx : x = l
    · subst x
      rw [degree_leaf, List.count_eq_zero_of_not_mem hm.1]
    · let y : Rest l := ⟨x, hx⟩
      change (graft p H).degree y.val = _ + 1
      rw [degree_rest, hd, List.count_cons, List.count_map_of_injective t _ Subtype.val_injective y]
      by_cases he : y = p
      · subst p
        simp [y]
        apply count_agree
      · have hne : p.val ≠ x := fun e => he (Subtype.ext e.symm)
        simp [he, beq_eq_false_iff_ne.mpr hne]
        apply count_agree

private theorem least_of_exists {V : Type} [LinearOrder V] [Fintype V] (P : V → Prop)
    (h : ∃ v, P v) : ∃ l, IsLeast {v | P v} l := by
  let s := univ.filter P
  have hs : s.Nonempty := by
    obtain ⟨v, hv⟩ := h
    exact ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩⟩
  exact ⟨s.min' hs, (mem_filter.mp (s.min'_mem hs)).2, fun x hx =>
    s.min'_le x (mem_filter.mpr ⟨mem_univ _, hx⟩)⟩

/-- Pruning the least leaf produces a trace for every tree. -/
private theorem exists_trace_word (k : ℕ) {V : Type} [LinearOrder V] [Fintype V]
    (hc : Fintype.card V = k + 2) (G : SimpleGraph V) (hg : G.IsTree) :
    ∃ w, Trace k G w := by
  induction k generalizing V with
  | zero => exact ⟨[], two_unique hc hg, rfl⟩
  | succ k ih =>
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨l, hl⟩ := least_of_exists _ hg.exists_vert_degree_one_of_nontrivial
    have hd : G.degree l = 1 := hl.1
    obtain ⟨p, hp, hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hd
    let a : Rest l := ⟨p, hp.ne.symm⟩
    let H := G.comap (Subtype.val : Rest l → V)
    have hT : H.IsTree :=
      ⟨hg.connected.induce_compl_singleton_of_degree_eq_one hd, hg.isAcyclic.induce {l}ᶜ⟩
    have hcard : Fintype.card (Rest l) = k + 2 := by rw [rest_card, hc]; omega
    obtain ⟨t, ht⟩ := ih hcard H hT
    have hG : graft a H = G := prune_graft a G fun x =>
      ⟨fun h => hu x h, fun h => h ▸ hp⟩
    let w := p :: t.map Subtype.val
    refine ⟨w, l, a, H, t, hG.symm, rfl, ⟨?_, ?_⟩, ht⟩
    · simp [w, hp.ne]
    · intro x hx
      apply hl.2
      by_cases he : x = l
      · exact he ▸ hd
      · let y : Rest l := ⟨x, he⟩
        have hx' : x ∉ w := hx
        have hxp : x ≠ p := fun e => hx' (by simp [w, e])
        have hyt : y ∉ t := fun h => hx' (List.mem_cons_of_mem _ (List.mem_map_of_mem h))
        have hya : y ≠ a := fun e => hxp (congrArg Subtype.val e)
        change G.degree y.val = 1
        rw [← hG, degree_rest, (trace_facts k hcard ht).2.2 y,
          ite_eq_right hya, Nat.add_zero, Nat.add_left_inj]
        calc
          _ = t.count y := by apply count_agree
          _ = 0 := List.count_eq_zero_of_not_mem hyt

/-- A word omits a label at every step, so reconstruction always succeeds. -/
private theorem exists_trace_tree (k : ℕ) {V : Type} [LinearOrder V] [Fintype V]
    (hc : Fintype.card V = k + 2) (w : List V) (hw : w.length = k) :
    ∃ G, Trace k G w := by
  induction k generalizing V with
  | zero => exact ⟨⊤, rfl, List.length_eq_zero_iff.mp hw⟩
  | succ k ih =>
    obtain ⟨p, t, rfl⟩ := List.exists_cons_of_ne_nil (l := w) (by rintro rfl; simp at hw)
    have hex : ∃ x : V, x ∉ p :: t := by
      by_contra! hall
      have he : (p :: t).toFinset = univ := eq_univ_of_forall fun v => List.mem_toFinset.mpr (hall v)
      have hb := (p :: t).toFinset_card_le
      rw [he, card_univ, hc] at hb
      omega
    obtain ⟨l, hl⟩ := least_of_exists _ hex
    have hn : l ∉ p :: t := hl.1
    let a : Rest l := ⟨p, fun h => hn (by simp [h])⟩
    let u := t.attachWith (· ≠ l) (fun x hx h => hn (List.mem_cons_of_mem _ (h ▸ hx)))
    have hu : u.map Subtype.val = t := by simp [u]
    obtain ⟨H, ht⟩ := ih (by rw [rest_card, hc]; omega) u (by simpa [u] using hw)
    exact ⟨graft a H, l, a, H, u, rfl, by simp [a, hu], hl, ht⟩

private theorem trace_graph_unique (k : ℕ) {V : Type} [LinearOrder V] {G G' : SimpleGraph V}
    {w : List V} (h : Trace k G w) (h' : Trace k G' w) : G = G' := by
  induction k generalizing V with
  | zero => exact h.1.trans h'.1.symm
  | succ k ih =>
    obtain ⟨l, p, H, t, rfl, hw, hm, ht⟩ := h
    obtain ⟨l', q, J, u, rfl, hw', hm', hu⟩ := h'
    obtain rfl := hm.unique hm'
    have hcons := List.cons.inj (hw.symm.trans hw')
    obtain rfl : p = q := Subtype.ext hcons.1
    obtain rfl : t = u := List.map_injective_iff.mpr Subtype.val_injective hcons.2
    rw [ih ht hu]

private theorem trace_word_unique (k : ℕ) {V : Type} [LinearOrder V] [Fintype V]
    (hc : Fintype.card V = k + 2) {G : SimpleGraph V} {w w' : List V}
    (h : Trace k G w) (h' : Trace k G w') : w = w' := by
  induction k generalizing V with
  | zero => exact h.2.trans h'.2.symm
  | succ k ih =>
    have absent (s : List V) (hs : Trace (k + 1) G s) :
        {v | v ∉ s} = {v | G.degree v = 1} := by
      ext x
      change x ∉ s ↔ G.degree x = 1
      rw [(trace_facts _ hc hs).2.2, Nat.add_left_inj, List.count_eq_zero]
    obtain ⟨l, p, H, t, hg, rfl, hm, ht⟩ := h
    obtain ⟨l', q, J, u, hg', rfl, hm', hu⟩ := h'
    unfold FirstMissing at hm hm'
    rw [absent _ ⟨l, p, H, t, hg, rfl, hm, ht⟩] at hm
    rw [absent _ ⟨l', q, J, u, hg', rfl, hm', hu⟩] at hm'
    obtain rfl := hm.unique hm'
    have he := hg.symm.trans hg'
    have heq : (graft q J).Adj l p.val := he ▸ (graft_leaf p H).2 rfl
    obtain rfl : p = q := Subtype.ext ((graft_leaf q J).1 heq)
    have hHJ : H = J := by
      ext a b
      rw [← graft_rest p a b H, he, graft_rest]
    subst J
    rw [ih (by rw [rest_card, hc]; omega) ht hu]

/-- A tree on the full set of labels, with no root or order on neighbours. -/
abbrev LabelledTree (n : ℕ) := {G : SimpleGraph (Fin n) // G.IsTree}

/-- The Prufer word, stored in deletion order. -/
def encodeList {n : ℕ} (hn : 2 ≤ n) (T : LabelledTree n) : List (Fin n) :=
  (exists_trace_word (n - 2) (by simp; omega) T.val T.property).choose

private theorem encode_spec {n : ℕ} (hn : 2 ≤ n) (T : LabelledTree n) :
    Trace (n - 2) T.val (encodeList hn T) :=
  (exists_trace_word (n - 2) (by simp; omega) T.val T.property).choose_spec

theorem encode_length {n : ℕ} (hn : 2 ≤ n) (T : LabelledTree n) :
    (encodeList hn T).length = n - 2 :=
  (trace_facts _ (by simp; omega) (encode_spec hn T)).2.1

theorem degree_eq_count_add_one {n : ℕ} (hn : 2 ≤ n) (T : LabelledTree n) (v : Fin n) :
    T.val.degree v = (encodeList hn T).count v + 1 := by
  rw [(trace_facts _ (by simp; omega) (encode_spec hn T)).2.2 v, Nat.add_left_inj]
  apply count_agree

theorem count_eq_degree_sub_one {n : ℕ} (hn : 2 ≤ n) (T : LabelledTree n) (v : Fin n) :
    (encodeList hn T).count v = T.val.degree v - 1 := by
  rw [degree_eq_count_add_one hn T v, Nat.add_sub_cancel]

theorem leaf_iff_absent {n : ℕ} (hn : 2 ≤ n) (T : LabelledTree n) (v : Fin n) :
    T.val.degree v = 1 ↔ v ∉ encodeList hn T := by
  simp [degree_eq_count_add_one hn, List.count_eq_zero]

/-- Read the word by position. -/
def encode {n : ℕ} (hn : 2 ≤ n) (T : LabelledTree n) (i : Fin (n - 2)) : Fin n :=
  (encodeList hn T).get (i.cast (encode_length hn T).symm)

private theorem ofFn_encode {n : ℕ} (hn : 2 ≤ n) (T : LabelledTree n) :
    List.ofFn (encode hn T) = encodeList hn T := by
  apply List.ext_getElem <;> simp [encode, encode_length]

/-- Attach a leaf to each successive letter and join the last two labels. -/
def decode {n : ℕ} (hn : 2 ≤ n) (w : Fin (n - 2) → Fin n) : LabelledTree n :=
  let h := exists_trace_tree (n - 2) (by simp; omega) (List.ofFn w) (List.length_ofFn)
  ⟨h.choose, (trace_facts _ (by simp; omega) h.choose_spec).1⟩

private theorem decode_spec {n : ℕ} (hn : 2 ≤ n) (w : Fin (n - 2) → Fin n) :
    Trace (n - 2) (decode hn w).val (List.ofFn w) :=
  (exists_trace_tree (n - 2) (by simp; omega) (List.ofFn w) List.length_ofFn).choose_spec

theorem decode_encode {n : ℕ} (hn : 2 ≤ n) (T : LabelledTree n) :
    decode hn (encode hn T) = T := by
  apply Subtype.ext
  have h := decode_spec hn (encode hn T)
  rw [ofFn_encode] at h
  exact trace_graph_unique _ h (encode_spec hn T)

theorem encode_decode {n : ℕ} (hn : 2 ≤ n) (w : Fin (n - 2) → Fin n) :
    encode hn (decode hn w) = w := by
  apply List.ofFn_injective
  rw [ofFn_encode]
  exact trace_word_unique _ (by simp; omega) (encode_spec hn _) (decode_spec hn w)

/-- Prufer's equivalence on all graphs satisfying the tree predicate. -/
def pruferEquiv {n : ℕ} (hn : 2 ≤ n) : LabelledTree n ≃ (Fin (n - 2) → Fin n) :=
  ⟨encode hn, decode hn, decode_encode hn, encode_decode hn⟩

theorem encode_bijective {n : ℕ} (hn : 2 ≤ n) : Function.Bijective (encode hn) :=
  (pruferEquiv hn).bijective

theorem decode_bijective {n : ℕ} (hn : 2 ≤ n) : Function.Bijective (decode hn) :=
  (pruferEquiv hn).symm.bijective

theorem cayley_formula {n : ℕ} (hn : 2 ≤ n) : Nat.card (LabelledTree n) = n ^ (n - 2) := by
  rw [Nat.card_congr (pruferEquiv hn), Nat.card_fun, Nat.card_fin, Nat.card_fin]

theorem degree_decode {n : ℕ} (hn : 2 ≤ n) (w : Fin (n - 2) → Fin n) (v : Fin n) :
    (decode hn w).val.degree v = #{i | w i = v} + 1 := by
  rw [degree_eq_count_add_one hn, ← ofFn_encode, encode_decode, List.count_ofFn]

theorem tree_degree_sum {n : ℕ} (T : LabelledTree n) :
    ∑ v, T.val.degree v = 2 * (n - 1) := by
  have hc := T.property.card_edgeFinset
  rw [Fintype.card_fin] at hc
  rw [T.val.sum_degrees_eq_twice_card_edges]
  omega

/-- Counting ordered words by extracting a coefficient of a power of a sum. -/
theorem word_multiplicity_count {k n : ℕ} (m : Fin n → ℕ) :
    Nat.card {w : Fin k → Fin n // ∀ v, #{i | w i = v} = m v} =
      if ∑ v, m v = k then Nat.multinomial univ m else 0 := by
  classical
  let d : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm m
  let X := (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℕ)
  have hprod (w : Fin k → Fin n) :
      ∏ i, X (w i) = ∏ v, X v ^ #{i | w i = v} := by
    simpa using (prod_fiberwise' univ w X).symm
  have hcoeff (w : Fin k → Fin n) :
      (∏ i, X (w i)).coeff d = if ∀ v, #{i | w i = v} = m v then 1 else 0 := by
    rw [hprod, MvPolynomial.coeff_prod_X_pow]
    congr 1
    apply propext
    rw [DFunLike.ext_iff]
    simp [d, eq_comm]
  have h := MvPolynomial.coeff_sum_X_pow_of_fintype (R := ℕ) d k
  have hsum : d.sum (fun _ a => a) = ∑ v, m v :=
    Finsupp.sum_of_support_subset _ (subset_univ _) _ (by simp)
  rw [hsum, Finsupp.multinomial_eq_of_support_subset (subset_univ _)] at h
  change ((∑ v, X v) ^ k).coeff d = _ at h
  rw [Finset.sum_pow', MvPolynomial.coeff_sum] at h
  simp only [hcoeff, Fintype.piFinset_univ] at h
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Finset.card_filter]
  exact h

/-- The cardinality includes the zero case for an incompatible total. -/
theorem prescribed_degree_count {n : ℕ} (hn : 2 ≤ n) (d : Fin n → ℕ) (hp : ∀ v, 0 < d v) :
    Nat.card {T : LabelledTree n // ∀ v, T.val.degree v = d v} =
      if ∑ v, (d v - 1) = n - 2 then Nat.multinomial univ (fun v => d v - 1) else 0 := by
  let e := (pruferEquiv hn).symm.subtypeEquiv
    (p := fun w => ∀ v, #{i | w i = v} = d v - 1)
    (q := fun T => ∀ v, T.val.degree v = d v) (by
      intro w
      apply forall_congr'
      intro v
      change _ ↔ (decode hn w).val.degree v = d v
      rw [degree_decode]
      have := hp v
      omega)
  exact (Nat.card_congr e.symm).trans (word_multiplicity_count _)

theorem prescribed_degree_factorial {n : ℕ} (hn : 2 ≤ n) (d : Fin n → ℕ)
    (hp : ∀ v, 0 < d v) (hs : ∑ v, (d v - 1) = n - 2) :
    Nat.card {T : LabelledTree n // ∀ v, T.val.degree v = d v} =
      (n - 2).factorial / ∏ v, (d v - 1).factorial := by
  rw [prescribed_degree_count hn d hp, ite_eq_left hs, Nat.multinomial, hs]

theorem degree_sequence_realizable {n : ℕ} (hn : 2 ≤ n) (d : Fin n → ℕ) :
    (∃ T : LabelledTree n, ∀ v, T.val.degree v = d v) ↔
      (∀ v, 0 < d v) ∧ ∑ v, (d v - 1) = n - 2 := by
  let S := {T : LabelledTree n // ∀ v, T.val.degree v = d v}
  have hpos : 0 < Nat.card S ↔ ∃ T : LabelledTree n, ∀ v, T.val.degree v = d v := by
    rw [Nat.card_pos_iff, and_iff_left (inferInstance : Finite S)]
    exact nonempty_subtype
  constructor
  · rintro ⟨T, hT⟩
    have hp (v : Fin n) : 0 < d v := by rw [← hT, degree_eq_count_add_one hn]; omega
    refine ⟨hp, ?_⟩
    have h := hpos.mpr ⟨T, hT⟩
    by_contra hbad
    change 0 < Nat.card {T : LabelledTree n // ∀ v, T.val.degree v = d v} at h
    rw [prescribed_degree_count hn d hp, ite_eq_right hbad] at h
    omega
  · rintro ⟨hp, hs⟩
    apply hpos.mp
    change 0 < Nat.card {T : LabelledTree n // ∀ v, T.val.degree v = d v}
    rw [prescribed_degree_count hn d hp, ite_eq_left hs]
    exact Nat.multinomial_pos _ _

/-- Domain and compatibility conditions for a prescribed degree vector. -/
structure ModelAssumptions {n : ℕ} (d : Fin n → ℕ) : Prop where
  order_ge_two : 2 ≤ n
  degree_positive : ∀ v, 0 < d v
  excess_sum : ∑ v, (d v - 1) = n - 2

theorem modelAssumptions_bridge {n : ℕ} {d : Fin n → ℕ} (h : ModelAssumptions d) :
    Nat.card {T : LabelledTree n // ∀ v, T.val.degree v = d v} =
      (n - 2).factorial / ∏ v, (d v - 1).factorial :=
  prescribed_degree_factorial h.order_ge_two d h.degree_positive h.excess_sum

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions (fun _ : Fin 2 => 1)) :=
  ⟨⟨by decide, fun _ => by decide, by simp⟩⟩

end ChemPaperLib.Structure.CayleyPrufer
