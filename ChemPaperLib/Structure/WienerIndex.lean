import ChemPaperLib.Structure.MolecularGraph
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.Nat.Dist
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! # Wiener index

Distances count bonds in a finite simple molecular graph. On a disconnected
graph, only pairs in the same component contribute. The extremal statements
concern trees of fixed order.

Reference: H. Wiener, "Structural Determination of Paraffin Boiling Points",
Journal of the American Chemical Society 69 (1947), 17-20.
-/

namespace ChemPaperLib.Structure.WienerIndex

noncomputable section

open SimpleGraph Finset
open scoped BigOperators
open Classical

variable {V : Type*} [Fintype V]

/-- Half the total shortest-path distance over ordered pairs. -/
def wienerIndex (G : SimpleGraph V) : ℕ := (∑ u, ∑ v, G.dist u v) / 2

/-- Connectivity and the edge count of the acyclic molecular skeleton. -/
structure ModelAssumptions (G : SimpleGraph V) : Prop where
  connected : G.Connected
  edgeCount : Nat.card G.edgeSet + 1 = Nat.card V

theorem modelAssumptions_bridge (G : SimpleGraph V) (h : ModelAssumptions G) : G.IsTree :=
  MolecularGraph.isTree_of_connected_and_card G h.connected h.edgeCount

private theorem ordered_sum [LinearOrder V] (G : SimpleGraph V) :
    (∑ u, ∑ v, G.dist u v) = 2 * ∑ u, ∑ v, if u < v then G.dist u v else 0 := by
  let f := fun u v : V => if u < v then G.dist u v else 0
  have h (u v : V) : G.dist u v = f u v + f v u := by
    rcases lt_trichotomy u v with h | rfl | h
    · simp [f, h, not_lt_of_gt h]
    · simp [f]
    · simpa [f, h, not_lt_of_gt h] using (G.dist_comm (u := u) (v := v))
  calc
    _ = ∑ u, ∑ v, (f u v + f v u) := by
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => h u v
    _ = _ := by simp only [sum_add_distrib]; rw [sum_comm (f := fun u v => f v u)]; simp [f, two_mul]

/-- A linear order selects one representative of each distinct unordered pair. -/
theorem wienerIndex_unordered [LinearOrder V] (G : SimpleGraph V) :
    wienerIndex G = ∑ u, ∑ v, if u < v then G.dist u v else 0 := by
  rw [wienerIndex, ordered_sum]; omega

theorem twice_wienerIndex (G : SimpleGraph V) :
    2 * wienerIndex G = ∑ u, ∑ v, G.dist u v := by
  let := (Fintype.equivFin V).linearOrder
  rw [wienerIndex_unordered, ordered_sum]

omit [Fintype V] in
theorem component_dist (G : SimpleGraph V) (c : G.ConnectedComponent) (u v : c) :
    c.toSimpleGraph.dist u v = G.dist u.val v.val := by
  apply le_antisymm _ (c.toSimpleGraph_hom.dist_le (c.connected_toSimpleGraph u v))
  obtain ⟨p, hp⟩ := (c.reachable_of_mem_supp u.property v.property).exists_walk_length_eq_dist
  have hs (x : V) (hx : x ∈ p.support) : x ∈ c.supp := by
    exact (ConnectedComponent.sound (p.takeUntil x hx).reachable).symm.trans u.property
  change (G.induce c.supp).dist u v ≤ G.dist u.val v.val
  rw [← hp, ← Walk.length_induce (s := c.supp) (w := p) hs]
  exact dist_le (p.induce c.supp hs)

theorem wienerIndex_components (G : SimpleGraph V) :
    wienerIndex G = ∑ c : G.ConnectedComponent, wienerIndex c.toSimpleGraph := by
  suffices 2 * wienerIndex G = 2 * ∑ c : G.ConnectedComponent, wienerIndex c.toSimpleGraph by omega
  rw [twice_wienerIndex, mul_sum, ← Fintype.sum_fiberwise G.connectedComponentMk]
  apply sum_congr rfl
  intro c _
  rw [twice_wienerIndex]
  apply sum_congr rfl
  intro u _
  rw [← Fintype.sum_subtype_add_sum_subtype (fun v => G.connectedComponentMk v = c)]
  have hz (v : {v // G.connectedComponentMk v ≠ c}) : G.dist u.val v.val = 0 :=
    dist_eq_zero_of_not_reachable fun h => v.property ((ConnectedComponent.sound h).symm.trans u.property)
  simp only [hz, sum_const_zero, add_zero]
  exact sum_congr rfl fun v _ => (component_dist G c u v).symm

/-- Vertices reachable from the chosen endpoint after deleting one edge. -/
def cutSide (G : SimpleGraph V) (e : Sym2 V) (a : V) : Finset V :=
  univ.filter fun x => (G.deleteEdges {e}).Reachable a x

omit [Fintype V] in
private theorem reach_either (G : SimpleGraph V) (a b x : V) (hx : G.Reachable x a) :
    (G.deleteEdges {s(a,b)}).Reachable a x ∨ (G.deleteEdges {s(a,b)}).Reachable b x := by
  let D := G.deleteEdges {s(a,b)}
  have step {u v : V} (w : G.Walk u v) :
      D.Reachable a v ∨ D.Reachable b v → D.Reachable a u ∨ D.Reachable b u := by
    induction w with
    | nil => exact id
    | @cons u v z h w ih =>
      intro hz
      by_cases he : s(u,v) = s(a,b)
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [D]
      · have hd : D.Adj u v := deleteEdges_adj.mpr ⟨h, he⟩
        exact (ih hz).imp (fun h' => h'.trans hd.symm.reachable) (fun h' => h'.trans hd.symm.reachable)
  exact step hx.some (Or.inl Reachable.rfl)

theorem cutSide_partition (G : SimpleGraph V) (h : G.IsTree) {a b : V} (hab : G.Adj a b) :
    cutSide G s(a,b) b = (cutSide G s(a,b) a)ᶜ := by
  have hd := isBridge_iff.mp (isAcyclic_iff_forall_isBridge.mp h.isAcyclic (G.mem_edgeSet.mpr hab))
  ext x
  simp only [cutSide, mem_compl, mem_filter, mem_univ, true_and]
  exact ⟨fun hb ha => hd (ha.trans hb.symm), (reach_either G a b x (h.connected x a)).resolve_left⟩

/-- A shortest tree path uses precisely the edges whose removal separates its ends. -/
private theorem dist_count (G : SimpleGraph V) (h : G.IsTree) (u v : V) :
    G.dist u v = ∑ e ∈ G.edgeFinset, if (G.deleteEdges {e}).Reachable u v then 0 else 1 := by
  obtain ⟨p, hp, hd⟩ := (h.connected u v).exists_path_of_dist
  have hm (e : Sym2 V) : e ∈ p.edges ↔ ¬(G.deleteEdges {e}).Reachable u v := by
    refine ⟨?_, p.mem_edges_of_not_reachable_deleteEdges⟩
    intro he hr
    induction e using Sym2.ind with | _ a b
    obtain ⟨q, hq⟩ := reachable_deleteEdges_iff_exists_walk.mp hr
    have hpath := (h.isAcyclic.subsingleton_path u v).elim ⟨p, hp⟩ ⟨q.bypass, q.bypass_isPath⟩
    have eqwalk : p = q.bypass := congrArg Subtype.val hpath
    exact hq (q.edges_bypass_subset_edges (eqwalk ▸ he))
  have hf : G.edgeFinset.filter (fun e => ¬(G.deleteEdges {e}).Reachable u v) = p.edges.toFinset := by
    ext e
    simp only [mem_filter, List.mem_toFinset, ← hm]
    exact ⟨And.right, fun he => ⟨G.mem_edgeFinset.mpr (p.edges_subset_edgeSet he), he⟩⟩
  rw [← hd, ← p.length_edges, ← List.toFinset_card_of_nodup hp.isTrail.edges_nodup, ← hf,
    card_eq_sum_ones, sum_filter]
  exact sum_congr rfl fun e _ => by by_cases he : (G.deleteEdges {e}).Reachable u v <;> simp [he]

/-- Each separated ordered pair chooses one vertex on either side, in either order. -/
private theorem cut_count (G : SimpleGraph V) (h : G.IsTree) {a b : V} (hab : G.Adj a b) :
    (∑ u, ∑ v, if (G.deleteEdges {s(a,b)}).Reachable u v then 0 else 1) =
    2 * (cutSide G s(a,b) a).card * (cutSide G s(a,b) b).card := by
  let A := cutSide G s(a,b) a
  let B := cutSide G s(a,b) b
  have hB : B = Aᶜ := cutSide_partition G h hab
  let D := G.deleteEdges {s(a,b)}
  have sideA (u : V) : u ∈ A ↔ D.Reachable a u := by simp [A, cutSide, D]
  have sideB (u : V) : u ∈ B ↔ D.Reachable b u := by simp [B, cutSide, D]
  have row (u : V) : (∑ v, if D.Reachable u v then 0 else 1) =
      if u ∈ A then B.card else A.card := by
    by_cases hu : u ∈ A
    · have eqv (v : V) : D.Reachable u v ↔ v ∈ A :=
        ⟨fun hv => (sideA v).2 ((sideA u).1 hu |>.trans hv),
         fun hv => ((sideA u).1 hu).symm.trans ((sideA v).1 hv)⟩
      simp [eqv, hu, hB, sum_ite, ← compl_eq_univ_sdiff, ← sdiff_eq_filter]
    · have hb : u ∈ B := by simpa [hB] using hu
      have eqv (v : V) : D.Reachable u v ↔ v ∈ B :=
        ⟨fun hv => (sideB v).2 ((sideB u).1 hb |>.trans hv),
         fun hv => ((sideB u).1 hb).symm.trans ((sideB v).1 hv)⟩
      simp [eqv, hu, hB]
  change (∑ u, ∑ v, if D.Reachable u v then 0 else 1) = 2 * A.card * B.card
  simp_rw [row]
  rw [sum_ite]
  simp [← sdiff_eq_filter, ← compl_eq_univ_sdiff, ← hB, two_mul, add_mul, mul_comm]

theorem wienerIndex_edge_cuts (G : SimpleGraph V) (h : G.IsTree) :
    wienerIndex G = ∑ e ∈ G.edgeFinset,
      (cutSide G e e.out.1).card * (cutSide G e e.out.2).card := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [twice_wienerIndex, mul_sum]
  simp_rw [dist_count G h]
  conv_lhs => arg 2; ext u; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  have hmk := Sym2.mk_fst_out_snd_out e
  have ha : G.Adj e.out.1 e.out.2 := G.mem_edgeSet.mp (by rw [hmk]; exact G.mem_edgeFinset.mp he)
  simpa only [hmk, mul_assoc] using cut_count G h ha

omit [Fintype V] in
private theorem endpoint_adj (G : SimpleGraph V) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    G.Adj e.out.1 e.out.2 := G.mem_edgeSet.mp (by
  rw [Sym2.mk_fst_out_snd_out]; exact he)

theorem cutSide_card_sum (G : SimpleGraph V) (h : G.IsTree) {e : Sym2 V}
    (he : e ∈ G.edgeSet) :
    (cutSide G e e.out.1).card + (cutSide G e e.out.2).card = Fintype.card V := by
  have hp := cutSide_partition G h (endpoint_adj G he)
  rw [Sym2.mk_fst_out_snd_out] at hp
  rw [hp, card_add_card_compl]

private theorem cutSide_pos (G : SimpleGraph V) (e : Sym2 V) (x : V) :
    0 < (cutSide G e x).card := card_pos.mpr ⟨x, by simp [cutSide]⟩

theorem tree_lower_bound (G : SimpleGraph V) (h : G.IsTree) :
    (Fintype.card V - 1)^2 ≤ wienerIndex G := by
  rw [wienerIndex_edge_cuts G h]
  calc
    _ = ∑ _e ∈ G.edgeFinset, (Fintype.card V - 1) := by simp [← h.card_edgeFinset, pow_two]
    _ ≤ _ := sum_le_sum fun e he => by
      have hs := cutSide_card_sum G h (G.mem_edgeFinset.mp he)
      have ha := cutSide_pos G e e.out.1
      have hb := cutSide_pos G e e.out.2
      obtain ⟨a, ha'⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
      obtain ⟨b, hb'⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
      rw [← hs, ha', hb']
      simp only [Nat.add_succ_sub_one]
      nlinarith

private theorem star_leaf_side (r x : V) (hx : x ≠ r) :
    cutSide (starGraph r) s(x,r) x = {x} := by
  ext v
  simp only [cutSide, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨p⟩
    cases p with
    | nil => rfl
    | cons edge _ =>
      obtain ⟨hadj, he⟩ := deleteEdges_adj.mp edge
      rcases (starGraph_adj.mp hadj).2 with h | rfl
      · exact (hx h).elim
      · exact (he rfl).elim
  · rintro rfl; exact Reachable.rfl

theorem wienerIndex_star (r : V) :
    wienerIndex (starGraph r) = (Fintype.card V - 1)^2 := by
  let G := starGraph r
  have ht : G.IsTree := isTree_starGraph r
  change wienerIndex G = _
  rw [wienerIndex_edge_cuts _ ht]
  calc
    _ = ∑ _e ∈ G.edgeFinset, (Fintype.card V - 1) := by
      apply sum_congr (by ext e; simp)
      intro e he
      have hem : e ∈ G.edgeSet := G.mem_edgeFinset.mp he
      have ha := starGraph_adj.mp (endpoint_adj G hem)
      have hs := cutSide_card_sum G ht hem
      have hm := Sym2.mk_fst_out_snd_out e
      have leaf {x : V} (hx : x ≠ r) (heq : s(x,r) = e) :
          (cutSide G e x).card = 1 := by rw [← heq, star_leaf_side r x hx, card_singleton]
      rcases ha.2 with h | h
      · have hleaf := leaf (x := e.out.2) (by rw [← h]; exact ha.1.symm)
            (by rw [← h, Sym2.eq_swap, hm])
        rw [hleaf, mul_one]; omega
      · have hleaf := leaf (x := e.out.1) (by rw [← h]; exact ha.1)
            (by rw [← h, hm])
        rw [hleaf, one_mul]; omega
    _ = _ := by simp [← ht.card_edgeFinset, pow_two]

private theorem delete_other_leaf (G : SimpleGraph V) (h : G.IsTree) [Nontrivial V] (r : V) :
    ∃ x : V, r ≠ x ∧ (G.induce {x}ᶜ).IsTree := by
  obtain ⟨a, b, hab, ha, hb⟩ := h.exists_ne_and_degree_eq_one
  have go (v : V) (hv : G.degree v = 1) : (G.induce {v}ᶜ).IsTree :=
    ⟨h.connected.induce_compl_singleton_of_degree_eq_one hv, h.isAcyclic.induce _⟩
  by_cases hr : r = a
  · exact ⟨b, hr ▸ hab, go b hb⟩
  · exact ⟨a, hr, go a ha⟩

private theorem sum_delete (x : V) (f : V → ℕ) : (∑ v, f v) =
    f x + ∑ v : ↥({x}ᶜ : Set V), f v.val := Fintype.sum_eq_add_sum_subtype_ne f x

private theorem remaining_card (x : V) :
    Fintype.card ↥({x}ᶜ : Set V) = Fintype.card V - 1 := by
  change Fintype.card {v : V // v ≠ x} = _
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

omit [Fintype V] in
private theorem deletion_dist_le (G : SimpleGraph V) (x : V) (hc : (G.induce {x}ᶜ).Connected)
    (u v : ↥({x}ᶜ : Set V)) : G.dist u.val v.val ≤ (G.induce {x}ᶜ).dist u v :=
  (Embedding.induce (G := G) {x}ᶜ).toHom.dist_le (hc u v)

/-- Keep the root while deleting a leaf. Its distance to the root is at most
the number of remaining vertices. -/
private theorem transmission_bound (n : ℕ) (G : SimpleGraph V) (h : G.IsTree)
    (hc : Fintype.card V = n + 1) (r : V) :
    2 * (∑ v, G.dist r v) ≤ n * (n+1) := by
  induction n generalizing V with
  | zero =>
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    simp [fun v : V => Subsingleton.elim v r]
  | succ n ih =>
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨x, hr, ht⟩ := delete_other_leaf G h r
    have hcard : Fintype.card ↥({x}ᶜ : Set V) = n + 1 := by rw [remaining_card, hc]; omega
    have hi := ih (G.induce {x}ᶜ) ht hcard ⟨r,hr⟩
    have hle := sum_le_sum (s := univ) fun v _ => deletion_dist_le G x ht.connected ⟨r,hr⟩ v
    obtain ⟨p,hp,hd⟩ := (h.connected r x).exists_path_of_dist
    have hx := hp.length_lt
    rw [hd, hc] at hx
    rw [sum_delete x _]
    change (∑ v : ↥({x}ᶜ : Set V), G.dist r v) ≤ _ at hle
    nlinarith

theorem tree_transmission_le (G : SimpleGraph V) (h : G.IsTree) (r : V) :
    ∑ v, G.dist r v ≤ Fintype.card V * (Fintype.card V - 1) / 2 := by
  have : Nonempty V := ⟨r⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := V))
  have hi := transmission_bound n G h hn r
  rw [hn, Nat.succ_sub_one, mul_comm]
  exact (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa [mul_comm] using hi)

/-- Deleting one leaf removes its row and column from the distance sum. -/
private theorem upper_bound_scaled (n : ℕ) (G : SimpleGraph V) (h : G.IsTree)
    (hc : Fintype.card V = n+1) :
    6 * wienerIndex G ≤ n * (n+1) * (n+2) := by
  induction n generalizing V with
  | zero =>
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hd (u v : V) : G.dist u v = 0 := by rw [Subsingleton.elim u v, dist_self]
    simp [wienerIndex, hd]
  | succ n ih =>
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨x, _, ht⟩ := delete_other_leaf G h h.connected.nonempty.some
    let H := G.induce {x}ᶜ
    have hcard : Fintype.card ↥({x}ᶜ : Set V) = n + 1 := by rw [remaining_card, hc]; omega
    have hi := ih H ht hcard
    have hr := transmission_bound (n+1) G h hc x
    have hrow (u : ↥({x}ᶜ : Set V)) :
        (∑ v, G.dist u.val v) ≤ G.dist x u.val + ∑ v, H.dist u v := by
      rw [sum_delete x _, G.dist_comm (u := u.val) (v := x)]
      exact Nat.add_le_add_left (sum_le_sum fun v _ => deletion_dist_le G x ht.connected u v) _
    have hrows := sum_le_sum (s := univ) fun u _ => hrow u
    rw [sum_add_distrib, ← twice_wienerIndex H] at hrows
    have htot := twice_wienerIndex G
    rw [sum_delete x (fun u => ∑ v, G.dist u v)] at htot
    have hsplit := sum_delete x (G.dist x)
    simp only [dist_self, zero_add] at hsplit
    nlinarith

theorem tree_upper_bound (G : SimpleGraph V) (h : G.IsTree) :
    wienerIndex G ≤ Fintype.card V * ((Fintype.card V)^2 - 1) / 6 := by
  have := h.connected.nonempty
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := V))
  have hi := upper_bound_scaled n G h hn
  rw [hn]
  have he : (n+1)^2 - 1 = n * (n+2) := by
    have : (n+1)^2 = n * (n+2) + 1 := by ring
    omega
  rw [he]
  have he' : (n+1) * (n*(n+2)) = n*(n+1)*(n+2) := by ring
  rw [he']; omega

private theorem path_walk_lower {n : ℕ} {i j : Fin n} (p : (pathGraph n).Walk i j) :
    j.val ≤ i.val + p.length := by
  induction p with
  | nil => simp
  | cons h _ ih =>
    have := pathGraph_adj.mp h
    simp only [Walk.length_cons]
    omega

private theorem path_dist_increasing {n : ℕ} (i j : Fin n) (hij : i.val ≤ j.val) :
    (pathGraph n).dist i j = j.val - i.val := by
  obtain ⟨p, hp⟩ := (preconnected_pathGraph n i j).exists_walk_length_eq_dist
  have hlo := path_walk_lower p
  rw [hp] at hlo
  have upper (k : ℕ) (hk : i.val + k < n) :
      (pathGraph n).dist i ⟨i.val+k,hk⟩ ≤ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : i.val + k < n := by omega
      let v : Fin n := ⟨i.val+k,hk'⟩
      let w : Fin n := ⟨i.val+(k+1),hk⟩
      have ha : (pathGraph n).Adj v w := pathGraph_adj.mpr (Or.inl rfl)
      have hd := (preconnected_pathGraph n i v).dist_triangle_left w
      rw [dist_eq_one_iff_adj.mpr ha] at hd
      exact hd.trans (Nat.add_le_add_right (ih hk') 1)
  have he : i.val + (j.val - i.val) = j.val := by omega
  have hu := upper (j.val - i.val) (by rw [he]; exact j.isLt)
  have hj : (⟨i.val + (j.val - i.val), by omega⟩ : Fin n) = j := Fin.ext he
  rw [hj] at hu
  omega

theorem path_dist {n : ℕ} (i j : Fin n) : (pathGraph n).dist i j = Nat.dist i.val j.val := by
  rcases le_total i.val j.val with h | h
  · rw [path_dist_increasing i j h, Nat.dist_eq_sub_of_le h]
  · rw [SimpleGraph.dist_comm, path_dist_increasing j i h, Nat.dist_eq_sub_of_le_right h]

private theorem path_step (n : ℕ) :
    2 * wienerIndex (pathGraph (n+1)) =
    2 * wienerIndex (pathGraph n) + 2 * ∑ i : Fin n, (i.val+1) := by
  simp only [twice_wienerIndex, path_dist]
  rw [Fin.sum_univ_succ]
  simp_rw [Fin.sum_univ_succ (f := fun j : Fin (n+1) => Nat.dist _ j.val)]
  simp only [Fin.val_zero, Fin.val_succ, Nat.dist_zero_left, Nat.dist_zero_right,
    Nat.dist_succ_succ, sum_add_distrib, zero_add]
  omega

private theorem path_scaled (n : ℕ) :
    6 * wienerIndex (pathGraph (n+1)) = n * (n+1) * (n+2) := by
  induction n with
  | zero => simp [wienerIndex]
  | succ n ih =>
    have hs := path_step (n+1)
    have hsum : (∑ i : Fin (n+1), (i.val+1)) * 2 = (n+1)*(n+2) := by
      rw [sum_add_distrib]
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      rw [add_mul]
      have hid : (∑ i : Fin (n+1), i.val) * 2 = (n+1)*n := by
        rw [Fin.sum_univ_eq_sum_range (fun i => i)]
        simpa only [Nat.succ_sub_one] using
          (sum_range_id_mul_two (n+1))
      rw [hid]; ring
    nlinarith

theorem wienerIndex_path (n : ℕ) :
    wienerIndex (pathGraph n) = n * (n^2 - 1) / 6 := by
  cases n with
  | zero => simp [wienerIndex]
  | succ n =>
    have hs := path_scaled n
    have he : (n+1)^2 = n*(n+2)+1 := by ring
    rw [he, Nat.add_sub_cancel]
    have he' : (n+1)*(n*(n+2)) = n*(n+1)*(n+2) := by ring
    rw [he', ← hs]; omega

theorem tree_bounds (G : SimpleGraph V) (h : G.IsTree) :
    (Fintype.card V - 1)^2 ≤ wienerIndex G ∧
    wienerIndex G ≤ Fintype.card V * ((Fintype.card V)^2 - 1) / 6 :=
  ⟨tree_lower_bound G h, tree_upper_bound G h⟩

theorem star_le_tree_le_path (G : SimpleGraph V) (h : G.IsTree) (r : V) :
    wienerIndex (starGraph r) ≤ wienerIndex G ∧
    wienerIndex G ≤ wienerIndex (pathGraph (Fintype.card V)) := by
  rw [wienerIndex_star, wienerIndex_path]
  exact tree_bounds G h

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions (SimpleGraph.pathGraph 2)) := by
  obtain ⟨hc, he⟩ := SimpleGraph.isTree_iff_connected_and_card.mp
    (SimpleGraph.isTree_pathGraph_add_one 1)
  exact ⟨⟨hc, he⟩⟩

end ChemPaperLib.Structure.WienerIndex
