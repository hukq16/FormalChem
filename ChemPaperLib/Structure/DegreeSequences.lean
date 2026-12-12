import ChemPaperLib.Structure.MolecularGraph
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Operations

/-! # Degree sequences of finite simple graphs

The vertices are labelled. Sorting is needed only to replace the subset bounds
by prefix bounds. Molecular skeletons have the tetravalent degree cap.

The sufficiency proof follows A. Tripathi, S. Venugopalan and D. B. West,
"A short constructive proof of the Erdos-Gallai characterization of graphic
lists", Discrete Mathematics 310 (2010), 843-844. At each index we maximize
the degree among graphs respecting every cap and realizing all earlier degrees.
The edge changes below rule out a deficit at that maximum.
-/

namespace ChemPaperLib.Structure.DegreeSequences

open Finset
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V]

/-- Vertex degrees in the supplied labelling. -/
def degreeSequence (G : SimpleGraph V) (v : V) : ℕ := G.degree v

/-- A realization uses exactly the prescribed labelled vertices. -/
def Graphical (d : V → ℕ) : Prop := ∃ G : SimpleGraph V, degreeSequence G = d

/-- A skeleton has at most four neighbors at each vertex. -/
def MolecularGraphical (d : V → ℕ) : Prop :=
  ∃ G : SimpleGraph V, degreeSequence G = d ∧ ∀ v, degreeSequence G v ≤ 4

/-- The first k indices, also allowing the empty and full prefixes. -/
def firstIndices (n k : ℕ) : Finset (Fin n) := univ.filter fun i => i.val < k

/-- The numerical prefix inequalities for a degree list. -/
def PrefixBounds {n : ℕ} (d : Fin n → ℕ) : Prop :=
  ∀ k ≤ n,
    let s := firstIndices n k
    ∑ i ∈ s, d i ≤ k * (k - 1) + ∑ i ∈ sᶜ, min k (d i)

theorem degreeSum_eq_twice_edges (G : SimpleGraph V) :
    ∑ v, degreeSequence G v = 2 * G.edgeFinset.card :=
  G.sum_degrees_eq_twice_card_edges

theorem even_oddDegree_count (G : SimpleGraph V) :
    Even (univ.filter fun v => Odd (degreeSequence G v)).card :=
  G.even_card_odd_degree_vertices

theorem graphical_even_sum {d : V → ℕ} (h : Graphical d) : Even (∑ v, d v) := by
  obtain ⟨G, rfl⟩ := h
  exact ⟨_, (degreeSum_eq_twice_edges G).trans (two_mul _)⟩

theorem not_graphical_of_odd_sum {d : V → ℕ} (h : Odd (∑ v, d v)) : ¬ Graphical d :=
  fun hg => (Nat.not_even_iff_odd.mpr h) (graphical_even_sum hg)

private def entry (G : SimpleGraph V) (x y : V) : ℕ := if G.Adj x y then 1 else 0

private theorem degree_row (G : SimpleGraph V) (x : V) :
    degreeSequence G x = ∑ y, entry G x y := by
  simp [degreeSequence, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter,
    entry, Finset.sum_boole]

omit [Fintype V] in
private theorem entry_symm (G : SimpleGraph V) (x y : V) : entry G x y = entry G y x := by
  simp [entry, G.adj_comm]

private theorem row_bound (G : SimpleGraph V) (s : Finset V) (x : V) :
    ∑ y ∈ s, entry G x y ≤ min s.card (degreeSequence G x) := by
  apply le_min
  · exact (sum_le_sum fun y (_ : y ∈ s) => (show entry G x y ≤ 1 by unfold entry; split <;> omega)).trans
      (by simp)
  · rw [degree_row]
    exact sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

private theorem row_internal (G : SimpleGraph V) {s : Finset V} {x : V} (hx : x ∈ s) :
    ∑ y ∈ s, entry G x y ≤ s.card - 1 := by
  have h := row_bound G (s.erase x) x
  rw [← sum_erase_add _ _ hx]
  simpa [entry, card_erase_of_mem hx] using (show
    (∑ y ∈ s.erase x, entry G x y) + entry G x x ≤ (s.erase x).card + 0 from
    Nat.add_le_add (le_trans h (min_le_left _ _)) (by simp [entry]))

variable [DecidableEq V] in
private theorem degree_sum_split (G : SimpleGraph V) (s : Finset V) :
    ∑ x ∈ s, degreeSequence G x =
      (∑ x ∈ s, ∑ y ∈ s, entry G x y) + ∑ x ∈ sᶜ, ∑ y ∈ s, entry G x y := by
  simp_rw [degree_row, ← sum_add_sum_compl s]
  rw [sum_add_distrib, add_right_inj, sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => entry_symm G y x

variable [DecidableEq V] in
theorem subset_degree_bound (G : SimpleGraph V) (s : Finset V) :
    ∑ v ∈ s, degreeSequence G v ≤
      s.card * (s.card - 1) + ∑ v ∈ sᶜ, min s.card (degreeSequence G v) := by
  rw [degree_sum_split]
  apply Nat.add_le_add
  · simpa using sum_le_sum fun x (hx : x ∈ s) => row_internal G hx
  · exact sum_le_sum fun x _ => row_bound G s x

private theorem first_card {n k : ℕ} (hk : k ≤ n) : (firstIndices n k).card = k := by
  have he : firstIndices n k = univ.map (Fin.castLEEmb hk) := by
    ext i
    simp only [firstIndices, mem_filter, mem_univ, true_and, mem_map]
    exact ⟨fun hi => ⟨⟨_, hi⟩, Fin.ext rfl⟩,
      fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
  simp [he]

theorem graphical_prefix_bounds {n : ℕ} {d : Fin n → ℕ} (h : Graphical d) :
    PrefixBounds d := by
  obtain ⟨G, rfl⟩ := h
  intro k hk
  simpa only [first_card hk] using subset_degree_bound G (firstIndices n k)

private def mark (a x : V) : ℕ := if x = a then 1 else 0

private def joinEdge (G : SimpleGraph V) (a b : V) := G ⊔ SimpleGraph.edge a b
private def cutEdge (G : SimpleGraph V) (a b : V) := G \ SimpleGraph.edge a b

omit [Fintype V] in
private theorem join_adj {G : SimpleGraph V} {a b x y : V} (hab : a ≠ b) :
    (joinEdge G a b).Adj x y ↔ G.Adj x y ∨ x = a ∧ y = b ∨ x = b ∧ y = a := by
  simp only [joinEdge, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  grind

omit [Fintype V] in
private theorem cut_adj {G : SimpleGraph V} {a b x y : V} :
    (cutEdge G a b).Adj x y ↔ G.Adj x y ∧ ¬(x = a ∧ y = b ∨ x = b ∧ y = a) := by
  simp only [cutEdge, SimpleGraph.sdiff_adj, SimpleGraph.edge_adj]
  have := G.loopless.irrefl x
  grind

private theorem join_degree (G : SimpleGraph V) {a b : V} (hab : a ≠ b) (hn : ¬ G.Adj a b)
    (x : V) : degreeSequence (joinEdge G a b) x = degreeSequence G x + mark a x + mark b x := by
  have he (y : V) : entry (joinEdge G a b) x y = entry G x y +
      (if y = b then mark a x else 0) + (if y = a then mark b x else 0) := by
    unfold entry mark
    rw [join_adj hab]
    have hn' : ¬ G.Adj b a := fun h => hn h.symm
    grind
  simp [degree_row, he, sum_add_distrib]

private theorem cut_degree (G : SimpleGraph V) {a b : V} (ha : G.Adj a b) (x : V) :
    degreeSequence (cutEdge G a b) x + mark a x + mark b x = degreeSequence G x := by
  have hr : joinEdge (cutEdge G a b) a b = G := by
    ext y z
    rw [join_adj ha.ne, cut_adj]
    have := ha.symm
    grind
  have hd := join_degree (cutEdge G a b) ha.ne (by simp [cut_adj]) x
  rwa [hr, eq_comm] at hd

/-- A neighbor can be moved from a higher-degree vertex to a lower-degree one. -/
private theorem neighbor_surplus (G : SimpleGraph V) {a b : V}
    (h : degreeSequence G b < degreeSequence G a) :
    ∃ u, G.Adj a u ∧ ¬ G.Adj b u ∧ u ≠ b := by
  by_contra! hn
  have hf (x : V) : entry G a x ≤ entry G b ((Equiv.swap a b) x) := by
    by_cases hxa : x = a
    · simp [hxa, entry]
    by_cases hxb : x = b
    · simp [hxb, entry_symm G a b]
    rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
    unfold entry
    by_cases ha : G.Adj a x
    · have hb : G.Adj b x := by by_contra hh; exact hxb (hn x ha hh)
      simp [ha, hb]
    · simp [ha]
  have hh := sum_le_sum fun x (_ : x ∈ univ) => hf x
  rw [Equiv.sum_comp (Equiv.swap a b) (entry G b), ← degree_row, ← degree_row] at hh
  omega

private def shift (G : SimpleGraph V) (a b u : V) :=
  joinEdge (cutEdge G a u) b u

private theorem shift_degree (G : SimpleGraph V) {a b u : V}
    (ha : G.Adj a u) (hb : ¬ G.Adj b u) (hu : u ≠ b) (x : V) :
    degreeSequence (shift G a b u) x + mark a x = degreeSequence G x + mark b x := by
  have hj := join_degree (cutEdge G a u) hu.symm (fun e => hb (cut_adj.mp e).1) x
  have hc := cut_degree G ha x
  unfold shift
  omega

omit [Fintype V] in
private theorem shift_adj {G : SimpleGraph V} {a b u x y : V} (h : u ≠ b) :
    (shift G a b u).Adj x y ↔
      (G.Adj x y ∧ ¬(x = a ∧ y = u ∨ x = u ∧ y = a)) ∨
        x = b ∧ y = u ∨ x = u ∧ y = b := by
  rw [shift, join_adj h.symm, cut_adj]

/-- A capped graph realizing all entries strictly before k. -/
private def Feasible {n : ℕ} (d : Fin n → ℕ) (k : ℕ) (G : SimpleGraph (Fin n)) :=
  (∀ i, degreeSequence G i ≤ d i) ∧ ∀ i, i.val < k → degreeSequence G i = d i

private theorem even_deficit_other {n : ℕ} {d : Fin n → ℕ} (G : SimpleGraph (Fin n))
    (he : Even (∑ i, d i)) (r : Fin n) (hr : d r = degreeSequence G r + 1) :
    ∃ x, x ≠ r ∧ d x ≠ degreeSequence G x := by
  by_contra! h
  obtain ⟨t, ht⟩ := he
  obtain ⟨u, hu⟩ := graphical_even_sum (d := degreeSequence G) ⟨G, rfl⟩
  rw [← sum_erase_add _ _ (mem_univ r)] at ht hu
  have heq : ∑ i ∈ univ.erase r, d i = ∑ i ∈ univ.erase r, degreeSequence G i :=
    sum_congr rfl fun x hx => h x (ne_of_mem_erase hx)
  omega

private def trim {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) : SimpleGraph (Fin n) where
  Adj x y := G.Adj x y ∧ (x ≤ r ∨ y ≤ r)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

private theorem trim_same {n : ℕ} (G : SimpleGraph (Fin n)) {r x : Fin n} (hx : x ≤ r) :
    degreeSequence (trim G r) x = degreeSequence G x := by
  simp [degree_row, entry, trim, hx]

private theorem trim_le {n : ℕ} (G : SimpleGraph (Fin n)) (r x : Fin n) :
    degreeSequence (trim G r) x ≤ degreeSequence G x := by
  simp only [degree_row]
  apply sum_le_sum
  intro y _
  unfold entry trim
  dsimp
  grind

/-- In a partial realization maximizing the degree at r, a deficit would force
the prefix incidence count to attain its upper bound before r is saturated. -/
private theorem maximal_saturates {n : ℕ} {d : Fin n → ℕ} (hd : Antitone d)
    (he : Even (∑ i, d i)) (hp : PrefixBounds d) (r : Fin n) (G : SimpleGraph (Fin n))
    (hf : Feasible d r.val G) (ht : ∀ x y, r < x → r < y → ¬G.Adj x y)
    (hm : ∀ H, Feasible d r.val H → degreeSequence H r ≤ degreeSequence G r) :
    degreeSequence G r = d r := by
  by_contra ne
  have deficit := lt_of_le_of_ne (hf.1 r) ne
  have high {i : Fin n} (hi : i < r) : degreeSequence G r < degreeSequence G i := by
    rw [hf.2 i hi]
    exact deficit.trans_le (hd hi.le)
  have up (H : SimpleGraph (Fin n)) (k : Fin n) (hk : r ≤ k)
      (hcap : degreeSequence G r + (if k = r then 2 else 1) ≤ d r)
      (hdk : degreeSequence G k < d k)
      (hdeg : ∀ x, degreeSequence H x = degreeSequence G x + mark r x + mark k x) : False := by
    have hf' : Feasible d r.val H := by
      constructor
      · intro x
        rw [hdeg]
        have hb := hf.1 x
        unfold mark
        split_ifs at * <;> grind
      · intro x hx
        have hxr : x < r := hx
        have hxk := hxr.trans_le hk
        simpa [hdeg, mark, hxr.ne, hxk.ne] using hf.2 x hx
    have hmax := hm H hf'
    rw [hdeg] at hmax
    simp [mark] at hmax
    omega
  have move (H : SimpleGraph (Fin n)) (k : Fin n) (hk : r < k)
      (hdeg : ∀ x, degreeSequence H x + mark k x = degreeSequence G x + mark r x) : False := by
    have hf' : Feasible d r.val H := by
      constructor
      · intro x
        have hx := hdeg x
        have hc := hf.1 x
        by_cases h : x = r
        · subst x
          simp [mark, hk.ne] at hx
          omega
        · simp [mark, h] at hx
          omega
      · intro x hx
        have hxr : x < r := hx
        simpa [mark, hxr.ne, (hxr.trans hk).ne, hf.2 x hx] using hdeg x
    have hmax := hm H hf'
    have hh := hdeg r
    simp [mark, hk.ne] at hh
    omega
  have tail_adj {k : Fin n} (hk : r < k) (hdk : degreeSequence G k < d k) : G.Adj r k := by
    by_contra hn
    exact up _ k hk.le (by simpa [hk.ne'] using deficit) hdk (join_degree G hk.ne hn)
  -- A missing earlier neighbor permits a shift and the insertion of that edge.
  -- When only one unit is missing, parity supplies another deficient vertex.
  have early_adj {i : Fin n} (hi : i < r) : G.Adj r i := by
    by_contra hn
    obtain ⟨u, hai, hbu, hur⟩ := neighbor_surplus G (high hi)
    let H := shift G i r u
    have hhi : ¬H.Adj r i := by
      rw [show H = shift G i r u from rfl, shift_adj hur]
      have := hai.ne
      grind
    let J := joinEdge H r i
    have eqJ (x) : degreeSequence J x = degreeSequence G x + mark r x + mark r x := by
      have h₁ := shift_degree G hai hbu hur x
      have h₂ := join_degree H hi.ne' hhi x
      change degreeSequence H x + _ = _ at h₁
      change degreeSequence J x = _ at h₂
      omega
    by_cases htwo : degreeSequence G r + 2 ≤ d r
    · exact up J r le_rfl (by simpa using htwo) deficit eqJ
    obtain ⟨k, hkr, hne⟩ := even_deficit_other G he r (by omega)
    have hk : r < k := by
      by_contra! hh
      exact hne (hf.2 k (show k < r from lt_of_le_of_ne hh hkr)).symm
    have hrk := tail_adj hk (lt_of_le_of_ne (hf.1 k) hne.symm)
    have hjk : J.Adj r k := by
      apply (join_adj hi.ne').2
      left
      apply (shift_adj hur).2
      left
      refine ⟨hrk, ?_⟩
      grind
    apply move (cutEdge J r k) k hk
    intro x
    have hcut := cut_degree J hjk x
    rw [eqJ] at hcut
    omega
  let s := firstIndices n (r.val + 1)
  have hs (x : Fin n) : x ∈ s ↔ x ≤ r := by
    simp only [s, firstIndices, mem_filter, mem_univ, true_and, Nat.lt_succ_iff, Fin.le_def]
  have hsc : s.card = r.val + 1 := first_card r.isLt
  have hout {x : Fin n} (hx : x ∈ sᶜ) : r < x :=
    lt_of_not_ge (fun h => (mem_compl.mp hx) ((hs x).2 h))
  have tail_row {x : Fin n} (hx : x ∈ sᶜ) :
      ∑ y ∈ s, entry G x y = degreeSequence G x := by
    rw [degree_row, ← sum_add_sum_compl s (entry G x)]
    have hz : ∑ y ∈ sᶜ, entry G x y = 0 :=
      sum_eq_zero fun y hy => by simp [entry, ht x y (hout hx) (hout hy)]
    simp [hz]
  -- Each tail vertex must contribute as many incidences as its cap permits.
  have tail_full {k : Fin n} (hk : k ∈ sᶜ) : degreeSequence G k = min s.card (d k) := by
    have hb := row_bound G s k
    rw [tail_row hk] at hb
    have le := le_min (hb.trans (min_le_left _ _)) (hf.1 k)
    by_contra hne
    have hh := lt_of_le_of_ne le hne
    have hdk := hh.trans_le (min_le_right _ _)
    have hrk := tail_adj (hout hk) hdk
    have hex : ∃ i ∈ s, ¬ G.Adj k i := by
      by_contra! hall
      have hrow : ∑ y ∈ s, entry G k y = s.card := by
        exact (sum_congr rfl fun y hy => (show entry G k y = 1 by simp [entry, hall y hy])).trans
          (by simp)
      rw [tail_row hk] at hrow
      omega
    obtain ⟨i, his, hik⟩ := hex
    have hi := lt_of_le_of_ne ((hs i).1 his) (fun e => hik (e ▸ hrk.symm))
    obtain ⟨u, hai, hbu, hur⟩ := neighbor_surplus G (high hi)
    let H := shift G i r u
    have hki : ¬H.Adj i k := by
      have hno : ¬G.Adj i k := fun h => hik h.symm
      change ¬(shift G i r u).Adj i k
      rw [shift_adj hur]
      have := (hout hk).ne
      grind
    have hneik := (hi.trans (hout hk)).ne
    apply up (joinEdge H i k) k (hout hk).le (by simpa [(hout hk).ne'] using deficit) hdk
    intro x
    have h₁ := shift_degree G hai hbu hur x
    change degreeSequence H x + _ = _ at h₁
    have h₂ := join_degree H hneik hki x
    omega
  -- A missing edge within the prefix also gives a degree increase at r.
  have clique {i j : Fin n} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) : G.Adj i j := by
    have hir := (hs i).1 hi
    have hjr := (hs j).1 hj
    rcases hir.eq_or_lt with rfl | hir
    · exact early_adj (lt_of_le_of_ne hjr hij.symm)
    rcases hjr.eq_or_lt with rfl | hjr
    · exact (early_adj hir).symm
    by_contra hn
    obtain ⟨u, hiu, hru, hur⟩ := neighbor_surplus G (high hir)
    obtain ⟨w, hjw, hrw, hwr⟩ := neighbor_surplus G (high hjr)
    have hw : r < w := lt_of_not_ge fun hh => hrw (early_adj (lt_of_le_of_ne hh hwr))
    let H := shift G i r u
    have hhw : H.Adj j w := by
      apply (shift_adj hur).2
      left
      exact ⟨hjw, by have := hir.trans hw; grind⟩
    let J := cutEdge H j w
    have hno : ¬J.Adj i j := by
      have hh : ¬ H.Adj i j := by
        change ¬(shift G i r u).Adj i j
        rw [shift_adj hur]
        grind
      exact fun h => hh (cut_adj.mp h).1
    apply move (joinEdge J i j) w hw
    intro x
    have h₁ := shift_degree G hiu hru hur x
    have h₂ := cut_degree H hhw x
    have h₃ := join_degree J hij hno x
    change degreeSequence H x + _ = _ at h₁
    change degreeSequence J x + _ + _ = _ at h₂
    omega
  -- The internal and external contributions now exhaust the prefix bound.
  have internal (i : Fin n) (hi : i ∈ s) : ∑ y ∈ s, entry G i y = s.card - 1 := by
    rw [← sum_erase_add _ _ hi]
    have hs1 : ∑ y ∈ s.erase i, entry G i y = (s.erase i).card := by
      exact (sum_congr rfl fun y hy => (show entry G i y = 1 by
        simp [entry, clique hi (mem_of_mem_erase hy) (ne_of_mem_erase hy).symm])).trans (by simp)
    rw [hs1, card_erase_of_mem hi]
    simp [entry]
  have heq := degree_sum_split G s
  rw [sum_congr rfl internal, sum_congr rfl (fun x hx => (tail_row hx).trans (tail_full hx))] at heq
  simp only [sum_const, smul_eq_mul] at heq
  have hlt : (∑ i ∈ s, degreeSequence G i) < ∑ i ∈ s, d i :=
    sum_lt_sum (fun i _ => hf.1 i) ⟨r, (hs r).2 le_rfl, deficit⟩
  have hbound := hp (r.val + 1) r.isLt
  change ∑ i ∈ s, d i ≤ _ + ∑ i ∈ sᶜ, min _ (d i) at hbound
  rw [hsc] at heq
  omega

private theorem realize_prefix {n : ℕ} {d : Fin n → ℕ} (hd : Antitone d)
    (he : Even (∑ i, d i)) (hp : PrefixBounds d) (k : ℕ) (hk : k ≤ n) :
    ∃ G, Feasible d k G := by
  induction k with
  | zero =>
    exact ⟨⊥, (fun i => by simp [degreeSequence]), fun i hi => by omega⟩
  | succ k ih =>
    let r : Fin n := ⟨k, hk⟩
    let candidates := univ.filter (Feasible d k)
    obtain ⟨G₀, h₀⟩ := ih (by omega)
    obtain ⟨M, hM, hmax⟩ := exists_max_image candidates (fun G => degreeSequence G r)
      ⟨G₀, mem_filter.mpr ⟨mem_univ _, h₀⟩⟩
    have hf := (mem_filter.mp hM).2
    let G := trim M r
    have ht : Feasible d k G := by
      refine ⟨fun i => (trim_le M r i).trans (hf.1 i), fun i hi => ?_⟩
      exact (trim_same M (show i ≤ r from Nat.le_of_lt hi)).trans (hf.2 i hi)
    have hs : degreeSequence G r = d r := by
      apply maximal_saturates hd he hp r G ht
      · intro x y hx hy hxy
        exact hxy.2.elim (not_le_of_gt hx) (not_le_of_gt hy)
      · intro H hH
        rw [show degreeSequence G r = degreeSequence M r from trim_same M le_rfl]
        exact hmax H (mem_filter.mpr ⟨mem_univ _, hH⟩)
    refine ⟨G, ht.1, fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
    · exact ht.2 i h
    · exact (show i = r from Fin.ext h) ▸ hs

theorem graphical_of_prefix_bounds {n : ℕ} {d : Fin n → ℕ} (hd : Antitone d)
    (he : Even (∑ i, d i)) (hp : PrefixBounds d) : Graphical d := by
  obtain ⟨G, _, hall⟩ := realize_prefix hd he hp n le_rfl
  exact ⟨G, funext fun i => hall i i.isLt⟩

/-- Erdos-Gallai, including the empty sequence. -/
theorem erdos_gallai {n : ℕ} {d : Fin n → ℕ} (hd : Antitone d) :
    Graphical d ↔ Even (∑ i, d i) ∧ PrefixBounds d :=
  ⟨fun h => ⟨graphical_even_sum h, graphical_prefix_bounds h⟩,
    fun ⟨he, hp⟩ => graphical_of_prefix_bounds hd he hp⟩

private def membership (s : Finset V) (x : V) : ℕ := if x ∈ s then 1 else 0

/-- Remove the first vertex and subtract one at each of the next m positions. -/
def havelHakimiResidual {n : ℕ} (m : ℕ) (d : Fin n → ℕ) (i : Fin n) : ℕ :=
  d i - (if i.val < m then 1 else 0)

private def extend {n : ℕ} (s : Finset (Fin n)) (R : SimpleGraph (Fin n)) :
    SimpleGraph (Fin (n + 1)) where
  Adj := Fin.cases (Fin.cases False (· ∈ s)) (fun i => Fin.cases (i ∈ s) (R.Adj i))
  symm := ⟨by
    intro x y
    refine Fin.cases ?_ (fun i => ?_) x <;> refine Fin.cases ?_ (fun j => ?_) y <;>
      simp [Fin.cases_zero, Fin.cases_succ, R.adj_comm]⟩
  loopless := ⟨fun x => Fin.cases (by simp) (fun i => by simp) x⟩

private theorem extend_zero {n : ℕ} (s : Finset (Fin n)) (R : SimpleGraph (Fin n)) :
    degreeSequence (extend s R) 0 = s.card := by
  rw [degree_row, Fin.sum_univ_succ]
  rw [show entry (extend s R) 0 0 = 0 by simp [entry], zero_add]
  calc
    _ = ∑ i : Fin n, (if i ∈ s then 1 else 0 : ℕ) := by
      apply sum_congr rfl
      intro i _
      by_cases h : i ∈ s <;> simp [entry, extend, h]
    _ = s.card := by simp

private theorem extend_succ {n : ℕ} (s : Finset (Fin n)) (R : SimpleGraph (Fin n)) (i : Fin n) :
    degreeSequence (extend s R) i.succ = degreeSequence R i + membership s i := by
  rw [degree_row, Fin.sum_univ_succ, degree_row]
  rw [add_comm (∑ _, _)]
  congr 1
  by_cases h : i ∈ s <;> simp [entry, extend, membership, h]

private theorem graphical_cons {n m : ℕ} {d : Fin n → ℕ} :
    Graphical (Fin.cons m d) ↔ ∃ (s : Finset (Fin n)) (R : SimpleGraph (Fin n)),
      s.card = m ∧ ∀ i, degreeSequence R i + membership s i = d i := by
  constructor
  · rintro ⟨G, hg⟩
    let s := univ.filter fun i : Fin n => G.Adj 0 i.succ
    let R := G.comap Fin.succ
    have he : G = extend s R := by
      ext x y
      refine Fin.cases ?_ (fun i => ?_) x <;> refine Fin.cases ?_ (fun j => ?_) y <;>
        simp [extend, R, s, G.adj_comm]
    rw [he] at hg
    refine ⟨s, R, ?_, fun i => ?_⟩
    · simpa [extend_zero] using congrFun hg 0
    · simpa [extend_succ] using congrFun hg i.succ
  · rintro ⟨s, R, hm, hR⟩
    refine ⟨extend s R, funext fun i => Fin.cases ?_ (fun j => ?_) i⟩
    · simpa [extend_zero] using hm
    · simpa [extend_succ] using hR j

/-- Maximize overlap with the target prefix. A misplaced neighbor has smaller
residual degree than a missing one, so transferring an edge improves overlap. -/
private theorem normalize_neighbors {n m : ℕ} {d : Fin n → ℕ} (hd : Antitone d)
    (hm : m ≤ n) (hg : Graphical (Fin.cons m d)) :
    ∃ R : SimpleGraph (Fin n), ∀ i,
      degreeSequence R i + membership (firstIndices n m) i = d i := by
  let t := firstIndices n m
  let good (s : Finset (Fin n)) :=
    s.card = m ∧ ∃ R : SimpleGraph (Fin n), ∀ i, degreeSequence R i + membership s i = d i
  let choices := univ.filter good
  obtain ⟨s₀, R₀, hc₀, hr₀⟩ := graphical_cons.mp hg
  obtain ⟨s, hmem, hmax⟩ := exists_max_image choices (fun s => (s ∩ t).card)
    ⟨s₀, mem_filter.mpr ⟨mem_univ _, hc₀, R₀, hr₀⟩⟩
  obtain ⟨hc, R, hR⟩ := (mem_filter.mp hmem).2
  have hct : t.card = m := first_card hm
  by_cases hst : s = t
  · exact ⟨R, by change ∀ i, degreeSequence R i + membership t i = d i; rwa [← hst]⟩
  have hsub : ¬t ⊆ s := fun h => hst (eq_of_subset_of_card_le h (by omega)).symm
  have hsub' : ¬s ⊆ t := fun h => hst (eq_of_subset_of_card_le h (by omega))
  obtain ⟨v, hv, hvs⟩ := not_subset.mp hsub
  obtain ⟨w, hw, hwt⟩ := not_subset.mp hsub'
  have hvw : v < w := by
    have hv' : v.val < m := (mem_filter.mp hv).2
    have hw' : ¬w.val < m := fun h => hwt (mem_filter.mpr ⟨mem_univ _, h⟩)
    exact Nat.lt_of_lt_of_le hv' (Nat.le_of_not_gt hw')
  have hgt : degreeSequence R w < degreeSequence R v := by
    have h1 := hR v
    have h2 := hR w
    simp [membership, hvs, hw] at h1 h2
    have := hd hvw.le
    omega
  obtain ⟨u, hau, hbu, huw⟩ := neighbor_surplus R hgt
  let s' := insert v (s.erase w)
  have hv' : v ∉ s.erase w := fun h => hvs (mem_of_mem_erase h)
  have hgood : good s' := by
    refine ⟨?_, shift R v w u, fun i => ?_⟩
    · simp [s', card_insert_of_notMem hv', card_erase_of_mem hw, ← hc,
        Nat.sub_add_cancel (card_pos.mpr ⟨w, hw⟩)]
    · have h₁ := shift_degree R hau hbu huw i
      have h₂ := hR i
      simp only [s', membership, mem_insert, mem_erase, mark] at *
      split_ifs at * <;> grind
  have hinc : s ∩ t ⊂ s' ∩ t := by
    apply (ssubset_iff_of_subset ?_).2
    · exact ⟨v, mem_inter.mpr ⟨mem_insert_self .., hv⟩, fun h => hvs (mem_inter.mp h).1⟩
    · intro i hi
      obtain ⟨his, hit⟩ := mem_inter.mp hi
      have hiw : i ≠ w := fun h => hwt (h ▸ hit)
      exact mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨hiw, his⟩), hit⟩
  exact False.elim ((not_lt_of_ge (hmax s' (mem_filter.mpr ⟨mem_univ _, hgood⟩)))
    (card_lt_card hinc))

/-- Havel-Hakimi in labelled form. The tail is sorted before the reduction;
its residual need not be sorted to have a realization. -/
theorem havel_hakimi {n m : ℕ} {d : Fin n → ℕ} (hd : Antitone d) :
    Graphical (Fin.cons m d) ↔ m ≤ n ∧
      (∀ i : Fin n, i.val < m → 0 < d i) ∧ Graphical (havelHakimiResidual m d) := by
  constructor
  · intro hg
    obtain ⟨s, _, hs, _⟩ := graphical_cons.mp hg
    have hm : m ≤ n := hs ▸ (by simpa using card_le_univ s)
    obtain ⟨R, hR⟩ := normalize_neighbors hd hm hg
    refine ⟨hm, fun i hi => ?_, R, funext fun i => ?_⟩
    · have hh := hR i
      simp [membership, firstIndices, hi] at hh
      omega
    · have hh := hR i
      simp only [membership, firstIndices, mem_filter, mem_univ, true_and] at hh
      unfold havelHakimiResidual
      omega
  · rintro ⟨hm, hpos, R, he⟩
    apply graphical_cons.mpr
    refine ⟨firstIndices n m, R, first_card hm, fun i => ?_⟩
    rw [congrFun he i]
    by_cases h : i.val < m
    · simpa [membership, firstIndices, h, havelHakimiResidual] using Nat.sub_add_cancel (hpos i h)
    · simp [membership, firstIndices, h, havelHakimiResidual]

/-- A realization in which the first vertex has precisely the prescribed
highest-degree neighbors, with ties broken by the given order. -/
theorem havel_hakimi_normal_form {n m : ℕ} {d : Fin n → ℕ} (hd : Antitone d)
    (hg : Graphical (Fin.cons m d)) :
    ∃ G : SimpleGraph (Fin (n + 1)), degreeSequence G = Fin.cons m d ∧
      ∀ i : Fin n, G.Adj 0 i.succ ↔ i.val < m := by
  have hm := ((havel_hakimi hd).mp hg).1
  obtain ⟨R, hR⟩ := normalize_neighbors hd hm hg
  refine ⟨extend (firstIndices n m) R, ?_, ?_⟩
  · funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [extend_zero] using first_card hm
    · simpa [extend_succ] using hR j
  · simp [extend, firstIndices]

theorem graphical_degree_lt_card {d : V → ℕ} (hg : Graphical d) (v : V) :
    d v < Fintype.card V := by
  obtain ⟨G, rfl⟩ := hg
  exact G.degree_lt_card_verts v

private theorem pull_realization {W : Type*} [Fintype W] (e : W ≃ V) {d : V → ℕ} :
    Graphical d → Graphical (d ∘ e) := by
  rintro ⟨G, rfl⟩
  refine ⟨G.comap e, funext fun x => ?_⟩
  change degreeSequence (G.comap e) x = degreeSequence G (e x)
  simp only [degree_row]
  exact Equiv.sum_comp e (entry G (e x))

/-- Graphicality is preserved by reordering, including sorting a residual. -/
theorem graphical_relabel {W : Type*} [Fintype W] (e : W ≃ V) {d : V → ℕ} :
    Graphical (d ∘ e) ↔ Graphical d :=
  ⟨fun h => by simpa [Function.comp_def] using pull_realization e.symm h, pull_realization e⟩

theorem molecularGraphical_iff {d : V → ℕ} :
    MolecularGraphical d ↔ (∀ i, d i ≤ 4) ∧ Graphical d := by
  constructor
  · rintro ⟨G, rfl, h⟩
    exact ⟨h, G, rfl⟩
  · rintro ⟨hc, G, rfl⟩
    exact ⟨G, rfl, hc⟩

theorem molecular_erdos_gallai {n : ℕ} {d : Fin n → ℕ} (hd : Antitone d) :
    MolecularGraphical d ↔ (∀ i, d i ≤ 4) ∧ Even (∑ i, d i) ∧ PrefixBounds d := by
  rw [molecularGraphical_iff, erdos_gallai hd]

theorem hydrogenCount_of_realization (G : SimpleGraph V) {d : V → ℕ}
    (h : degreeSequence G = d) :
    MolecularGraph.hydrogenCount G = 4 * (Fintype.card V : ℤ) - ∑ i, (d i : ℤ) := by
  subst d
  simp [MolecularGraph.hydrogenCount, degreeSequence, sum_sub_distrib, mul_comm]

/-- The input order and the valence cap for a tetravalent skeleton. -/
structure ModelAssumptions {n : ℕ} (d : Fin n → ℕ) : Prop where
  nonincreasing : Antitone d
  valence_bound : ∀ i, d i ≤ 4

theorem modelAssumptions_bridge {n : ℕ} {d : Fin n → ℕ} (h : ModelAssumptions d) :
    (Even (∑ i, d i) ∧ PrefixBounds d) ↔
      ∃ G : SimpleGraph (Fin n), degreeSequence G = d ∧ (∀ i, degreeSequence G i ≤ 4) ∧
        MolecularGraph.hydrogenCount G = 4 * (n : ℤ) - ∑ i, (d i : ℤ) := by
  constructor
  · intro hp
    obtain ⟨G, hr, hc⟩ := (molecular_erdos_gallai h.nonincreasing).2 ⟨h.valence_bound, hp⟩
    exact ⟨G, hr, hc, by simpa using hydrogenCount_of_realization G hr⟩
  · rintro ⟨G, hr, _, _⟩
    exact (erdos_gallai h.nonincreasing).1 ⟨G, hr⟩

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions (fun _ : Fin 2 => 1)) :=
  ⟨⟨antitone_const, fun _ => by decide⟩⟩

end ChemPaperLib.Structure.DegreeSequences
