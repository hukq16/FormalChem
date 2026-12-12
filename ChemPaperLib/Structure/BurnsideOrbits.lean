import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Burnside orbit counting for molecular substitution patterns

Substitution patterns of a molecular skeleton are orbits of the skeleton's automorphism
group acting on the set of colourings of its sites by substituent types. For a finite
group acting on a finite set, the number of such orbits is the average number of
colourings fixed by a group element, while the size of a single orbit is the group order
divided by the order of the stabiliser. Independent actions on two fragments compose
multiplicatively, so pattern counts of a product of skeletons multiply.
The statements concern finite group actions on finite sets only; weighted enumeration,
infinite groups and continuous symmetry are outside the model.
-/

namespace ChemPaperLib.Structure.BurnsideOrbits

open MulAction

attribute [local instance] Classical.propDecidable

noncomputable section

/-- Product action of a product group on a product of site sets.

Declared as a `local instance` so that it is visible only inside this file: importing this
module must never hijack the product actions that a downstream file synthesises for its own
types. -/
local instance instMulActionProd {G H X Y : Type*} [Monoid G] [Monoid H]
    [MulAction G X] [MulAction H Y] : MulAction (G × H) (X × Y) where
  smul p q := (p.1 • q.1, p.2 • q.2)
  one_smul q := by
    obtain ⟨a, b⟩ := q
    show ((1 : G) • a, (1 : H) • b) = (a, b)
    rw [one_smul, one_smul]
  mul_smul p q r := by
    obtain ⟨g₁, g₂⟩ := p
    obtain ⟨h₁, h₂⟩ := q
    obtain ⟨a, b⟩ := r
    show ((g₁ * h₁) • a, (g₂ * h₂) • b) = (g₁ • (h₁ • a), g₂ • (h₂ • b))
    rw [mul_smul, mul_smul]

/-- Number of colourings of the site set `X` fixed by a group element `g`. -/
def fixedPointCount (G : Type*) [Monoid G] (X : Type*) [MulAction G X] [Fintype X]
    (g : G) : ℕ :=
  Fintype.card (fixedBy X g)

/-- Total number of fixed colourings summed over all group elements. -/
def fixedPointSum (G : Type*) [Monoid G] (X : Type*) [MulAction G X] [Fintype X]
    [Fintype G] : ℕ :=
  ∑ g : G, fixedPointCount G X g

/-- Number of substitution patterns, that is the number of orbits of the action. -/
def orbitCount (G : Type*) [Group G] (X : Type*) [MulAction G X] [Fintype X] : ℕ :=
  Fintype.card (Quotient (orbitRel G X))

/-- Hypotheses for a finite molecular automorphism group acting on a finite site set. -/
structure ModelAssumptions (G X : Type*) [Group G] [MulAction G X] [Fintype G] [Fintype X] where
  nonempty_sites : Nonempty X

theorem fixedPointCount_one {G X : Type*} [Monoid G] [MulAction G X] [Fintype X] :
    fixedPointCount G X (1 : G) = Fintype.card X := by
  have h : fixedBy X (1 : G) = Set.univ := Set.eq_univ_of_forall fun x => by simp
  simp [fixedPointCount, h]

theorem fixedPointCount_le_card {G X : Type*} [Group G] [MulAction G X] [Fintype X] (g : G) :
    fixedPointCount G X g ≤ Fintype.card X :=
  Fintype.card_subtype_le _

/-- Orbit-stabiliser relation in exact quotient form: the orbit of `x` has size equal to the
group order divided by the stabiliser order. The division is exact — the stabiliser order is
positive and the two orders multiply to the group order — so the natural-number quotient
carries no truncation error. -/
theorem orbit_card_eq_card_div_stabilizer {G X : Type*} [Group G] [MulAction G X]
    [Fintype G] [Fintype X] (x : X) :
    Fintype.card (orbit G x) = Fintype.card G / Fintype.card (stabilizer G x) ∧
      0 < Fintype.card (stabilizer G x) ∧
      Fintype.card (stabilizer G x) * Fintype.card (orbit G x) = Fintype.card G := by
  have h : Fintype.card (orbit G x) * Fintype.card (stabilizer G x) = Fintype.card G :=
    MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x
  have hpos : 0 < Fintype.card (stabilizer G x) := Fintype.card_pos
  refine ⟨?_, hpos, ?_⟩
  · rw [← h]
    exact (Nat.mul_div_left (Fintype.card (orbit G x)) hpos).symm
  · rw [mul_comm]
    exact h

theorem stabilizer_card_dvd {G X : Type*} [Group G] [MulAction G X] [Fintype G] [Fintype X]
    (x : X) : Fintype.card (stabilizer G x) ∣ Fintype.card G :=
  ⟨Fintype.card (orbit G x), by
    rw [mul_comm]
    exact (MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x).symm⟩

/-- Burnside's counting identity, kept internal: the general average form
`burnside_average` is the registered statement and this equation is only the arithmetic step
that the product-count and bridge proofs reuse. -/
private theorem orbitCount_mul_card_eq_fixedPointSum {G X : Type*} [Group G] [MulAction G X]
    [Fintype G] [Fintype X] :
    fixedPointSum G X = orbitCount G X * Fintype.card G :=
  MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X

/-- Burnside's lemma as a group average: the number of substitution patterns is the mean
number of colourings fixed by a group element, taken over the group. -/
theorem burnside_average {G X : Type*} [Group G] [MulAction G X] [Fintype G] [Fintype X] :
    (fixedPointSum G X : ℚ) / Fintype.card G = orbitCount G X := by
  have hG : 0 < Fintype.card G := Fintype.card_pos
  have hG' : (Fintype.card G : ℚ) ≠ 0 := by exact_mod_cast hG.ne'
  rw [orbitCount_mul_card_eq_fixedPointSum, Nat.cast_mul, mul_div_cancel_right₀ _ hG']

theorem orbitCount_pos {G X : Type*} [Group G] [MulAction G X] [Fintype G] [Fintype X]
    (hX : Nonempty X) : 0 < orbitCount G X := by
  unfold orbitCount
  exact Fintype.card_pos_iff.mpr ⟨Quotient.mk'' hX.some⟩

theorem fixedBy_prod {G H X Y : Type*} [Group G] [Group H] [MulAction G X] [MulAction H Y]
    (g : G) (h : H) :
    fixedBy (X × Y) (g, h) = fixedBy X g ×ˢ fixedBy Y h := by
  ext p
  obtain ⟨a, b⟩ := p
  show ((g, h) • (a, b) = (a, b)) ↔ (g • a = a ∧ h • b = b)
  rw [show ((g, h) • (a, b) : X × Y) = (g • a, h • b) from rfl, Prod.mk.injEq]

theorem orbit_prod {G H X Y : Type*} [Group G] [Group H] [MulAction G X] [MulAction H Y]
    (x : X) (y : Y) : orbit (G × H) (x, y) = orbit G x ×ˢ orbit H y := by
  ext p
  simp only [MulAction.mem_orbit_iff, Set.mem_prod, Prod.exists]
  constructor
  · rintro ⟨g, h, rfl⟩
    exact ⟨⟨g, rfl⟩, ⟨h, rfl⟩⟩
  · rintro ⟨⟨g, hg⟩, ⟨h, hh⟩⟩
    refine ⟨g, h, ?_⟩
    show (g • x, h • y) = p
    rw [hg, hh]

theorem card_orbit_prod {G H X Y : Type*} [Group G] [Group H] [MulAction G X] [MulAction H Y]
    [Fintype G] [Fintype H] [Fintype X] [Fintype Y] (x : X) (y : Y) :
    Fintype.card (orbit (G × H) (x, y)) =
      Fintype.card (orbit G x) * Fintype.card (orbit H y) := by
  rw [Set.fintypeCard_eq_ncard, orbit_prod, Set.ncard_prod, ← Set.fintypeCard_eq_ncard,
    ← Set.fintypeCard_eq_ncard]

theorem mem_stabilizer_prod {G H X Y : Type*} [Group G] [Group H] [MulAction G X]
    [MulAction H Y] (g : G) (h : H) (x : X) (y : Y) :
    ((g, h) ∈ stabilizer (G × H) (x, y)) ↔
      (g ∈ stabilizer G x ∧ h ∈ stabilizer H y) := by
  show ((g, h) • (x, y) = (x, y)) ↔ (g • x = x ∧ h • y = y)
  rw [show ((g, h) • (x, y) : X × Y) = (g • x, h • y) from rfl, Prod.mk.injEq]

theorem fixedPointSum_prod {G H X Y : Type*} [Group G] [Group H] [MulAction G X]
    [MulAction H Y] [Fintype G] [Fintype H] [Fintype X] [Fintype Y] :
    fixedPointSum (G × H) (X × Y) =
      fixedPointSum G X * fixedPointSum H Y := by
  simp only [fixedPointSum]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
  simp only [fixedPointCount, fixedBy_prod, Set.fintypeCard_eq_ncard, Set.ncard_prod]

theorem orbitCount_prod {G H X Y : Type*} [Group G] [Group H] [MulAction G X] [MulAction H Y]
    [Fintype G] [Fintype H] [Fintype X] [Fintype Y] :
    orbitCount (G × H) (X × Y) = orbitCount G X * orbitCount H Y := by
  have hGH : fixedPointSum (G × H) (X × Y) =
      orbitCount (G × H) (X × Y) * (Fintype.card G * Fintype.card H) := by
    rw [orbitCount_mul_card_eq_fixedPointSum, Fintype.card_prod]
  have h1 : orbitCount (G × H) (X × Y) * (Fintype.card G * Fintype.card H) =
      (orbitCount G X * Fintype.card G) * (orbitCount H Y * Fintype.card H) :=
    calc orbitCount (G × H) (X × Y) * (Fintype.card G * Fintype.card H)
        = fixedPointSum (G × H) (X × Y) := hGH.symm
      _ = fixedPointSum G X * fixedPointSum H Y := fixedPointSum_prod
      _ = (orbitCount G X * Fintype.card G) * (orbitCount H Y * Fintype.card H) := by
        rw [orbitCount_mul_card_eq_fixedPointSum (G := G) (X := X),
          orbitCount_mul_card_eq_fixedPointSum (G := H) (X := Y)]
  have h2 : orbitCount (G × H) (X × Y) * (Fintype.card G * Fintype.card H) =
      (orbitCount G X * orbitCount H Y) * (Fintype.card G * Fintype.card H) := by
    rw [h1]
    ring
  exact Nat.mul_right_cancel (Nat.mul_pos (Fintype.card_pos) (Fintype.card_pos)) h2

theorem fixedPointCount_eq_card_of_forall {G X : Type*} [Group G] [MulAction G X]
    [Fintype X] (g : G) (h : ∀ x : X, g • x = x) : fixedPointCount G X g = Fintype.card X := by
  have hset : fixedBy X g = Set.univ := Set.eq_univ_of_forall fun x => h x
  simp [fixedPointCount, hset]

/-! ## Concrete binary substitution model on two equivalent sites -/

/-- Constant colouring with both sites unsubstituted. -/
def patternFF : Fin 2 → Bool := fun _ => false

/-- One substituted site, the other unsubstituted. -/
def patternFT : Fin 2 → Bool := ![false, true]

/-- Constant colouring with both sites substituted. -/
def patternTT : Fin 2 → Bool := fun _ => true

/-- The three distinguishable binary substitution patterns of two equivalent sites. -/
def twoSitePatterns : Finset (Fin 2 → Bool) := {patternFF, patternFT, patternTT}

/-- Colourings identified by exchanging the two equivalent sites. -/
def exchangeSites (f : Fin 2 → Bool) : Fin 2 → Bool :=
  fun i => f (Equiv.swap (0 : Fin 2) 1 i)

/-- Two colourings describe the same substitution pattern when one is obtained from the
other by the site exchange. -/
def SamePattern (f g : Fin 2 → Bool) : Prop := f = g ∨ f = exchangeSites g

theorem twoSitePatterns_card : twoSitePatterns.card = 3 := by
  have h1 : patternFF ∉ ({patternFT, patternTT} : Finset (Fin 2 → Bool)) := by decide
  have h2 : patternFT ∉ ({patternTT} : Finset (Fin 2 → Bool)) := by decide
  rw [twoSitePatterns, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_singleton]

/-- Every binary colouring of the two sites is a substitution pattern represented in
`twoSitePatterns`. -/
theorem twoSitePatterns_cover (f : Fin 2 → Bool) :
    ∃ p ∈ twoSitePatterns, SamePattern f p := by
  cases h0 : f 0 <;> cases h1 : f 1
  · exact ⟨patternFF, by simp [twoSitePatterns], Or.inl (funext (fun i => by
      fin_cases i <;> simp [patternFF, h0, h1]))⟩
  · exact ⟨patternFT, by simp [twoSitePatterns], Or.inl (funext (fun i => by
      fin_cases i <;> simp [patternFT, h0, h1]))⟩
  · refine ⟨patternFT, by simp [twoSitePatterns], Or.inr (funext (fun i => by
      fin_cases i <;> simp [patternFT, exchangeSites, h0, h1]))⟩
  · exact ⟨patternTT, by simp [twoSitePatterns], Or.inl (funext (fun i => by
      fin_cases i <;> simp [patternTT, h0, h1]))⟩

/-- The three representatives are pairwise inequivalent, so no two of them describe the
same substitution pattern. -/
theorem twoSitePatterns_antichain {p q : Fin 2 → Bool} (hp : p ∈ twoSitePatterns)
    (hq : q ∈ twoSitePatterns) (h : SamePattern p q) : p = q := by
  simp only [twoSitePatterns, Finset.mem_insert, Finset.mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
  · rfl
  · exfalso
    rcases h with h | h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  · exfalso
    rcases h with h | h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  · exfalso
    rcases h with h | h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  · rfl
  · exfalso
    rcases h with h | h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  · exfalso
    rcases h with h | h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  · exfalso
    rcases h with h | h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  · rfl

theorem modelAssumptions_bridge {G X : Type*} [Group G] [MulAction G X] [Fintype G]
    [Fintype X] (M : ModelAssumptions G X) :
    (fixedPointSum G X : ℚ) / Fintype.card G = orbitCount G X ∧
      0 < orbitCount G X ∧ fixedPointCount G X (1 : G) = Fintype.card X := by
  exact ⟨burnside_average (G := G) (X := X), orbitCount_pos M.nonempty_sites,
    fixedPointCount_one⟩

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions (Equiv.Perm (Fin 2)) (Fin 2)) :=
  ⟨⟨⟨0⟩⟩⟩

end ChemPaperLib.Structure.BurnsideOrbits
