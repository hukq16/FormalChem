import ChemPaperLib.Composition.PetriNet
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Place invariants and conserved species pools

A rational weight on places assigns a mass to each marking. A single firing
changes this mass by the weight of its incidence column. Conversely, firing
from the input multiset itself realizes every column, so conservation from
every initial marking detects the whole left kernel.

Reference: T. Murata, *Petri nets: properties, analysis and applications*,
Proceedings of the IEEE 77 (1989), 541–580.
-/

namespace ChemPaperLib.Composition.PlaceInvariants

open Matrix ChemPaperLib.Composition.PetriNet

variable {P T : Type*} [Fintype P] [Fintype T]

/-- The integer incidence matrix of the net, with scalars extended to ℚ. -/
def rationalIncidence (N : Net P T) : Matrix P T ℚ :=
  (incidence N).map (Int.castRingHom ℚ)

/-- The row-vector equation for a rational left kernel vector. -/
def IsLeftKernel (N : Net P T) (y : P → ℚ) : Prop :=
  y ᵥ* rationalIncidence N = 0

/-- A P-semiflow is a nonzero, nonnegative place invariant. -/
def IsPSemiflow (N : Net P T) (y : P → ℚ) : Prop :=
  (∀ p, 0 ≤ y p) ∧ y ≠ 0 ∧ IsLeftKernel N y

/-- Evaluate the linear functional with coefficients `y` on the marking. -/
def weightedMass (y : P → ℚ) (m : Marking P) : ℚ :=
  dotProductBilin ℚ ℚ y (fun p => (m p : ℚ))

variable {N : Net P T} {y : P → ℚ} {m n : Marking P} {t : T} {ts : List T}

/-- On integer weights the rational kernel recovers the original P-invariant predicate. -/
theorem isLeftKernel_intCast_iff (w : P → ℤ) :
    IsLeftKernel N (fun p => (w p : ℚ)) ↔ IsPInvariant N w := by
  change (Int.castRingHom ℚ ∘ w) ᵥ* (incidence N).map (Int.castRingHom ℚ) = 0 ↔
    w ᵥ* incidence N = 0
  simp only [funext_iff, Pi.zero_apply, ← (Int.castRingHom ℚ).map_vecMul (incidence N) w]
  exact forall_congr' fun _ => Int.cast_eq_zero

/-- The change in the weighted pool is determined by the fired transition. -/
theorem weightedMass_fire_change (h : Fire N m t n) :
    weightedMass y n = weightedMass y m + (y ᵥ* rationalIncidence N) t := by
  have hcol : (fun p => (n p : ℚ)) =
      (fun p => (m p : ℚ)) + (rationalIncidence N).col t := by
    funext p
    have hp := congrFun (fire_state h) p
    change (n p : ℤ) = (m p : ℤ) + incidence N p t at hp
    change (n p : ℚ) = (m p : ℚ) + ((incidence N p t : ℤ) : ℚ)
    exact_mod_cast hp
  change y ⬝ᵥ _ = y ⬝ᵥ _ + _
  rw [hcol, dotProduct_add, vecMul_apply]

theorem weightedMass_fire (hy : IsLeftKernel N y) (h : Fire N m t n) :
    weightedMass y n = weightedMass y m := by
  rw [weightedMass_fire_change h, show y ᵥ* rationalIncidence N = 0 from hy]
  exact add_zero _

theorem weightedMass_fires (hy : IsLeftKernel N y) (h : Fires N m ts n) :
    weightedMass y n = weightedMass y m := by
  induction h with
  | nil => rfl
  | cons step _ ih => exact ih.trans (weightedMass_fire hy step)

theorem weightedMass_reachable (hy : IsLeftKernel N y) (h : Reachable N m n) :
    weightedMass y n = weightedMass y m := by
  obtain ⟨ts, hts⟩ := h
  exact weightedMass_fires hy hts

theorem IsPSemiflow.conserved (hy : IsPSemiflow N y) (h : Reachable N m n) :
    weightedMass y n = weightedMass y m :=
  weightedMass_reachable hy.2.2 h

/-- Testing conservation at every possible initial marking detects every column. -/
theorem isLeftKernel_iff_conserved :
    IsLeftKernel N y ↔ ∀ a b, Reachable N a b → weightedMass y b = weightedMass y a := by
  refine ⟨fun hy _ _ => weightedMass_reachable hy, ?_⟩
  intro h
  funext t
  have step : Fire N (N.input.col t) t (N.output.col t) :=
    ⟨0, (add_zero _).symm, (add_zero _).symm⟩
  have same := h _ _ ⟨[t], .cons step (.nil _)⟩
  have changeMass := weightedMass_fire_change (y := y) step
  rw [same] at changeMass
  exact (add_eq_left.mp changeMass.symm)

/-- Weights whose linear functional vanishes on each transition displacement. -/
def conservationSpace (N : Net P T) : Submodule ℚ (P → ℚ) where
  carrier := {y | ∀ t, y ⬝ᵥ (rationalIncidence N).col t = 0}
  zero_mem' := fun _ => zero_dotProduct _
  add_mem' := by
    intro x y hx hy t
    rw [add_dotProduct, hx t, hy t, add_zero]
  smul_mem' := by
    intro c y hy t
    rw [smul_dotProduct, hy t, smul_zero]

theorem conservationSpace_eq_ker (N : Net P T) :
    conservationSpace N = LinearMap.ker (rationalIncidence N)ᵀ.mulVecLin := by
  ext y
  change (∀ t, y ⬝ᵥ (rationalIncidence N).col t = 0) ↔ (rationalIncidence N)ᵀ *ᵥ y = 0
  rw [mulVec_transpose]
  exact ⟨fun h => funext h, fun h t => congrFun h t⟩

theorem finrank_conservationSpace_add_rank (N : Net P T) :
    Module.finrank ℚ (conservationSpace N) + (rationalIncidence N).rank = Fintype.card P := by
  rw [conservationSpace_eq_ker, ← rank_transpose (rationalIncidence N), Nat.add_comm, Matrix.rank,
    LinearMap.finrank_range_add_finrank_ker, Module.finrank_fintype_fun_eq_card]

/-- One positive weight vector preserves mass for every initial marking. -/
def IsConservative (N : Net P T) : Prop :=
  ∃ y : P → ℚ, (∀ p, 0 < y p) ∧
    ∀ a b, Reachable N a b → weightedMass y b = weightedMass y a

theorem conservative_iff_positive_leftKernel :
    IsConservative N ↔ ∃ y : P → ℚ, (∀ p, 0 < y p) ∧ IsLeftKernel N y := by
  simp only [IsConservative, isLeftKernel_iff_conserved]

/-- Each place can account for at most the entire initial mass of a positive pool. -/
theorem reachable_place_le (hpos : ∀ p, 0 < y p) (hy : IsLeftKernel N y)
    (h : Reachable N m n) (p : P) : (n p : ℚ) ≤ weightedMass y m / y p := by
  apply (le_div_iff₀ (hpos p)).2
  rw [← weightedMass_reachable hy h, mul_comm]
  exact Finset.single_le_sum (f := fun q => y q * (n q : ℚ))
    (fun q _ => mul_nonneg (hpos q).le (Nat.cast_nonneg _)) (Finset.mem_univ p)

/-- Each initial marking admits one natural bound for all reachable token counts. -/
def IsStructurallyBounded (N : Net P T) : Prop :=
  ∀ m, ∃ B : ℕ, ∀ n, Reachable N m n → ∀ p, n p ≤ B

theorem IsConservative.structurallyBounded (hN : IsConservative N) : IsStructurallyBounded N := by
  obtain ⟨y, hpos, hy⟩ := conservative_iff_positive_leftKernel.mp hN
  intro m
  let bound := fun p => ⌈weightedMass y m / y p⌉₊
  refine ⟨Finset.univ.sup bound, fun n hn p => ?_⟩
  have hp : (n p : ℚ) ≤ (bound p : ℚ) := (reachable_place_le hpos hy hn p).trans (Nat.le_ceil _)
  exact (Nat.cast_le.mp hp).trans (Finset.le_sup (Finset.mem_univ p))

/-- Data for a conserved pool measured between two reachable markings. -/
structure ModelAssumptions (P T : Type*) [Fintype P] [Fintype T] where
  net : Net P T
  initial : Marking P
  observed : Marking P
  reachable : Reachable net initial observed
  weight : P → ℚ
  positive : ∀ p, 0 < weight p
  balance : IsLeftKernel net weight

theorem modelAssumptions_bridge (A : ModelAssumptions P T) :
    weightedMass A.weight A.observed = weightedMass A.weight A.initial ∧
      ∀ p, (A.observed p : ℚ) ≤ weightedMass A.weight A.initial / A.weight p :=
  ⟨weightedMass_reachable A.balance A.reachable, reachable_place_le A.positive A.balance A.reachable⟩

end ChemPaperLib.Composition.PlaceInvariants

namespace ChemPaperLib.Composition.PlaceInvariants

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions Unit Unit) := by
  refine ⟨⟨⟨0, 0⟩, 0, 0, ⟨[], .nil _⟩, fun _ => 1, fun _ => zero_lt_one, ?_⟩⟩
  funext t
  simp [Matrix.vecMul, dotProduct, rationalIncidence, PetriNet.incidence]

end ChemPaperLib.Composition.PlaceInvariants
