import ChemPaperLib.Foundations.Stoichiometry
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Complexes, net reaction vectors and the free commutative algebra on species

Species complexes form the free commutative additive monoid on the species set. Sending each
multiplicity to its integer value embeds complexes into the free abelian group of net reactions.
In the species algebra over ℤ, multiplying the monomials of two complexes adds their exponents.
A net reaction with coefficients in ℤ also determines a linear form in the polynomial algebra
over ℚ. Each species variable has its signed reaction coefficient cast from ℤ to ℚ.
Composition adds these forms, and the empty reaction gives the zero polynomial.

For finitely many species, element counting is additive. Its kernel consists of the balanced
reactions, and balance of every matrix column is equivalent to element balance of the matrix.
Topology, measure theory, and uniqueness of element decompositions are outside the scope
of these algebraic statements.
-/

namespace ChemPaperLib.Composition.StoichiometricMonoid

noncomputable section

/-- Nonnegative species complexes: the free commutative monoid on the species set. -/
abbrev Complex (S : Type*) := S →₀ ℕ

/-- Signed net reaction vectors: the free abelian group on the species set. -/
abbrev NetReaction (S : Type*) := S →₀ ℤ

/-- Free commutative algebra on the species set: the monoid algebra of complexes. -/
abbrev SpeciesAlgebra (S : Type*) := MvPolynomial S ℤ

/-- Canonical map from complexes to signed net reaction vectors. -/
def netOfComplex {S : Type*} [DecidableEq S] (c : Complex S) : NetReaction S :=
  Finsupp.mapRange (fun n : ℕ => (n : ℤ)) (by simp) c

/-- The monomial attached to a species complex. -/
def complexMonomial {S : Type*} (c : Complex S) : SpeciesAlgebra S :=
  MvPolynomial.monomial c 1

/-- Linear form of a net reaction in the rational-coefficient algebra: the coefficient of the
species `s` is the signed reaction coefficient `r s`. -/
def reactionLinearForm {S : Type*} (r : NetReaction S) : MvPolynomial S ℚ :=
  r.support.sum fun s => (r s : ℚ) • MvPolynomial.X s

/-- Composition of two reactions, addition of net vectors. -/
def compose {S : Type*} (r s : NetReaction S) : NetReaction S := r + s

/-- The empty reaction. -/
def emptyReaction (S : Type*) : NetReaction S := 0

/-- Scaling of a reaction by an integer reaction extent. -/
def scaleReaction {S : Type*} (k : ℤ) (r : NetReaction S) : NetReaction S := k • r

/-- Element counts of a net reaction vector. -/
def elementCount {E S : Type*} [Fintype S] (elem : E → S → ℤ) (r : NetReaction S) : E → ℤ :=
  fun e => ∑ s, elem e s * r s

/-- A column of a stoichiometric matrix read as a net reaction vector. -/
def columnReaction {iota kappa : Type*} [Fintype iota]
    (S : ChemPaperLib.Foundations.Stoichiometry.StoichMatrix iota kappa) (r : kappa) :
    NetReaction iota :=
  Finsupp.onFinset Finset.univ (fun i => S i r) (fun i _ => Finset.mem_univ i)

/-- A reaction is balanced when every element count vanishes. -/
def ReactionBalanced {E S : Type*} [Fintype S] (elem : E → S → ℤ) (r : NetReaction S) : Prop :=
  elementCount elem r = 0

/-- Data for a pair of balanced reactions over a finite species set. -/
structure ModelAssumptions (E S : Type*) [Fintype S] where
  elem : E → S → ℤ
  r : NetReaction S
  s : NetReaction S
  balanced_r : ReactionBalanced elem r
  balanced_s : ReactionBalanced elem s

theorem netOfComplex_add {S : Type*} [DecidableEq S] (c d : Complex S) :
    netOfComplex (c + d) = netOfComplex c + netOfComplex d := by
  exact Finsupp.mapRange_add Nat.cast_add c d

theorem netOfComplex_injective {S : Type*} [DecidableEq S] :
    Function.Injective (netOfComplex (S := S)) := by
  exact Finsupp.mapRange_injective (fun n : ℕ => (n : ℤ)) (by simp) Nat.cast_injective

theorem complexMonomial_mul {S : Type*} (c d : Complex S) :
    complexMonomial c * complexMonomial d = complexMonomial (c + d) := by
  simp [complexMonomial, MvPolynomial.monomial_mul_monomial]

theorem complexMonomial_injective {S : Type*} :
    Function.Injective (complexMonomial (S := S)) := by
  intro c d h
  simpa [complexMonomial, MvPolynomial.monomial_eq_monomial_iff] using h

/-- The linear form of a net reaction is additive: composing reactions adds their linear forms in
the rational-coefficient algebra. -/
theorem reactionLinearForm_add {S : Type*} (r s : NetReaction S) :
    reactionLinearForm (compose r s) = reactionLinearForm r + reactionLinearForm s := by
  let term (i : S) (n : ℤ) : MvPolynomial S ℚ := (n : ℚ) • MvPolynomial.X i
  change (r + s).sum term = r.sum term + s.sum term
  apply Finsupp.sum_add_index'
  · intro i
    simp [term]
  · intro i n m
    simp [term, add_smul]

/-- The empty reaction has vanishing linear form. -/
theorem reactionLinearForm_zero (S : Type*) :
    reactionLinearForm (emptyReaction S) = 0 := by
  simp [reactionLinearForm, emptyReaction]

theorem compose_assoc {S : Type*} (r s t : NetReaction S) :
    compose (compose r s) t = compose r (compose s t) := by
  exact add_assoc r s t

theorem compose_empty_left {S : Type*} (r : NetReaction S) :
    compose (emptyReaction S) r = r := by
  exact zero_add r

theorem compose_empty_right {S : Type*} (r : NetReaction S) :
    compose r (emptyReaction S) = r := by
  exact add_zero r

theorem elementCount_add {E S : Type*} [Fintype S] (elem : E → S → ℤ) (r s : NetReaction S) :
    elementCount elem (compose r s) = elementCount elem r + elementCount elem s := by
  funext e
  simp [elementCount, compose, mul_add, Finset.sum_add_distrib]

theorem elementCount_zero {E S : Type*} [Fintype S] (elem : E → S → ℤ) :
    elementCount elem (emptyReaction S) = 0 := by
  funext e
  simp [elementCount, emptyReaction]

theorem elementCount_neg {E S : Type*} [Fintype S] (elem : E → S → ℤ) (r : NetReaction S) :
    elementCount elem (-r) = -elementCount elem r := by
  funext e
  simp [elementCount, Finset.sum_neg_distrib]

theorem reactionBalanced_iff {E S : Type*} [Fintype S] (elem : E → S → ℤ) (r : NetReaction S) :
    ReactionBalanced elem r ↔ ∀ e, ∑ s, elem e s * r s = 0 := by
  exact funext_iff

theorem reactionBalanced_compose {E S : Type*} [Fintype S] {elem : E → S → ℤ}
    {r s : NetReaction S} (hr : ReactionBalanced elem r) (hs : ReactionBalanced elem s) :
    ReactionBalanced elem (compose r s) := by
  change elementCount elem (compose r s) = 0
  rw [elementCount_add, hr, hs, add_zero]

theorem elementBalanced_iff_column_balanced {eps iota kappa : Type*} [Fintype iota]
    (E : ChemPaperLib.Foundations.Stoichiometry.ElementMatrix eps iota)
    (S : ChemPaperLib.Foundations.Stoichiometry.StoichMatrix iota kappa) :
    (∀ r, ReactionBalanced (fun e i => E e i) (columnReaction S r)) ↔
      ChemPaperLib.Foundations.Stoichiometry.ElementBalanced E S := by
  simp only [reactionBalanced_iff]
  exact ⟨fun h e r => h r e, fun h r e => h e r⟩

theorem modelAssumptions_bridge {E S : Type*} [Fintype S] (M : ModelAssumptions E S) :
    ReactionBalanced M.elem (compose M.r M.s) ∧
      ReactionBalanced M.elem (scaleReaction 2 M.r) ∧
      ReactionBalanced M.elem (compose M.r (-M.s)) := by
  refine ⟨reactionBalanced_compose M.balanced_r M.balanced_s, ?_, ?_⟩
  · simpa only [scaleReaction, two_zsmul, compose] using
      reactionBalanced_compose M.balanced_r M.balanced_r
  · apply reactionBalanced_compose M.balanced_r
    change elementCount M.elem (-M.s) = 0
    rw [elementCount_neg, M.balanced_s, neg_zero]

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions Unit Unit) :=
  ⟨⟨fun _ _ => 1, 0, 0, elementCount_zero _, elementCount_zero _⟩⟩

end ChemPaperLib.Composition.StoichiometricMonoid
