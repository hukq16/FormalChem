import ChemPaperLib.Composition.StoichiometricMonoid
import Mathlib.Logic.Equiv.Sum

/-!
# Open reaction networks as cospans of finite sets

The places of a serial composite are the quotient of a disjoint union by the
shared boundary. Each transition retains both of its stoichiometric multisets,
pushed forward to the new places. Parallel composition takes disjoint unions.

Reference: J. C. Baez and J. Master, Open Petri nets, MSCS 30 (2020), 314-341.
-/

namespace ChemPaperLib.Composition.OpenNetworks

open ChemPaperLib.Composition.StoichiometricMonoid (Complex)

noncomputable section

universe u v

/-- The two multisets incident with a Petri net transition. -/
inductive Side
  | input
  | output

/-- Boundaries are finite as well, by their embeddings into the finite place set. -/
structure Network (X Y : Type u) where
  Place : Type u
  Transition : Type u
  [finitePlace : Finite Place]
  [finiteTransition : Finite Transition]
  stoich : Side → Transition → Complex Place
  inlet : X ↪ Place
  outlet : Y ↪ Place

attribute [local instance] Network.finitePlace Network.finiteTransition

variable {X Y Z W X' Y' Z' : Type u}

/-- The boundary equivalences are explicit so that tensor laws can reindex their feet. -/
structure Iso {A B C D : Type u} (e : A ≃ C) (f : B ≃ D)
    (N : Network A B) (M : Network C D) where
  place : N.Place ≃ M.Place
  transition : N.Transition ≃ M.Transition
  map_stoich : ∀ s t, Finsupp.mapDomain place (N.stoich s t) = M.stoich s (transition t)
  map_inlet : ∀ x, place (N.inlet x) = M.inlet (e x)
  map_outlet : ∀ y, place (N.outlet y) = M.outlet (f y)

section Pushout

variable {B P Q : Type u} (f : B ↪ P) (g : B ↪ Q)

/-- One generating identification for each shared boundary port. -/
inductive Seam : P ⊕ Q → P ⊕ Q → Prop
  | port (b : B) : Seam (Sum.inl (f b)) (Sum.inr (g b))

/-- The quotient freely imposes the seam identifications. -/
def Glue := Quot (Seam f g)

def Glue.left (p : P) : Glue f g := Quot.mk _ (Sum.inl p)

def Glue.right (q : Q) : Glue f g := Quot.mk _ (Sum.inr q)

theorem glue_boundary (b : B) : Glue.left f g (f b) = Glue.right f g (g b) :=
  Quot.sound (Seam.port b)

/-- Eliminate a glued place using functions agreeing at the seam. -/
def Glue.desc {R : Sort v} (l : P → R) (r : Q → R) (h : ∀ b, l (f b) = r (g b)) :
    Glue f g → R :=
  Quot.lift (Sum.elim l r) (by rintro _ _ ⟨b⟩; exact h b)

theorem glue_universal {R : Sort v} (l : P → R) (r : Q → R)
    (h : ∀ b, l (f b) = r (g b)) :
    ∃! k : Glue f g → R, (∀ p, k (Glue.left f g p) = l p) ∧
      (∀ q, k (Glue.right f g q) = r q) := by
  refine ⟨Glue.desc f g l r h, ⟨fun _ => rfl, fun _ => rfl⟩, ?_⟩
  rintro k ⟨hl, hr⟩
  funext x
  induction x using Quot.inductionOn with
  | _ a => cases a with
    | inl p => exact hl p
    | inr q => exact hr q

theorem glue_left_injective : Function.Injective (Glue.left f g) := by
  intro p p' heq
  let k := Glue.desc f g (fun a => p = a) (fun a => ∃ b, p = f b ∧ g b = a)
    (fun b => propext ⟨fun h => ⟨b, h, rfl⟩, by
      rintro ⟨c, h, eq⟩
      exact (g.injective eq) ▸ h⟩)
  exact (congrArg k heq).mp rfl

theorem glue_right_injective : Function.Injective (Glue.right f g) := by
  intro q q' heq
  let k := Glue.desc f g (fun a => ∃ b, q = g b ∧ f b = a) (fun a => q = a)
    (fun b => propext ⟨by
      rintro ⟨c, h, eq⟩
      exact (f.injective eq) ▸ h, fun h => ⟨b, h, rfl⟩⟩)
  exact (congrArg k heq).mp rfl

end Pushout

/-- Transport the incidence data of a disjoint union of transitions. -/
private def mergeStoich {P Q R T U : Type u} (l : P → R) (r : Q → R)
    (a : T → Complex P) (b : U → Complex Q) : T ⊕ U → Complex R :=
  Sum.elim (fun t => Finsupp.mapDomain l (a t)) (fun t => Finsupp.mapDomain r (b t))

abbrev compose (N : Network X Y) (M : Network Y Z) : Network X Z where
  Place := Glue N.outlet M.inlet
  Transition := N.Transition ⊕ M.Transition
  finitePlace := Finite.of_surjective (Quot.mk (Seam N.outlet M.inlet)) Quot.mk_surjective
  stoich s := mergeStoich (Glue.left N.outlet M.inlet) (Glue.right N.outlet M.inlet)
    (N.stoich s) (M.stoich s)
  inlet := N.inlet.trans ⟨_, glue_left_injective N.outlet M.inlet⟩
  outlet := M.outlet.trans ⟨_, glue_right_injective N.outlet M.inlet⟩

abbrev identity (X : Type u) [Finite X] : Network X X where
  Place := X
  Transition := PEmpty
  stoich _ := PEmpty.elim
  inlet := Function.Embedding.refl _
  outlet := Function.Embedding.refl _

abbrev tensor (N : Network X Y) (M : Network X' Y') : Network (X ⊕ X') (Y ⊕ Y') where
  Place := N.Place ⊕ M.Place
  Transition := N.Transition ⊕ M.Transition
  stoich s := mergeStoich Sum.inl Sum.inr (N.stoich s) (M.stoich s)
  inlet := N.inlet.sumMap M.inlet
  outlet := N.outlet.sumMap M.outlet

/-- Include a place of the first component in a serial composite. -/
abbrev leftPlace (N : Network X Y) (M : Network Y Z) : N.Place → (compose N M).Place :=
  Glue.left N.outlet M.inlet

/-- Include a place of the second component in a serial composite. -/
abbrev rightPlace (N : Network X Y) (M : Network Y Z) : M.Place → (compose N M).Place :=
  Glue.right N.outlet M.inlet

/-- The quotient preserves every input and output multiplicity within each component. -/
theorem compose_stoich (N : Network X Y) (M : Network Y Z) (s : Side) :
    (∀ t p, (compose N M).stoich s (Sum.inl t) (leftPlace N M p) = N.stoich s t p) ∧
    (∀ t p, (compose N M).stoich s (Sum.inr t) (rightPlace N M p) = M.stoich s t p) := by
  exact ⟨fun t p => Finsupp.mapDomain_apply_of_injective (glue_left_injective _ _) (N.stoich s t) p,
    fun t p => Finsupp.mapDomain_apply_of_injective (glue_right_injective _ _) (M.stoich s t) p⟩

theorem tensor_stoich (N : Network X Y) (M : Network X' Y') (s : Side) :
    (∀ t p, (tensor N M).stoich s (Sum.inl t) (Sum.inl p) = N.stoich s t p) ∧
    (∀ t p, (tensor N M).stoich s (Sum.inr t) (Sum.inr p) = M.stoich s t p) := by
  exact ⟨fun t p => Finsupp.mapDomain_apply_of_injective Sum.inl_injective (N.stoich s t) p,
    fun t p => Finsupp.mapDomain_apply_of_injective Sum.inr_injective (M.stoich s t) p⟩

private abbrev descend (N : Network X Y) (M : Network Y Z) {R : Type u}
    (l : N.Place → R) (r : M.Place → R) (h : ∀ y, l (N.outlet y) = r (M.inlet y)) :
    (compose N M).Place → R := Glue.desc _ _ l r h

/-- Rebracket glued places. Each direction descends through both of the seams. -/
def composeAssocPlaces (N : Network X Y) (M : Network Y Z) (K : Network Z W) :
    (compose (compose N M) K).Place ≃ (compose N (compose M K)).Place := by
  let nm := compose N M
  let mk := compose M K
  let forwardNM := descend N M (leftPlace N mk) (rightPlace N mk ∘ leftPlace M K)
    (glue_boundary N.outlet mk.inlet)
  let forward := descend nm K forwardNM (rightPlace N mk ∘ rightPlace M K)
    (fun z => congrArg (rightPlace N mk) (glue_boundary M.outlet K.inlet z))
  let backMK := descend M K (leftPlace nm K ∘ rightPlace N M) (rightPlace nm K)
    (glue_boundary nm.outlet K.inlet)
  let back := descend N mk (leftPlace nm K ∘ leftPlace N M) backMK
    (fun y => congrArg (leftPlace nm K) (glue_boundary N.outlet M.inlet y))
  refine ⟨forward, back, ?_, ?_⟩
  · rintro ⟨(⟨a⟩ | p)⟩
    · rcases a with ⟨p | p⟩ <;> rfl
    · rfl
  · rintro ⟨(p | ⟨a⟩)⟩
    · rfl
    · rcases a with ⟨p | p⟩ <;> rfl

/-- Serial associativity, including the canonical actions on places and transitions. -/
theorem compose_assoc (N : Network X Y) (M : Network Y Z) (K : Network Z W) :
    ∃ i : Iso (Equiv.refl X) (Equiv.refl W) (compose (compose N M) K)
        (compose N (compose M K)),
      i.place = composeAssocPlaces N M K ∧ i.transition = Equiv.sumAssoc _ _ _ := by
  refine ⟨⟨composeAssocPlaces N M K, Equiv.sumAssoc _ _ _, ?_, fun _ => rfl, fun _ => rfl⟩,
    rfl, rfl⟩
  rintro s ((t | t) | t) <;>
    simp only [Equiv.sumAssoc_apply_inl_inl, Equiv.sumAssoc_apply_inl_inr,
        Equiv.sumAssoc_apply_inr, compose, mergeStoich, Sum.elim_inl, Sum.elim_inr,
        ← Finsupp.mapDomain_comp] <;> rfl

theorem compose_left_unit [Finite X] (N : Network X Y) :
    ∃ i : Iso (Equiv.refl X) (Equiv.refl Y) (compose (identity X) N) N,
      (∀ p, i.place (rightPlace (identity X) N p) = p) ∧ i.transition = Equiv.emptySum _ _ := by
  let e : (compose (identity X) N).Place ≃ N.Place := {
    toFun := descend (identity X) N N.inlet id (fun _ => rfl)
    invFun := rightPlace (identity X) N
    left_inv := by
      rintro ⟨(x | p)⟩
      · exact (glue_boundary (identity X).outlet N.inlet x).symm
      · rfl
    right_inv := fun _ => rfl }
  refine ⟨⟨e, Equiv.emptySum _ _, ?_, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, rfl⟩
  rintro s (t | t)
  · exact t.elim
  · change Finsupp.mapDomain e (Finsupp.mapDomain _ (N.stoich s t)) = N.stoich s t
    rw [← Finsupp.mapDomain_comp]
    exact Finsupp.mapDomain_id

theorem compose_right_unit [Finite Y] (N : Network X Y) :
    ∃ i : Iso (Equiv.refl X) (Equiv.refl Y) (compose N (identity Y)) N,
      (∀ p, i.place (leftPlace N (identity Y) p) = p) ∧ i.transition = Equiv.sumEmpty _ _ := by
  let e : (compose N (identity Y)).Place ≃ N.Place := {
    toFun := descend N (identity Y) id N.outlet (fun _ => rfl)
    invFun := leftPlace N (identity Y)
    left_inv := by
      rintro ⟨(p | y)⟩
      · rfl
      · exact glue_boundary N.outlet (identity Y).inlet y
    right_inv := fun _ => rfl }
  refine ⟨⟨e, Equiv.sumEmpty _ _, ?_, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, rfl⟩
  rintro s (t | t)
  · change Finsupp.mapDomain e (Finsupp.mapDomain _ (N.stoich s t)) = N.stoich s t
    rw [← Finsupp.mapDomain_comp]
    exact Finsupp.mapDomain_id
  · exact t.elim

theorem tensor_assoc {A B : Type u} (N : Network X Y) (M : Network X' Y') (K : Network A B) :
    ∃ i : Iso (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _) (tensor (tensor N M) K)
        (tensor N (tensor M K)),
      i.place = Equiv.sumAssoc _ _ _ ∧ i.transition = Equiv.sumAssoc _ _ _ := by
  refine ⟨⟨Equiv.sumAssoc _ _ _, Equiv.sumAssoc _ _ _, ?_, ?_, ?_⟩, rfl, rfl⟩
  · rintro s ((t | t) | t) <;>
      simp only [Equiv.sumAssoc_apply_inl_inl, Equiv.sumAssoc_apply_inl_inr,
        Equiv.sumAssoc_apply_inr, tensor, mergeStoich, Sum.elim_inl, Sum.elim_inr,
        ← Finsupp.mapDomain_comp] <;> rfl
  · rintro ((x | x) | x) <;> rfl
  · rintro ((y | y) | y) <;> rfl

/-- The empty network serves as the parallel unit. -/
abbrev emptyNetwork : Network PEmpty.{u+1} PEmpty := identity _

theorem tensor_left_unit (N : Network X Y) :
    ∃ i : Iso (Equiv.emptySum PEmpty.{u+1} X) (Equiv.emptySum PEmpty.{u+1} Y) (tensor emptyNetwork.{u} N) N,
      i.place = Equiv.emptySum _ _ ∧ i.transition = Equiv.emptySum _ _ := by
  refine ⟨⟨Equiv.emptySum _ _, Equiv.emptySum _ _, ?_, ?_, ?_⟩, rfl, rfl⟩
  · rintro s (t | t)
    · exact t.elim
    · change Finsupp.mapDomain _ (Finsupp.mapDomain _ (N.stoich s t)) = N.stoich s t
      rw [← Finsupp.mapDomain_comp]
      exact Finsupp.mapDomain_id
  · rintro (x | x)
    · exact x.elim
    · rfl
  · rintro (y | y)
    · exact y.elim
    · rfl

theorem tensor_right_unit (N : Network X Y) :
    ∃ i : Iso (Equiv.sumEmpty X PEmpty.{u+1}) (Equiv.sumEmpty Y PEmpty.{u+1}) (tensor N emptyNetwork.{u}) N,
      i.place = Equiv.sumEmpty _ _ ∧ i.transition = Equiv.sumEmpty _ _ := by
  refine ⟨⟨Equiv.sumEmpty _ _, Equiv.sumEmpty _ _, ?_, ?_, ?_⟩, rfl, rfl⟩
  · rintro s (t | t)
    · change Finsupp.mapDomain _ (Finsupp.mapDomain _ (N.stoich s t)) = N.stoich s t
      rw [← Finsupp.mapDomain_comp]
      exact Finsupp.mapDomain_id
    · exact t.elim
  · rintro (x | x)
    · rfl
    · exact x.elim
  · rintro (y | y)
    · rfl
    · exact y.elim

/-- Swap both summands, including their boundaries and stoichiometric data. -/
def braiding (N : Network X Y) (M : Network X' Y') :
    Iso (Equiv.sumComm _ _) (Equiv.sumComm _ _) (tensor N M) (tensor M N) where
  place := Equiv.sumComm _ _
  transition := Equiv.sumComm _ _
  map_stoich := by
    rintro s (t | t) <;>
      dsimp only [tensor, mergeStoich, Equiv.sumComm, Sum.elim_inl, Sum.elim_inr] <;>
      simp only [← Finsupp.mapDomain_comp] <;> rfl
  map_inlet := by rintro (x | x) <;> rfl
  map_outlet := by rintro (y | y) <;> rfl

theorem tensor_braiding (N : Network X Y) (M : Network X' Y') :
    ∃! i : Iso (Equiv.sumComm _ _) (Equiv.sumComm _ _) (tensor N M) (tensor M N),
      i.place = Equiv.sumComm _ _ ∧ i.transition = Equiv.sumComm _ _ := by
  refine ⟨braiding N M, ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨p, t, hs, hi, ho⟩ ⟨rfl, rfl⟩
  rfl

theorem braiding_involutive (N : Network X Y) (M : Network X' Y') :
    (∀ p, (braiding M N).place ((braiding N M).place p) = p) ∧
    (∀ t, (braiding M N).transition ((braiding N M).transition t) = t) := by
  constructor <;> rintro (_ | _) <;> rfl

section Interchange

variable (N : Network X Y) (K : Network Y Z) (M : Network X' Y') (L : Network Y' Z')

/-- Distribute the quotient over the two parallel components. -/
def interchangePlaces :
    (tensor (compose N K) (compose M L)).Place ≃ (compose (tensor N M) (tensor K L)).Place := by
  let left := tensor N M
  let right := tensor K L
  let fromNK := descend N K (leftPlace left right ∘ Sum.inl) (rightPlace left right ∘ Sum.inl)
    (fun y => glue_boundary left.outlet right.inlet (Sum.inl y))
  let fromML := descend M L (leftPlace left right ∘ Sum.inr) (rightPlace left right ∘ Sum.inr)
    (fun y => glue_boundary left.outlet right.inlet (Sum.inr y))
  let back := descend left right (Sum.map (leftPlace N K) (leftPlace M L))
    (Sum.map (rightPlace N K) (rightPlace M L)) (by
      rintro (y | y)
      · exact congrArg Sum.inl (glue_boundary N.outlet K.inlet y)
      · exact congrArg Sum.inr (glue_boundary M.outlet L.inlet y))
  refine ⟨Sum.elim fromNK fromML, back, ?_, ?_⟩
  · rintro (p | q)
    · rcases p with ⟨a | b⟩ <;> rfl
    · rcases q with ⟨a | b⟩ <;> rfl
  · rintro ⟨(p | q)⟩
    · cases p <;> rfl
    · cases q <;> rfl

theorem interchange :
    ∃ i : Iso (Equiv.refl _) (Equiv.refl _) (tensor (compose N K) (compose M L))
        (compose (tensor N M) (tensor K L)),
      i.place = interchangePlaces N K M L ∧ i.transition = Equiv.sumSumSumComm _ _ _ _ := by
  refine ⟨⟨interchangePlaces N K M L, Equiv.sumSumSumComm _ _ _ _, ?_, ?_, ?_⟩, rfl, rfl⟩
  · rintro s ((t | t) | (t | t)) <;>
      change Finsupp.mapDomain _ (Finsupp.mapDomain _ (Finsupp.mapDomain _ _)) =
        Finsupp.mapDomain _ (Finsupp.mapDomain _ _) <;>
      simp only [← Finsupp.mapDomain_comp] <;> rfl
  · rintro (x | x) <;> rfl
  · rintro (z | z) <;> rfl

end Interchange

/-- Compatible place labels on two networks to be composed. -/
structure ModelAssumptions (X Y Z R : Type u) where
  first : Network X Y
  second : Network Y Z
  labelFirst : first.Place → R
  labelSecond : second.Place → R
  compatible : ∀ y, labelFirst (first.outlet y) = labelSecond (second.inlet y)

/-- The common labeling is unique and computes labeled stoichiometry on either component. -/
theorem modelAssumptions_bridge {R : Type u} (A : ModelAssumptions X Y Z R) :
    ∃! k : (compose A.first A.second).Place → R,
      (∀ p, k (leftPlace A.first A.second p) = A.labelFirst p) ∧
      (∀ q, k (rightPlace A.first A.second q) = A.labelSecond q) ∧
      (∀ s t, Finsupp.mapDomain k ((compose A.first A.second).stoich s t) =
        Sum.elim (fun a => Finsupp.mapDomain A.labelFirst (A.first.stoich s a))
          (fun b => Finsupp.mapDomain A.labelSecond (A.second.stoich s b)) t) := by
  obtain ⟨k, ⟨hl, hr⟩, unique⟩ := glue_universal _ _ _ _ A.compatible
  refine ⟨k, ⟨hl, hr, ?_⟩, fun m hm => unique m ⟨hm.1, hm.2.1⟩⟩
  rintro s (t | t)
  · change Finsupp.mapDomain k (Finsupp.mapDomain _ _) = Finsupp.mapDomain A.labelFirst _
    rw [← Finsupp.mapDomain_comp, show k ∘ leftPlace A.first A.second = A.labelFirst from funext hl]
  · change Finsupp.mapDomain k (Finsupp.mapDomain _ _) = Finsupp.mapDomain A.labelSecond _
    rw [← Finsupp.mapDomain_comp, show k ∘ rightPlace A.first A.second = A.labelSecond from funext hr]

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions Unit Unit Unit Unit) :=
  ⟨⟨identity Unit, identity Unit, id, id, fun _ => rfl⟩⟩

end ChemPaperLib.Composition.OpenNetworks
