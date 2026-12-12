import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Category.RelCat
import Mathlib.CategoryTheory.PathCategory.Basic
import Mathlib.Data.Fintype.Sum

/-!
# Finite parallel wiring diagrams

A box has two banks of labeled ports. Two Boolean incidence matrices per box
wire the shell inputs to its inputs and its outputs to the shell outputs.
Boxes are parallel branches; insertion composes the matrices along each new
branch. A relational system transmits a signal whenever some branch carries
it. The empty family of boxes gives the empty relation.

The shape is the path category of the directed incidence graph. Each actual
input or output wire is a separate edge, and each box contributes one process
edge. All paths have length at most three. The interpretation sends wires to
singleton relations and process edges to the assigned systems.
-/

namespace ChemPaperLib.Composition.WiringDiagrams

open CategoryTheory
open scoped Classical
attribute [local instance 2000] Classical.propDecidable

structure Interface where
  inputs : Nat
  outputs : Nat

/-- Ports in a bank are labeled by their finite indices. -/
abbrev PortSet (n : Nat) : RelCat := Fin n

/-- The category of finite port banks and relational systems. An object is its
arity, an arrow is a Boolean matrix, and composition is the relational product. -/
def systemCategory : Cat.{0, 0} :=
  letI : Category.{0} Nat := {
    Hom := fun m n => PortSet m ⟶ PortSet n
    id := fun n => 𝟙 (PortSet n)
    comp := fun f g => f ≫ g
    id_comp := fun f => Category.id_comp f
    comp_id := fun f => Category.comp_id f
    assoc := fun f g h => Category.assoc f g h }
  Cat.of Nat

abbrev System (A : Interface) := PortSet A.inputs ⟶ PortSet A.outputs

structure Branch (O : Interface) where
  box : Interface
  incoming : PortSet O.inputs ⟶ PortSet box.inputs
  outgoing : PortSet box.outputs ⟶ PortSet O.outputs

abbrev Diagram (I : Type) [Fintype I] (O : Interface) := I → Branch O

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable {O : Interface}

def Branch.insert (b : Branch O) (c : Branch b.box) : Branch O :=
  ⟨c.box, b.incoming ≫ c.incoming, c.outgoing ≫ b.outgoing⟩

def identity (O : Interface) : Diagram Unit O :=
  fun _ => ⟨O, 𝟙 _, 𝟙 _⟩

/-- The survivors of an insertion and the entire family of new labels. -/
abbrev Slots (I : Type) (i : I) (J : Type) := {a : I // a ≠ i} ⊕ J

def substitute (D : Diagram I O) (i : I) (E : Diagram J (D i).box) :
    Diagram (Slots I i J) O
  | .inl a => D a.val
  | .inr j => (D i).insert (E j)

/-- The bijection reads a new label as its old label. -/
def relabel (D : Diagram I O) (e : J ≃ I) : Diagram J O := fun j => D (e j)

theorem relabel_id (D : Diagram I O) : relabel D (Equiv.refl I) = D := rfl

theorem relabel_comp (D : Diagram I O) (e : J ≃ I) (f : K ≃ J) :
    relabel (relabel D e) f = relabel D (f.trans e) := rfl

/-- Nested insertion keeps the outer survivors, inner survivors and new boxes. -/
def nestedSlots (i : I) (j : J) :
    Slots (Slots I i J) (.inr j) K ≃ Slots I i (Slots J j K) where
  toFun
    | .inl ⟨.inl a, _⟩ => .inl a
    | .inl ⟨.inr b, h⟩ => .inr (.inl ⟨b, fun e => h (congrArg Sum.inr e)⟩)
    | .inr c => .inr (.inr c)
  invFun
    | .inl a => .inl ⟨.inl a, by simp⟩
    | .inr (.inl b) => .inl ⟨.inr b.val, by simpa using b.property⟩
    | .inr (.inr c) => .inr c
  left_inv
    | .inl ⟨.inl _, _⟩ | .inl ⟨.inr _, _⟩ | .inr _ => rfl
  right_inv
    | .inl _ | .inr (.inl _) | .inr (.inr _) => rfl

theorem substitute_assoc (D : Diagram I O) (i : I) (E : Diagram J (D i).box)
    (j : J) (F : Diagram K (E j).box) :
    substitute (substitute D i E) (.inr j) F =
      relabel (substitute D i (substitute E j F)) (nestedSlots i j) := by
  funext x
  match x with
  | .inl ⟨.inl _, _⟩ | .inl ⟨.inr _, _⟩ => rfl
  | .inr k => simp [substitute, relabel, nestedSlots, Branch.insert, Category.assoc]

def leftUnitSlots : Slots Unit () J ≃ J where
  toFun
    | .inr j => j
    | .inl a => False.elim (a.property (Subsingleton.elim ..))
  invFun := Sum.inr
  left_inv
    | .inr _ => rfl
    | .inl a => False.elim (a.property (Subsingleton.elim ..))
  right_inv _ := rfl

theorem substitute_unit_left (D : Diagram I O) :
    substitute (identity O) () D = relabel D leftUnitSlots := by
  funext x
  match x with
  | .inl a => exact False.elim (a.property (Subsingleton.elim ..))
  | .inr i => simp [substitute, identity, Branch.insert, relabel, leftUnitSlots]

noncomputable def rightUnitSlots (i : I) : Slots I i Unit ≃ I where
  toFun := Sum.elim Subtype.val (fun _ => i)
  invFun a := if h : a = i then .inr () else .inl ⟨a, h⟩
  left_inv
    | .inl a => by simp [a.property]
    | .inr () => by simp
  right_inv a := by by_cases h : a = i <;> simp [h]

theorem substitute_unit_right (D : Diagram I O) (i : I) :
    substitute D i (identity (D i).box) = relabel D (rightUnitSlots i) := by
  funext x
  match x with
  | .inl _ => rfl
  | .inr () => simp [substitute, identity, Branch.insert, relabel, rightUnitSlots]

/-- Move a final label across two insertions at distinct original boxes. -/
private def swapLabel {i b : I} (h : b ≠ i) :
    Slots (Slots I i J) (.inl ⟨b, h⟩) K → Slots (Slots I b K) (.inl ⟨i, h.symm⟩) J
  | .inl ⟨.inl a, ha⟩ =>
    .inl ⟨.inl ⟨a.val, fun e => ha (congrArg Sum.inl (Subtype.ext e))⟩,
      fun e => a.property (congrArg Subtype.val (Sum.inl.inj e))⟩
  | .inl ⟨.inr j, _⟩ => .inr j
  | .inr k => .inl ⟨.inr k, by simp⟩

def parallelSlots {i b : I} (h : b ≠ i) :
    Slots (Slots I i J) (.inl ⟨b, h⟩) K ≃ Slots (Slots I b K) (.inl ⟨i, h.symm⟩) J where
  toFun := swapLabel h
  invFun := swapLabel h.symm
  left_inv
    | .inl ⟨.inl _, _⟩ | .inl ⟨.inr _, _⟩ | .inr _ => rfl
  right_inv
    | .inl ⟨.inl _, _⟩ | .inl ⟨.inr _, _⟩ | .inr _ => rfl

theorem substitute_interchange (D : Diagram I O) {i b : I} (h : b ≠ i)
    (E : Diagram J (D i).box) (F : Diagram K (D b).box) :
    substitute (substitute D i E) (.inl ⟨b, h⟩) F =
      relabel (substitute (substitute D b F) (.inl ⟨i, h.symm⟩) E) (parallelSlots h) := by
  funext x
  match x with
  | .inl ⟨.inl _, _⟩ | .inl ⟨.inr _, _⟩ | .inr _ => rfl

def permutedSlots (e : K ≃ I) (f : L ≃ J) (k : K) : Slots K k L ≃ Slots I (e k) J :=
  Equiv.sumCongr
    { toFun := fun a => ⟨e a.val, fun h => a.property (e.injective h)⟩
      invFun := fun a => ⟨e.symm a.val, fun h => a.property (by simpa using congrArg e h)⟩
      left_inv := fun a => Subtype.ext (e.symm_apply_apply a.val)
      right_inv := fun a => Subtype.ext (e.apply_symm_apply a.val) } f

theorem substitute_relabel (D : Diagram I O) (e : K ≃ I) (k : K)
    (E : Diagram J (D (e k)).box) (f : L ≃ J) :
    substitute (relabel D e) k (relabel E f) =
      relabel (substitute D (e k) E) (permutedSlots e f k) := by
  funext x
  cases x <;> rfl

abbrev Assignment (D : Diagram I O) := (i : I) → System (D i).box

def eval (D : Diagram I O) (s : Assignment D) : System O :=
  .ofRel {p | ∃ i, p ∈ ((D i).incoming ≫ s i ≫ (D i).outgoing).rel}

/-- Paste the inserted systems and the surviving systems along their labels. -/
def paste (D : Diagram I O) (i : I) (E : Diagram J (D i).box)
    (s : Assignment D) (t : Assignment E) : Assignment (substitute D i E)
  | .inl a => s a.val
  | .inr j => t j

theorem eval_identity (s : System O) : eval (identity O) (fun _ => s) = s := by
  apply RelCat.Hom.ext
  ext p
  simp [eval, identity]

theorem eval_relabel (D : Diagram I O) (e : J ≃ I) (s : Assignment D) :
    eval (relabel D e) (fun j => s (e j)) = eval D s := by
  apply RelCat.Hom.ext
  ext p
  exact (e.surjective.exists (p := fun i => p ∈ ((D i).incoming ≫ s i ≫ (D i).outgoing).rel)).symm

theorem eval_substitute (D : Diagram I O) (i : I) (E : Diagram J (D i).box)
    (s : Assignment D) (t : Assignment E) :
    eval (substitute D i E) (paste D i E s t) =
      eval D (Function.update s i (eval E t)) := by
  apply RelCat.Hom.ext
  ext ⟨x, y⟩
  change (∃ a, _) ↔ ∃ b, _
  constructor
  · rintro ⟨a, ha⟩
    rcases a with a | j
    · refine ⟨a.val, ?_⟩
      simpa only [Function.update_of_ne a.property, substitute, paste] using ha
    · refine ⟨i, ?_⟩
      rw [Function.update_self]
      obtain ⟨v, ⟨u, hxu, huv⟩, w, hvw, z, hwz, hzy⟩ := ha
      exact ⟨u, hxu, z, ⟨j, v, huv, w, hvw, hwz⟩, hzy⟩
  · rintro ⟨b, hb⟩
    by_cases h : b = i
    · subst b
      rw [Function.update_self] at hb
      obtain ⟨u, hxu, z, ⟨j, v, huv, w, hvw, hwz⟩, hzy⟩ := hb
      exact ⟨.inr j, v, ⟨u, hxu, huv⟩, w, hvw, z, hwz, hzy⟩
    · refine ⟨.inl ⟨b, h⟩, ?_⟩
      simpa only [Function.update_of_ne h, substitute, paste] using hb

/-- Each bank is a vertex, including the two banks of the outer shell. -/
inductive Vertex (D : Diagram I O) where
  | source
  | receiver (i : I)
  | sender (i : I)
  | sink

def vertexArity (D : Diagram I O) : Vertex D → systemCategory
  | .source => O.inputs
  | .receiver i => (D i).box.inputs
  | .sender i => (D i).box.outputs
  | .sink => O.outputs

/-- Only port pairs present in the incidence matrices give wire generators. -/
inductive Edge (D : Diagram I O) : Vertex D → Vertex D → Type where
  | incoming (i : I) (x : Fin O.inputs) (u : Fin (D i).box.inputs)
      (wire : (x, u) ∈ (D i).incoming.rel) : Edge D .source (.receiver i)
  | process (i : I) : Edge D (.receiver i) (.sender i)
  | outgoing (i : I) (v : Fin (D i).box.outputs) (y : Fin O.outputs)
      (wire : (v, y) ∈ (D i).outgoing.rel) : Edge D (.sender i) .sink

local instance shapeQuiver (D : Diagram I O) : Quiver (Vertex D) := ⟨Edge D⟩

/-- Paths compose by concatenation and the empty path is the identity. -/
def shapeCategory (D : Diagram I O) : Cat := Cat.of (Paths (Vertex D))

def shapeObject {D : Diagram I O} (a : Vertex D) : shapeCategory D := (Paths.of _).obj a

def edgePath {D : Diagram I O} {a b : Vertex D} (w : Edge D a b) :
    shapeObject a ⟶ shapeObject b := (Paths.of _).map w

def singleWire {m n : Nat} (x : Fin m) (y : Fin n) : PortSet m ⟶ PortSet n :=
  .ofRel {p | p.1 = x ∧ p.2 = y}

def edgeSystem {D : Diagram I O} (s : Assignment D) {a b : Vertex D} :
    Edge D a b → (vertexArity D a ⟶ vertexArity D b)
  | .incoming _ x u _ => singleWire x u
  | .process i => s i
  | .outgoing _ v y _ => singleWire v y

def shapeInterpretation (D : Diagram I O) (s : Assignment D) : Vertex D ⥤q systemCategory where
  obj := vertexArity D
  map := edgeSystem s

def shapeFunctor (D : Diagram I O) (s : Assignment D) : shapeCategory D ⥤ systemCategory :=
  Paths.lift (V := Vertex D) (shapeInterpretation D s)

theorem shapeFunctor_map_id (D : Diagram I O) (s : Assignment D) (a : shapeCategory D) :
    (shapeFunctor D s).map (𝟙 a) = 𝟙 ((shapeFunctor D s).obj a) :=
  (shapeFunctor D s).map_id a

theorem shapeFunctor_map_comp (D : Diagram I O) (s : Assignment D) {a b c : shapeCategory D}
    (f : a ⟶ b) (g : b ⟶ c) :
    (shapeFunctor D s).map (f ≫ g) = (shapeFunctor D s).map f ≫ (shapeFunctor D s).map g :=
  (shapeFunctor D s).map_comp f g

theorem shapeFunctor_map_edge (D : Diagram I O) (s : Assignment D) {a b : Vertex D}
    (w : Edge D a b) : (shapeFunctor D s).map (edgePath w) = edgeSystem s w :=
  Paths.lift_toPath (shapeInterpretation D s) w

/-- A route specifies both actual wires and the intervening box. -/
structure Route (D : Diagram I O) (x : Fin O.inputs) (y : Fin O.outputs) where
  box : I
  input : Fin (D box).box.inputs
  output : Fin (D box).box.outputs
  incoming : (x, input) ∈ (D box).incoming.rel
  outgoing : (output, y) ∈ (D box).outgoing.rel

def Route.path {D : Diagram I O} {x : Fin O.inputs} {y : Fin O.outputs}
    (r : Route D x y) : shapeObject (.source (D := D)) ⟶ shapeObject (.sink (D := D)) :=
  edgePath (.incoming r.box x r.input r.incoming) ≫ edgePath (.process r.box) ≫
    edgePath (.outgoing r.box r.output y r.outgoing)

theorem shapeFunctor_route (D : Diagram I O) (s : Assignment D) {x : Fin O.inputs}
    {y : Fin O.outputs} (r : Route D x y) :
    (x, y) ∈ ((shapeFunctor D s).map r.path).rel ↔ (r.input, r.output) ∈ (s r.box).rel := by
  simp only [Route.path, shapeFunctor_map_comp, shapeFunctor_map_edge]
  change (∃ u, (x = x ∧ u = r.input) ∧ ∃ v, (u, v) ∈ (s r.box).rel ∧
    (v = r.output ∧ y = y)) ↔ _
  simp

theorem eval_iff_shape_route (D : Diagram I O) (s : Assignment D) (x : Fin O.inputs)
    (y : Fin O.outputs) :
    (x, y) ∈ (eval D s).rel ↔ ∃ r : Route D x y, (x, y) ∈ ((shapeFunctor D s).map r.path).rel := by
  simp only [shapeFunctor_route]
  constructor
  · rintro ⟨i, u, hu, v, huv, hv⟩
    exact ⟨⟨i, u, v, hu, hv⟩, huv⟩
  · rintro ⟨r, hr⟩
    exact ⟨r.box, r.input, r.incoming, r.output, hr, r.outgoing⟩

structure ModelAssumptions (I J : Type) [Fintype I] [Fintype J] (O : Interface) where
  diagram : Diagram I O
  slot : I
  inserted : Diagram J (diagram slot).box
  outerSystems : Assignment diagram
  innerSystems : Assignment inserted

/-- A signal in the updated outer system is witnessed by an interpreted route
in the flattened diagram. -/
theorem modelAssumptions_bridge (m : ModelAssumptions I J O) (x : Fin O.inputs)
    (y : Fin O.outputs) :
    (x, y) ∈ (eval m.diagram (Function.update m.outerSystems m.slot
      (eval m.inserted m.innerSystems))).rel ↔
    ∃ r : Route (substitute m.diagram m.slot m.inserted) x y,
      (x, y) ∈ ((shapeFunctor _ (paste _ _ _ m.outerSystems m.innerSystems)).map r.path).rel := by
  rw [← eval_substitute m.diagram m.slot m.inserted m.outerSystems m.innerSystems]
  exact eval_iff_shape_route _ _ x y

end ChemPaperLib.Composition.WiringDiagrams

namespace ChemPaperLib.Composition.WiringDiagrams

open CategoryTheory in
theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions Unit Unit ⟨1, 1⟩) :=
  ⟨⟨identity _, (), identity _, fun _ => 𝟙 _, fun _ => 𝟙 _⟩⟩

end ChemPaperLib.Composition.WiringDiagrams
