import ChemPaperLib.Structure.BurnsideOrbits
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Polya enumeration theorem and cycle index polynomials

Cycles are the equivalence classes of sites under integer powers of a permutation,
including singleton fixed sites. The cycle index is given by its evaluation in
any commutative rational algebra, so the weights may themselves be polynomials.

Reference: G. Polya, Acta Mathematica 68 (1937), 145-254.
-/

namespace ChemPaperLib.Structure.PolyaEnumeration

open MulAction Equiv
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable

variable {G H X Y C R : Type*}

/-- Each fixed pair contributes the weight of its orbit. The fixed-pair bijection
preserves the orbit coordinate and leaves one copy for every group element. -/
theorem weighted_burnside [Group G] [Fintype G] [MulAction G X] [Fintype X]
    [∀ g : G, Fintype (fixedBy X g)] [CommSemiring R] (W : Quotient (orbitRel G X) → R) :
    (∑ g : G, ∑ x : fixedBy X g, W (Quotient.mk _ x.val)) =
      (Fintype.card G : R) * ∑ o, W o := by
  classical
  let e := sigmaFixedByEquivOrbitsProdGroup G X
  calc
    _ = ∑ a : (Σ g : G, fixedBy X g), W (Quotient.mk _ a.2.val) :=
      (Fintype.sum_sigma _).symm
    _ = ∑ b : Quotient (orbitRel G X) × G, W b.1 :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := by simp [Fintype.sum_prod_type, Finset.mul_sum]

abbrev Cycles (p : Perm X) := Quotient (Perm.SameCycle.setoid p)

def cycleOf (p : Perm X) (x : X) : Cycles p := Quotient.mk _ x

def cycleLength [Fintype X] (p : Perm X) (q : Cycles p) : ℕ :=
  Fintype.card {x // cycleOf p x = q}

theorem cycleLength_pos [Fintype X] (p : Perm X) (q : Cycles p) :
    0 < cycleLength p q := by
  induction q using Quotient.inductionOn with
  | _ x => exact Fintype.card_pos_iff.mpr ⟨⟨x, rfl⟩⟩

theorem sum_cycleLengths [Fintype X] (p : Perm X) :
    ∑ q, cycleLength p q = Fintype.card X := by
  classical
  simpa [cycleLength] using Fintype.card_congr (Equiv.sigmaFiberEquiv (cycleOf p))

def cycleMonomial [Fintype X] [CommMonoid R] (p : Perm X) (s : ℕ → R) : R :=
  ∏ q : Cycles p, s (cycleLength p q)

/-- The action on site colourings is pullback along the inverse site permutation. -/
@[instance_reducible] def colourAction (G X C : Type*) [Group G] [MulAction G X] :
    MulAction G (X → C) where
  smul g f x := f (g⁻¹ • x)
  one_smul f := by
    funext x
    change f ((1 : G)⁻¹ • x) = f x
    simp
  mul_smul g h f := by
    funext x
    change f ((g * h)⁻¹ • x) = f (h⁻¹ • g⁻¹ • x)
    simp [mul_smul]

attribute [local instance] colourAction

def colouringWeight [Fintype X] [CommMonoid R] (w : C → R) (f : X → C) : R :=
  ∏ x, w (f x)

theorem colouringWeight_smul [Group G] [MulAction G X] [Fintype X] [CommMonoid R]
    (w : C → R) (g : G) (f : X → C) :
    colouringWeight w (g • f) = colouringWeight w f :=
  Equiv.prod_comp (MulAction.toPermHom G X g⁻¹) (fun x => w (f x))

def orbitWeight (G : Type*) [Group G] [MulAction G X] [Fintype X] [CommMonoid R]
    (w : C → R) : Quotient (orbitRel G (X → C)) → R :=
  Quotient.lift (colouringWeight w) fun _ _ ⟨g, hg⟩ => hg ▸ colouringWeight_smul w g _

theorem fixedColouring_iff [Group G] [MulAction G X] (g : G) (f : X → C) :
    f ∈ fixedBy (X → C) g ↔ ∀ x, f (g • x) = f x := by
  change (fun x => f (g⁻¹ • x)) = f ↔ _
  constructor
  · intro h x
    simpa using (congrFun h (g • x)).symm
  · intro h
    funext x
    simpa using (h (g⁻¹ • x)).symm

/-- Fixed colourings are precisely independent choices of one colour per cycle. -/
def fixedColouringEquiv [Group G] [MulAction G X] [Fintype X] (g : G) (C : Type*) :
    fixedBy (X → C) g ≃ (Cycles (MulAction.toPermHom G X g) → C) where
  toFun f := Quotient.lift f.val fun x y h => by
    obtain ⟨n, rfl⟩ := Perm.SameCycle.exists_nat_pow_eq h
    clear h
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      exact ih.trans ((fixedColouring_iff g f.val).mp f.property _).symm
  invFun a := ⟨fun x => a (cycleOf (MulAction.toPerm g) x),
    (fixedColouring_iff g _).mpr fun x => congrArg a
      (Quotient.sound ((Perm.SameCycle.refl (MulAction.toPermHom G X g) x).apply_left))⟩
  left_inv _ := rfl
  right_inv a := funext fun q => Quotient.inductionOn q fun _ => rfl

theorem cycleColouring_weight [Fintype X] [CommMonoid R] (p : Perm X)
    (w : C → R) (a : Cycles p → C) :
    colouringWeight w (a ∘ cycleOf p) = ∏ q, w (a q) ^ cycleLength p q := by
  classical
  simpa [colouringWeight, cycleLength] using
    (Fintype.prod_fiberwise' (cycleOf p) (fun q => w (a q))).symm

theorem fixedColouring_sum [Group G] [MulAction G X] [Fintype X] [Fintype C]
    [CommSemiring R] (g : G) (w : C → R) :
    (∑ f : fixedBy (X → C) g, colouringWeight w f.val) =
      cycleMonomial (MulAction.toPermHom G X g) (fun n => ∑ c, w c ^ n) := by
  classical
  let p : Perm X := MulAction.toPerm g
  let e := fixedColouringEquiv (X := X) g C
  unfold cycleMonomial
  rw [Fintype.prod_sum]
  symm
  apply Fintype.sum_equiv e.symm
  intro a
  exact (cycleColouring_weight p w a).symm

/-- Evaluation of the cycle index at a sequence of ring elements. -/
def cycleIndex [Group G] [Fintype G] [Fintype X] [CommSemiring R] [Algebra ℚ R]
    (ρ : G →* Perm X) (s : ℕ → R) : R :=
  algebraMap ℚ R (Fintype.card G : ℚ)⁻¹ * ∑ g, cycleMonomial (ρ g) s

private theorem normalize_card (G R : Type*) [Group G] [Fintype G] [CommSemiring R]
    [Algebra ℚ R] : algebraMap ℚ R (Fintype.card G : ℚ)⁻¹ * (Fintype.card G : R) = 1 := by
  have hn : (Fintype.card G : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  simpa only [map_mul, map_one, map_natCast] using
    congrArg (algebraMap ℚ R) (inv_mul_cancel₀ hn)

theorem polya_enumeration [Group G] [Fintype G] [MulAction G X] [Fintype X]
    [Fintype C] [CommSemiring R] [Algebra ℚ R] (w : C → R) :
    (∑ o, orbitWeight G (X := X) w o) =
      cycleIndex (MulAction.toPermHom G X) (fun n => ∑ c, w c ^ n) := by
  let W := orbitWeight G (X := X) w
  have total : (∑ g : G, cycleMonomial (MulAction.toPermHom G X g) (fun n => ∑ c, w c ^ n)) =
      (Fintype.card G : R) * ∑ o, W o := calc
    _ = ∑ g : G, ∑ f : fixedBy (X → C) g, W (Quotient.mk _ f.val) :=
      Finset.sum_congr rfl fun g _ => (fixedColouring_sum g w).symm
    _ = _ := weighted_burnside (G := G) (X := X → C) W
  rw [cycleIndex, total, ← mul_assoc, normalize_card, one_mul]

/-- A surjective labelling whose fibres are exactly the cycles gives the same monomial. -/
theorem cycleMonomial_of_partition {B : Type*} [Fintype X] [Fintype B] [CommMonoid R]
    (p : Perm X) (b : X → B) (hb : Function.Surjective b)
    (h : ∀ x y, p.SameCycle x y ↔ b x = b y) (s : ℕ → R) :
    cycleMonomial p s = ∏ j, s (Fintype.card {x // b x = j}) := by
  classical
  let label : Cycles p → B := Quotient.lift b fun x y hxy => (h x y).mp hxy
  have inj : Function.Injective label := by
    intro i j
    induction i using Quotient.inductionOn with
    | _ x =>
      induction j using Quotient.inductionOn with
      | _ y => exact fun hxy => Quotient.sound ((h x y).mpr hxy)
  let e := Equiv.ofBijective label ⟨inj, fun j => (hb j).elim fun x hx => ⟨cycleOf p x, hx⟩⟩
  apply Fintype.prod_equiv e
  intro j
  exact congrArg s (Fintype.card_congr (Equiv.subtypeEquivRight fun x =>
    (inj.eq_iff (a := cycleOf p x) (b := j)).symm))

private theorem split_cycle_iff (p : Perm X) (r : Perm Y) (x y : X ⊕ Y) :
    (Perm.sumCongr p r).SameCycle x y ↔
      Sum.map (cycleOf p) (cycleOf r) x = Sum.map (cycleOf p) (cycleOf r) y := by
  have hz (i : ℤ) : (Perm.sumCongr p r) ^ i = Perm.sumCongr (p ^ i) (r ^ i) :=
    ((Perm.sumCongrHom X Y).map_zpow (p, r) i).symm
  cases x <;> cases y <;>
    simp [Perm.SameCycle, hz, cycleOf, Quotient.eq,
      Perm.SameCycle.setoid]

private theorem card_fiber_indicator {A B : Type*} [Fintype A] (f : A → B) (b : B)
    [Fintype {x // f x = b}] :
    Fintype.card {x // f x = b} = ∑ x, if f x = b then 1 else 0 := by
  simp [Fintype.card_subtype]

theorem cycleMonomial_disjointUnion [Fintype X] [Fintype Y] [CommMonoid R]
    (p : Perm X) (r : Perm Y) (s : ℕ → R) :
    cycleMonomial (Perm.sumCongr p r) s = cycleMonomial p s * cycleMonomial r s := by
  classical
  rw [cycleMonomial_of_partition _ (Sum.map (cycleOf p) (cycleOf r))
    (Sum.map_surjective.mpr ⟨Quotient.mk_surjective, Quotient.mk_surjective⟩)
    (split_cycle_iff p r), Fintype.prod_sum_type]
  simp only [cycleMonomial, cycleLength, card_fiber_indicator, Fintype.sum_sum_type,
    Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ite_false,
    Finset.sum_const_zero, add_zero, zero_add]
  congr!

/-- Independent permutations of the two disjoint sets of sites. -/
def disjointUnionAction [Group G] [Group H] (ρ : G →* Perm X) (τ : H →* Perm Y) :
    G × H →* Perm (X ⊕ Y) := (Perm.sumCongrHom X Y).comp (ρ.prodMap τ)

theorem cycleIndex_disjointUnion [Group G] [Group H] [Fintype G] [Fintype H]
    [Fintype X] [Fintype Y] [CommSemiring R] [Algebra ℚ R]
    (ρ : G →* Perm X) (τ : H →* Perm Y) (s : ℕ → R) :
    cycleIndex (disjointUnionAction ρ τ) s = cycleIndex ρ s * cycleIndex τ s := by
  simp only [cycleIndex, Fintype.card_prod, Nat.cast_mul, mul_inv_rev, map_mul,
    Fintype.sum_prod_type, disjointUnionAction, MonoidHom.comp_apply, MonoidHom.coe_prodMap,
    Prod.map_fst, Prod.map_snd, Perm.sumCongrHom_apply, cycleMonomial_disjointUnion]
  rw [← Finset.sum_mul_sum]
  ac_rfl

theorem cycleIndex_uniform [Group G] [Fintype G] [MulAction G X] [Fintype X]
    (C : Type*) [Fintype C] [CommSemiring R] [Algebra ℚ R] :
    (BurnsideOrbits.orbitCount G (X → C) : R) =
      cycleIndex (MulAction.toPermHom G X) (fun _ => (Fintype.card C : R)) := by
  have hw (o : Quotient (orbitRel G (X → C))) : orbitWeight G (fun _ : C => (1 : R)) o = 1 := by
    induction o using Quotient.inductionOn with
    | _ f => simp [orbitWeight, colouringWeight]
  simpa [hw, BurnsideOrbits.orbitCount] using
    (polya_enumeration (G := G) (X := X) (fun _ : C => (1 : R)))

theorem cycleIndex_one [Group G] [Fintype G] [Fintype X] [CommSemiring R] [Algebra ℚ R]
    (ρ : G →* Perm X) : cycleIndex ρ (fun _ => (1 : R)) = 1 := by
  simpa [cycleIndex, cycleMonomial] using normalize_card G R

/-- A rigid hexagon with exactly two identical substituents at distinct sites. -/
abbrev BenzenePair := {a : Finset (Fin 6) // a.card = 2}

/-- Rotations act on the six positions by addition modulo six. -/
@[instance_reducible] def benzeneRotation : MulAction (Multiplicative (Fin 6)) BenzenePair where
  smul g a := ⟨a.val.map (Equiv.addLeft g.toAdd).toEmbedding, by simp [a.property]⟩
  one_smul a := by
    apply Subtype.ext
    change a.val.map (Equiv.addLeft (0 : Fin 6)).toEmbedding = a.val
    simp only [Equiv.addLeft_zero]
    exact Finset.map_refl
  mul_smul g h a := by
    apply Subtype.ext
    change a.val.map (Equiv.addLeft (g.toAdd + h.toAdd)).toEmbedding =
      (a.val.map (Equiv.addLeft h.toAdd).toEmbedding).map (Equiv.addLeft g.toAdd).toEmbedding
    rw [Finset.map_map]
    congr 1
    ext
    simp [add_assoc]

attribute [local instance] benzeneRotation

/-- Only the identity and half-turn fix a pair; the half-turn fixes the three diameters. -/
theorem benzene_fixed_pairs (g : Multiplicative (Fin 6)) :
    BurnsideOrbits.fixedPointCount _ BenzenePair g =
      if g.toAdd = 0 then 15 else if g.toAdd = 3 then 3 else 0 := by
  rw [BurnsideOrbits.fixedPointCount, Fintype.card_subtype]
  change (Finset.univ.filter (fun a : BenzenePair => g • a = a)).card = _
  revert g
  decide

/-- The three positional isomers of disubstituted benzene under cyclic rotations. -/
theorem benzene_disubstitution_orbits :
    BurnsideOrbits.orbitCount (Multiplicative (Fin 6)) BenzenePair = 3 := by
  have total : BurnsideOrbits.fixedPointSum (Multiplicative (Fin 6)) BenzenePair = 18 := by
    unfold BurnsideOrbits.fixedPointSum
    simp_rw [benzene_fixed_pairs]
    decide
  have h := BurnsideOrbits.burnside_average (G := Multiplicative (Fin 6)) (X := BenzenePair)
  rw [total, Fintype.card_multiplicative, Fintype.card_fin] at h
  exact_mod_cast (show (BurnsideOrbits.orbitCount (Multiplicative (Fin 6)) BenzenePair : ℚ) = 3 by
    rw [← h]
    norm_num)

/-- A physically available colour supplies at least one substitution pattern. -/
structure ModelAssumptions (C : Type*) : Prop where
  available_colour : Nonempty C

theorem modelAssumptions_bridge [Group G] [Fintype G] [MulAction G X] [Fintype X]
    [Fintype C] [CommSemiring R] [Algebra ℚ R] (M : ModelAssumptions C) (w : C → R) :
    (∑ o, orbitWeight G (X := X) w o) =
      cycleIndex (MulAction.toPermHom G X) (fun n => ∑ c, w c ^ n) ∧
      0 < BurnsideOrbits.orbitCount G (X → C) :=
  ⟨polya_enumeration w, BurnsideOrbits.orbitCount_pos ⟨fun _ => M.available_colour.some⟩⟩

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions Bool) :=
  ⟨⟨⟨false⟩⟩⟩

end ChemPaperLib.Structure.PolyaEnumeration
