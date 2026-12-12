import ChemPaperLib.QuantumChemistry.SpinHalf
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Finite angular momentum multiplets

In units with hbar = 1 the three Cartesian commutators determine the ladder
algebra. Finiteness of the projection spectrum forces both ends of a ladder.
Irreducibility then makes the descendants of one highest vector a basis.
-/

namespace ChemPaperLib.QuantumChemistry.AngularMomentum

noncomputable section

open Complex Module
attribute [local instance 100] LieRing.ofAssociativeRing

section Algebra

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Cartesian angular momentum relations in cyclic order. -/
structure Cartesian (x y z : A) : Prop where
  xy : ⁅x, y⁆ = I • z
  yz : ⁅y, z⁆ = I • x
  zx : ⁅z, x⁆ = I • y

def raising (x y : A) : A := x + I • y

def lowering (x y : A) : A := x - I • y

def casimir (x y z : A) : A := x ^ 2 + y ^ 2 + z ^ 2

/-- The Pauli representation realizes the same normalization. -/
theorem spinHalf_cartesian : Cartesian (SpinHalf.spinOp 0) (SpinHalf.spinOp 1)
    (SpinHalf.spinOp 2) := by
  have cyc (k : Fin 3) : ⁅SpinHalf.spinOp k, SpinHalf.spinOp (SpinHalf.pauliSucc k)⁆ =
      I • SpinHalf.spinOp (SpinHalf.pauliSucc (SpinHalf.pauliSucc k)) := by
    simp only [SpinHalf.spinOp]
    rw [smul_lie, lie_smul, Ring.lie_def, SpinHalf.pauli_cyclic_commutator]
    simp only [smul_smul]
    congr 1
    ring
  exact ⟨cyc 0, cyc 1, cyc 2⟩

variable {x y z : A} (h : Cartesian x y z)
include h

private theorem zy_comm : ⁅z, y⁆ = -(I • x) := by rw [← h.yz, lie_skew]

theorem projection_raising : ⁅z, raising x y⁆ = raising x y := by
  simp [raising, lie_add, lie_smul, h.zx, zy_comm h, smul_smul, add_comm]

theorem projection_lowering : ⁅z, lowering x y⁆ = -lowering x y := by
  simp [lowering, lie_sub, lie_smul, h.zx, zy_comm h, smul_smul, neg_sub]

theorem ladder_commutator : ⁅raising x y, lowering x y⁆ = z + z := by
  have hyx : ⁅y, x⁆ = -(I • z) := by rw [← h.xy, lie_skew]
  simp [raising, lowering, add_lie, lie_sub, smul_lie, lie_smul, h.xy, hyx, smul_smul]

theorem casimir_factorization : casimir x y z =
    lowering x y * raising x y + z ^ 2 + z := by
  have hxy := congrArg (I • ·) h.xy
  simp only [Ring.lie_def, smul_sub, smul_smul, I_mul_I, neg_one_smul] at hxy
  simp only [casimir, lowering, raising, sub_mul, mul_add, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, smul_sub, smul_smul, I_mul_I, neg_one_smul, sq]
  linear_combination (norm := abel) -hxy

omit h [Algebra ℂ A] in
private theorem bracket_prod (a b c : A) :
    ⁅a * b, c⁆ = a * ⁅b, c⁆ + ⁅a, c⁆ * b := by simp only [Ring.lie_def]; noncomm_ring

theorem casimir_raising : ⁅casimir x y z, raising x y⁆ = 0 := by
  have hfe : ⁅lowering x y, raising x y⁆ = -(z + z) := by
    rw [← ladder_commutator h, lie_skew]
  have hz := projection_raising h
  rw [casimir_factorization h, sq, add_lie, add_lie, bracket_prod, bracket_prod,
    lie_self, hfe, hz, mul_zero, zero_add]
  rw [Ring.lie_def] at hz
  simp only [neg_mul, add_mul]
  linear_combination (norm := abel) -hz

theorem casimir_lowering : ⁅casimir x y z, lowering x y⁆ = 0 := by
  have hz := projection_lowering h
  rw [casimir_factorization h, sq, add_lie, add_lie, bracket_prod, bracket_prod,
    ladder_commutator h, lie_self, hz, zero_mul, add_zero]
  rw [Ring.lie_def] at hz
  simp only [mul_add, mul_neg, neg_mul]
  linear_combination (norm := abel) -hz

end Algebra

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {X Y Z : End ℂ V}

/-- Successive applications of one ladder operator, without normalization. -/
def rung (T : End ℂ V) (v : V) : ℕ → V
  | 0 => v
  | k + 1 => T (rung T v k)

private theorem comm_apply {S T U : End ℂ V} (hc : ⁅S, T⁆ = U) (w : V) :
    S (T w) = T (S w) + U w := by
  have he := LinearMap.congr_fun hc w
  change S (T w) - T (S w) = U w at he
  rw [← he]
  abel

private theorem rung_weight {T : End ℂ V} {a m : ℂ} {v : V}
    (hc : ⁅Z, T⁆ = a • T) (hv : Z v = m • v) (k : ℕ) :
    Z (rung T v k) = (m + k * a) • rung T v k := by
  induction k with
  | zero => simpa [rung] using hv
  | succ k ih =>
    rw [rung, comm_apply hc, ih, map_smul, LinearMap.smul_apply, ← add_smul, Nat.cast_succ]
    congr 1
    ring

private theorem finite_ladder [FiniteDimensional ℂ V] {T : End ℂ V} {a m : ℂ} {v : V}
    (ha : a ≠ 0) (hc : ⁅Z, T⁆ = a • T) (hv : Z v = m • v) (hn : v ≠ 0) :
    ∃ n : ℕ, (∀ k ≤ n, rung T v k ≠ 0) ∧ rung T v (n + 1) = 0 := by
  classical
  have hex : ∃ k, rung T v k = 0 := by
    by_contra! hall
    have hinj : Function.Injective (fun k : ℕ => m + k * a) := by
      intro k l eq
      simpa [ha] using eq
    apply (Set.infinite_range_of_injective hinj)
    apply (Module.End.finite_hasEigenvalue Z).subset
    rintro _ ⟨k, rfl⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (rung_weight hc hv k), hall k⟩
  have hzero := Nat.find_spec hex
  cases he : Nat.find hex with
  | zero => exact (hn (by simpa [he, rung] using hzero)).elim
  | succ n =>
    refine ⟨n, fun k hk => Nat.find_min hex (he ▸ Nat.lt_succ_of_le hk), he ▸ hzero⟩

variable (h : Cartesian X Y Z)
include h

/-- Starting at any projection eigenvector and raising gives a highest vector. -/
theorem exists_highest_weight [FiniteDimensional ℂ V] [Nontrivial V] :
    ∃ (j : ℂ) (v : V), v ≠ 0 ∧ Z v = j • v ∧ raising X Y v = 0 := by
  obtain ⟨m, hm⟩ := Z.exists_eigenvalue
  obtain ⟨w, hw⟩ := hm.exists_hasEigenvector
  have hc : ⁅Z, raising X Y⁆ = (1 : ℂ) • raising X Y := by simpa using projection_raising h
  obtain ⟨n, hn, ht⟩ := finite_ladder one_ne_zero hc hw.apply_eq_smul hw.2
  exact ⟨_, _, hn n le_rfl, rung_weight hc hw.apply_eq_smul n, ht⟩

theorem descendant_weight {j : ℂ} {v : V} (hv : Z v = j • v) (k : ℕ) :
    Z (rung (lowering X Y) v k) = (j - k) • rung (lowering X Y) v k := by
  have hc : ⁅Z, lowering X Y⁆ = (-1 : ℂ) • lowering X Y := by simpa using projection_lowering h
  simpa [sub_eq_add_neg] using rung_weight hc hv k

/-- The coefficient follows by commuting the raising operator through each lowering step. -/
theorem raising_descendant {j : ℂ} {v : V} (hv : Z v = j • v) (ht : raising X Y v = 0)
    (k : ℕ) : raising X Y (rung (lowering X Y) v (k + 1)) =
      ((k + 1) * (2 * j - k)) • rung (lowering X Y) v k := by
  induction k with
  | zero => simp [rung, comm_apply (ladder_commutator h), ht, hv, add_smul,
      two_mul]
  | succ k ih =>
    rw [rung, comm_apply (ladder_commutator h), ih, map_smul, LinearMap.add_apply,
      descendant_weight h hv, ← add_smul]
    change _ • rung (lowering X Y) v (k + 1) + _ • _ = _
    rw [← add_smul, Nat.cast_succ]
    congr 1
    ring

/-- At the first vanishing descendant the raising coefficient forces twice the spin
to equal the number of nonzero lowering steps. -/
theorem quantized_ladder [FiniteDimensional ℂ V] {j : ℂ} {v : V} (hn : v ≠ 0)
    (hv : Z v = j • v) (ht : raising X Y v = 0) :
    ∃ n : ℕ, j = (n : ℂ) / 2 ∧ (∀ k ≤ n, rung (lowering X Y) v k ≠ 0) ∧
      rung (lowering X Y) v (n + 1) = 0 := by
  have hc : ⁅Z, lowering X Y⁆ = (-1 : ℂ) • lowering X Y := by simpa using projection_lowering h
  obtain ⟨n, hne, he⟩ := finite_ladder (neg_ne_zero.mpr one_ne_zero) hc hv hn
  have hr := raising_descendant h hv ht n
  rw [he, map_zero, eq_comm, smul_eq_zero_iff_left (hne n le_rfl)] at hr
  have hz := (mul_eq_zero.mp hr).resolve_left (Nat.cast_add_one_ne_zero (R := ℂ) n)
  exact ⟨n, by linear_combination hz / 2, hne, he⟩

theorem casimir_descendant {j : ℂ} {v : V} (hv : Z v = j • v) (ht : raising X Y v = 0)
    (k : ℕ) : casimir X Y Z (rung (lowering X Y) v k) =
      (j * (j + 1)) • rung (lowering X Y) v k := by
  induction k with
  | zero =>
    simp [rung, casimir_factorization h, sq, hv, ht, smul_smul,
      mul_add, add_smul]
  | succ k ih =>
    rw [rung, comm_apply (casimir_lowering h), ih, map_smul, LinearMap.zero_apply, add_zero]

/-- A nonzero subspace stable under the three Cartesian components is the whole space. -/
def Irreducible (X Y Z : End ℂ V) : Prop :=
  ∀ S : Submodule ℂ V, S ≠ ⊥ → S ≤ S.comap X → S ≤ S.comap Y → S ≤ S.comap Z → S = ⊤

/-- A basis obtained by repeatedly lowering its highest vector. -/
structure LadderBasis (X Y Z : End ℂ V) (n : ℕ) where
  highest : V
  weight : Z highest = ((n : ℂ) / 2) • highest
  top_killed : raising X Y highest = 0
  bottom_killed : rung (lowering X Y) highest (n + 1) = 0
  basis : Basis (Fin (n + 1)) ℂ V
  basis_eq : ∀ i, basis i = rung (lowering X Y) highest i.val

omit h in
private theorem stable_cartesian (S : Submodule ℂ V)
    (he : S ≤ S.comap (raising X Y)) (hf : S ≤ S.comap (lowering X Y)) :
    S ≤ S.comap X ∧ S ≤ S.comap Y := by
  have halves (w : V) : (1 / 2 : ℂ) • (raising X Y w + lowering X Y w) = X w := by
    simp only [raising, lowering, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
    module
  have diff (w : V) : (-I / 2) • (raising X Y w - lowering X Y w) = Y w := by
    simp only [raising, lowering, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
    match_scalars <;> ring_nf
    norm_num [I_sq]
  constructor
  · intro w hw
    change X w ∈ S
    rw [← halves w]
    exact S.smul_mem _ (S.add_mem (he hw) (hf hw))
  · intro w hw
    change Y w ∈ S
    rw [← diff w]
    exact S.smul_mem _ (S.sub_mem (he hw) (hf hw))

/-- Distinct weights give independence. Invariance and irreducibility give spanning. -/
theorem irreducible_ladder_basis [FiniteDimensional ℂ V] [Nontrivial V]
    (hirr : Irreducible X Y Z) : ∃ n, Nonempty (LadderBasis X Y Z n) := by
  obtain ⟨j, v, hn, hv, ht⟩ := exists_highest_weight h
  obtain ⟨n, rfl, hne, hlast⟩ := quantized_ladder h hn hv ht
  let u (i : Fin (n + 1)) := rung (lowering X Y) v i.val
  let S := Submodule.span ℂ (Set.range u)
  have mem (i : Fin (n + 1)) : u i ∈ S := Submodule.subset_span ⟨i, rfl⟩
  have stable (T : End ℂ V) (hu : ∀ i, T (u i) ∈ S) : S ≤ S.comap T :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hu i)
  have he : S ≤ S.comap (raising X Y) := by
    apply stable
    rintro ⟨k, hk⟩
    cases k with
    | zero => simp [u, rung, ht]
    | succ k =>
      change raising X Y (rung (lowering X Y) v (k + 1)) ∈ S
      rw [raising_descendant h hv ht]
      exact S.smul_mem _ (mem ⟨k, by omega⟩)
  have hf : S ≤ S.comap (lowering X Y) := by
    apply stable
    rintro ⟨k, hk⟩
    change rung (lowering X Y) v (k + 1) ∈ S
    by_cases hkn : k = n
    · simp [hkn, hlast]
    · exact mem ⟨k + 1, by omega⟩
  have hz : S ≤ S.comap Z := by
    apply stable
    intro i
    exact (descendant_weight h hv i.val) ▸ S.smul_mem _ (mem i)
  have hbot : S ≠ ⊥ := by
    intro hb
    have hm := mem 0
    rw [hb] at hm
    exact hn hm
  obtain ⟨hx, hy⟩ := stable_cartesian S he hf
  have htop := hirr S hbot hx hy hz
  have hli : LinearIndependent ℂ u := by
    apply Module.End.eigenvectors_linearIndependent' Z (fun i : Fin (n + 1) => (n : ℂ) / 2 - i.val)
    · intro i j hij
      exact Fin.ext (by simpa using hij)
    · intro i
      exact ⟨Module.End.mem_eigenspace_iff.mpr (descendant_weight h hv i.val),
        hne i.val (Nat.le_of_lt_succ i.isLt)⟩
  exact ⟨n, ⟨⟨v, hv, ht, hlast, Basis.mk hli htop.ge, fun _ => Basis.mk_apply ..⟩⟩⟩

/-- The projection spectrum consists of all n+1 weights from n/2 down to -n/2. -/
theorem projection_spectrum {n : ℕ} (b : LadderBasis X Y Z n) (m : ℂ) :
    Z.HasEigenvalue m ↔ ∃ i : Fin (n + 1), (n : ℂ) / 2 - i.val = m := by
  let d (i : Fin (n + 1)) := (n : ℂ) / 2 - i.val
  have hd : Z = Matrix.toLin b.basis b.basis (Matrix.diagonal d) := by
    apply b.basis.ext
    intro i
    rw [(hasEigenvector_toLin_diagonal d i b.basis).apply_eq_smul, b.basis_eq]
    exact descendant_weight h b.weight _
  rw [hd]
  exact hasEigenvalue_toLin_diagonal_iff d b.basis

/-- On the entire multiplet the Casimir acts by j(j+1), with j = n/2. -/
theorem casimir_scalar {n : ℕ} (b : LadderBasis X Y Z n) :
    casimir X Y Z = (((n : ℂ) / 2) * (n / 2 + 1)) • (1 : End ℂ V) := by
  apply b.basis.ext
  intro i
  rw [b.basis_eq]
  exact casimir_descendant h b.weight b.top_killed _

/-- Primitive inputs for a finite, nonzero, irreducible complex representation. -/
structure ModelAssumptions (V : Type*) [AddCommGroup V] [Module ℂ V] where
  x : End ℂ V
  y : End ℂ V
  z : End ℂ V
  relations : Cartesian x y z
  irreducible : Irreducible x y z

omit h in
theorem modelAssumptions_bridge [FiniteDimensional ℂ V] [Nontrivial V] (M : ModelAssumptions V) :
    ∃ (n : ℕ) (b : LadderBasis M.x M.y M.z n),
      finrank ℂ V = n + 1 ∧
      (∀ m : ℂ, M.z.HasEigenvalue m ↔ ∃ i : Fin (n + 1), (n : ℂ) / 2 - i.val = m) ∧
      casimir M.x M.y M.z = (((n : ℂ) / 2) * (n / 2 + 1)) • (1 : End ℂ V) ∧
      M.z (b.basis (Fin.last n)) = -((n : ℂ) / 2) • b.basis (Fin.last n) ∧
      lowering M.x M.y (b.basis (Fin.last n)) = 0 := by
  obtain ⟨n, ⟨b⟩⟩ := irreducible_ladder_basis M.relations M.irreducible
  refine ⟨n, b, by simpa using finrank_eq_card_basis b.basis,
    projection_spectrum M.relations b, casimir_scalar M.relations b, ?_, ?_⟩
  · rw [b.basis_eq, descendant_weight M.relations b.weight, Fin.val_last]
    congr 1
    ring
  · rw [b.basis_eq]
    exact b.bottom_killed

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions ℂ) := by
  refine ⟨⟨0, 0, 0, ⟨by simp, by simp, by simp⟩, ?_⟩⟩
  exact fun S hS _ _ _ => (eq_bot_or_eq_top S).resolve_left hS

end ChemPaperLib.QuantumChemistry.AngularMomentum
