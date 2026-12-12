import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic

/-!
# Two-layer QM/MM energy partitioning

At fixed geometry each elementary energy term is supported inside the quantum
region, inside the environment, or across the interface. Terms may be many-body.
The index sets enumerate contributions once, with any pair-counting factors
already included. A classical force field is evaluated at that same geometry.

For electrostatic embedding we use a finite orthonormal configuration basis in
which positions are diagonal. Complex amplitudes describe the quantum state.
All quantum charges, including fixed nuclei if desired, interact with the
environmental point charges by the Coulomb law in atomic units. All sampled
separations are positive. Quadratic forms give energies on normalized states;
the identities also hold without normalization. Non-Coulomb boundary terms
can be included separately in the classical term table.

Reference: H. M. Senn and W. Thiel, Angew. Chem. Int. Ed. 48 (2009), 1198-1229.
-/

namespace ChemPaperLib.ComputationalChemistry.QMMMEnergyPartitioning

noncomputable section

open scoped BigOperators Matrix ComplexConjugate

variable {Q M B : Type*} [Fintype Q] [Fintype M] [Fintype B]

/-- Evaluate the whole table once, dispatching each term by its support. -/
def additiveEnergy (qm : Q → ℝ) (mm : M → ℝ) (cross : B → ℝ) : ℝ :=
  ∑ t : Q ⊕ (M ⊕ B), Sum.elim qm (Sum.elim mm cross) t

theorem additive_partition (qm : Q → ℝ) (mm : M → ℝ) (cross : B → ℝ) :
    additiveEnergy qm mm cross = (∑ i, qm i) + (∑ j, mm j) + ∑ b, cross b := by
  simp [additiveEnergy, Fintype.sum_sum_type, add_assoc]

theorem coupling_vanishes (cross : B → ℝ) (h : ∀ b, cross b = 0) :
    (∑ b, cross b) = 0 := by simp [h]

theorem additive_energy_of_noninteracting (qm : Q → ℝ) (mm : M → ℝ)
    (cross : B → ℝ) (h : ∀ b, cross b = 0) :
    additiveEnergy qm mm cross = (∑ i, qm i) + ∑ j, mm j := by
  rw [additive_partition, coupling_vanishes cross h, add_zero]

variable {X A J : Type*} [Fintype X] [Fintype A] [Fintype J]

/-- Real part of the quantum quadratic form in an orthonormal basis. -/
def quantumEnergy (H : Matrix X X ℂ) (ψ : X → ℂ) : ℝ :=
  ∑ x, (conj (ψ x) * (H *ᵥ ψ) x).re

/-- Select the isolated quantum calculation or a classical force-field term. -/
def mechanicalEnergy (H : Matrix X X ℂ) (ψ : X → ℂ) (ff : M ⊕ B → ℝ) : ℝ :=
  ∑ t : Unit ⊕ (M ⊕ B), Sum.elim (fun _ => quantumEnergy H ψ) ff t

theorem mechanical_embedding_energy (H : Matrix X X ℂ) (ψ : X → ℂ)
    (ff : M ⊕ B → ℝ) : mechanicalEnergy H ψ ff =
      quantumEnergy H ψ + (∑ j, ff (.inl j)) + ∑ b, ff (.inr b) := by
  simp [mechanicalEnergy, Fintype.sum_sum_type, add_assoc]

theorem mechanical_energy_state_difference (H : Matrix X X ℂ) (ψ φ : X → ℂ)
    (ff : M ⊕ B → ℝ) : mechanicalEnergy H ψ ff - mechanicalEnergy H φ ff =
      quantumEnergy H ψ - quantumEnergy H φ := by
  rw [mechanical_embedding_energy, mechanical_embedding_energy]
  ring

/-- Distances from quantum charge a in configuration x to environment site j. -/
abbrev Separations (X A J : Type*) := X → A → J → {r : ℝ // 0 < r}

/-- Potential of the environmental charge distribution at one quantum site. -/
def pointPotential (q : J → ℝ) (r : Separations X A J) (x : X) (a : A) : ℝ :=
  ∑ j, q j / (r x a j).val

variable [DecidableEq X]

/-- Assemble the Hamiltonian from the local Coulomb operator of each MM charge. -/
def embeddedHamiltonian (H : Matrix X X ℂ) (z : A → ℝ) (q : J → ℝ)
    (r : Separations X A J) : Matrix X X ℂ :=
  H + ∑ j, Matrix.diagonal (fun x => ((∑ a, z a * q j / (r x a j).val : ℝ) : ℂ))

omit [Fintype X] in
theorem external_potential_operator (H : Matrix X X ℂ) (z : A → ℝ) (q : J → ℝ)
    (r : Separations X A J) : embeddedHamiltonian H z q r =
      H + Matrix.diagonal (fun x => ((∑ a, z a * pointPotential q r x a : ℝ) : ℂ)) := by
  unfold embeddedHamiltonian
  congr 1
  ext x y
  by_cases h : x = y
  · subst y
    simp only [Matrix.sum_apply, Matrix.diagonal_apply_eq, ← Complex.ofReal_sum]
    congr 1
    rw [Finset.sum_comm]
    simp [pointPotential, Finset.mul_sum, mul_div_assoc]
  · simp [Matrix.sum_apply, h]

theorem embedded_hamiltonian_action (H : Matrix X X ℂ) (ψ : X → ℂ)
    (z : A → ℝ) (q : J → ℝ) (r : Separations X A J) (x : X) :
    (embeddedHamiltonian H z q r *ᵥ ψ) x =
      (H *ᵥ ψ) x + ((∑ a, z a * pointPotential q r x a : ℝ) : ℂ) * ψ x := by
  rw [external_potential_operator, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal]

omit [Fintype X] in
theorem embedded_hamiltonian_hermitian {H : Matrix X X ℂ} (hH : H.IsHermitian)
    (z : A → ℝ) (q : J → ℝ) (r : Separations X A J) :
    (embeddedHamiltonian H z q r).IsHermitian := by
  rw [external_potential_operator]
  apply hH.add
  apply Matrix.isHermitian_diagonal_of_self_adjoint
  funext x
  simp

/-- The electrostatic shift weights the external potential by the Born density. -/
theorem electrostatic_embedding_energy (H : Matrix X X ℂ) (ψ : X → ℂ)
    (z : A → ℝ) (q : J → ℝ) (r : Separations X A J) :
    quantumEnergy (embeddedHamiltonian H z q r) ψ = quantumEnergy H ψ +
      ∑ x, Complex.normSq (ψ x) * ∑ a, z a * pointPotential q r x a := by
  unfold quantumEnergy
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [embedded_hamiltonian_action, mul_add, Complex.add_re]
  congr 1
  simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

/-- Correct a full low-level calculation by the change on an isolated model. -/
def subtractiveEnergy {I : Type*} [Fintype I] (low : Q ⊕ (M ⊕ B) → ℝ)
    (highModel lowModel : I → ℝ) : ℝ :=
  (∑ t, low t) + ∑ i, (highModel i - lowModel i)

theorem subtractive_replaces_quantum_region (low : Q ⊕ (M ⊕ B) → ℝ) (qm : Q → ℝ) :
    subtractiveEnergy low qm (fun i => low (.inl i)) =
      (∑ i, qm i) + (∑ j, low (.inr (.inl j))) + ∑ b, low (.inr (.inr b)) := by
  simp only [subtractiveEnergy, Fintype.sum_sum_type, Finset.sum_sub_distrib]
  ring

/-- Both schemes retain the same environment; their difference is supported on
the mixed terms when the isolated model is the same physical quantum region. -/
theorem scheme_difference (low : Q ⊕ (M ⊕ B) → ℝ) (qm : Q → ℝ) (cross : B → ℝ) :
    subtractiveEnergy low qm (fun i => low (.inl i)) -
      additiveEnergy qm (fun j => low (.inr (.inl j))) cross =
      ∑ b, (low (.inr (.inr b)) - cross b) := by
  rw [subtractive_replaces_quantum_region, additive_partition, Finset.sum_sub_distrib]
  ring

theorem schemes_equal_iff (low : Q ⊕ (M ⊕ B) → ℝ) (qm : Q → ℝ) (cross : B → ℝ) :
    subtractiveEnergy low qm (fun i => low (.inl i)) =
      additiveEnergy qm (fun j => low (.inr (.inl j))) cross ↔
      (∑ b, low (.inr (.inr b))) = ∑ b, cross b := by
  rw [← sub_eq_zero, scheme_difference, Finset.sum_sub_distrib, sub_eq_zero]

theorem schemes_equal_of_matched_terms (low : Q ⊕ (M ⊕ B) → ℝ) (qm : Q → ℝ)
    (cross : B → ℝ) (h : ∀ b, low (.inr (.inr b)) = cross b) :
    subtractiveEnergy low qm (fun i => low (.inl i)) =
      additiveEnergy qm (fun j => low (.inr (.inl j))) cross :=
  (schemes_equal_iff ..).2 (Finset.sum_congr rfl fun b _ => h b)

/-- The full low-level calculation includes one mixed term of value one.
An independent additive coupling of value two gives a different energy. -/
theorem whole_system_counterexample :
    ∃ (low : Unit ⊕ (Unit ⊕ Unit) → ℝ) (qm cross : Unit → ℝ),
      subtractiveEnergy low qm (fun i => low (.inl i)) ≠
        additiveEnergy qm (fun j => low (.inr (.inl j))) cross := by
  refine ⟨fun _ => 1, fun _ => 3, fun _ => 2, ?_⟩
  rw [ne_eq, schemes_equal_iff]
  norm_num

/-- Additional model terms involving a link atom contribute the difference
of their high- and low-level energies, even if all physical terms match. -/
theorem link_atom_residual {L : Type*} [Fintype L] (low : Q ⊕ (M ⊕ B) → ℝ)
    (qm : Q → ℝ) (highLink lowLink : L → ℝ) :
    subtractiveEnergy low (Sum.elim qm highLink)
      (Sum.elim (fun i => low (.inl i)) lowLink) -
      additiveEnergy qm (fun j => low (.inr (.inl j))) (fun b => low (.inr (.inr b))) =
      ∑ l, (highLink l - lowLink l) := by
  simp only [subtractiveEnergy, additive_partition, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Finset.sum_sub_distrib]
  ring

/-- Independent force-field evaluations agree termwise on environment and mixed
supports with the low-level whole-system calculation at the chosen geometry. -/
structure ModelAssumptions (Q M B : Type*) where
  low : Q ⊕ (M ⊕ B) → ℝ
  high : Q → ℝ
  forceField : M ⊕ B → ℝ
  consistent : ∀ t, low (.inr t) = forceField t

example : Nonempty (ModelAssumptions Unit Unit Unit) :=
  ⟨⟨fun _ => 1, fun _ => 3, fun _ => 1, fun _ => rfl⟩⟩

theorem modelAssumptions_bridge (m : ModelAssumptions Q M B) :
    subtractiveEnergy m.low m.high (fun i => m.low (.inl i)) =
      additiveEnergy m.high (fun j => m.forceField (.inl j))
        (fun b => m.forceField (.inr b)) := by
  rw [subtractive_replaces_quantum_region, additive_partition]
  simp only [m.consistent]

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions Unit Unit Unit) :=
  ⟨⟨fun _ => 1, fun _ => 3, fun _ => 1, fun _ => rfl⟩⟩

end ChemPaperLib.ComputationalChemistry.QMMMEnergyPartitioning
