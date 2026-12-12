import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
# Pauli matrices and the Bloch sphere

The Pauli matrices act on two-component complex spinors. Their half-scaled operators have
eigenvalues ±1/2 along each coordinate axis. The Bloch map sends normalised spinors onto
the unit sphere, with orthogonality corresponding to antipodal points. Relativistic spinors
and decoherence dynamics are outside the scope of this finite-dimensional model.
-/

namespace ChemPaperLib.QuantumChemistry.SpinHalf

noncomputable section
open scoped Matrix

/-- Pauli matrix sigma_1. -/
def sigma1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Pauli matrix sigma_2. -/
def sigma2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- Pauli matrix sigma_3. -/
def sigma3 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The three Pauli matrices indexed by `Fin 3`. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => sigma1
  | 1 => sigma2
  | 2 => sigma3

/-- The cyclic successor `0 ↦ 1 ↦ 2 ↦ 0` on `Fin 3`. -/
def pauliSucc : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 2
  | 2 => 0

/-- Spin-one-half operators `S_k = sigma_k / 2`. -/
def spinOp (k : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • pauli k

/-- A normalised pure state of the two-dimensional Hilbert space. -/
def IsPureState (psi : Fin 2 → ℂ) : Prop := ∑ i, Complex.normSq (psi i) = 1

/-- Expectation value of `sigma_k` in the state `psi` (real by Hermiticity). -/
noncomputable def spinExpectation (k : Fin 3) (psi : Fin 2 → ℂ) : ℝ :=
  (∑ i, ∑ j, star (psi i) * pauli k i j * psi j).re

/-- Bloch vector of a state, the three spin expectation values. -/
noncomputable def blochVector (psi : Fin 2 → ℂ) : Fin 3 → ℝ :=
  fun k => spinExpectation k psi

/-- Euclidean dot product on `Fin 3 → ℝ`. -/
noncomputable def dot (u v : Fin 3 → ℝ) : ℝ := ∑ k, u k * v k

structure ModelAssumptions where
  psi : Fin 2 → ℂ
  pure : IsPureState psi

/-- Every Pauli matrix is Hermitian. -/
theorem pauli_isHermitian (k : Fin 3) : (pauli k).IsHermitian := by
  apply Matrix.ext
  intro i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.conjTranspose_apply, pauli, sigma1, sigma2, sigma3, Matrix.of_apply]

theorem pauli_trace_zero (k : Fin 3) : (pauli k).trace = 0 := by
  fin_cases k <;> norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_two, pauli,
    sigma1, sigma2, sigma3, Matrix.of_apply]

-- Expand a product of two Pauli matrices at fixed row and column indices.
local macro "pauli_entry" : tactic => `(tactic|
  norm_num [pauli, pauliSucc, sigma1, sigma2, sigma3, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.one_apply, Complex.I_mul_I])

theorem pauli_sq (k : Fin 3) : pauli k * pauli k = 1 := by
  ext i j : 1
  fin_cases k <;> fin_cases i <;> fin_cases j <;> pauli_entry

theorem pauli_anticommute {k l : Fin 3} (h : k ≠ l) : pauli k * pauli l + pauli l * pauli k = 0 := by
  ext i j : 1
  fin_cases k <;> fin_cases l <;> try exact (h rfl).elim
  all_goals fin_cases i <;> fin_cases j <;> pauli_entry

theorem pauli_cyclic_commutator (k : Fin 3) :
    pauli k * pauli (pauliSucc k) - pauli (pauliSucc k) * pauli k =
      (2 * Complex.I) • pauli (pauliSucc (pauliSucc k)) := by
  ext i j : 1
  fin_cases k <;> fin_cases i <;> fin_cases j <;> pauli_entry <;> ring_nf <;> norm_num [Complex.I_sq]

theorem spin_state_dimension : Module.finrank ℂ (Fin 2 → ℂ) = 2 := by
  simp

local macro "pauli_eigenvectors" : tactic => `(tactic|
  (constructor <;> funext i <;> fin_cases i <;>
    norm_num [sigma1, sigma2, sigma3, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Complex.I_mul_I]))

theorem sigma1_eigen_pair :
    sigma1 *ᵥ ![(1 : ℂ), 1] = (1 : ℂ) • ![(1 : ℂ), 1] ∧
      sigma1 *ᵥ ![(1 : ℂ), -1] = (-1 : ℂ) • ![(1 : ℂ), -1] := by
  pauli_eigenvectors

theorem sigma2_eigen_pair :
    sigma2 *ᵥ ![(1 : ℂ), Complex.I] = (1 : ℂ) • ![(1 : ℂ), Complex.I] ∧
      sigma2 *ᵥ ![(1 : ℂ), -Complex.I] = (-1 : ℂ) • ![(1 : ℂ), -Complex.I] := by
  pauli_eigenvectors

theorem sigma3_eigen_pair :
    sigma3 *ᵥ ![(1 : ℂ), 0] = (1 : ℂ) • ![(1 : ℂ), 0] ∧
      sigma3 *ᵥ ![(0 : ℂ), 1] = (-1 : ℂ) • ![(0 : ℂ), 1] := by
  pauli_eigenvectors

theorem pauli_eigenvalue_sq {k : Fin 3} {mu : ℂ}
    (h : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ pauli k *ᵥ v = mu • v) : mu ^ 2 = 1 := by
  obtain ⟨v, hv, he⟩ := h
  have he₂ : mu ^ 2 • v = v := calc
    mu ^ 2 • v = pauli k *ᵥ (pauli k *ᵥ v) := by rw [he, Matrix.mulVec_smul, he, smul_smul, sq]
    _ = v := by rw [Matrix.mulVec_mulVec, pauli_sq, Matrix.one_mulVec]
  have hz : (mu ^ 2 - 1) • v = 0 := by rw [sub_smul, he₂, one_smul, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hv)

theorem spin_half_spectrum (k : Fin 3) :
    (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ spinOp k *ᵥ v = (1 / 2 : ℂ) • v) ∧
      (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ spinOp k *ᵥ v = (-(1 / 2) : ℂ) • v) := by
  suffices h : ∃ p m : Fin 2 → ℂ, p ≠ 0 ∧ m ≠ 0 ∧
      pauli k *ᵥ p = (1 : ℂ) • p ∧ pauli k *ᵥ m = (-1 : ℂ) • m by
    obtain ⟨p, m, hp, hm, ep, em⟩ := h
    exact ⟨⟨p, hp, by simp [spinOp, Matrix.smul_mulVec, ep]⟩,
      ⟨m, hm, by simp [spinOp, Matrix.smul_mulVec, em]⟩⟩
  fin_cases k
  · exact ⟨_, _, fun h => one_ne_zero (congrFun h 0), fun h => one_ne_zero (congrFun h 0),
      sigma1_eigen_pair⟩
  · exact ⟨_, _, fun h => one_ne_zero (congrFun h 0), fun h => one_ne_zero (congrFun h 0),
      sigma2_eigen_pair⟩
  · exact ⟨_, _, fun h => one_ne_zero (congrFun h 0), fun h => one_ne_zero (congrFun h 1),
      sigma3_eigen_pair⟩

/-- Entrywise Hilbert-space inner product, the `EuclideanSpace` inner product written out. -/
noncomputable def overlap (psi phi : Fin 2 → ℂ) : ℂ := ∑ i, psi i * star (phi i)

/-- Cartesian components of the Bloch vector in terms of the two complex amplitudes. -/
private theorem bloch_components (psi : Fin 2 → ℂ) :
    blochVector psi =
      ![2 * ((psi 0).re * (psi 1).re + (psi 0).im * (psi 1).im),
        2 * ((psi 0).re * (psi 1).im - (psi 0).im * (psi 1).re),
        Complex.normSq (psi 0) - Complex.normSq (psi 1)] := by
  funext k
  fin_cases k <;>
    norm_num [blochVector, spinExpectation, Fin.sum_univ_two, pauli, sigma1, sigma2, sigma3,
      Matrix.of_apply, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.normSq_apply] <;>
    ring

theorem overlap_normSq_eq_bloch (psi phi : Fin 2 → ℂ) (hpsi : IsPureState psi)
    (hphi : IsPureState phi) :
    2 * Complex.normSq (overlap psi phi) = 1 + dot (blochVector psi) (blochVector phi) := by
  rw [IsPureState, Fin.sum_univ_two] at hpsi hphi
  have hnorm := congrArg₂ (· * ·) hpsi hphi
  rw [mul_one] at hnorm
  rw [← hnorm]
  simp [overlap, Fin.sum_univ_two, dot, Fin.sum_univ_three, bloch_components,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

theorem blochVector_dot_self {psi : Fin 2 → ℂ} (h : IsPureState psi) :
    dot (blochVector psi) (blochVector psi) = 1 := by
  have hself : overlap psi psi = 1 := by
    simpa [IsPureState, overlap, Complex.mul_conj] using congrArg Complex.ofReal h
  have hid := overlap_normSq_eq_bloch psi psi h h
  rw [hself, Complex.normSq_one] at hid
  linarith

/-- Every point of the unit sphere is the Bloch vector of a normalised pure state. -/
theorem bloch_sphere_surjective {u : Fin 3 → ℝ} (h : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) :
    ∃ psi : Fin 2 → ℂ, IsPureState psi ∧ blochVector psi = u := by
  by_cases hpole : u 2 ^ 2 = 1
  · have hx : u 0 = 0 := by nlinarith [sq_nonneg (u 1)]
    have hy : u 1 = 0 := by nlinarith [sq_nonneg (u 0)]
    rcases sq_eq_one_iff.mp hpole with hz | hz
    · refine ⟨![1, 0], by norm_num [IsPureState, Fin.sum_univ_two], ?_⟩
      rw [bloch_components]
      funext k
      fin_cases k <;> norm_num [hx, hy, hz]
    · refine ⟨![0, 1], by norm_num [IsPureState, Fin.sum_univ_two], ?_⟩
      rw [bloch_components]
      funext k
      fin_cases k <;> norm_num [hx, hy, hz]
  · have hz : -1 < u 2 := by
      have : u 2 ^ 2 < 1 := lt_of_le_of_ne (by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]) hpole
      nlinarith [sq_nonneg (u 2 + 1)]
    let a := Real.sqrt ((1 + u 2) / 2)
    have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
    have ha₂ : a ^ 2 = (1 + u 2) / 2 := Real.sq_sqrt (by linarith)
    let b : ℂ := ⟨u 0 / (2 * a), u 1 / (2 * a)⟩
    have hb : Complex.normSq b = (1 - u 2) / 2 := calc
      Complex.normSq b = (u 0 ^ 2 + u 1 ^ 2) / (2 * a) ^ 2 := by
        dsimp [b, Complex.normSq_apply]
        ring
      _ = (1 - u 2) / 2 := by
        field_simp
        nlinarith [congrArg (fun t : ℝ => (1 - u 2) * t) ha₂]
    refine ⟨![(a : ℂ), b], ?_, ?_⟩
    · simp [IsPureState, Fin.sum_univ_two, hb, Complex.normSq_ofReal]
      nlinarith
    · rw [bloch_components]
      funext k
      fin_cases k <;> simp [hb, Complex.normSq_ofReal, b] <;> field_simp
      nlinarith

/-- The third Bloch component is the population difference `|a|^2 - |b|^2`. -/
theorem blochVector_third_eq_population_difference {psi : Fin 2 → ℂ} :
    blochVector psi 2 = Complex.normSq (psi 0) - Complex.normSq (psi 1) := by
  rw [bloch_components]
  rfl

theorem bloch_orthogonal_iff_antipodal {psi phi : Fin 2 → ℂ} (hpsi : IsPureState psi)
    (hphi : IsPureState phi) : overlap psi phi = 0 ↔ blochVector phi = -blochVector psi := by
  have hid := overlap_normSq_eq_bloch psi phi hpsi hphi
  have hp := blochVector_dot_self hpsi
  have hq := blochVector_dot_self hphi
  change _ = 1 + blochVector psi ⬝ᵥ blochVector phi at hid
  change blochVector psi ⬝ᵥ blochVector psi = 1 at hp
  change blochVector phi ⬝ᵥ blochVector phi = 1 at hq
  constructor
  · intro h
    rw [h, Complex.normSq_zero] at hid
    apply eq_neg_of_add_eq_zero_left
    apply dotProduct_self_eq_zero.mp
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hp, hq,
      dotProduct_comm (blochVector phi) (blochVector psi)]
    linarith
  · intro h
    rw [h, dotProduct_neg, hp] at hid
    exact Complex.normSq_eq_zero.mp (by linarith)

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    dot (blochVector M.psi) (blochVector M.psi) = 1 := by
  exact blochVector_dot_self M.pure

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨![1, 0], by norm_num [IsPureState, Fin.sum_univ_two]⟩⟩

end ChemPaperLib.QuantumChemistry.SpinHalf
