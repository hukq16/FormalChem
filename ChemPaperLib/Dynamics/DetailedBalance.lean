import ChemPaperLib.Foundations.PerronFrobenius
import ChemPaperLib.Dynamics.LinearSystems
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

/-!
# Detailed balance and convergence of continuous-time Markov chains

Generators act on observables by left multiplication and laws evolve as row vectors.
The Dirichlet form identifies the kernel. Conjugating by the square roots of the
stationary masses gives the spectral decomposition of the transition semigroup.
Closed walks characterize when edge-rate ratios integrate to a potential.

Reference: Anderson and Kurtz, *Stochastic Analysis of Biochemical Systems* (2015), Ch. 2.
-/

namespace ChemPaperLib.Dynamics.DetailedBalance

noncomputable section

open Matrix Finset Filter NormedSpace
open scoped Matrix Topology

variable {α : Type*} {Q : Matrix α α ℝ} {π μ : α → ℝ}

/-- A walk records the endpoints even when it has no steps. -/
inductive Walk (α : Type*) : α → α → Type _
  | nil (i : α) : Walk α i i
  | snoc {i j : α} (p : Walk α i j) (k : α) : Walk α i k

namespace Walk

variable {i j k : α}

/-- Product in traversal order, with the empty product equal to one. -/
def weight (Q : Matrix α α ℝ) : {i j : α} → Walk α i j → ℝ
  | _, _, .nil _ => 1
  | _, _, .snoc (j := j) p k => p.weight Q * Q j k

/-- Every traversed edge has strictly positive rate. -/
def Positive (Q : Matrix α α ℝ) : {i j : α} → Walk α i j → Prop
  | _, _, .nil _ => True
  | _, _, .snoc (j := j) p k => p.Positive Q ∧ 0 < Q j k

private def append (p : Walk α i j) : {k : α} → Walk α j k → Walk α i k
  | _, .nil _ => p
  | _, .snoc q k => (p.append q).snoc k

private theorem weight_append (p : Walk α i j) (q : Walk α j k) :
    (p.append q).weight Q = p.weight Q * q.weight Q := by
  induction q with
  | nil => simp [append, weight]
  | snoc q k ih => simp [append, weight, ih, mul_assoc]

private theorem positive_append (p : Walk α i j) (q : Walk α j k)
    (hp : p.Positive Q) (hq : q.Positive Q) : (p.append q).Positive Q := by
  induction q with
  | nil => simpa only [append] using hp
  | snoc q k ih =>
    simp only [Positive] at hq
    simp only [append, Positive]
    exact ⟨ih hq.1, hq.2⟩

private theorem weight_pos {p : Walk α i j} (h : p.Positive Q) : 0 < p.weight Q := by
  induction p with
  | nil => simp [weight]
  | snoc p k ih =>
    simp only [Positive] at h
    simpa only [weight] using mul_pos (ih h.1) h.2

end Walk

/-- Strong connectivity of the directed positive-rate graph. -/
def Irreducible (Q : Matrix α α ℝ) : Prop :=
  ∀ i j, ∃ p : Walk α i j, p.Positive Q

def IsDetailedBalanced (Q : Matrix α α ℝ) (π : α → ℝ) : Prop :=
  ∀ i j, π i * Q i j = π j * Q j i

def SymmetricSupport (Q : Matrix α α ℝ) : Prop :=
  ∀ i j, 0 < Q i j ↔ 0 < Q j i

/-- Using the transpose evaluates the reverse traversal on the same list of edges. -/
def CycleCriterion (Q : Matrix α α ℝ) : Prop :=
  ∀ i (p : Walk α i i), p.Positive Q → p.weight Q = p.weight Qᵀ

variable [Fintype α]

/-- Finite-state generator with finite real rates. -/
structure IsGenerator (Q : Matrix α α ℝ) : Prop where
  row_sum (i : α) : ∑ j, Q i j = 0
  offDiag {i j : α} : i ≠ j → 0 ≤ Q i j

def StationaryDistribution (Q : Matrix α α ℝ) (π : α → ℝ) : Prop :=
  (∀ i, 0 < π i) ∧ ∑ i, π i = 1 ∧ π ᵥ* Q = 0

/-- Hypotheses for convergence to the reversible probability law. -/
structure ModelAssumptions (Q : Matrix α α ℝ) (π : α → ℝ) : Prop where
  generator : IsGenerator Q
  irreducible : Irreducible Q
  positive (i : α) : 0 < π i
  normalized : ∑ i, π i = 1
  balance : IsDetailedBalanced Q π

def weightedInner (π f g : α → ℝ) : ℝ := ∑ i, π i * f i * g i

/-- Detailed balance identifies the forward action on densities relative to π. -/
theorem density_action (h : IsDetailedBalanced Q π) (f : α → ℝ) (j : α) :
    ((fun i => π i * f i) ᵥ* Q) j = π j * (Q *ᵥ f) j := by
  simp only [vecMul, mulVec, dotProduct, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  linear_combination f i * h i j

theorem detailedBalance_stationary (q : IsGenerator Q) (h : IsDetailedBalanced Q π)
    (hp : ∀ i, 0 < π i) (hn : ∑ i, π i = 1) : StationaryDistribution Q π := by
  refine ⟨hp, hn, funext fun j => ?_⟩
  simpa [mulVec, dotProduct, q.row_sum] using density_action h (fun _ => 1) j

theorem selfAdjoint (h : IsDetailedBalanced Q π) (f g : α → ℝ) :
    weightedInner π f (Q *ᵥ g) = weightedInner π (Q *ᵥ f) g := by
  change (fun i => π i * f i) ⬝ᵥ (Q *ᵥ g) = _
  rw [dotProduct_mulVec]
  simp only [dotProduct, weightedInner, density_action h]

private theorem edge_nonneg (q : IsGenerator Q) (hp : ∀ i, 0 < π i) (f : α → ℝ) (i j : α) :
    0 ≤ π i * Q i j * (f i - f j)^2 := by
  by_cases hij : i = j
  · simp [hij]
  · exact mul_nonneg (mul_nonneg (hp i).le (q.offDiag hij)) (sq_nonneg _)

/-- Polarizing the squared differences cancels the two diagonal terms by balance
and the zero row sums. The factor one half counts each unordered pair once. -/
theorem dirichlet_identity (q : IsGenerator Q) (h : IsDetailedBalanced Q π) (f : α → ℝ) :
    weightedInner π f (Q *ᵥ f) = -(1/2) * ∑ i, ∑ j, π i * Q i j * (f i - f j)^2 := by
  let w i j := π i * Q i j
  have row : ∑ i, ∑ j, w i j * f i^2 = 0 := by
    simp [w, ← Finset.sum_mul, ← Finset.mul_sum, q.row_sum]
  have col : ∑ i, ∑ j, w i j * f j^2 = 0 := by
    rw [Finset.sum_comm]
    simpa only [show ∀ i j, w i j = w j i from h] using row
  have cross : weightedInner π f (Q *ᵥ f) = ∑ i, ∑ j, w i j * (f i * f j) := by
    simp [weightedInner, mulVec, dotProduct, Finset.mul_sum, w, mul_left_comm, mul_comm]
  have expand (i j : α) : π i * Q i j * (f i - f j)^2 =
      w i j * f i^2 + w i j * f j^2 - 2 * (w i j * (f i * f j)) := by dsimp [w]; ring
  simp only [expand, sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum, row, col, ← cross]
  ring

theorem negative_semidefinite (q : IsGenerator Q) (h : IsDetailedBalanced Q π)
    (hp : ∀ i, 0 < π i) (f : α → ℝ) : weightedInner π f (Q *ᵥ f) ≤ 0 := by
  rw [dirichlet_identity q h]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
    (sum_nonneg fun i _ => sum_nonneg fun j _ => edge_nonneg q hp f i j)

theorem kernel_iff_constant (q : IsGenerator Q) (h : IsDetailedBalanced Q π)
    (hp : ∀ i, 0 < π i) (hi : Irreducible Q) (f : α → ℝ) :
    Q *ᵥ f = 0 ↔ ∀ i j, f i = f j := by
  constructor
  · intro hz i j
    have e := dirichlet_identity q h f
    rw [hz] at e
    simp only [weightedInner, Pi.zero_apply, mul_zero, sum_const_zero] at e
    have s : ∑ i, ∑ j, π i * Q i j * (f i - f j)^2 = 0 := by linarith
    have step (a b : α) (hab : 0 < Q a b) : f a = f b := by
      have r := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ =>
        edge_nonneg q hp f i j)).mp s a (mem_univ _)
      have v := (sum_eq_zero_iff_of_nonneg (fun j _ => edge_nonneg q hp f a j)).mp r b (mem_univ _)
      exact sub_eq_zero.mp (pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp
        ((mul_eq_zero.mp v).resolve_left (mul_pos (hp _) hab).ne'))
    obtain ⟨p, hpos⟩ := hi i j
    induction p with
    | nil => rfl
    | snoc p k ih =>
      simp only [Walk.Positive] at hpos
      exact (ih hpos.1).trans (step _ _ hpos.2)
  · intro hc
    funext i
    change ∑ j, Q i j * f j = 0
    simp only [fun j => hc j i, ← Finset.sum_mul, q.row_sum, zero_mul]

/-- Normalized signed stationary laws already coincide with the reversible law. -/
theorem stationary_unique (m : ModelAssumptions Q π) (hn : ∑ i, μ i = 1)
    (hs : μ ᵥ* Q = 0) : μ = π := by
  let f i := μ i / π i
  have hf (i) : π i * f i = μ i := by
    dsimp [f]
    field_simp [(m.positive i).ne']
  have hz : Q *ᵥ f = 0 := by
    funext i
    have he := density_action m.balance f i
    simp only [hf, hs, Pi.zero_apply] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (m.positive i).ne'
  have hc := (kernel_iff_constant m.generator m.balance m.positive m.irreducible f).mp hz
  funext i
  have he : ∑ j, π j * f i = 1 := by
    calc
      _ = ∑ j, π j * f j := sum_congr rfl fun j _ => congrArg (π j * ·) (hc i j)
      _ = 1 := by simpa only [hf] using hn
  rw [← Finset.sum_mul, m.normalized, one_mul] at he
  simpa [he] using (hf i).symm

omit [Fintype α] in
/-- Detailed balance telescopes along any finite sequence, including zero-rate steps. -/
theorem path_balance (h : IsDetailedBalanced Q π) {i j : α} (p : Walk α i j) :
    π i * p.weight Q = π j * p.weight Qᵀ := by
  induction p with
  | nil => simp [Walk.weight]
  | @snoc j p k ih =>
    simp only [Walk.weight, transpose_apply]
    linear_combination Q j k * ih + p.weight Qᵀ * h j k

omit [Fintype α] in
theorem detailedBalance_cycleCriterion (hp : ∀ i, 0 < π i) (h : IsDetailedBalanced Q π) :
    CycleCriterion Q := fun i p _ => mul_left_cancel₀ (hp i).ne' (path_balance h p)

omit [Fintype α] in
private theorem reverse_positive (hs : SymmetricSupport Q) {i j : α} {p : Walk α i j}
    (hp : p.Positive Q) : p.Positive Qᵀ := by
  induction p with
  | nil => simp [Walk.Positive]
  | snoc p k ih =>
    simp only [Walk.Positive, transpose_apply] at hp ⊢
    exact ⟨ih hp.1, (hs _ _).mp hp.2⟩

omit [Fintype α] in
/-- Closing two walks by the same positive return path makes their rate ratios equal. -/
theorem path_ratio_independent (hi : Irreducible Q) (hs : SymmetricSupport Q)
    (hc : CycleCriterion Q) {i j : α} (p q : Walk α i j) (hp : p.Positive Q)
    (hq : q.Positive Q) : p.weight Q / p.weight Qᵀ = q.weight Q / q.weight Qᵀ := by
  obtain ⟨r, hr⟩ := hi j i
  have close (s : Walk α i j) (h : s.Positive Q) := hc i (s.append r) (s.positive_append r h hr)
  simp only [Walk.weight_append] at close
  have ratio (s : Walk α i j) (h : s.Positive Q) :
      s.weight Q / s.weight Qᵀ = r.weight Qᵀ / r.weight Q := by
    apply (div_eq_div_iff (Walk.weight_pos (reverse_positive hs h)).ne' (Walk.weight_pos hr).ne').mpr
    simpa [mul_comm] using close s h
  exact (ratio p hp).trans (ratio q hq).symm

/-- Construct a law by transport from an arbitrary root and normalization. -/
theorem cycleCriterion_iff_exists [Nonempty α] (q : IsGenerator Q) (hi : Irreducible Q)
    (hs : SymmetricSupport Q) : CycleCriterion Q ↔
      ∃ π : α → ℝ, (∀ i, 0 < π i) ∧ ∑ i, π i = 1 ∧ IsDetailedBalanced Q π := by
  classical
  refine ⟨fun hc => ?_, fun ⟨_, hp, _, h⟩ => detailedBalance_cycleCriterion hp h⟩
  let root := Classical.arbitrary α
  choose path hp using hi root
  let w i := (path i).weight Q / (path i).weight Qᵀ
  have hw i : 0 < w i := div_pos (Walk.weight_pos (hp i)) (Walk.weight_pos (reverse_positive hs (hp i)))
  have balance : IsDetailedBalanced Q w := by
    intro i j
    by_cases hij : i = j
    · simp [hij]
    by_cases he : 0 < Q i j
    · have hr := (hs i j).mp he
      have ind := path_ratio_independent hi hs hc ((path i).snoc j) (path j)
        (by simpa only [Walk.Positive] using And.intro (hp i) he) (hp j)
      change _ = w j at ind
      rw [← ind]
      simp only [Walk.weight, transpose_apply, w, mul_div_mul_comm]
      field_simp
    · have hz := le_antisymm (le_of_not_gt he) (q.offDiag hij)
      have hz' := le_antisymm (le_of_not_gt (he ∘ (hs i j).mpr)) (q.offDiag (Ne.symm hij))
      simp [hz, hz']
  let Z := ∑ i, w i
  have hZ : 0 < Z := sum_pos (fun i _ => hw i) univ_nonempty
  refine ⟨fun i => w i / Z, fun i => div_pos (hw i) hZ, ?_, fun i j => ?_⟩
  · rw [← Finset.sum_div]; exact div_self hZ.ne'
  · dsimp only
    linear_combination Z⁻¹ * balance i j

theorem stationary_detailedBalance_of_cycleCriterion [Nonempty α] (q : IsGenerator Q)
    (hi : Irreducible Q) (hs : SymmetricSupport Q) (hc : CycleCriterion Q)
    (hn : ∑ i, μ i = 1) (hz : μ ᵥ* Q = 0) : IsDetailedBalanced Q μ := by
  obtain ⟨π, hp, hπ, hb⟩ := (cycleCriterion_iff_exists q hi hs).mp hc
  rw [stationary_unique ⟨q, hi, hp, hπ, hb⟩ hn hz]
  exact hb

variable [DecidableEq α]

/-- Testing weighted self-adjointness on two point indicators recovers edge balance. -/
theorem selfAdjoint_iff : (∀ f g, weightedInner π f (Q *ᵥ g) =
    weightedInner π (Q *ᵥ f) g) ↔ IsDetailedBalanced Q π := by
  refine ⟨fun h i j => ?_, fun h => selfAdjoint h⟩
  simpa [weightedInner, Pi.single_apply, mul_ite, ite_mul] using h (Pi.single i 1) (Pi.single j 1)

open scoped Matrix.Norms.Operator in
/-- For nonnegative time the exponential is a stochastic matrix. A scalar
shift makes the generator entrywise nonnegative in the exponential series. -/
theorem transition_rowStochastic (q : IsGenerator Q) {t : ℝ} (ht : 0 ≤ t) :
    exp (t • Q) ∈ rowStochastic ℝ α := by
  classical
  apply mem_rowStochastic.mpr
  constructor
  · let c := ∑ i, |(t • Q) i i|
    let B := t • Q + c • (1 : Matrix α α ℝ)
    have hB (i j : α) : 0 ≤ B i j := by
      by_cases hij : i = j
      · subst j
        have h := single_le_sum (s := univ) (f := fun j => |(t • Q) j j|)
          (fun j _ => abs_nonneg _) (mem_univ i)
        have bound := (neg_le_abs _).trans h
        simp only [B, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
        change 0 ≤ t * Q i i + ∑ j, |(t • Q) j j|
        change -(t * Q i i) ≤ _ at bound
        linarith
      · simpa [B, Matrix.one_apply_ne hij] using mul_nonneg ht (q.offDiag hij)
    have hExp (i j : α) : 0 ≤ exp B i j := by
      have H := exp_series_hasSum_exp' (𝕂 := ℝ) B
      have he := Pi.hasSum.mp (Pi.hasSum.mp H i) j
      calc
        0 ≤ ∑' n : ℕ, (n.factorial : ℝ)⁻¹ * (B ^ n) i j :=
          tsum_nonneg fun n => mul_nonneg (by positivity) (pow_apply_nonneg hB n i j)
        _ = _ := he.tsum_eq
    have comm : Commute B ((-c) • (1 : Matrix α α ℝ)) := (Commute.one_right B).smul_right _
    have shift : t • Q = B + (-c) • (1 : Matrix α α ℝ) := by simp [B]
    rw [shift, Matrix.exp_add_of_commute _ _ comm,
      ← diagonal_one (n := α) (α := ℝ), ← diagonal_smul, Matrix.exp_diagonal, Pi.exp_def]
    intro i j
    rw [mul_diagonal]
    exact mul_nonneg (hExp i j) ((Real.exp_pos _).le.trans_eq (congrFun Real.exp_eq_exp_ℝ _))
  · have hq : Q *ᵥ (1 : α → ℝ) = 0 := by ext i; simp [mulVec, dotProduct, q.row_sum]
    have h := LinearSystems.solution_eq_exponential Q (fun _ => (1 : α → ℝ))
      (fun s => hq.symm ▸ hasDerivAt_const s _)
    exact (congrFun h t).symm

private def sqrtDiagonal (hp : ∀ i, 0 < π i) : (Matrix α α ℝ)ˣ where
  val := diagonal fun i => Real.sqrt (π i)
  inv := diagonal fun i => (Real.sqrt (π i))⁻¹
  val_inv := by simp [diagonal_mul_diagonal, (Real.sqrt_pos_of_pos (hp _)).ne']
  inv_val := by simp [diagonal_mul_diagonal, (Real.sqrt_pos_of_pos (hp _)).ne']

private theorem column_eigen {U : (Matrix α α ℝ)ˣ} {d : α → ℝ}
    (hh : Q = U * diagonal d * (↑(U⁻¹) : Matrix α α ℝ)) (i : α) :
    Q *ᵥ (U : Matrix α α ℝ).col i = d i • (U : Matrix α α ℝ).col i := by
  have key : Q * U = U * diagonal d := by simp [hh, mul_assoc]
  funext j
  change (Q * U) j i = d i * (U : Matrix α α ℝ) j i
  rw [key, mul_diagonal, mul_comm]

/-- Square-root conjugation turns the generator into a real symmetric matrix.
Transport its orthonormal eigenbasis back to the original coordinates. -/
theorem spectral_decomposition (q : IsGenerator Q) (hp : ∀ i, 0 < π i)
    (hb : IsDetailedBalanced Q π) : ∃ (U : (Matrix α α ℝ)ˣ) (d : α → ℝ),
      Q = U * diagonal d * (↑(U⁻¹) : Matrix α α ℝ) ∧ ∀ i, d i ≤ 0 := by
  let D := sqrtDiagonal hp
  let S : Matrix α α ℝ := D * Q * (↑(D⁻¹) : Matrix α α ℝ)
  have symm : S.IsHermitian := by
    ext i j
    change S j i = S i j
    dsimp only [S, D, sqrtDiagonal, Units.val_mk, Units.inv_mk]
    simp only [mul_diagonal, diagonal_mul]
    field_simp [(Real.sqrt_pos_of_pos (hp i)).ne', (Real.sqrt_pos_of_pos (hp j)).ne']
    nlinarith only [hb j i, Real.sq_sqrt (hp i).le, Real.sq_sqrt (hp j).le,
      congrArg (· * Q i j) (Real.sq_sqrt (hp i).le),
      congrArg (· * Q j i) (Real.sq_sqrt (hp j).le)]
  let V := Unitary.toUnits symm.eigenvectorUnitary
  let d := symm.eigenvalues
  have hS : S = V * diagonal d * (↑(V⁻¹) : Matrix α α ℝ) := symm.spectral_theorem
  let U := D⁻¹ * V
  have hh : Q = U * diagonal d * (↑(U⁻¹) : Matrix α α ℝ) := by
    have eq := congrArg (fun B : Matrix α α ℝ => (↑(D⁻¹) : Matrix α α ℝ) * B * D) hS
    simpa [S, U, mul_assoc] using eq
  refine ⟨U, d, hh, fun i => ?_⟩
  let f := (U : Matrix α α ℝ).col i
  have hf : f ≠ 0 := by
    intro hz
    have he := congrArg (fun x => (↑(U⁻¹) : Matrix α α ℝ) *ᵥ x) hz
    rw [show f = U *ᵥ Pi.single i 1 from (mulVec_single_one _ _).symm,
      mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_zero] at he
    simpa using congrFun he i
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hf
  have pos : 0 < ∑ k, π k * (f k)^2 :=
    sum_pos' (fun k _ => mul_nonneg (hp k).le (sq_nonneg _))
      ⟨j, mem_univ _, mul_pos (hp j) (sq_pos_of_ne_zero hj)⟩
  have he := negative_semidefinite q hb hp f
  rw [show Q *ᵥ f = d i • f from column_eigen hh i] at he
  have scale : weightedInner π f (d i • f) = d i * ∑ k, π k * (f k)^2 := by
    rw [weightedInner, Finset.mul_sum]
    apply sum_congr rfl
    intro k _
    change π k * f k * (d i * f k) = _
    ring
  rw [scale] at he
  exact nonpos_of_mul_nonpos_left he pos

private theorem complex_spectrum_diagonalized {U : (Matrix α α ℝ)ˣ} {d : α → ℝ}
    (hh : Q = U * diagonal d * (↑(U⁻¹) : Matrix α α ℝ)) :
    spectrum ℂ (Q.map Complex.ofReal) = Set.range (fun i => (d i : ℂ)) := by
  let F : Matrix α α ℝ →+* Matrix α α ℂ := Complex.ofRealHom.mapMatrix
  let V := Units.map F.toMonoidHom U
  have eq : Q.map Complex.ofReal = V * diagonal (fun i => (d i : ℂ)) * (↑(V⁻¹) : Matrix α α ℂ) := by
    change F Q = _
    rw [hh, map_mul, map_mul]
    have hd : F (diagonal d) = diagonal (fun i => (d i : ℂ)) :=
      diagonal_map Complex.ofReal_zero
    rw [hd]
    rfl
  rw [eq, spectrum.units_conjugate, spectrum_diagonal]

/-- The complex spectrum consists of real nonpositive eigenvalues. -/
theorem spectrum_real_nonpositive (q : IsGenerator Q) (hp : ∀ i, 0 < π i)
    (hb : IsDetailedBalanced Q π) {z : ℂ} (hz : z ∈ spectrum ℂ (Q.map Complex.ofReal)) :
    z.im = 0 ∧ z.re ≤ 0 := by
  obtain ⟨_, _, hh, hd⟩ := spectral_decomposition q hp hb
  rw [complex_spectrum_diagonalized hh] at hz
  obtain ⟨i, rfl⟩ := hz
  exact ⟨rfl, hd i⟩

/-- With at least two states the smallest nonzero eigenvalue of −Q is attained
and strictly positive. The bound ranges over every complex eigenvalue of Q. -/
theorem positive_spectral_gap (m : ModelAssumptions Q π) (hcard : 1 < Fintype.card α) :
    ∃ gap : ℝ, 0 < gap ∧
      ChemPaperLib.Foundations.PerronFrobenius.ComplexEigenvalue Q (-(gap : ℂ)) ∧
      ∀ z, ChemPaperLib.Foundations.PerronFrobenius.ComplexEigenvalue Q z → z ≠ 0 →
        z.re ≤ -gap := by
  classical
  obtain ⟨U, d, hh, hd⟩ := spectral_decomposition m.generator m.positive m.balance
  let T := univ.filter fun i => d i ≠ 0
  have ne : T.Nonempty := by
    by_contra hempty
    have hz : d = 0 := by
      funext i
      by_contra hn
      exact hempty ⟨i, mem_filter.mpr ⟨mem_univ _, hn⟩⟩
    have hQ : Q = 0 := by simp [hh, hz]
    obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp hcard
    have hc := (kernel_iff_constant m.generator m.balance m.positive m.irreducible
      (Pi.single i 1)).mp (by simp [hQ]) i j
    simp [Pi.single_eq_of_ne (Ne.symm hij)] at hc
  obtain ⟨k, hk, hmax⟩ := exists_max_image T d ne
  have hn := (mem_filter.mp hk).2
  have spec := complex_spectrum_diagonalized hh
  refine ⟨-d k, neg_pos.mpr (lt_of_le_of_ne (hd k) hn), ?_, ?_⟩
  · apply ChemPaperLib.Foundations.PerronFrobenius.complexEigenvalue_iff.mpr
    rw [spec]
    exact ⟨k, by simp⟩
  · intro z he hn
    have hz := ChemPaperLib.Foundations.PerronFrobenius.complexEigenvalue_iff.mp he
    rw [spec] at hz
    obtain ⟨i, rfl⟩ := hz
    simpa using hmax i (mem_filter.mpr ⟨mem_univ _, fun h => hn (by simp [h])⟩)

private theorem exp_diagonalized {U : (Matrix α α ℝ)ˣ} {d : α → ℝ}
    (hh : Q = U * diagonal d * (↑(U⁻¹) : Matrix α α ℝ)) (t : ℝ) : exp (t • Q) =
    U * diagonal (fun i => Real.exp (t * d i)) * (↑(U⁻¹) : Matrix α α ℝ) := by
  rw [hh, ← Matrix.smul_mul, ← Matrix.mul_smul, Matrix.exp_units_conj,
    ← diagonal_smul, Matrix.exp_diagonal, Pi.exp_def, Real.exp_eq_exp_ℝ]
  rfl

/-- The forward law is multiplied by the transition matrix on its right.
Each negative mode decays exponentially. On the zero modes normalization
identifies the coefficient of the initial law with that of π. -/
theorem transition_tendsto (m : ModelAssumptions Q π) (hn : ∑ i, μ i = 1) :
    Tendsto (fun t : ℝ => μ ᵥ* exp (t • Q)) atTop (𝓝 π) := by
  obtain ⟨U, d, hh, hd⟩ := spectral_decomposition m.generator m.positive m.balance
  have hs := (detailedBalance_stationary m.generator m.balance m.positive m.normalized).2.2
  have key : Q * U = U * diagonal d := by simp [hh, mul_assoc]
  have coeff (i : α) : Tendsto (fun t : ℝ => (μ ᵥ* U) i * Real.exp (t * d i))
      atTop (𝓝 ((π ᵥ* U) i)) := by
    by_cases hz : d i = 0
    · have he := column_eigen hh i
      rw [hz, zero_smul] at he
      have hc := (kernel_iff_constant m.generator m.balance m.positive m.irreducible _).mp he
      have eval (v : α → ℝ) (hv : ∑ j, v j = 1) : (v ᵥ* U) i = (U : Matrix α α ℝ) i i := by
        change ∑ j, v j * (U : Matrix α α ℝ).col i j = _
        simp only [fun j => hc j i, ← Finset.sum_mul, hv, one_mul]
        rfl
      simp [hz, eval μ hn, eval π m.normalized]
    · have eq := congrArg (fun A : Matrix α α ℝ => (π ᵥ* A) i) key
      simp only [← vecMul_vecMul, hs, zero_vecMul, Pi.zero_apply, vecMul_diagonal] at eq
      have hzero := (mul_eq_zero.mp eq.symm).resolve_right hz
      have decay : Tendsto (fun t : ℝ => Real.exp (t * d i)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, id_eq, mul_comm (d i)] using Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (lt_of_le_of_ne (hd _) hz))
      simpa [hzero] using decay.const_mul ((μ ᵥ* U) i)
  apply tendsto_pi_nhds.mpr
  intro j
  have lim := tendsto_finsetSum univ fun i _ => (coeff i).mul_const ((↑(U⁻¹) : Matrix α α ℝ) i j)
  have cancel : (π ᵥ* U) ᵥ* (↑(U⁻¹) : Matrix α α ℝ) = π := by rw [vecMul_vecMul, Units.mul_inv, vecMul_one]
  have value (t : ℝ) : (μ ᵥ* exp (t • Q)) j =
      ∑ i, ((μ ᵥ* U) i * Real.exp (t * d i)) * (↑(U⁻¹) : Matrix α α ℝ) i j := by
    rw [exp_diagonalized hh, ← vecMul_vecMul, ← vecMul_vecMul]
    exact sum_congr rfl fun i _ => congrArg (· * (↑(U⁻¹) : Matrix α α ℝ) i j)
      (vecMul_diagonal _ _ i)
  simp_rw [value]
  rw [← congrFun cancel j]
  exact lim

end

theorem modelAssumptions_nonempty :
    Nonempty (ModelAssumptions (0 : Matrix Unit Unit ℝ) (fun _ => 1)) := by
  refine ⟨⟨⟨fun _ => by simp, fun _ => le_rfl⟩, ?_, fun _ => zero_lt_one, by simp, fun _ _ => rfl⟩⟩
  rintro ⟨⟩ ⟨⟩
  exact ⟨.nil (), by simp [Walk.Positive]⟩

end ChemPaperLib.Dynamics.DetailedBalance
