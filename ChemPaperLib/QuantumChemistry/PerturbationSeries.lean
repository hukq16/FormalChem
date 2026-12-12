import Mathlib
import ChemPaperLib.QuantumChemistry.AngularMomentum

/-!
# Nondegenerate Rayleigh–Schrödinger perturbation series

In an orthonormal eigenbasis split off the selected state. The normalized
wavefunction is then the column (1,w). The two block rows of the eigenvalue
equation give a fixed point problem with an analytic local solution.
Reference: Szabo and Ostlund, Modern Quantum Chemistry (1996), Chapter 6.
-/

namespace ChemPaperLib.QuantumChemistry.PerturbationSeries

noncomputable section

open Filter Complex
open scoped Topology BigOperators

/-- Spectral coordinates of the unperturbed Hamiltonian and the four blocks
of the Hermitian perturbation. The row coupling is the adjoint of the column. -/
structure ModelAssumptions (n : ℕ) where
  base : ℝ
  level : Fin n → ℝ
  simple : ∀ i, level i ≠ base
  diagonal : ℝ
  coupling : Fin n → ℂ
  block : Matrix (Fin n) (Fin n) ℂ
  hermitian : block.IsHermitian

variable {n : ℕ} (M : ModelAssumptions n)

theorem model_nonempty (n : ℕ) : Nonempty (ModelAssumptions n) :=
  ⟨⟨0, fun _ => 1, fun _ => one_ne_zero, 0, 0, 0, Matrix.isHermitian_zero⟩⟩

namespace ModelAssumptions

/-- Reference row of the perturbation applied to (1,w). -/
def row (w : Fin n → ℂ) : ℂ := M.diagonal + ∑ i, star (M.coupling i) * w i

/-- Complementary rows of the perturbation applied to (1,w). -/
def rows (w : Fin n → ℂ) (i : Fin n) : ℂ := M.coupling i + ∑ j, M.block i j * w j

/-- Both block rows of the full eigenvalue equation in intermediate normalization. -/
def Eigenpair (t e : ℂ) (w : Fin n → ℂ) : Prop :=
  M.base + t * M.row w = e ∧
  ∀ i, M.level i * w i + t * M.rows w i = e * w i

theorem row_zero : M.row 0 = M.diagonal := by simp [row]
theorem rows_zero (i : Fin n) : M.rows 0 i = M.coupling i := by simp [rows]
theorem unperturbed : M.Eigenpair 0 M.base 0 := by simp [Eigenpair]

theorem gap_ne_zero (i : Fin n) : (M.level i : ℂ) - M.base ≠ 0 := by
  exact sub_ne_zero.mpr (Complex.ofReal_injective.ne (M.simple i))

/-- Hamiltonian matrices in an orthonormal basis with reference index none. -/
def unperturbedMatrix : Matrix (Option (Fin n)) (Option (Fin n)) ℂ :=
  Matrix.diagonal (fun i => ((i.elim M.base M.level : ℝ) : ℂ))

def perturbation : Matrix (Option (Fin n)) (Option (Fin n)) ℂ
  | none, none => M.diagonal
  | none, some j => star (M.coupling j)
  | some i, none => M.coupling i
  | some i, some j => M.block i j

def state (w : Fin n → ℂ) (i : Option (Fin n)) : ℂ := i.elim 1 w

theorem perturbation_hermitian : M.perturbation.IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  cases i <;> cases j <;> simp [perturbation, M.hermitian.apply]

theorem unperturbed_hermitian : M.unperturbedMatrix.IsHermitian := by
  apply Matrix.isHermitian_diagonal_of_self_adjoint
  ext i
  simp [Pi.star_apply]

theorem matrix_eigenpair_iff (t e : ℂ) (w : Fin n → ℂ) :
    (M.unperturbedMatrix + t • M.perturbation).mulVec (state w) = e • state w ↔
      M.Eigenpair t e w := by
  rw [funext_iff]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
    unperturbedMatrix, Matrix.mulVec_diagonal, smul_eq_mul]
  constructor
  · intro h
    exact ⟨by simpa [Matrix.mulVec, dotProduct, Fintype.sum_option, perturbation, state, row]
                using h none,
      fun i => by simpa [Matrix.mulVec, dotProduct, Fintype.sum_option, perturbation, state, rows]
                    using h (some i)⟩
  · rintro ⟨h, hw⟩ (_ | i)
    · simpa [Matrix.mulVec, dotProduct, Fintype.sum_option, perturbation, state, row] using h
    · simpa [Matrix.mulVec, dotProduct, Fintype.sum_option, perturbation, state, rows] using hw i

private def rhs (w : Fin n → ℂ) (i : Fin n) : ℂ :=
  (M.row w * w i - M.rows w i) / (M.level i - (M.base : ℂ))

theorem eigenpair_iff (t e : ℂ) (w : Fin n → ℂ) :
    M.Eigenpair t e w ↔ e = M.base + t * M.row w ∧
      ∀ i, w i = t * ((M.row w * w i - M.rows w i) / (M.level i - (M.base : ℂ))) := by
  constructor <;> rintro ⟨h, hw⟩ <;> refine ⟨h.symm, fun i => ?_⟩
  · rw [← h] at hw
    field_simp [M.gap_ne_zero i]
    linear_combination hw i
  · rw [h]
    specialize hw i
    field_simp [M.gap_ne_zero i] at hw
    linear_combination hw

private theorem analytic_fixed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (f : E → E) (hf : AnalyticAt ℂ f 0) :
    ∃ w : ℂ → E, AnalyticAt ℂ w 0 ∧ w 0 = 0 ∧ ∀ᶠ t in 𝓝 0, w t = t • f (w t) := by
  let F (p : ℂ × E) := (p.1, p.2 - p.1 • (f p.2 - f 0))
  have hF : AnalyticAt ℂ F 0 :=
    analyticAt_fst.prod (analyticAt_snd.sub
      (analyticAt_fst.smul ((hf.comp (f := Prod.snd) analyticAt_snd).sub analyticAt_const)))
  let I := ContinuousLinearEquiv.refl ℂ (ℂ × E)
  have hd : HasStrictFDerivAt F I.toContinuousLinearMap 0 := by
    have h := (hasStrictFDerivAt_fst (𝕜 := ℂ) (p := (0 : ℂ × E))).prodMk
      ((hasStrictFDerivAt_snd (𝕜 := ℂ) (p := (0 : ℂ × E))).sub
      ((hasStrictFDerivAt_fst (𝕜 := ℂ) (p := (0 : ℂ × E))).smul
      ((hf.hasStrictFDerivAt.comp 0 (hasStrictFDerivAt_snd (𝕜 := ℂ) (p := (0 : ℂ × E)))).sub
        (hasStrictFDerivAt_const (f 0) 0))))
    convert h using 1
    ext p <;> simp [I]
  let R := hd.toOpenPartialHomeomorph F
  have hx := hd.mem_toOpenPartialHomeomorph_source
  have h0 : F 0 = 0 := by simp [F]
  have ha : AnalyticAt ℂ R.symm 0 := h0 ▸ R.analyticAt_symm' hx hF hd.hasFDerivAt.fderiv
  let g (t : ℂ) : ℂ × E := (t, t • f 0)
  have hg : AnalyticAt ℂ g 0 := analyticAt_id.prod (analyticAt_id.smul analyticAt_const)
  have hg0 : g 0 = 0 := by simp [g]
  refine ⟨fun t => (R.symm (g t)).2, analyticAt_snd.comp ((hg0.symm ▸ ha : AnalyticAt ℂ R.symm (g 0)).comp hg), ?_, ?_⟩
  · change (R.symm (g 0)).2 = 0
    rw [hg0, ← h0]; exact congrArg Prod.snd (R.left_inv hx)
  · have ht : Tendsto g (𝓝 0) (𝓝 (F 0)) := by simpa [h0, hg0] using hg.continuousAt.tendsto
    filter_upwards [ht.eventually (hd.eventually_right_inverse)] with t h
    change F (R.symm (g t)) = g t at h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change (R.symm (g t)).1 = t at h₁
    change (R.symm (g t)).2 - (R.symm (g t)).1 • _ = t • f 0 at h₂
    rw [h₁, smul_sub] at h₂
    exact (sub_eq_iff_eq_add.mp h₂).trans (by abel)

private theorem analytic_rhs : AnalyticAt ℂ M.rhs 0 := by
  apply analyticAt_pi_iff.mpr
  intro i
  change AnalyticAt ℂ (fun w => (M.row w * w i - M.rows w i) /
    (M.level i - (M.base : ℂ))) 0
  have ev (j : Fin n) : AnalyticAt ℂ (fun w : Fin n → ℂ => w j) 0 :=
    (ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ).analyticAt _
  apply AnalyticAt.div_const
  apply AnalyticAt.sub
  · exact (analyticAt_const.add (Finset.analyticAt_fun_sum _ fun j _ =>
      analyticAt_const.mul (ev j))).mul (ev i)
  · exact analyticAt_const.add (Finset.analyticAt_fun_sum _ fun j _ =>
      analyticAt_const.mul (ev j))

/-- A holomorphic normalized eigenpair through the selected simple eigenvalue. -/
theorem analytic_eigenpair :
    ∃ (e : ℂ → ℂ) (w : ℂ → Fin n → ℂ), AnalyticAt ℂ e 0 ∧ AnalyticAt ℂ w 0 ∧
      e 0 = M.base ∧ w 0 = 0 ∧ ∀ᶠ t in 𝓝 0, M.Eigenpair t (e t) (w t) := by
  obtain ⟨w, hw, h0, h⟩ := analytic_fixed M.rhs M.analytic_rhs
  refine ⟨fun t => M.base + t * M.row (w t), w, ?_, hw, by simp, h0, ?_⟩
  · exact analyticAt_const.add (analyticAt_id.mul (analyticAt_const.add
      (Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (analyticAt_pi_iff.mp hw j))))
  · filter_upwards [h] with t ht
    exact (M.eigenpair_iff ..).2 ⟨rfl, fun i => congrFun ht i⟩

/-- The two local series converge to an eigenpair on a common neighborhood. -/
theorem convergent_series :
    ∃ (e : ℂ → ℂ) (w : ℂ → Fin n → ℂ) (p : FormalMultilinearSeries ℂ ℂ ℂ)
      (q : FormalMultilinearSeries ℂ ℂ (Fin n → ℂ)),
      HasFPowerSeriesAt e p 0 ∧ HasFPowerSeriesAt w q 0 ∧ e 0 = M.base ∧ w 0 = 0 ∧
      ∀ᶠ t in 𝓝 0, M.Eigenpair t (e t) (w t) := by
  obtain ⟨e, w, ⟨p, hp⟩, ⟨q, hq⟩, he, hw, h⟩ := M.analytic_eigenpair
  exact ⟨e, w, p, q, hp, hq, he, hw, h⟩

variable {e : ℂ → ℂ} {w : ℂ → Fin n → ℂ}
  (hw : AnalyticAt ℂ w 0) (h0 : w 0 = 0)
  (h : ∀ᶠ t in 𝓝 0, M.Eigenpair t (e t) (w t))

include h in
theorem energy_row : e =ᶠ[𝓝 0] fun t => M.base + t * M.row (w t) :=
  h.mono fun _ ht => ht.1.symm

include hw h0 h

theorem first_order : HasDerivAt e (M.diagonal : ℂ) 0 := by
  have hr : AnalyticAt ℂ (fun t => M.row (w t)) 0 := analyticAt_const.add
    (Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (analyticAt_pi_iff.mp hw j))
  simpa [h0, M.row_zero] using (((hasDerivAt_id (0 : ℂ)).mul hr.differentiableAt.hasDerivAt).const_add
    (M.base : ℂ)).congr_of_eventuallyEq (M.energy_row h)

/-- Hellmann–Feynman in the original matrix coordinates at zero coupling. -/
theorem first_order_expectation : deriv e 0 =
    dotProduct (star (state (0 : Fin n → ℂ))) (M.perturbation.mulVec (state 0)) := by
  rw [(M.first_order hw h0 h).deriv]
  simp [dotProduct, Matrix.mulVec, Fintype.sum_option, perturbation, state]

theorem complementary_amplitude (i : Fin n) :
    HasDerivAt (fun t => w t i) (-M.coupling i / (M.level i - (M.base : ℂ))) 0 := by
  have ha := M.analytic_rhs
  rw [← h0] at ha
  have hi : AnalyticAt ℂ (fun t => M.rhs (w t) i) 0 :=
    analyticAt_pi_iff.mp (ha.comp hw) i
  have heq : (fun t => w t i) =ᶠ[𝓝 0] fun t => t * M.rhs (w t) i :=
    h.mono fun t ht => ((M.eigenpair_iff ..).1 ht).2 i
  simpa [h0, rhs, M.rows_zero] using
    ((hasDerivAt_id (0 : ℂ)).mul hi.differentiableAt.hasDerivAt).congr_of_eventuallyEq heq

/-- After removing the constant and linear terms, the energy is t² times
an analytic function. Its value at zero is the quadratic Taylor coefficient. -/
theorem quadratic_remainder :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r 0 ∧
      (e =ᶠ[𝓝 0] fun t => M.base + t * M.diagonal + t ^ 2 * r t) ∧
      r 0 = -∑ i, (normSq (M.coupling i) : ℂ) / (M.level i - (M.base : ℂ)) := by
  let r (t : ℂ) := ∑ i, star (M.coupling i) * M.rhs (w t) i
  have ha := M.analytic_rhs
  rw [← h0] at ha
  refine ⟨r, Finset.analyticAt_fun_sum _ (fun i _ => analyticAt_const.mul
    (analyticAt_pi_iff.mp (ha.comp hw) i)), ?_, ?_⟩
  · filter_upwards [h] with t ht
    obtain ⟨he, hs⟩ := (M.eigenpair_iff ..).1 ht
    rw [he]
    unfold row r
    rw [mul_add, pow_two, mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    rw [← add_assoc]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change t * (star (M.coupling i) * w t i) = _
    rw [hs i]
    unfold rhs
    ring
  · simp only [r, h0, rhs, Pi.zero_apply, mul_zero, zero_sub, M.rows_zero,
      ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_div_assoc', mul_neg, neg_div, mul_comm, Complex.star_def, Complex.mul_conj]

theorem second_order :
    iteratedDeriv 2 e 0 / 2 =
      -∑ i, (normSq (M.coupling i) : ℂ) / (M.level i - (M.base : ℂ)) := by
  obtain ⟨r, hr, he, hc⟩ := M.quadratic_remainder hw h0 h
  rw [← hc, he.iteratedDeriv_eq 2]
  change iteratedDeriv 2 ((fun t : ℂ => M.base + t * M.diagonal) +
    (fun t : ℂ => t ^ 2) * r) 0 / 2 = r 0
  have hs : ContDiffAt ℂ 2 ((fun t : ℂ => t ^ 2) * r) 0 :=
    (by fun_prop : ContDiffAt ℂ 2 (fun t : ℂ => t ^ 2) 0).mul hr.contDiffAt
  rw [iteratedDeriv_add (f := fun t : ℂ => M.base + t * M.diagonal) (by fun_prop) hs,
    iteratedDeriv_mul (f := fun t : ℂ => t ^ 2) (by fun_prop) hr.contDiffAt]
  rw [iteratedDeriv_const_add (by decide : 0 < 2)]
  have hi : iteratedDeriv 2 (fun t : ℂ => t) 0 = 0 := by
    change iteratedDeriv 2 id (0 : ℂ) = 0
    simp [iteratedDeriv_id]
  norm_num [Finset.sum_range_succ, iteratedDeriv_mul_const_field, hi,
    Nat.choose, Nat.descFactorial]

omit hw h0 h in
theorem ground_quadratic_nonpositive (hg : ∀ i, M.base < M.level i) :
    -(∑ i, normSq (M.coupling i) / (M.level i - M.base)) ≤ 0 := by
  exact neg_nonpos.mpr (Finset.sum_nonneg fun i _ =>
    div_nonneg (normSq_nonneg _) (sub_nonneg.mpr (hg i).le))

theorem ground_second_order (hg : ∀ i, M.base < M.level i) :
    (iteratedDeriv 2 e 0 / 2).re ≤ 0 := by
  rw [M.second_order hw h0 h]
  exact_mod_cast (show (-(∑ i, normSq (M.coupling i) / (M.level i - M.base)) : ℝ) ≤ 0
    from M.ground_quadratic_nonpositive hg)

end ModelAssumptions

/-- In the angular momentum projection spectrum the highest weight has
complementary gaps exactly −1, …, −n in units of ħ. -/
theorem projection_complement {V : Type*} [AddCommGroup V] [Module ℂ V]
    {X Y Z : Module.End ℂ V} (hc : AngularMomentum.Cartesian X Y Z)
    (b : AngularMomentum.LadderBasis X Y Z n) (z : ℂ) :
    (Z.HasEigenvalue z ∧ z ≠ (n : ℂ) / 2) ↔
      ∃ i : Fin n, z - (n : ℂ) / 2 = -(i.val + 1 : ℂ) := by
  rw [AngularMomentum.projection_spectrum hc b]
  constructor
  · rintro ⟨⟨j, rfl⟩, hj⟩
    cases j using Fin.cases with
    | zero => simp at hj
    | succ i => exact ⟨i, by simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring⟩
  · rintro ⟨i, hi⟩
    refine ⟨⟨i.succ, ?_⟩, ?_⟩
    · simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
      linear_combination -hi
    · intro he
      rw [he, sub_self] at hi
      have hp : (i.val : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i.val
      exact hp (by linear_combination hi)


end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions 1) :=
  model_nonempty 1

end ChemPaperLib.QuantumChemistry.PerturbationSeries
