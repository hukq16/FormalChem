import ChemPaperLib.Dynamics.Flow
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Finite-dimensional constant-coefficient linear systems

The coefficient matrix acts on column vectors. Time ranges over the reals.
On each complex generalized eigenspace, the exponential series reduces to a
polynomial times a scalar exponential. Negative real part gives decay; on the
imaginary axis a Jordan chain of length two already gives an unbounded orbit.
-/

namespace ChemPaperLib.Dynamics.LinearSystems

noncomputable section

open NormedSpace Filter Set
open scoped Matrix Topology Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Data of the autonomous initial-value problem. -/
structure ModelAssumptions (n : Type*) where
  generator : Matrix n n ℝ
  initial : n → ℝ

/-- The fundamental matrix starts at the identity. -/
theorem fundamental_zero (A : Matrix n n ℝ) : exp ((0 : ℝ) • A) = 1 := by simp

/-- Adding time increments composes the corresponding fundamental matrices. -/
theorem fundamental_add (A : Matrix n n ℝ) (s t : ℝ) :
    exp ((s + t) • A) = exp (s • A) * exp (t • A) := by
  rw [add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left s).smul_right t)

/-- The real matrix exponential is a unit. -/
theorem exponential_isUnit (A : Matrix n n ℝ) : IsUnit (exp A) := Matrix.isUnit_exp A

/-- Negating the generator gives the inverse exponential. -/
theorem exponential_inverse (A : Matrix n n ℝ) : (exp A)⁻¹ = exp (-A) :=
  (Matrix.exp_neg A).symm

/-- Each column trajectory solves the constant-coefficient differential equation. -/
theorem trajectory_hasDerivAt (A : Matrix n n ℝ) (x : n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (s • A) *ᵥ x) (A *ᵥ (exp (t • A) *ᵥ x)) t := by
  let L : Matrix n n ℝ →L[ℝ] (n → ℝ) :=
    ((Matrix.mulVecBilin ℝ ℝ).flip x).toContinuousLinearMap
  rw [Matrix.mulVec_mulVec]
  exact L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' A t)

/-- The exponential trajectory is a global forward solution in the flow library. -/
theorem trajectory_globalForward (A : Matrix n n ℝ) (x : n → ℝ) :
    IsGlobalForwardSolution A.mulVec x (fun t : ℝ => exp (t • A) *ᵥ x) := by
  exact ⟨⟨by simp, fun t _ => (trajectory_hasDerivAt A x t).hasDerivWithinAt⟩,
    fun t _ => trajectory_hasDerivAt A x t⟩

/-- Every differentiable solution on the time line has the exponential formula. -/
theorem solution_eq_exponential (A : Matrix n n ℝ) (x : ℝ → n → ℝ)
    (hx : ∀ t, HasDerivAt x (A *ᵥ x t) t) :
    x = fun t : ℝ => exp (t • A) *ᵥ x 0 := by
  let L := A.mulVecLin.toContinuousLinearMap
  exact ODE_solution_unique_univ (t₀ := 0) (v := fun _ => A.mulVec) (s := fun _ => univ)
    (fun _ => L.lipschitzWith.lipschitzOnWith)
    (fun t => ⟨hx t, trivial⟩) (fun t => ⟨trajectory_hasDerivAt A (x 0) t, trivial⟩)
    (by simp)

/-- The model data determine a unique solution on the entire real time line. -/
theorem modelAssumptions_bridge (m : ModelAssumptions n) :
    ∃! x : ℝ → n → ℝ, x 0 = m.initial ∧ ∀ t, HasDerivAt x (m.generator *ᵥ x t) t := by
  refine ⟨fun t : ℝ => exp (t • m.generator) *ᵥ m.initial,
    ⟨by simp, trajectory_hasDerivAt _ _⟩, ?_⟩
  intro y hy
  simpa only [hy.1] using solution_eq_exponential _ y hy.2

/-- Complexification of a real generator in its original coordinate basis. -/
abbrev complexify (A : Matrix n n ℝ) : Matrix n n ℂ := A.map Complex.ofReal

/-- Extension of scalars commutes with the real-time fundamental matrix. -/
theorem complexify_exponential (A : Matrix n n ℝ) (t : ℝ) :
    complexify (exp (t • A)) = exp ((t : ℂ) • complexify A) := by
  let F : Matrix n n ℝ →+* Matrix n n ℂ := Complex.ofRealHom.mapMatrix
  have hc : Continuous F := continuous_pi fun i => continuous_pi fun j =>
    Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i))
  exact (map_exp F hc (t • A)).trans (congrArg exp (by ext; simp [F, complexify]))

private abbrev shift (B : Matrix n n ℂ) (z : ℂ) := B - z • 1

private theorem shift_power (B : Matrix n n ℂ) (z : ℂ) (k : ℕ) (v : n → ℂ) :
    (shift B z ^ k) *ᵥ v = ((B.toLin' - z • 1) ^ k) v := by
  change (Matrix.toLin' (shift B z ^ k)) v = _
  simp [shift, Matrix.toLin'_pow]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- On a generalized eigenvector the exponential is a finite polynomial times one mode. -/
theorem generalizedEigenvector_trajectory (B : Matrix n n ℂ) (z : ℂ) (v : n → ℂ) (k : ℕ)
    (hv : ((B.toLin' - z • 1) ^ k) v = 0) (t : ℝ) :
    exp ((t : ℂ) • B) *ᵥ v =
      Complex.exp (t * z) • ∑ j ∈ Finset.range k,
        (((j.factorial : ℂ)⁻¹ * (t : ℂ) ^ j) • (((B - z • 1) ^ j) *ᵥ v)) := by
  let N := shift B z
  have hsplit : (t : ℂ) • B = (t * z : ℂ) • 1 + (t : ℂ) • N := by
    simp [N, shift, smul_sub, smul_smul]
  have hcomm : Commute ((t * z : ℂ) • (1 : Matrix n n ℂ)) ((t : ℂ) • N) :=
    (Commute.one_left _).smul_left _
  erw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, ← Algebra.algebraMap_eq_smul_one,
    ← algebraMap_exp_comm (𝔸 := Matrix n n ℂ) (t * z : ℂ), Algebra.algebraMap_eq_smul_one,
    ← Complex.exp_eq_exp_ℂ, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  congr 1
  let L : Matrix n n ℂ →L[ℂ] (n → ℂ) :=
    ((Matrix.mulVecBilin ℂ ℂ).flip v).toContinuousLinearMap
  have hL (M : Matrix n n ℂ) : L M = M *ᵥ v := rfl
  have hs := (exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • N)).mapL L
  have hs' : HasSum (fun j : ℕ => ((j.factorial : ℂ)⁻¹ * (t : ℂ) ^ j) • ((N ^ j) *ᵥ v))
      (exp ((t : ℂ) • N) *ᵥ v) := by
    simpa only [map_smul, smul_pow, smul_smul, hL, Matrix.smul_mulVec] using hs
  refine hs'.unique (hasSum_sum_of_ne_finset_zero fun j hj => ?_)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt (Finset.mem_range.not.mp hj))
  rw [add_comm k d, pow_add N, ← Matrix.mulVec_mulVec, show N ^ k *ᵥ v = 0 from
    (shift_power B z k v).trans hv, Matrix.mulVec_zero, smul_zero]

/-- A genuine eigenvector evolves by its scalar complex exponential. -/
theorem eigenvector_trajectory (B : Matrix n n ℂ) (z : ℂ) (v : n → ℂ)
    (hv : B.toLin' v = z • v) (t : ℝ) :
    exp ((t : ℂ) • B) *ᵥ v = Complex.exp (t * z) • v := by
  have h : ((B.toLin' - z • 1) ^ (1 : ℕ)) v = 0 := by simp [hv]
  simpa using generalizedEigenvector_trajectory B z v 1 h t

private abbrev orbit (B : Matrix n n ℂ) (v : n → ℂ) (t : ℝ) := exp ((t : ℂ) • B) *ᵥ v

private def decaying (B : Matrix n n ℂ) : Submodule ℂ (n → ℂ) where
  carrier := {v | Tendsto (orbit B v) atTop (𝓝 0)}
  zero_mem' := by
    change Tendsto (fun t => orbit B 0 t) _ _
    simp [orbit]
  add_mem' := fun {v w} hv hw => by
    change Tendsto (fun t => orbit B (v + w) t) _ _
    simpa [orbit, Matrix.mulVec_add] using
      (show Tendsto (orbit B v) atTop (𝓝 0) from hv).add hw
  smul_mem' := fun c v hv => by
    change Tendsto (fun t => orbit B (c • v) t) _ _
    simpa [orbit, Matrix.mulVec_smul] using
      (show Tendsto (orbit B v) atTop (𝓝 0) from hv).const_smul c

private def bounded (B : Matrix n n ℂ) : Submodule ℂ (n → ℂ) where
  carrier := {v | ∃ C : ℝ, ∀ t ≥ 0, ‖orbit B v t‖ ≤ C}
  zero_mem' := ⟨0, by simp [orbit]⟩
  add_mem' := by
    rintro v w ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨C + D, fun t ht => ?_⟩
    rw [orbit, Matrix.mulVec_add]
    exact (norm_add_le ..).trans (add_le_add (hC t ht) (hD t ht))
  smul_mem' := by
    rintro c v ⟨C, hC⟩
    refine ⟨‖c‖ * C, fun t ht => ?_⟩
    simpa [orbit, Matrix.mulVec_smul, norm_smul] using
      mul_le_mul_of_nonneg_left (hC t ht) (norm_nonneg c)

private theorem decaying_le_bounded (B : Matrix n n ℂ) : decaying B ≤ bounded B := by
  intro v hv
  have h : Tendsto (orbit B v) atTop (𝓝 0) := hv
  obtain ⟨T, hT⟩ := eventually_atTop.mp (h.norm.eventually_lt_const (by simp : ‖(0 : n → ℂ)‖ < 1))
  have hc : Continuous (fun t => ‖orbit B v t‖) := by
    unfold orbit
    fun_prop
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image (K := Icc (0 : ℝ) T) hc.continuousOn
  exact ⟨max C 1, fun t ht => by
    by_cases hTt : T ≤ t
    · exact (hT t hTt).le.trans (le_max_right ..)
    · exact (hC (mem_image_of_mem _ ⟨ht, le_of_not_ge hTt⟩)).trans (le_max_left ..)⟩

private theorem negative_generalized_decays (B : Matrix n n ℂ) (z : ℂ) (hz : z.re < 0) :
    Module.End.maxGenEigenspace B.toLin' z ≤ decaying B := by
  intro v hv
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace ..).mp hv
  change Tendsto (fun t : ℝ => exp ((t : ℂ) • B) *ᵥ v) atTop (𝓝 0)
  simp_rw [generalizedEigenvector_trajectory B z v k hk, Finset.smul_sum, smul_smul]
  have hterm (j : ℕ) : Tendsto (fun t : ℝ =>
      Complex.exp (t * z) * ((j.factorial : ℂ)⁻¹ * (t : ℂ) ^ j)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (j : ℝ) (-z.re) (neg_pos.mpr hz)
    have h0 : Tendsto (fun t : ℝ => t ^ (j : ℝ) * Real.exp (z.re * t) * ‖(j.factorial : ℂ)⁻¹‖)
        atTop (𝓝 0) := by
      simpa only [neg_neg, zero_mul] using h.mul_const ‖(j.factorial : ℂ)⁻¹‖
    apply h0.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp [Complex.norm_exp, Real.rpow_natCast, norm_pow,
      Real.norm_eq_abs, abs_of_nonneg ht, mul_comm, mul_left_comm, mul_assoc]
  simpa using tendsto_finsetSum (Finset.range k) fun j _ =>
    (hterm j).smul (tendsto_const_nhds (x := ((B - z • 1) ^ j) *ᵥ v))

private theorem eq_top_of_generalizedEigenspaces_le (B : Matrix n n ℂ) (S : Submodule ℂ (n → ℂ))
    (h : ∀ z, Module.End.HasEigenvalue B.toLin' z → Module.End.maxGenEigenspace B.toLin' z ≤ S) :
    S = ⊤ := by
  apply top_unique
  rw [← Module.End.iSup_maxGenEigenspace_eq_top B.toLin']
  refine iSup_le fun z => ?_
  by_cases he : Module.End.HasEigenvalue B.toLin' z
  · exact h z he
  · have hb : Module.End.maxGenEigenspace B.toLin' z = ⊥ := by
      by_contra hn
      exact he (Module.End.HasUnifEigenvalue.lt (k := ⊤) zero_lt_one hn)
    simp [hb]

private theorem eigen_norm (B : Matrix n n ℂ) (z : ℂ) (v : n → ℂ)
    (hv : B.toLin' v = z • v) (t : ℝ) :
    ‖orbit B v t‖ = Real.exp (t * z.re) * ‖v‖ := by
  rw [orbit, eigenvector_trajectory _ _ _ hv, norm_smul, Complex.norm_exp, Complex.re_ofReal_mul]

private theorem decaying_top_iff (B : Matrix n n ℂ) :
    decaying B = ⊤ ↔ ∀ z, Module.End.HasEigenvalue B.toLin' z → z.re < 0 := by
  refine ⟨fun h z he => ?_, fun h => eq_top_of_generalizedEigenspaces_le _ _ fun z he =>
    negative_generalized_decays _ _ (h z he)⟩
  obtain ⟨v, hv⟩ := he.exists_hasEigenvector
  have hd : v ∈ decaying B := h ▸ Submodule.mem_top
  have hlim : Tendsto (orbit B v) atTop (𝓝 0) := hd
  by_contra! hn
  have small := hlim.norm.eventually_lt_const (by simpa using norm_pos_iff.mpr hv.2 :
    ‖(0 : n → ℂ)‖ < ‖v‖)
  obtain ⟨t, ht, hsmall⟩ := ((eventually_ge_atTop (0 : ℝ)).and small).exists
  rw [eigen_norm _ _ _ hv.apply_eq_smul] at hsmall
  exact (le_mul_of_one_le_left (norm_nonneg v) (Real.one_le_exp (mul_nonneg ht hn))).not_gt hsmall

/-- At a semisimple eigenvalue every generalized eigenvector is an eigenvector or zero. -/
def SemisimpleAt (B : Matrix n n ℂ) (z : ℂ) : Prop :=
  Module.End.maxGenEigenspace B.toLin' z ≤ Module.End.eigenspace B.toLin' z

private theorem semisimple_of_bounded (B : Matrix n n ℂ) (hb : bounded B = ⊤)
    (z : ℂ) (hz : z.re = 0) : SemisimpleAt B z := by
  let N : Module.End ℂ (n → ℂ) := B.toLin' - z • 1
  have two (v : n → ℂ) (h2 : N (N v) = 0) : N v = 0 := by
    by_contra hne
    have hv : v ∈ bounded B := hb ▸ Submodule.mem_top
    obtain ⟨C, hC⟩ := hv
    have hlim : Tendsto (fun t : ℝ => t * ‖N v‖) atTop atTop :=
      tendsto_id.atTop_mul_const (norm_pos_iff.mpr hne)
    obtain ⟨t, ht, ht'⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      (hlim.eventually_gt_atTop (C + ‖v‖))).exists
    have hpoly := generalizedEigenvector_trajectory B z v 2 (by simpa [pow_two, N] using h2) t
    have hw : (shift B z) *ᵥ v = N v := by simpa only [pow_one] using shift_power B z 1 v
    have hn := hC t ht
    change ‖exp ((t : ℂ) • B) *ᵥ v‖ ≤ C at hn
    rw [hpoly, norm_smul, Complex.norm_exp, Complex.re_ofReal_mul, hz] at hn
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.factorial_one,
      Nat.cast_one, inv_one, pow_zero, pow_one, one_mul, one_smul, Matrix.one_mulVec,
      zero_add, mul_zero, Real.exp_zero] at hn
    change ‖v + (t : ℂ) • ((shift B z) *ᵥ v)‖ ≤ C at hn
    rw [hw] at hn
    have htri := norm_sub_le (v + (t : ℂ) • N v) v
    rw [add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht] at htri
    exact (not_lt_of_ge (htri.trans (add_le_add_left hn _))) ht'
  intro v hv
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace ..).mp hv
  change (N ^ k) v = 0 at hk
  have reduce (k : ℕ) (v : n → ℂ) (hk : (N ^ k) v = 0) : N v = 0 := by
    induction k generalizing v with
    | zero => simpa using congrArg N hk
    | succ k ih =>
      exact two v (ih (N v) (by simpa [pow_succ, mul_apply_eq_comp] using hk))
  apply Module.End.mem_eigenspace_iff.mpr
  exact sub_eq_zero.mp (reduce k v hk)

private theorem bounded_top_iff (B : Matrix n n ℂ) :
    bounded B = ⊤ ↔ ∀ z, Module.End.HasEigenvalue B.toLin' z →
      z.re ≤ 0 ∧ (z.re = 0 → SemisimpleAt B z) := by
  constructor
  · intro h z he
    refine ⟨?_, semisimple_of_bounded B h z⟩
    by_contra! hz
    obtain ⟨v, hv⟩ := he.exists_hasEigenvector
    have hb : v ∈ bounded B := h ▸ Submodule.mem_top
    obtain ⟨C, hC⟩ := hb
    have hlim : Tendsto (fun t : ℝ => Real.exp (t * z.re) * ‖v‖) atTop atTop :=
      (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const hz)).atTop_mul_const
        (norm_pos_iff.mpr hv.2)
    obtain ⟨t, ht, hlarge⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      (hlim.eventually_gt_atTop C)).exists
    exact ((eigen_norm B z v hv.apply_eq_smul t).symm ▸ hC t ht).not_gt hlarge
  · intro h
    refine eq_top_of_generalizedEigenspaces_le B _ fun z he => ?_
    obtain ⟨hz, hs⟩ := h z he
    rcases hz.lt_or_eq with hneg | hzero
    · exact (negative_generalized_decays B z hneg).trans (decaying_le_bounded B)
    · intro v hv
      have heq := Module.End.mem_eigenspace_iff.mp (hs hzero hv)
      exact ⟨‖v‖, fun t _ => by simp [eigen_norm B z v heq, hzero]⟩

/-- A solution on any finite forward interval agrees there with the exponential. -/
theorem segment_eq_exponential (A : Matrix n n ℝ) (v : n → ℝ) (T : ℝ) (x : ℝ → n → ℝ)
    (hx : IsForwardSolutionSegment A.mulVec v x T) :
    EqOn x (fun t : ℝ => exp (t • A) *ᵥ v) (Icc 0 T) := by
  let L := A.mulVecLin.toContinuousLinearMap
  apply ODE_solution_unique (v := fun _ => A.mulVec) (fun _ => L.lipschitzWith)
  · exact fun t ht => (hx.2 t ht).continuousWithinAt
  · exact fun t ht => (hx.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)
  · exact fun t _ => (trajectory_hasDerivAt A v t).continuousAt.continuousWithinAt
  · exact fun t _ => (trajectory_hasDerivAt A v t).hasDerivWithinAt
  · simpa using hx.1

/-- Lyapunov stability of the origin, in the real state norm and for forward time. -/
def LyapunovStable (A : Matrix n n ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ v : n → ℝ, ‖v‖ < δ →
    ∀ t ≥ (0 : ℝ), ‖exp (t • A) *ᵥ v‖ < ε

private theorem norm_le_column_sum {𝕂 : Type*} [RCLike 𝕂] (M : Matrix n n 𝕂) :
    ‖M‖ ≤ ∑ j, ‖M.col j‖ := by
  have h : (Finset.univ.sup fun i => ∑ j, ‖M i j‖₊) ≤ ∑ j, ‖M.col j‖₊ :=
    Finset.sup_le fun i _ => Finset.sum_le_sum fun j _ => nnNorm_le_pi_nnNorm (M.col j) i
  simpa only [Matrix.linfty_opNorm_def, NNReal.coe_sum, coe_nnNorm] using (NNReal.coe_le_coe.mpr h)

private theorem uniform_of_columns {𝕂 : Type*} [RCLike 𝕂] (F : ℝ → Matrix n n 𝕂)
    (h : ∀ j, ∃ C : ℝ, ∀ t ≥ 0, ‖(F t).col j‖ ≤ C) :
    ∃ C : ℝ, ∀ t ≥ 0, ‖F t‖ ≤ C := by
  choose C hC using h
  exact ⟨∑ j, C j, fun t ht => (norm_le_column_sum _).trans
    (Finset.sum_le_sum fun j _ => hC j t ht)⟩

/-- Uniform boundedness of the fundamental matrix is equivalent to Lyapunov stability. -/
theorem lyapunovStable_iff_bounded (A : Matrix n n ℝ) :
    LyapunovStable A ↔ ∃ C : ℝ, ∀ t ≥ (0 : ℝ), ‖exp (t • A)‖ ≤ C := by
  constructor
  · intro h
    obtain ⟨δ, hδ, hsmall⟩ := h 1 zero_lt_one
    apply uniform_of_columns
    intro j
    let r := δ / 2
    have hr : 0 < r := half_pos hδ
    refine ⟨1 / r, fun t ht => (le_div_iff₀ hr).mpr ?_⟩
    have hdata : ‖r • (Pi.single j 1 : n → ℝ)‖ < δ := by
      simpa only [norm_smul, Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_of_pos hr]
        using half_lt_self hδ
    have hs := hsmall _ hdata t ht
    rw [Matrix.mulVec_smul, Matrix.mulVec_single_one, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr, mul_comm] at hs
    exact hs.le
  · rintro ⟨C, hC⟩ ε hε
    have hpos : 0 < |C| + 1 := by positivity
    refine ⟨ε / (|C| + 1), div_pos hε hpos, fun v hv t ht => ?_⟩
    apply (Matrix.linfty_opNorm_mulVec _ _).trans_lt
    calc
      ‖exp (t • A)‖ * ‖v‖ ≤ (|C| + 1) * ‖v‖ := by
        gcongr
        linarith [hC t ht, le_abs_self C]
      _ < ε := by simpa [mul_comm] using (lt_div_iff₀ hpos).mp hv

private theorem complex_norm_eq (A : Matrix n n ℝ) :
    ‖complexify A‖ = ‖A‖ := by
  simp only [Matrix.linfty_opNorm_def, complexify, Matrix.map_apply, Complex.nnNorm_real]

private theorem stable_iff_bounded_top (A : Matrix n n ℝ) :
    LyapunovStable A ↔ bounded (complexify A) = ⊤ := by
  rw [lyapunovStable_iff_bounded]
  constructor
  · rintro ⟨C, hC⟩
    apply top_unique
    intro v _
    refine ⟨C * ‖v‖, fun t ht => (Matrix.linfty_opNorm_mulVec _ _).trans ?_⟩
    rw [← complexify_exponential, complex_norm_eq]
    exact mul_le_mul_of_nonneg_right (hC t ht) (norm_nonneg v)
  · intro h
    have hcols (j : n) : ∃ C : ℝ, ∀ t ≥ (0 : ℝ),
        ‖(exp ((t : ℂ) • complexify A)).col j‖ ≤ C := by
      have hm : Pi.single j 1 ∈ bounded (complexify A) := h ▸ Submodule.mem_top
      obtain ⟨C, hC⟩ := hm
      exact ⟨C, fun t ht => by simpa only [orbit, Matrix.mulVec_single_one] using hC t ht⟩
    obtain ⟨C, hC⟩ := uniform_of_columns _ hcols
    exact ⟨C, fun t ht => by simpa only [← complexify_exponential, complex_norm_eq] using hC t ht⟩

/-- Stability allows neutral eigenvalues precisely when their generalized spaces are semisimple. -/
theorem lyapunovStable_iff_spectrum (A : Matrix n n ℝ) :
    LyapunovStable A ↔ ∀ z, Module.End.HasEigenvalue (complexify A).toLin' z →
      z.re ≤ 0 ∧ (z.re = 0 → SemisimpleAt (complexify A) z) :=
  (stable_iff_bounded_top A).trans (bounded_top_iff _)

/-- Instability comes from a growing mode or a nontrivial Jordan chain on the imaginary axis. -/
theorem unstable_iff_spectrum (A : Matrix n n ℝ) :
    ¬ LyapunovStable A ↔ ∃ z, Module.End.HasEigenvalue (complexify A).toLin' z ∧
      (0 < z.re ∨ (z.re = 0 ∧ ¬ SemisimpleAt (complexify A) z)) := by
  rw [lyapunovStable_iff_spectrum]
  constructor
  · intro h
    push Not at h
    obtain ⟨z, he, hz⟩ := h
    exact ⟨z, he, or_iff_not_imp_left.mpr (fun hn => by simpa using hz (le_of_not_gt hn))⟩
  · rintro ⟨z, he, hz⟩ h
    obtain ⟨hne, hs⟩ := h z he
    exact hz.elim hne.not_gt fun ⟨hz, hn⟩ => hn (hs hz)

private theorem matrix_decay_iff {𝕂 : Type*} [RCLike 𝕂] (F : ℝ → Matrix n n 𝕂) :
    Tendsto F atTop (𝓝 0) ↔ ∀ v : n → 𝕂, Tendsto (fun t => F t *ᵥ v) atTop (𝓝 0) := by
  constructor
  · intro h v
    have hc : Continuous (fun M : Matrix n n 𝕂 => M *ᵥ v) := by fun_prop
    simpa only [Function.comp_def, Matrix.zero_mulVec] using (hc.tendsto 0).comp h
  · intro h
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.zero_apply, Pi.zero_apply] using
      (tendsto_pi_nhds.mp (h (Pi.single j 1)) i)

set_option backward.isDefEq.respectTransparency false in
private theorem real_decay_iff (A : Matrix n n ℝ) :
    Tendsto (fun t : ℝ => exp (t • A)) atTop (𝓝 0) ↔ decaying (complexify A) = ⊤ := by
  have heq (t : ℝ) : ‖exp ((t : ℂ) • complexify A)‖ = ‖exp (t • A)‖ := by
    rw [← complexify_exponential, complex_norm_eq]
  rw [← top_le_iff, IsConcreteLE.le_iff]
  simp only [Submodule.mem_top, true_implies]
  change _ ↔ ∀ v, Tendsto (fun t : ℝ => exp ((t : ℂ) • complexify A) *ᵥ v) atTop (𝓝 0)
  rw [← matrix_decay_iff, tendsto_zero_iff_norm_tendsto_zero, tendsto_zero_iff_norm_tendsto_zero
    (f := fun t : ℝ => exp ((t : ℂ) • complexify A))]
  simp only [heq]

private theorem matrix_decay_of_local (A : Matrix n n ℝ) (δ : ℝ) (hδ : 0 < δ)
    (h : ∀ v : n → ℝ, ‖v‖ < δ → Tendsto (fun t : ℝ => exp (t • A) *ᵥ v) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ => exp (t • A)) atTop (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  let r := δ / 2
  have hr : 0 < r := half_pos hδ
  have hsmall : ‖r • (Pi.single j 1 : n → ℝ)‖ < δ := by
    simpa only [norm_smul, Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_of_pos hr]
      using half_lt_self hδ
  have hc := (h _ hsmall).const_smul r⁻¹
  simpa only [Matrix.mulVec_smul, Matrix.mulVec_single_one, smul_smul, inv_mul_cancel₀ hr.ne',
    one_smul, smul_zero, Matrix.col_apply, Matrix.zero_apply, Pi.zero_apply] using
    tendsto_pi_nhds.mp hc i

/-- The origin attracts nearby real solutions and is stable exactly for a strictly left spectrum. -/
theorem asymptoticallyStable_iff_spectrum (A : Matrix n n ℝ) :
    LocallyAsymptoticallyStableWithin univ A.mulVec 0 ↔
      ∀ z, Module.End.HasEigenvalue (complexify A).toLin' z → z.re < 0 := by
  rw [← decaying_top_iff, ← real_decay_iff]
  constructor
  · rintro ⟨_, _, _, δ, hδ, hattr⟩
    apply matrix_decay_of_local A δ hδ
    intro v hv
    exact (hattr v trivial (by simpa using hv)).2 _ (trajectory_globalForward A v)
  · intro h
    have hd := (real_decay_iff A).mp h
    have hb : bounded (complexify A) = ⊤ := top_unique (hd ▸ decaying_le_bounded _)
    have hs := (stable_iff_bounded_top A).mpr hb
    refine ⟨trivial, Matrix.mulVec_zero _, ?_, 1, zero_lt_one, ?_⟩
    · intro ε hε
      obtain ⟨δ, hδ, hx⟩ := hs ε hε
      refine ⟨δ, hδ, fun v _ hv T _ x hseg t ht => ⟨trivial, ?_⟩⟩
      rw [segment_eq_exponential A v T x hseg ht, dist_zero_right]
      exact hx v (by simpa using hv) t ht.1
    · intro v _ _
      refine ⟨⟨⟨_, trajectory_globalForward A v⟩, fun T _ x hx =>
        ⟨_, trajectory_globalForward A v, (segment_eq_exponential A v T x hx).symm⟩⟩, ?_⟩
      intro x hx
      apply ((matrix_decay_iff _).mp h v).congr'
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      apply Eq.symm
      apply segment_eq_exponential A v t x _ ⟨ht, le_rfl⟩
      exact ⟨hx.1.1, fun s hs => (hx.1.2 s hs.1).mono Icc_subset_Ici_self⟩

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions Unit) :=
  ⟨⟨1, fun _ => 1⟩⟩

end ChemPaperLib.Dynamics.LinearSystems
