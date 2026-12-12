import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import ChemPaperLib.Dynamics.LinearSystems

/-!
# The homogeneous Brusselator

The feed parameters are `A` and `B`. For fixed positive `A`, the conjugate
eigenvalues of the linearization at the unique steady state cross the
imaginary axis at `B = 1 + A ^ 2`. The stability statements concern the
linearized flow in concentration perturbations.

## ModelAssumptions

Both feed parameters are positive real constants. The dynamics are spatially
homogeneous and follow the two polynomial rate equations in `field`.

Reference: I. Prigogine and R. Lefever, *Symmetry breaking instabilities in
dissipative systems II*, Journal of Chemical Physics 48 (1968), 1695–1700.
-/

namespace ChemPaperLib.Dynamics.Brusselator

noncomputable section

open LinearSystems NormedSpace Filter Polynomial
open scoped Matrix Topology Matrix.Norms.Operator

/-- Fixed positive feed parameters of the homogeneous model. -/
structure ModelAssumptions where
  A : ℝ
  B : ℝ
  A_pos : 0 < A
  B_pos : 0 < B

abbrev State := Fin 2 → ℝ

/-- Concentration rates in the two-species model. -/
def field (A B : ℝ) (u : State) : State :=
  ![A - (B + 1) * u 0 + u 0 ^ 2 * u 1, B * u 0 - u 0 ^ 2 * u 1]

def steadyState (A B : ℝ) : State := ![A, B / A]

/-- Adding the rates determines the first coordinate even outside the positive quadrant. -/
theorem steadyState_iff {A : ℝ} (hA : 0 < A) (B : ℝ) (u : State) :
    field A B u = 0 ↔ u = steadyState A B := by
  constructor
  · intro h
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    change A - (B + 1) * u 0 + u 0 ^ 2 * u 1 = 0 at h₀
    change B * u 0 - u 0 ^ 2 * u 1 = 0 at h₁
    have hx : u 0 = A := by linarith only [h₀, h₁]
    rw [hx] at h₁
    have hy : A * (B - A * u 1) = 0 := by linarith only [h₁]
    ext i
    fin_cases i
    · exact hx
    · change u 1 = B / A
      exact (eq_div_iff hA.ne').mpr (by linarith only [(mul_eq_zero.mp hy).resolve_left hA.ne'])
  · rintro rfl
    ext i
    fin_cases i <;> simp [field, steadyState] <;> field_simp <;> ring

theorem steadyState_pos {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (i : Fin 2) :
    0 < steadyState A B i := by
  fin_cases i
  · exact hA
  · exact div_pos hB hA

/-- The Jacobian in concentration coordinates at the steady state. -/
def jacobian (A B : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![B - 1, A ^ 2; -B, -A ^ 2]

theorem field_hasFDerivAt {A : ℝ} (hA : 0 < A) (B : ℝ) :
    HasFDerivAt (field A B) (jacobian A B).mulVecLin.toContinuousLinearMap
      (steadyState A B) := by
  let p := steadyState A B
  have hx := hasFDerivAt_apply (𝕜 := ℝ) 0 p
  have hy := hasFDerivAt_apply (𝕜 := ℝ) 1 p
  have hr := ((hx.mul hx).mul hy)
  apply hasFDerivAt_pi''
  intro i
  fin_cases i
  · convert (((hasFDerivAt_const A p).sub (hx.const_mul (B + 1))).add hr) using 1
    · ext u
      simp [field, sq]
    · ext v
      simp [jacobian, p, steadyState, dotProduct, Fin.sum_univ_two]
      field_simp
      ring
  · convert ((hx.const_mul B).sub hr) using 1
    · ext u
      simp [field, sq]
    · ext v
      simp [jacobian, p, steadyState, dotProduct, Fin.sum_univ_two]
      field_simp
      ring

theorem jacobian_trace (A B : ℝ) : (jacobian A B).trace = B - (1 + A ^ 2) := by
  simp [jacobian, Matrix.trace, Fin.sum_univ_two]
  ring

theorem jacobian_det (A B : ℝ) : (jacobian A B).det = A ^ 2 := by
  simp [jacobian, Matrix.det_fin_two]
  ring

theorem jacobian_charpoly (A B : ℝ) :
    (jacobian A B).charpoly = X ^ 2 - C (B - (1 + A ^ 2)) * X + C (A ^ 2) := by
  rw [Matrix.charpoly_fin_two, jacobian_trace, jacobian_det]

/-- Half the trace of the steady-state Jacobian. -/
def halfTrace (A B : ℝ) : ℝ := (B - (1 + A ^ 2)) / 2

/-- One quarter of the discriminant of the characteristic polynomial. -/
def discriminant (A B : ℝ) : ℝ := halfTrace A B ^ 2 - A ^ 2

/-- The conjugate pair occurs strictly between the two node boundaries. -/
theorem discriminant_neg_iff {A : ℝ} (hA : 0 < A) (B : ℝ) :
    discriminant A B < 0 ↔ (A - 1) ^ 2 < B ∧ B < (A + 1) ^ 2 := by
  have h : discriminant A B = (B - (A - 1) ^ 2) * (B - (A + 1) ^ 2) / 4 := by
    unfold discriminant halfTrace
    ring
  rw [h, div_lt_iff₀ (by norm_num : (0 : ℝ) < 4), zero_mul, mul_neg_iff]
  constructor
  · rintro (⟨hl, hr⟩ | ⟨hl, hr⟩) <;> constructor <;> linarith
  · rintro ⟨hl, hr⟩
    exact Or.inl ⟨sub_pos.mpr hl, sub_neg.mpr hr⟩

/-- The signed branches of the quadratic formula, including a repeated root. -/
def rootOffset (A B : ℝ) : ℂ :=
  (Real.sqrt (discriminant A B) : ℂ) + (Real.sqrt (-discriminant A B) : ℂ) * Complex.I

def eigenPlus (A B : ℝ) : ℂ := (halfTrace A B : ℂ) + rootOffset A B
def eigenMinus (A B : ℝ) : ℂ := (halfTrace A B : ℂ) - rootOffset A B

private theorem rootOffset_sq (A B : ℝ) : rootOffset A B ^ 2 = (discriminant A B : ℂ) := by
  rcases le_total 0 (discriminant A B) with h | h
  · simp [rootOffset, Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr h), ← Complex.ofReal_pow,
      Real.sq_sqrt h]
  · simp [rootOffset, Real.sqrt_eq_zero_of_nonpos h, mul_pow, ← Complex.ofReal_pow,
      Real.sq_sqrt (neg_nonneg.mpr h), Complex.I_sq]

/-- The two branches exhaust the spectrum of the complexified derivative. -/
theorem hasEigenvalue_iff (A B : ℝ) (z : ℂ) :
    Module.End.HasEigenvalue (complexify (jacobian A B)).toLin' z ↔
      z = eigenPlus A B ∨ z = eigenMinus A B := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
  change ((jacobian A B).map Complex.ofRealHom).charpoly.eval z = 0 ↔ _
  rw [Matrix.charpoly_map, jacobian_charpoly]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
    map_X, map_C, eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C]
  have hfactor : (z - eigenPlus A B) * (z - eigenMinus A B) =
      z ^ 2 - Complex.ofRealHom (B - (1 + A ^ 2)) * z + Complex.ofRealHom (A ^ 2) := by
    unfold eigenPlus eigenMinus
    calc
      _ = (z - (halfTrace A B : ℂ)) ^ 2 - rootOffset A B ^ 2 := by ring
      _ = _ := by rw [rootOffset_sq]; simp [discriminant, halfTrace]; ring
  rw [← hfactor, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Nonnegative discriminant gives the two real node exponents (equal at zero). -/
theorem node_spectrum {A B : ℝ} (h : 0 ≤ discriminant A B) :
    eigenPlus A B = ((halfTrace A B + Real.sqrt (discriminant A B) : ℝ) : ℂ) ∧
    eigenMinus A B = ((halfTrace A B - Real.sqrt (discriminant A B) : ℝ) : ℂ) := by
  simp [eigenPlus, eigenMinus, rootOffset, Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr h)]

/-- Negative discriminant gives a conjugate pair with strictly positive upper frequency. -/
theorem focus_spectrum {A B : ℝ} (h : discriminant A B < 0) :
    eigenPlus A B = (halfTrace A B : ℂ) + (Real.sqrt (-discriminant A B) : ℂ) * Complex.I ∧
    eigenMinus A B = (halfTrace A B : ℂ) - (Real.sqrt (-discriminant A B) : ℂ) * Complex.I ∧
    0 < Real.sqrt (-discriminant A B) := by
  simp [eigenPlus, eigenMinus, rootOffset, Real.sqrt_eq_zero_of_nonpos h.le, h]

theorem onset_spectrum {A : ℝ} (hA : 0 < A) :
    (jacobian A (1 + A ^ 2)).trace = 0 ∧ 0 < (jacobian A (1 + A ^ 2)).det ∧
    ∀ z : ℂ, Module.End.HasEigenvalue (complexify (jacobian A (1 + A ^ 2))).toLin' z ↔
      z = A * Complex.I ∨ z = -(A * Complex.I) := by
  simp [jacobian_trace, jacobian_det, hasEigenvalue_iff, eigenPlus, eigenMinus, rootOffset,
    discriminant, halfTrace, Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr (sq_nonneg A)),
    Real.sqrt_sq hA.le, sq_pos_of_pos hA]

theorem onset_transversality {A : ℝ} (hA : 0 < A) :
    HasDerivAt (fun B => (jacobian A B).trace) 1 (1 + A ^ 2) ∧
    HasDerivAt (fun B => (eigenPlus A B).re) (1 / 2) (1 + A ^ 2) ∧
    HasDerivAt (fun B => (eigenMinus A B).re) (1 / 2) (1 + A ^ 2) := by
  have ht := (hasDerivAt_id (1 + A ^ 2)).sub_const (1 + A ^ 2)
  have hh : HasDerivAt (halfTrace A) (1 / 2) (1 + A ^ 2) := ht.div_const 2
  have hd : Continuous (discriminant A) := by unfold discriminant halfTrace; fun_prop
  have hn : ∀ᶠ B in 𝓝 (1 + A ^ 2), discriminant A B < 0 :=
    hd.continuousAt.eventually_lt continuousAt_const
      (by simp [discriminant, halfTrace, sq_pos_of_pos hA])
  refine ⟨by simp only [jacobian_trace]; exact ht, hh.congr_of_eventuallyEq ?_,
    hh.congr_of_eventuallyEq ?_⟩
  · filter_upwards [hn] with B h
    simp [(focus_spectrum h).1]
  · filter_upwards [hn] with B h
    simp [(focus_spectrum h).2.1]

private theorem real_parts (A B : ℝ) :
    (eigenPlus A B).re = halfTrace A B + Real.sqrt (discriminant A B) ∧
    (eigenMinus A B).re = halfTrace A B - Real.sqrt (discriminant A B) := by
  simp [eigenPlus, eigenMinus, rootOffset]

private theorem largest_re_neg {A B : ℝ} (hA : 0 < A) (hB : B < 1 + A ^ 2) :
    (eigenPlus A B).re < 0 := by
  have hh : halfTrace A B < 0 := by unfold halfTrace; linarith
  have hlt : Real.sqrt (discriminant A B) < -halfTrace A B :=
    (Real.sqrt_lt' (neg_pos.mpr hh)).mpr (by unfold discriminant; nlinarith [sq_pos_of_pos hA])
  rw [(real_parts A B).1]
  linarith

private theorem re_le_largest {A B : ℝ} {z : ℂ}
    (hz : Module.End.HasEigenvalue (complexify (jacobian A B)).toLin' z) :
    z.re ≤ (eigenPlus A B).re := by
  rcases (hasEigenvalue_iff A B z).mp hz with rfl | rfl
  · exact le_rfl
  · rw [(real_parts A B).1, (real_parts A B).2]
    linarith [Real.sqrt_nonneg (discriminant A B)]

/-- Above onset both modes grow, including in the real-node regime. -/
theorem eigenvalue_re_pos {A B : ℝ} (hA : 0 < A) (hB : 1 + A ^ 2 < B) {z : ℂ}
    (hz : Module.End.HasEigenvalue (complexify (jacobian A B)).toLin' z) : 0 < z.re := by
  have hh : 0 < halfTrace A B := by unfold halfTrace; linarith
  have hlt : Real.sqrt (discriminant A B) < halfTrace A B :=
    (Real.sqrt_lt' hh).mpr (by unfold discriminant; linarith [sq_pos_of_pos hA])
  rcases (hasEigenvalue_iff A B z).mp hz with rfl | rfl
  · rw [(real_parts A B).1]
    linarith [Real.sqrt_nonneg (discriminant A B)]
  · rw [(real_parts A B).2]
    linarith

/-- Exact domain of asymptotic stability for the linearized ODE on real perturbations. -/
theorem linearized_asymptoticallyStable_iff {A : ℝ} (hA : 0 < A) (B : ℝ) :
    LocallyAsymptoticallyStableWithin Set.univ (jacobian A B).mulVec 0 ↔ B < 1 + A ^ 2 := by
  rw [asymptoticallyStable_iff_spectrum]
  refine ⟨fun h => ?_, fun h z hz => (re_le_largest hz).trans_lt (largest_re_neg hA h)⟩
  have he := h _ ((hasEigenvalue_iff A B _).mpr (Or.inl rfl))
  rw [(real_parts A B).1] at he
  unfold halfTrace at he
  linarith [Real.sqrt_nonneg (discriminant A B)]

/-- A positive real part violates Lyapunov stability of the real linearized flow. -/
theorem linearized_unstable {A B : ℝ} (hA : 0 < A) (hB : 1 + A ^ 2 < B) :
    ¬ LyapunovStable (jacobian A B) := by
  have he := (hasEigenvalue_iff A B (eigenPlus A B)).mpr (Or.inl rfl)
  exact (unstable_iff_spectrum _).mpr ⟨_, he, Or.inl (eigenvalue_re_pos hA hB he)⟩

/-- At onset the linearization is a center. Its distinct imaginary modes are semisimple. -/
theorem linearized_stable_at_onset {A : ℝ} (hA : 0 < A) :
    LyapunovStable (jacobian A (1 + A ^ 2)) := by
  let L := (complexify (jacobian A (1 + A ^ 2))).toLin'
  have hpoly : L.charpoly = X ^ 2 - C (-(A : ℂ) ^ 2) := by
    dsimp [L, complexify]
    change ((jacobian A (1 + A ^ 2)).map Complex.ofRealHom).toLin'.charpoly = _
    rw [Matrix.charpoly_toLin', Matrix.charpoly_map, jacobian_charpoly]
    simp
  have hsep : L.charpoly.Separable := by
    rw [hpoly]
    exact separable_X_pow_sub_C _ (by norm_num) (by simp [hA.ne'])
  have hss := Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    hsep.squarefree (LinearMap.aeval_self_charpoly L)
  apply (lyapunovStable_iff_spectrum _).mpr
  intro z he
  refine ⟨?_, fun _ => ?_⟩
  · rcases ((onset_spectrum hA).2.2 z).mp he with rfl | rfl <;> simp
  · exact ((Module.End.isFinitelySemisimple_iff_isSemisimple.mpr hss).maxGenEigenspace_eq_eigenspace z).le

/-- A uniform exponential bound in the operator norm, valid also at a repeated negative root.
Shifting the generator by half the spectral gap leaves it stable and hence bounded. -/
theorem linearized_exponential_decay {A B : ℝ} (hA : 0 < A) (hB : B < 1 + A ^ 2) :
    ∃ K > (0 : ℝ), ∃ c > (0 : ℝ), ∀ t ≥ (0 : ℝ),
      ‖exp (t • jacobian A B)‖ ≤ K * Real.exp (-c * t) := by
  let J := jacobian A B
  let c := -(eigenPlus A B).re / 2
  have hn := largest_re_neg hA hB
  have hc : 0 < c := by dsimp [c]; linarith
  let S := J + c • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hshift : (complexify S).toLin' = (complexify J).toLin' + (c : ℂ) • LinearMap.id := by
    have hm : complexify S = complexify J + (c : ℂ) • 1 := by
      change Complex.ofRealHom.mapMatrix (J + c • 1) = _
      rw [map_add]
      congr 1
      ext i j
      by_cases h : i = j <;> simp [h]
    rw [hm, map_add, map_smul, Matrix.toLin'_one]
  have hstable : LyapunovStable S := by
    apply (lyapunovStable_iff_spectrum S).mpr
    intro z hz
    rw [hshift, Module.End.hasEigenvalue_add_iff] at hz
    have hu := re_le_largest hz
    rw [Complex.sub_re, Complex.ofReal_re] at hu
    dsimp [c] at hu
    have hneg : z.re < 0 := by linarith
    exact ⟨hneg.le, fun heq => (hneg.ne heq).elim⟩
  obtain ⟨C₀, hC⟩ := (lyapunovStable_iff_bounded S).mp hstable
  refine ⟨max C₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right ..), c, hc, fun t ht => ?_⟩
  have hsplit : t • J = (-c * t) • 1 + t • S := by
    dsimp [S]
    rw [smul_add, smul_smul]
    module
  have hcomm : Commute ((-c * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (t • S) :=
    (Commute.one_left _).smul_left _
  change ‖exp (t • J)‖ ≤ _
  erw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, ← Algebra.algebraMap_eq_smul_one,
    ← algebraMap_exp_comm (𝔸 := Matrix (Fin 2) (Fin 2) ℝ) (-c * t), Algebra.algebraMap_eq_smul_one,
    ← Real.exp_eq_exp_ℝ, Matrix.smul_mul, Matrix.one_mul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right ((hC t ht).trans (le_max_left ..)) (Real.exp_pos _).le

/-- A strict quadratic Lyapunov certificate below onset. For a planar generator
the Gram matrix of its adjugate, plus its determinant times the identity,
solves the Lyapunov equation with scalar right-hand side. -/
theorem quadratic_lyapunov {A B : ℝ} (hA : 0 < A) (hB : B < 1 + A ^ 2) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, P.PosDef ∧
      ∃ q > (0 : ℝ), (jacobian A B)ᵀ * P + P * jacobian A B = -(q • 1) := by
  let J := jacobian A B
  let P := A ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) + J.adjugateᵀ * J.adjugate
  have hgram := Matrix.posSemidef_conjTranspose_mul_self J.adjugate
  refine ⟨P, (Matrix.PosDef.one.smul (sq_pos_of_pos hA)).add_posSemidef ?_,
    2 * A ^ 2 * ((1 + A ^ 2) - B), by positivity, ?_⟩
  · simpa using hgram
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, J, jacobian, Matrix.adjugate_fin_two_of, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.one_apply] <;> ring

/-- The positive model has a unique steady state in the entire real plane,
and its linearized flow attracts nearby perturbations exactly below onset. -/
theorem modelAssumptions_bridge (m : ModelAssumptions) :
    (∃! u : State, field m.A m.B u = 0) ∧
    (∀ i, 0 < steadyState m.A m.B i) ∧
    (LocallyAsymptoticallyStableWithin Set.univ (jacobian m.A m.B).mulVec 0 ↔
      m.B < 1 + m.A ^ 2) := by
  exact ⟨⟨_, (steadyState_iff m.A_pos m.B _).mpr rfl,
    fun u => (steadyState_iff m.A_pos m.B u).mp⟩, steadyState_pos m.A_pos m.B_pos,
    linearized_asymptoticallyStable_iff m.A_pos m.B⟩

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨1, 1, zero_lt_one, zero_lt_one⟩⟩

end ChemPaperLib.Dynamics.Brusselator
