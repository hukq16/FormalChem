import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Perron eigenvalues of finite nonnegative matrices

For a positive matrix, maximize the feasible growth rate on the unit simplex.
Applying the matrix once turns any nonzero slack into strict slack in every row.
Positive perturbations and compactness then give an eigenvector for a
nonnegative matrix, including one with zero spectral radius.

For primitive matrices, subtract a positive multiple of the Perron projection
from a positive power. The remainder contracts the weighted maximum norm on
the kernel of the left eigenvector. This yields convergence of all powers.
-/

namespace ChemPaperLib.Foundations.PerronFrobenius

open Matrix Finset Filter Topology
open scoped Matrix ENNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Reachability allows the path of length zero from an index to itself. -/
def Irreducible (A : Matrix ι ι ℝ) : Prop :=
  ∀ i j, ∃ k : ℕ, 0 < (A ^ k) i j

/-- A real matrix acts on complex vectors by extension of scalars. -/
def ComplexEigenvalue (A : Matrix ι ι ℝ) (z : ℂ) : Prop :=
  ∃ x : ι → ℂ, x ≠ 0 ∧ A.map Complex.ofReal *ᵥ x = z • x

private def Simplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

section
omit [DecidableEq ι] [Nonempty ι]

private theorem simplex_le_one {x : ι → ℝ} (hx : x ∈ Simplex ι) (i : ι) : x i ≤ 1 :=
  hx.2 ▸ single_le_sum (fun j _ => hx.1 j) (mem_univ i)

private theorem simplex_compact : IsCompact (Simplex ι) := by
  have hc : IsClosed (Simplex ι) := by
    change IsClosed ({x : ι → ℝ | ∀ i, 0 ≤ x i} ∩ {x | ∑ i, x i = 1})
    apply IsClosed.inter _ (isClosed_eq (by fun_prop) continuous_const)
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  exact (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).of_isClosed_subset hc
    fun x hx => ⟨hx.1, simplex_le_one hx⟩

private theorem positive_coord {x : ι → ℝ} (hx : 0 ≤ x) (hn : x ≠ 0) : ∃ i, 0 < x i := by
  by_contra! h
  exact hn (funext fun i => le_antisymm (h i) (hx i))

private theorem simplex_ne_zero {x : ι → ℝ} (hx : x ∈ Simplex ι) : x ≠ 0 := by
  rintro rfl
  simpa using hx.2

private theorem positive_image {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 < A i j)
    {x : ι → ℝ} (hx : 0 ≤ x) (hn : x ≠ 0) (i : ι) : 0 < (A *ᵥ x) i := by
  obtain ⟨j, hj⟩ := positive_coord hx hn
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hA i k).le (hx k))
    ⟨j, mem_univ _, mul_pos (hA i j) hj⟩

private theorem growth_bound {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {r : ℝ} {x : ι → ℝ} (hx : x ∈ Simplex ι) (h : r • x ≤ A *ᵥ x) :
    r ≤ ∑ i, ∑ j, A i j := by
  calc
    r = ∑ i, r * x i := by rw [← Finset.mul_sum, hx.2, mul_one]
    _ ≤ ∑ i, (A *ᵥ x) i := sum_le_sum fun i _ => h i
    _ ≤ _ := sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_of_le_one_right (hA i j) (simplex_le_one hx j)

end

private theorem positive_perron {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 < A i j) :
    ∃ r : ℝ, ∃ x ∈ Simplex ι, 0 ≤ r ∧ A *ᵥ x = r • x ∧
      ∀ (t : ℝ) (y : ι → ℝ), 0 ≤ t → 0 ≤ y → y ≠ 0 → t • y ≤ A *ᵥ y → t ≤ r := by
  classical
  let B := ∑ i, ∑ j, A i j
  let S : Set (ℝ × (ι → ℝ)) := (Set.Icc 0 B ×ˢ Simplex ι) ∩
    ⋂ i, {p | p.1 * p.2 i ≤ (A *ᵥ p.2) i}
  have closed (i : ι) : IsClosed {p : ℝ × (ι → ℝ) | p.1 * p.2 i ≤ (A *ᵥ p.2) i} := by
    apply isClosed_le
    · fun_prop
    · unfold Matrix.mulVec dotProduct
      fun_prop
  have hS : IsCompact S :=
    (isCompact_Icc.prod simplex_compact).inter_right (isClosed_iInter closed)
  let e : ι → ℝ := Pi.single (Classical.arbitrary ι) (1 : ℝ)
  have he : e ∈ Simplex ι := ⟨fun j => by simp [e, Pi.single_apply]; split <;> norm_num, by simp [e]⟩
  have hb : 0 ≤ B := sum_nonneg fun i _ => sum_nonneg fun j _ => (hA i j).le
  have hne : (0, e) ∈ S := ⟨⟨⟨le_rfl, hb⟩, he⟩, Set.mem_iInter.mpr fun i => by
    simpa using (positive_image hA he.1 (simplex_ne_zero he) i).le⟩
  obtain ⟨⟨r, x⟩, hrx, hmax⟩ := hS.exists_isMaxOn ⟨_, hne⟩ continuous_fst.continuousOn
  have hx := hrx.1.2
  have hr := hrx.1.1.1
  have hsub : r • x ≤ A *ᵥ x := fun i => Set.mem_iInter.mp hrx.2 i
  have bound (t : ℝ) (y : ι → ℝ) (ht : 0 ≤ t) (hy : 0 ≤ y) (hn : y ≠ 0)
      (h : t • y ≤ A *ᵥ y) : t ≤ r := by
    obtain ⟨j, hj⟩ := positive_coord hy hn
    let s := ∑ i, y i
    have hs : 0 < s := sum_pos' (fun i _ => hy i) ⟨j, mem_univ _, hj⟩
    let w := s⁻¹ • y
    have hw : w ∈ Simplex ι := ⟨fun i => mul_nonneg (inv_pos.mpr hs).le (hy i), by
      simp [w, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← show s = ∑ i, y i from rfl, hs.ne']⟩
    have hw' : t • w ≤ A *ᵥ w := by
      rw [show A *ᵥ w = s⁻¹ • (A *ᵥ y) from mulVec_smul .., smul_comm t s⁻¹ y]
      exact fun i => mul_le_mul_of_nonneg_left (h i) (inv_pos.mpr hs).le
    exact hmax (show (t, w) ∈ S from ⟨⟨⟨ht, growth_bound (fun i j => (hA i j).le) hw hw'⟩,
      hw⟩, Set.mem_iInter.mpr fun i => hw' i⟩)
  refine ⟨r, x, hx, hr, ?_, bound⟩
  by_contra hn
  let y := A *ᵥ x
  have hy := positive_image hA hx.1 (simplex_ne_zero hx)
  have hd : 0 ≤ y - r • x := sub_nonneg.mpr hsub
  have hd' : y - r • x ≠ 0 := sub_ne_zero.mpr hn
  have hstrict (i : ι) : r * y i < (A *ᵥ y) i := by
    have H := positive_image hA hd hd' i
    rw [mulVec_sub, mulVec_smul] at H
    exact sub_pos.mp H
  let ratio (i : ι) := (A *ᵥ y) i / y i
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image univ ratio univ_nonempty
  have hi' : r < ratio i := (lt_div_iff₀ (hy i)).mpr (hstrict i)
  exact (not_le.mpr hi') (bound (ratio i) y (hr.trans hi'.le) (fun j => (hy j).le)
    (fun h => (hy i).ne' (congrFun h i)) (fun j => (le_div_iff₀ (hy j)).mp (hi j (mem_univ j))))

omit [DecidableEq ι] [Nonempty ι] in
private theorem complex_bound_vector {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {z : ℂ} (hz : ComplexEigenvalue A z) :
    ∃ y : ι → ℝ, 0 ≤ y ∧ y ≠ 0 ∧ ‖z‖ • y ≤ A *ᵥ y := by
  obtain ⟨x, hn, hx⟩ := hz
  refine ⟨fun i => ‖x i‖, fun _ => norm_nonneg _, fun h => hn (funext fun i =>
    norm_eq_zero.mp (congrFun h i)), fun i => ?_⟩
  calc
    ‖z‖ * ‖x i‖ = ‖(A.map Complex.ofReal *ᵥ x) i‖ := by rw [hx]; simp
    _ ≤ ∑ j, ‖(A i j : ℂ) * x j‖ := norm_sum_le ..
    _ = _ := by simp [mulVec, dotProduct, Real.norm_eq_abs, Complex.norm_real, abs_of_nonneg, hA]

/-- The Perron root dominates the modulus of every complex eigenvalue. -/
theorem exists_perron {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    ∃ (r : ℝ) (v : ι → ℝ), 0 ≤ r ∧ 0 ≤ v ∧ ∑ i, v i = 1 ∧ A *ᵥ v = r • v ∧
      ∀ z, ComplexEigenvalue A z → ‖z‖ ≤ r := by
  classical
  let B (k : ℕ) : Matrix ι ι ℝ := fun i j => A i j + 1 / ((k : ℝ) + 1)
  have hp (k : ℕ) (i j : ι) : 0 < B k i j :=
    add_pos_of_nonneg_of_pos (hA i j) (by positivity)
  choose t x hx ht he hb using fun k => positive_perron (hp k)
  obtain ⟨v, hv, φ, hφ, hlim⟩ := simplex_compact.tendsto_subseq hx
  let r := ∑ i, (A *ᵥ v) i
  have hxlim (i : ι) : Tendsto (fun k => x (φ k) i) atTop (𝓝 (v i)) :=
    (tendsto_pi_nhds.mp hlim) i
  have hB (i j : ι) : Tendsto (fun k => B (φ k) i j) atTop (𝓝 (A i j)) := by
    simpa [B] using (tendsto_const_nhds (x := A i j)).add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop)
  have hAv (i : ι) : Tendsto (fun k => (B (φ k) *ᵥ x (φ k)) i) atTop (𝓝 ((A *ᵥ v) i)) :=
    tendsto_finsetSum _ fun j _ => (hB i j).mul (hxlim j)
  have ht' (k : ℕ) : ∑ i, (B k *ᵥ x k) i = t k := by
    simp [he, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, (hx k).2]
  have htl : Tendsto (fun k => t (φ k)) atTop (𝓝 r) := by
    simpa only [ht'] using tendsto_finsetSum univ (fun i _ => hAv i)
  refine ⟨r, v, ge_of_tendsto' htl (fun k => ht _), hv.1, hv.2, funext fun i => ?_, ?_⟩
  · apply tendsto_nhds_unique (hAv i)
    simpa only [he, Pi.smul_apply, smul_eq_mul] using (htl.mul (hxlim i))
  · intro z hz
    obtain ⟨y, hy, hn, hg⟩ := complex_bound_vector hA hz
    apply ge_of_tendsto' htl
    intro k
    apply hb _ _ y (norm_nonneg _) hy hn
    exact fun i => (hg i).trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (show 0 ≤ 1 / ((φ k : ℝ) + 1) by positivity)) (hy j))

omit [Nonempty ι] in
private theorem pow_eigen {K : Type*} [CommSemiring K] {A : Matrix ι ι K} {r : K} {v : ι → K}
    (he : A *ᵥ v = r • v) (k : ℕ) : (A ^ k) *ᵥ v = (r ^ k) • v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, he, smul_smul, pow_succ]

omit [Nonempty ι] in
/-- Reachability propagates a positive coordinate to every row. -/
theorem irreducible_vector_pos {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hI : Irreducible A) {r : ℝ} {v : ι → ℝ} (hv : 0 ≤ v) (hn : v ≠ 0)
    (he : A *ᵥ v = r • v) (i : ι) : 0 < v i := by
  obtain ⟨j, hj⟩ := positive_coord hv hn
  obtain ⟨k, hk⟩ := hI i j
  have h : 0 < ((A ^ k) *ᵥ v) i := sum_pos'
    (fun l _ => mul_nonneg (pow_apply_nonneg hA k i l) (hv l))
    ⟨j, mem_univ _, mul_pos hk hj⟩
  rw [pow_eigen he] at h
  by_contra! hl
  simp [le_antisymm hl (hv i)] at h

omit [Nonempty ι] in
/-- A nonzero irreducible nonnegative matrix has positive Perron root. -/
theorem irreducible_root_pos {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hI : Irreducible A) (hne : A ≠ 0) {r : ℝ} {v : ι → ℝ} (hv : 0 ≤ v)
    (hn : v ≠ 0) (he : A *ᵥ v = r • v) : 0 < r := by
  have hp := irreducible_vector_pos hA hI hv hn he
  obtain ⟨i, j, hij⟩ : ∃ i j, 0 < A i j := by
    by_contra! h
    exact hne (Matrix.ext fun i j => le_antisymm (h i j) (hA i j))
  have h : 0 < (A *ᵥ v) i := sum_pos' (fun l _ => mul_nonneg (hA i l) (hv l))
    ⟨j, mem_univ _, mul_pos hij (hp j)⟩
  rw [he] at h
  exact pos_of_mul_pos_left h (hv i)

/-- The Perron eigenspace consists of the multiples of a positive eigenvector. -/
private theorem irreducible_eigenvector_multiple {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hI : Irreducible A) {r : ℝ} {v w : ι → ℝ} (hv : ∀ i, 0 < v i)
    (he : A *ᵥ v = r • v) (hw : A *ᵥ w = r • w) : ∃ c : ℝ, w = c • v := by
  let f (i : ι) := w i / v i
  obtain ⟨i, _, hi⟩ := exists_min_image univ f univ_nonempty
  let d := w - f i • v
  have hd : 0 ≤ d := fun j => sub_nonneg.mpr ((le_div_iff₀ (hv j)).mp (hi j (mem_univ j)))
  have hz : d i = 0 := by simp [d, f, (hv i).ne']
  refine ⟨f i, sub_eq_zero.mp (show d = 0 from ?_)⟩
  by_contra hn
  have hde : A *ᵥ d = r • d := by
    simp [d, mulVec_sub, mulVec_smul, hw, he, smul_sub, smul_comm (f i) r v]
  exact (irreducible_vector_pos hA hI hd hn hde i).ne' hz

/-- The geometric multiplicity of the Perron root is one. -/
theorem irreducible_eigenspace_finrank {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hI : Irreducible A) {r : ℝ} {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (he : A *ᵥ v = r • v) :
    Module.finrank ℝ (Module.End.eigenspace A.mulVecLin r) = 1 := by
  have hn : v ≠ 0 := fun h => (hv (Classical.arbitrary ι)).ne' (congrFun h _)
  have hs : Module.End.eigenspace A.mulVecLin r = Submodule.span ℝ {v} := by
    ext w
    rw [Module.End.mem_eigenspace_iff, Submodule.mem_span_singleton]
    constructor
    · intro hw
      obtain ⟨c, hc⟩ := irreducible_eigenvector_multiple hA hI hv he hw
      exact ⟨c, hc.symm⟩
    · rintro ⟨c, rfl⟩
      change A *ᵥ (c • v) = _
      rw [mulVec_smul, he, smul_comm]
  rw [hs, finrank_span_singleton hn]

omit [Nonempty ι] in
/-- The coordinate definition agrees with the complex spectrum. -/
theorem complexEigenvalue_iff {A : Matrix ι ι ℝ} {z : ℂ} :
    ComplexEigenvalue A z ↔ z ∈ spectrum ℂ (A.map Complex.ofReal) := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · rintro ⟨x, hn, he⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := x) ⟨Module.End.mem_eigenspace_iff.mpr he, hn⟩
  · intro h
    obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    exact ⟨x, hx.2, hx.apply_eq_smul⟩

/-- The nonnegative root is the spectral radius of the complexification. -/
theorem exists_spectral_radius {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    ∃ (r : ℝ) (v : ι → ℝ), 0 ≤ r ∧ 0 ≤ v ∧ v ≠ 0 ∧ A *ᵥ v = r • v ∧
      spectralRadius ℂ (A.map Complex.ofReal) = ENNReal.ofReal r := by
  obtain ⟨r, v, hr, hv, hs, he, hmax⟩ := exists_perron hA
  have hn := simplex_ne_zero (show v ∈ Simplex ι from ⟨hv, hs⟩)
  have hz : ComplexEigenvalue A (r : ℂ) := by
    refine ⟨Complex.ofReal ∘ v, fun h => hn (funext fun i => Complex.ofReal_injective
      (congrFun h i)), funext fun i => ?_⟩
    change (A.map Complex.ofRealHom *ᵥ (Complex.ofRealHom ∘ v)) i = _
    rw [← RingHom.map_mulVec, he]
    simp
  refine ⟨r, v, hr, hv, hn, he, ?_⟩
  rw [spectralRadius_eq_of_unital]
  apply le_antisymm
  · apply iSup₂_le
    intro z hz'
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    exact ENNReal.ofReal_le_ofReal (hmax z (complexEigenvalue_iff.mpr hz'))
  · have H := le_iSup₂ (f := fun (z : ℂ) (_ : z ∈ spectrum ℂ (A.map Complex.ofReal)) =>
        (‖z‖₊ : ℝ≥0∞)) (r : ℂ) (complexEigenvalue_iff.mp hz)
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] at H
    exact H

omit [DecidableEq ι] in
private theorem pairing_pos {u v : ι → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    0 < u ⬝ᵥ v := sum_pos (fun i _ => mul_pos (hu i) (hv i)) univ_nonempty

/-- Left and right positive eigenvectors have the same eigenvalue. -/
theorem irreducible_left_vector {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hI : Irreducible A) {r : ℝ} {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (he : A *ᵥ v = r • v) :
    ∃ u : ι → ℝ, (∀ i, 0 < u i) ∧ Aᵀ *ᵥ u = r • u := by
  have ha (i j : ι) : 0 ≤ Aᵀ i j := hA j i
  have hi : Irreducible Aᵀ := by
    intro i j
    obtain ⟨k, hk⟩ := hI j i
    exact ⟨k, by simpa only [← transpose_pow, transpose_apply] using hk⟩
  obtain ⟨s, u, _, hu, hs, hu', _⟩ := exists_perron ha
  have hp := irreducible_vector_pos ha hi hu (simplex_ne_zero ⟨hu, hs⟩) hu'
  have hh := congrArg (u ⬝ᵥ ·) he
  rw [dotProduct_mulVec, ← mulVec_transpose, hu', smul_dotProduct, dotProduct_smul] at hh
  exact ⟨u, hp, (mul_right_cancel₀ (pairing_pos hp hv).ne' hh) ▸ hu'⟩

/-- A left eigenvector rules out a nontrivial Jordan chain at the Perron root. -/
theorem irreducible_rootMultiplicity {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hI : Irreducible A) {r : ℝ} {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (he : A *ᵥ v = r • v) : A.charpoly.rootMultiplicity r = 1 := by
  obtain ⟨u, hu, hu'⟩ := irreducible_left_vector hA hI hv he
  let T := A.mulVecLin - r • (1 : Module.End ℝ (ι → ℝ))
  have hT (x : ι → ℝ) : T x = A *ᵥ x - r • x := rfl
  have step (x : ι → ℝ) (h : T (T x) = 0) : T x = 0 := by
    obtain ⟨c, hc⟩ := irreducible_eigenvector_multiple hA hI hv he (sub_eq_zero.mp (hT _ ▸ h))
    have h0 : u ⬝ᵥ T x = 0 := by
      rw [hT, dotProduct_sub, dotProduct_mulVec, ← mulVec_transpose, hu', smul_dotProduct,
        dotProduct_smul, sub_self]
    rw [hc, dotProduct_smul] at h0
    have hc0 : c = 0 := (mul_eq_zero.mp h0).resolve_right (pairing_pos hu hv).ne'
    simp [hc, hc0]
  have reduce (k : ℕ) (x : ι → ℝ) (h : (T ^ k) x = 0) : T x = 0 := by
    induction k generalizing x with
    | zero => simpa using congrArg T h
    | succ k ih => exact step x (ih (T x) (by simpa [pow_succ, mul_apply_eq_comp] using h))
  have eqsp : Module.End.maxGenEigenspace A.mulVecLin r = Module.End.eigenspace A.mulVecLin r := by
    apply le_antisymm _ Module.End.eigenspace_le_maxGenEigenspace
    intro x hx
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace ..).mp hx
    exact Module.End.mem_eigenspace_iff.mpr (sub_eq_zero.mp (reduce k x hk))
  rw [← Matrix.charpoly_mulVecLin, ← LinearMap.finrank_maxGenEigenspace_eq, eqsp]
  exact irreducible_eigenspace_finrank hA hI hv he

/-- An irreducible matrix has a simple Perron root and positive eigenvectors on both sides. -/
theorem irreducible_perron {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (hI : Irreducible A) :
    ∃ (r : ℝ) (v u : ι → ℝ), 0 ≤ r ∧ (A ≠ 0 → 0 < r) ∧ (∀ i, 0 < v i) ∧ (∀ i, 0 < u i) ∧
      A *ᵥ v = r • v ∧ Aᵀ *ᵥ u = r • u ∧ Module.finrank ℝ (Module.End.eigenspace A.mulVecLin r) = 1 ∧
      A.charpoly.rootMultiplicity r = 1 ∧ ∀ z, ComplexEigenvalue A z → ‖z‖ ≤ r := by
  obtain ⟨r, v, hr, hv, hs, he, hmax⟩ := exists_perron hA
  have hn := simplex_ne_zero (show v ∈ Simplex ι from ⟨hv, hs⟩)
  have hp := irreducible_vector_pos hA hI hv hn he
  obtain ⟨u, hu, hl⟩ := irreducible_left_vector hA hI hp he
  exact ⟨r, v, u, hr, fun h => irreducible_root_pos hA hI h hv hn he, hp, hu, he, hl,
    irreducible_eigenspace_finrank hA hI hp he, irreducible_rootMultiplicity hA hI hp he, hmax⟩

omit [Nonempty ι] in
/-- Any strictly positive power gives reachability between every pair. -/
theorem primitive_irreducible {A : Matrix ι ι ℝ} (h : A.IsPrimitive) : Irreducible A := by
  obtain ⟨k, _, hk⟩ := h.exists_pos_pow
  exact fun i j => ⟨k, hk i j⟩

/-- Primitive matrices have a positive root with positive left and right eigenvectors. -/
theorem primitive_perron {A : Matrix ι ι ℝ} (h : A.IsPrimitive) :
    ∃ (r : ℝ) (v u : ι → ℝ), 0 < r ∧ (∀ i, 0 < v i) ∧ (∀ i, 0 < u i) ∧
      A *ᵥ v = r • v ∧ Aᵀ *ᵥ u = r • u ∧ ∀ z, ComplexEigenvalue A z → ‖z‖ ≤ r := by
  obtain ⟨r, v, u, _, hr, hv, hu, he, hl, _, _, hh⟩ :=
    irreducible_perron h.nonneg (primitive_irreducible h)
  obtain ⟨k, hk, hk'⟩ := h.exists_pos_pow
  have ha : A ≠ 0 := by
    rintro rfl
    simpa [zero_pow hk.ne'] using hk' (Classical.arbitrary ι) (Classical.arbitrary ι)
  exact ⟨r, v, u, hr ha, hv, hu, he, hl, hh⟩

/-- Projection along the left Perron functional onto the right Perron line. -/
noncomputable def projector (v u : ι → ℝ) : Matrix ι ι ℝ :=
  vecMulVec v ((u ⬝ᵥ v)⁻¹ • u)

omit [DecidableEq ι] [Nonempty ι] in
private theorem dual_normalized {v u : ι → ℝ} (hd : u ⬝ᵥ v ≠ 0) :
    ((u ⬝ᵥ v)⁻¹ • u) ⬝ᵥ v = 1 := by simp [smul_dotProduct, hd]

omit [DecidableEq ι] [Nonempty ι] in
/-- The normalized outer product is idempotent. -/
theorem projector_idempotent {v u : ι → ℝ} (hd : u ⬝ᵥ v ≠ 0) :
    projector v u * projector v u = projector v u := by
  simp only [projector, vecMulVec_mul_vecMulVec, dual_normalized hd, one_smul]

/-- The normalized outer product has rank one. -/
theorem projector_rank {v u : ι → ℝ} (hv : ∀ i, 0 < v i) (hu : ∀ i, 0 < u i) :
    (projector v u).rank = 1 := by
  have hd := pairing_pos hu hv
  have hn : projector v u ≠ 0 := by
    intro h
    let i := Classical.arbitrary ι
    have hz := congrArg (fun M : Matrix ι ι ℝ => M i i) h
    exact (mul_pos (hv i) (mul_pos (inv_pos.mpr hd) (hu i))).ne' hz
  exact le_antisymm (Matrix.rank_vecMulVec_le ..) (Nat.one_le_iff_ne_zero.mpr
    (by
      intro h
      apply hn
      have hh := Submodule.finrank_eq_zero.mp h
      have hlin := LinearMap.range_eq_bot.mp hh
      apply Matrix.toLin'.injective
      rw [map_zero]
      exact hlin))

omit [DecidableEq ι] [Nonempty ι] in
private theorem weighted_bound {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {w v : ι → ℝ} {C : ℝ} (hw : ∀ j, |w j| ≤ C * v j) (i : ι) :
    |(M *ᵥ w) i| ≤ C * (M *ᵥ v) i := by
  calc
    _ ≤ ∑ j, |M i j * w j| := Finset.abs_sum_le_sum_abs ..
    _ = ∑ j, M i j * |w j| := by simp [abs_mul, abs_of_nonneg, hM]
    _ ≤ ∑ j, M i j * (C * v j) := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hw j) (hM i j)
    _ = _ := by simp [mulVec, dotProduct, Finset.mul_sum, mul_left_comm]

private theorem centered_decay {B : Matrix ι ι ℝ} (h : B.IsPrimitive)
    {v u : ι → ℝ} (hv : ∀ i, 0 < v i) (hu : ∀ i, 0 < u i)
    (he : B *ᵥ v = v) (hl : Bᵀ *ᵥ u = u) (hd : u ⬝ᵥ v = 1)
    (w : ι → ℝ) (hw : u ⬝ᵥ w = 0) (i : ι) :
    Tendsto (fun k : ℕ => ((B ^ k) *ᵥ w) i) atTop (𝓝 0) := by
  classical
  obtain ⟨m, hm, hpos⟩ := h.exists_pos_pow
  let f (ij : ι × ι) := (B ^ m) ij.1 ij.2 / (v ij.1 * u ij.2)
  obtain ⟨ij, _, hmin⟩ := exists_min_image univ f univ_nonempty
  let δ := min 1 (f ij)
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos (hpos ..) (mul_pos (hv _) (hu _)))
  have hq : 0 ≤ 1 - δ := sub_nonneg.mpr (min_le_left ..)
  let D := B ^ m - δ • vecMulVec v u
  have hD (a b : ι) : 0 ≤ D a b := sub_nonneg.mpr ((le_div_iff₀ (mul_pos (hv a) (hu b))).mp
    ((min_le_right 1 (f ij)).trans (hmin (a, b) (mem_univ _))))
  have fixed (k : ℕ) : (B ^ k) *ᵥ v = v := by
    simpa using pow_eigen (A := B) (v := v) (r := 1) (by simpa using he) k
  have lfixed (k : ℕ) : (B ^ k)ᵀ *ᵥ u = u := by
    simpa using pow_eigen (A := Bᵀ) (v := u) (r := 1) (by simpa using hl) k
  have dfixed : D *ᵥ v = (1 - δ) • v := by
    simp only [D, sub_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, hd, fixed,
      one_smul, sub_smul]
  have centered (k : ℕ) : u ⬝ᵥ ((B ^ k) *ᵥ w) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, lfixed, hw]
  have iterate (n : ℕ) : (B ^ (m * n)) *ᵥ w = (D ^ n) *ᵥ w := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, add_comm, pow_add, pow_succ', ← mulVec_mulVec, ← mulVec_mulVec, ← ih]
      simp only [D, sub_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, centered,
        zero_smul, smul_zero, sub_zero]
  obtain ⟨j, _, hj⟩ := exists_max_image univ (fun j => |w j| / v j) univ_nonempty
  let C := |w j| / v j
  have bound (l : ι) : |w l| ≤ C * v l := (div_le_iff₀ (hv l)).mp (hj l (mem_univ l))
  have block (n : ℕ) (l : ι) : |((D ^ n) *ᵥ w) l| ≤ (C * (1 - δ) ^ n) * v l := by
    have H := weighted_bound (pow_apply_nonneg hD n) bound l
    simpa only [pow_eigen dfixed, Pi.smul_apply, smul_eq_mul, mul_assoc] using H
  have all_bound (k : ℕ) : |((B ^ k) *ᵥ w) i| ≤ (C * (1 - δ) ^ (k / m)) * v i := by
    have H := weighted_bound (pow_apply_nonneg h.nonneg (k % m)) (block (k / m)) i
    rwa [← iterate, mulVec_mulVec, ← pow_add, Nat.mod_add_div, fixed] at H
  have divlim : Tendsto (fun k : ℕ => k / m) atTop atTop := by
    refine tendsto_atTop.mpr fun n => eventually_atTop.mpr ⟨m * n, fun k hk => ?_⟩
    exact (Nat.le_div_iff_mul_le hm).mpr (Nat.mul_comm .. ▸ hk)
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one hq (by linarith : 1 - δ < 1)).comp divlim
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero (fun _ => abs_nonneg _) all_bound
  simpa using (lim.const_mul C).mul_const (v i)

/-- Each entry of the normalized powers tends to the corresponding projector entry. -/
theorem primitive_powers_tendsto {A : Matrix ι ι ℝ} (h : A.IsPrimitive)
    {r : ℝ} {v u : ι → ℝ} (hr : 0 < r) (hv : ∀ i, 0 < v i) (hu : ∀ i, 0 < u i)
    (he : A *ᵥ v = r • v) (hl : Aᵀ *ᵥ u = r • u) (i j : ι) :
    Tendsto (fun k : ℕ => ((r⁻¹ • A) ^ k) i j) atTop (𝓝 (projector v u i j)) := by
  let B := r⁻¹ • A
  let t := (u ⬝ᵥ v)⁻¹ • u
  have hd := pairing_pos hu hv
  have ht (i : ι) : 0 < t i := mul_pos (inv_pos.mpr hd) (hu i)
  have htv : t ⬝ᵥ v = 1 := dual_normalized hd.ne'
  have hb : B.IsPrimitive := by
    obtain ⟨m, hm, hpos⟩ := h.exists_pos_pow
    refine ⟨fun i j => mul_nonneg (inv_nonneg.mpr hr.le) (h.nonneg i j), m, hm, ?_⟩
    intro a b
    rw [show B ^ m = (r⁻¹) ^ m • A ^ m from smul_pow ..]
    exact mul_pos (pow_pos (inv_pos.mpr hr) m) (hpos a b)
  have hf : B *ᵥ v = v := by simp [B, smul_mulVec, he, smul_smul, hr.ne']
  have hf' : Bᵀ *ᵥ t = t := by
    simp [B, t, transpose_smul, smul_mulVec, mulVec_smul, hl, smul_smul, hr.ne']
  let e : ι → ℝ := Pi.single j 1
  have hw : t ⬝ᵥ (e - t j • v) = 0 := by simp [e, dotProduct_sub, dotProduct_smul, htv]
  have lim := centered_decay hb hv ht hf hf' htv _ hw i
  have hf'' (k : ℕ) : (B ^ k) *ᵥ v = v := by simpa using pow_eigen (A := B) (v := v) (r := 1) (by simpa using hf) k
  have eqn (k : ℕ) : ((B ^ k) *ᵥ (e - t j • v)) i + t j * v i = (B ^ k) i j := by
    simp only [e, mulVec_sub, mulVec_single_one, mulVec_smul, hf'', Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, sub_add_cancel]
    rfl
  simpa only [eqn, zero_add, projector, vecMulVec_apply, mul_comm (v i)] using
    lim.add_const (t j * v i)

/-- All other complex eigenvalues lie strictly inside the Perron circle. -/
theorem primitive_spectral_gap {A : Matrix ι ι ℝ} (h : A.IsPrimitive)
    {r : ℝ} {v u : ι → ℝ} (hr : 0 < r) (hv : ∀ i, 0 < v i) (hu : ∀ i, 0 < u i)
    (he : A *ᵥ v = r • v) (hl : Aᵀ *ᵥ u = r • u) {z : ℂ}
    (hz : ComplexEigenvalue A z) (hne : z ≠ (r : ℂ)) : ‖z‖ < r := by
  obtain ⟨x, hx, hex⟩ := hz
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by simpa [funext_iff] using hx
  let B := r⁻¹ • A
  let a := (r : ℂ)⁻¹ * z
  have hn : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have ha : a ≠ 1 := by
    intro eq
    apply hne
    change (r : ℂ)⁻¹ * z = 1 at eq
    field_simp at eq
    simpa [mul_comm] using eq
  have hBx : B.map Complex.ofRealHom *ᵥ x = a • x := by
    have hm : B.map Complex.ofRealHom = (r : ℂ)⁻¹ • A.map Complex.ofReal := by
      ext p q
      simp [B, Matrix.map_apply]
    rw [hm, smul_mulVec, hex, smul_smul]
  have power (k : ℕ) : ∑ j, ((B ^ k) i j : ℂ) * x j = a ^ k * x i := by
    have hh := congrFun (pow_eigen hBx k) i
    rwa [← Matrix.map_pow] at hh
  let L := ∑ j, (projector v u i j : ℂ) * x j
  have lim : Tendsto (fun k : ℕ => a ^ k * x i) atTop (𝓝 L) := by
    simp_rw [← power]
    exact tendsto_finsetSum _ fun j _ =>
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (primitive_powers_tendsto h hr hv hu he hl i j)).mul_const (x j)
  have powlim : Tendsto (fun k : ℕ => a ^ k) atTop (𝓝 (L / x i)) := by
    simpa [hi] using lim.div_const (x i)
  have hshift := powlim.comp (tendsto_add_atTop_nat 1)
  have heq : L / x i * a = L / x i := tendsto_nhds_unique (powlim.mul_const a)
    (by simpa [Function.comp_def, pow_succ] using hshift)
  have hzero : L / x i = 0 := by
    by_contra hn'
    exact ha (mul_left_cancel₀ hn' (heq.trans (mul_one _).symm))
  rw [hzero] at powlim
  have H := tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp powlim
  simpa [a, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    ← div_eq_inv_mul, div_lt_one hr] using H

/-- The model provides its entrywise sign and a witness to primitivity. -/
structure ModelAssumptions (A : Matrix ι ι ℝ) : Prop where
  nonnegative : ∀ i j, 0 ≤ A i j
  positive_power : ∃ m : ℕ, 0 < m ∧ ∀ i j, 0 < (A ^ m) i j

/-- The model hypotheses give simple dominant growth and its asymptotic projection. -/
theorem modelAssumptions_bridge {A : Matrix ι ι ℝ} (h : ModelAssumptions A) :
    ∃ (r : ℝ) (v u : ι → ℝ), 0 < r ∧ (∀ i, 0 < v i) ∧ (∀ i, 0 < u i) ∧
      A *ᵥ v = r • v ∧ Aᵀ *ᵥ u = r • u ∧ A.charpoly.rootMultiplicity r = 1 ∧
      (∀ z, ComplexEigenvalue A z → z ≠ (r : ℂ) → ‖z‖ < r) ∧
      (projector v u).rank = 1 ∧ projector v u * projector v u = projector v u ∧
      ∀ i j, Tendsto (fun k : ℕ => ((r⁻¹ • A) ^ k) i j) atTop (𝓝 (projector v u i j)) := by
  have hp : A.IsPrimitive := ⟨h.nonnegative, h.positive_power⟩
  obtain ⟨r, v, u, hr, hv, hu, he, hl, _⟩ := primitive_perron hp
  exact ⟨r, v, u, hr, hv, hu, he, hl, irreducible_rootMultiplicity hp.nonneg (primitive_irreducible hp) hv he,
    fun _ => primitive_spectral_gap hp hr hv hu he hl, projector_rank hv hu,
    projector_idempotent (pairing_pos hu hv).ne', primitive_powers_tendsto hp hr hv hu he hl⟩

end ChemPaperLib.Foundations.PerronFrobenius

namespace ChemPaperLib.Foundations.PerronFrobenius

theorem modelAssumptions_nonempty :
    Nonempty (ModelAssumptions (Matrix.of (fun _ _ : Unit => (1 : ℝ)))) := by
  exact ⟨⟨fun _ _ => zero_le_one, 1, Nat.zero_lt_one, by simp⟩⟩

end ChemPaperLib.Foundations.PerronFrobenius
