import ChemPaperLib.QuantumChemistry.SlaterDeterminant
import ChemPaperLib.Foundations.CauchyBinet

/-!
# Löwdin symmetric orthogonalization of nonorthogonal orbitals

The positive square root and its inverse are constructed in the eigenbasis of the
overlap. In that basis the trace maximized by symmetric orthogonalization is a
positively weighted sum of the real parts of unitary diagonal entries.

## ModelAssumptions

The finite list of occupied orbitals is linearly independent in a real or complex
inner product space. Its Gram matrix is therefore positive definite.

P.-O. Löwdin, “On the non-orthogonality problem connected with the use of atomic wave
functions in the theory of molecules and crystals”, J. Chem. Phys. 18 (1950), 365–375.
-/

namespace ChemPaperLib.QuantumChemistry.LowdinOrthogonalization

noncomputable section
open Matrix Unitary SlaterDeterminant
open scoped Matrix ComplexOrder

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable {n : ℕ}

variable {S : Matrix (Fin n) (Fin n) 𝕜} (h : S.PosDef)

/-- The positive square root, with diagonal entries √λ in the eigenbasis of S. -/
def overlapSqrt : Matrix (Fin n) (Fin n) 𝕜 :=
  conjStarAlgAut 𝕜 _ h.1.eigenvectorUnitary
    (diagonal (RCLike.ofReal ∘ Real.sqrt ∘ h.1.eigenvalues))

/-- The Löwdin transformation, with diagonal entries 1/√λ in the same eigenbasis. -/
def inverseSqrt : Matrix (Fin n) (Fin n) 𝕜 :=
  conjStarAlgAut 𝕜 _ h.1.eigenvectorUnitary
    (diagonal (RCLike.ofReal ∘ (fun x => (Real.sqrt x)⁻¹) ∘ h.1.eigenvalues))

theorem overlapSqrt_posDef : (overlapSqrt h).PosDef := by
  simpa [overlapSqrt, isUnit_coe.posDef_star_right_conjugate_iff]
    using fun i => Real.sqrt_pos.mpr (h.eigenvalues_pos i)

theorem inverseSqrt_posDef : (inverseSqrt h).PosDef := by
  simpa [inverseSqrt, isUnit_coe.posDef_star_right_conjugate_iff]
    using fun i => Real.sqrt_pos.mpr (h.eigenvalues_pos i)

theorem overlapSqrt_sq : overlapSqrt h ^ 2 = S := by
  calc
    _ = conjStarAlgAut 𝕜 _ h.1.eigenvectorUnitary
          (diagonal (RCLike.ofReal ∘ h.1.eigenvalues)) := by
      unfold overlapSqrt
      rw [sq, ← map_mul, diagonal_mul_diagonal]
      congr 2
      funext i
      simp [← RCLike.ofReal_mul, Real.mul_self_sqrt (h.eigenvalues_pos i).le]
    _ = S := h.1.spectral_theorem.symm

theorem overlapSqrt_mul_inverseSqrt : overlapSqrt h * inverseSqrt h = 1 := by
  unfold overlapSqrt inverseSqrt
  rw [← map_mul, diagonal_mul_diagonal]
  simp [(Real.sqrt_pos.mpr (h.eigenvalues_pos _)).ne']

theorem inverseSqrt_mul_overlapSqrt : inverseSqrt h * overlapSqrt h = 1 :=
  mul_eq_one_comm.mp (overlapSqrt_mul_inverseSqrt h)

theorem inverseSqrt_sq : inverseSqrt h ^ 2 = S⁻¹ := by
  calc
    _ = (overlapSqrt h * overlapSqrt h)⁻¹ := by
      rw [Matrix.mul_inv_rev, Matrix.inv_eq_right_inv (overlapSqrt_mul_inverseSqrt h), sq]
    _ = S⁻¹ := congrArg Inv.inv (by simpa [sq] using overlapSqrt_sq h)

private theorem positive_sq_injective {A B : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    (he : A ^ 2 = B ^ 2) : A = B := by
  -- In the left and right eigenbases, A Z + Z B = 0 multiplies entry (i,j)
  -- by the sum of two positive eigenvalues. Apply this to Z = A − B.
  let U := hA.1.eigenvectorUnitary
  let V := hB.1.eigenvectorUnitary
  let DA := diagonal (RCLike.ofReal ∘ hA.1.eigenvalues : Fin n → 𝕜)
  let DB := diagonal (RCLike.ofReal ∘ hB.1.eigenvalues : Fin n → 𝕜)
  let Z := A - B
  let T := star U.val * Z * V.val
  have ha : A = U.val * DA * star U.val := hA.1.spectral_theorem
  have hb : B = V.val * DB * star V.val := hB.1.spectral_theorem
  have hl : star U.val * A = DA * star U.val := by
    rw [ha, ← mul_assoc, ← mul_assoc, U.property.1, one_mul]
  have hr : B * V.val = V.val * DB := by
    rw [hb, mul_assoc _ (star V.val), V.property.1, mul_one]
  have hz : A * Z + Z * B = 0 := by
    dsimp only [Z]
    rw [mul_sub, sub_mul]
    rw [sq, sq] at he
    rw [he]
    abel
  have ht : DA * T + T * DB = 0 := by
    calc
      _ = (DA * star U.val) * Z * V.val + star U.val * Z * (V.val * DB) := by
        simp only [T, mul_assoc]
      _ = star U.val * (A * Z + Z * B) * V.val := by
        rw [← hl, ← hr]
        simp only [mul_add, add_mul, mul_assoc]
      _ = 0 := by rw [hz, mul_zero, zero_mul]
  have ht0 : T = 0 := by
    ext i j
    have hij := congrArg (fun M : Matrix (Fin n) (Fin n) 𝕜 => M i j) ht
    change (DA * T) i j + (T * DB) i j = 0 at hij
    simp only [DA, DB, diagonal_mul, mul_diagonal, Function.comp_apply] at hij
    rw [mul_comm (T i j), ← add_mul, ← RCLike.ofReal_add] at hij
    exact (mul_eq_zero.mp hij).resolve_left (RCLike.ofReal_ne_zero.mpr
      (add_pos (hA.eigenvalues_pos i) (hB.eigenvalues_pos j)).ne')
  apply sub_eq_zero.mp
  calc
    A - B = U.val * T * star V.val := by
      simp only [T, mul_assoc, V.property.2, mul_one]
      rw [← mul_assoc, U.property.2, one_mul]
    _ = 0 := by rw [ht0, mul_zero, zero_mul]

theorem overlapSqrt_unique {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosDef) (hs : A ^ 2 = S) :
    A = overlapSqrt h :=
  positive_sq_injective hA (overlapSqrt_posDef h) (hs.trans (overlapSqrt_sq h).symm)

theorem inverseSqrt_unique {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosDef) (hs : A ^ 2 = S⁻¹) :
    A = inverseSqrt h :=
  positive_sq_injective hA (inverseSqrt_posDef h) (hs.trans (inverseSqrt_sq h).symm)

theorem inverseSqrt_isUnit : IsUnit (inverseSqrt h) := (inverseSqrt_posDef h).isUnit

theorem inverseSqrt_orthogonalizes : (inverseSqrt h)ᴴ * S * inverseSqrt h = 1 := by
  rw [(inverseSqrt_posDef h).isHermitian.eq]
  calc
    _ = inverseSqrt h * (overlapSqrt h * overlapSqrt h) * inverseSqrt h := by
      rw [← sq, overlapSqrt_sq]
    _ = 1 := by rw [← mul_assoc, inverseSqrt_mul_overlapSqrt, one_mul, overlapSqrt_mul_inverseSqrt]

private theorem inner_mixed_right (φ : Fin n → E) (X : Matrix (Fin n) (Fin n) 𝕜) (i j : Fin n) :
    inner 𝕜 (φ i) (mixOrbitals φ X j) = (gram 𝕜 φ * X) i j := by
  simp [mixOrbitals, inner_sum, inner_smul_right, Matrix.mul_apply, mul_comm]

theorem gram_mixOrbitals (φ : Fin n → E) (X : Matrix (Fin n) (Fin n) 𝕜) :
    gram 𝕜 (mixOrbitals φ X) = Xᴴ * gram 𝕜 φ * X := by
  ext i j
  rw [mul_assoc, gram_apply]
  conv_lhs => arg 2; unfold mixOrbitals
  simp [sum_inner, inner_smul_left, inner_mixed_right, Matrix.mul_apply]

variable {φ : Fin n → E}

theorem lowdin_orthonormal (hφ : (gram 𝕜 φ).PosDef) :
    Orthonormal 𝕜 (mixOrbitals φ (inverseSqrt hφ)) := by
  rw [← gram_eq_one_iff_orthonormal, gram_mixOrbitals, inverseSqrt_orthogonalizes]

private theorem mix_comp (φ : Fin n → E) (X Y : Matrix (Fin n) (Fin n) 𝕜) :
    mixOrbitals (mixOrbitals φ X) Y = mixOrbitals φ (X * Y) := by
  funext i
  simp_rw [mixOrbitals, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

private theorem span_mix_le (φ : Fin n → E) (X : Matrix (Fin n) (Fin n) 𝕜) :
    Submodule.span 𝕜 (Set.range (mixOrbitals φ X)) ≤ Submodule.span 𝕜 (Set.range φ) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

theorem lowdin_span (hφ : (gram 𝕜 φ).PosDef) :
    Submodule.span 𝕜 (Set.range (mixOrbitals φ (inverseSqrt hφ))) =
      Submodule.span 𝕜 (Set.range φ) := by
  apply le_antisymm (span_mix_le ..)
  have hle := span_mix_le (mixOrbitals φ (inverseSqrt hφ)) (overlapSqrt hφ)
  rw [mix_comp, inverseSqrt_mul_overlapSqrt] at hle
  have hi : mixOrbitals φ (1 : Matrix (Fin n) (Fin n) 𝕜) = φ := by
    funext j
    simp [mixOrbitals, Matrix.one_apply, ite_smul]
  rwa [hi] at hle

/-- For real orbitals a positive Gram determinant certifies the spectral construction. -/
theorem lowdin_of_gram_det_pos {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {v : Fin n → F} (hv : 0 < (gram ℝ v).det) :
    ∃ X : Matrix (Fin n) (Fin n) ℝ, X.PosDef ∧ Orthonormal ℝ (mixOrbitals v X) ∧
      Submodule.span ℝ (Set.range (mixOrbitals v X)) = Submodule.span ℝ (Set.range v) := by
  have hp := posDef_gram_of_linearIndependent
    ((Foundations.CauchyBinet.linearIndependent_iff_gram_det_pos v).mpr hv)
  exact ⟨inverseSqrt hp, inverseSqrt_posDef hp, lowdin_orthonormal hp, lowdin_span hp⟩

private theorem factor_unitary {X : Matrix (Fin n) (Fin n) 𝕜} (hx : Xᴴ * S * X = 1) :
    overlapSqrt h * X ∈ unitaryGroup (Fin n) 𝕜 := by
  apply mem_unitaryGroup_iff'.mpr
  change (overlapSqrt h * X)ᴴ * _ = 1
  rw [conjTranspose_mul, (overlapSqrt_posDef h).isHermitian.eq, mul_assoc,
    ← mul_assoc (overlapSqrt h), ← sq, overlapSqrt_sq, ← mul_assoc, hx]

private theorem unitary_factor_orthogonalizes (U : unitaryGroup (Fin n) 𝕜) :
    (inverseSqrt h * U.val)ᴴ * S * (inverseSqrt h * U.val) = 1 := by
  calc
    _ = U.valᴴ * ((inverseSqrt h)ᴴ * S * inverseSqrt h) * U.val := by
      simp only [conjTranspose_mul, mul_assoc]
    _ = 1 := by rw [inverseSqrt_orthogonalizes, mul_one]; exact U.property.1

/-- Multiplication by the positive square root recovers the unitary factor. -/
theorem unitary_factor_eq {X : Matrix (Fin n) (Fin n) 𝕜} {U : unitaryGroup (Fin n) 𝕜}
    (he : X = inverseSqrt h * U.val) : U.val = overlapSqrt h * X := by
  rw [he, ← mul_assoc, overlapSqrt_mul_inverseSqrt, one_mul]

theorem orthogonalizes_iff_unique_unitary (X : Matrix (Fin n) (Fin n) 𝕜) :
    Xᴴ * S * X = 1 ↔ ∃! U : unitaryGroup (Fin n) 𝕜, X = inverseSqrt h * U.val := by
  constructor
  · intro hx
    refine ⟨⟨overlapSqrt h * X, factor_unitary h hx⟩, ?_, ?_⟩
    · change X = inverseSqrt h * (overlapSqrt h * X)
      rw [← mul_assoc, inverseSqrt_mul_overlapSqrt, one_mul]
    · intro U hU
      apply Subtype.ext
      exact unitary_factor_eq h hU
  · rintro ⟨U, rfl, -⟩
    exact unitary_factor_orthogonalizes h U

include h in
theorem unitary_between {X Y : Matrix (Fin n) (Fin n) 𝕜} (hx : Xᴴ * S * X = 1) (hy : Yᴴ * S * Y = 1) :
    ∃ U : unitaryGroup (Fin n) 𝕜, Y = X * U.val := by
  obtain ⟨U, rfl, -⟩ := (orthogonalizes_iff_unique_unitary h X).mp hx
  obtain ⟨V, rfl, -⟩ := (orthogonalizes_iff_unique_unitary h Y).mp hy
  refine ⟨star U * V, ?_⟩
  change _ = _ * (star U.val * V.val)
  rw [mul_assoc, ← mul_assoc U.val, U.property.2, one_mul]

/-- Sum of squared displacements of the occupied columns in the ambient Hilbert space. -/
def orbitalDistanceSq (φ : Fin n → E) (X : Matrix (Fin n) (Fin n) 𝕜) : ℝ :=
  ∑ j, ‖mixOrbitals φ X j - φ j‖ ^ 2

private theorem mix_sub_one (φ : Fin n → E) (X : Matrix (Fin n) (Fin n) 𝕜) (j : Fin n) :
    mixOrbitals φ (X - 1) j = mixOrbitals φ X j - φ j := by
  simp [mixOrbitals, sub_smul, Finset.sum_sub_distrib, Matrix.one_apply, ite_smul]

private theorem cross_overlap (U : unitaryGroup (Fin n) 𝕜) :
    S * (inverseSqrt h * U.val) = overlapSqrt h * U.val := by
  calc
    _ = (overlapSqrt h * overlapSqrt h) * (inverseSqrt h * U.val) := by
      rw [← sq, overlapSqrt_sq]
    _ = _ := by rw [mul_assoc, ← mul_assoc (overlapSqrt h) (inverseSqrt h), overlapSqrt_mul_inverseSqrt, one_mul]

/-- The Gram matrix of the displacement has the two mixed overlaps as cross terms. -/
theorem distance_trace_matrix (hφ : (gram 𝕜 φ).PosDef) (U : unitaryGroup (Fin n) 𝕜) :
    (orbitalDistanceSq φ (inverseSqrt hφ * U.val) : 𝕜) =
      (1 + gram 𝕜 φ - overlapSqrt hφ * U.val - U.valᴴ * overlapSqrt hφ).trace := by
  let X := inverseSqrt hφ * U.val
  have hx : Xᴴ * gram 𝕜 φ * X = 1 := unitary_factor_orthogonalizes hφ U
  have hcross := cross_overlap hφ U
  have hadj : Xᴴ * gram 𝕜 φ = U.valᴴ * overlapSqrt hφ := by
    simpa only [X, conjTranspose_mul, hφ.isHermitian.eq, (overlapSqrt_posDef hφ).isHermitian.eq]
      using congrArg Matrix.conjTranspose hcross
  calc
    _ = (gram 𝕜 (mixOrbitals φ (X - 1))).trace := by
      simp [orbitalDistanceSq, Matrix.trace, diag_apply, gram_apply, mix_sub_one, X,
        inner_self_eq_norm_sq_to_K]
    _ = _ := by
      rw [gram_mixOrbitals, conjTranspose_sub, conjTranspose_one, sub_mul, one_mul,
        mul_sub, sub_mul, hx, sub_mul, mul_one, mul_one, hadj]
      change (1 - gram 𝕜 φ * X - (_ - gram 𝕜 φ)).trace = _
      rw [show gram 𝕜 φ * X = _ from hcross]
      congr 1
      abel

theorem distance_trace (hφ : (gram 𝕜 φ).PosDef) (U : unitaryGroup (Fin n) 𝕜) :
    orbitalDistanceSq φ (inverseSqrt hφ * U.val) =
      RCLike.re (gram 𝕜 φ).trace + n - 2 * RCLike.re (overlapSqrt hφ * U.val).trace := by
  have ha : U.valᴴ * overlapSqrt hφ = (overlapSqrt hφ * U.val)ᴴ := by
    rw [conjTranspose_mul, (overlapSqrt_posDef hφ).isHermitian.eq]
  have he := congrArg RCLike.re (distance_trace_matrix hφ U)
  rw [ha, trace_sub, trace_sub, trace_add, trace_one, trace_conjTranspose] at he
  simpa [RCLike.star_def, two_mul, add_comm, sub_sub] using he

private theorem trace_conjugate (W : unitaryGroup (Fin n) 𝕜) (A : Matrix (Fin n) (Fin n) 𝕜) :
    (conjStarAlgAut 𝕜 _ W A).trace = A.trace := by
  rw [conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self, one_mul]

private theorem diagonal_trace (d : Fin n → ℝ) (V : unitaryGroup (Fin n) 𝕜) :
    RCLike.re ((diagonal fun i => (d i : 𝕜)) * V.val).trace =
      ∑ i, d i * RCLike.re (V.val i i) := by
  simp [Matrix.trace, diag_apply, diagonal_mul]

/-- If every diagonal real part is one, the squared Frobenius norm of V − I vanishes. -/
private theorem unitary_eq_one_of_diag (V : unitaryGroup (Fin n) 𝕜)
    (hd : ∀ i, RCLike.re (V.val i i) = 1) : V = 1 := by
  have hd' (i : Fin n) : V.val i i = 1 := by
    have he := RCLike.re_eq_self_of_le (a := V.val i i)
      (by rw [hd]; exact entry_norm_bound_of_unitary V.property i i)
    simpa [hd] using he.symm
  have ht : V.val.trace = n := by simp [Matrix.trace, diag_apply, hd']
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply trace_conjTranspose_mul_self_eq_zero_iff.mp
  change ((V.val - 1)ᴴ * (V.val - 1)).trace = 0
  rw [conjTranspose_sub, conjTranspose_one, sub_mul, mul_sub, show V.valᴴ * V.val = 1 from V.property.1, mul_one,
    one_mul, trace_sub, trace_sub, trace_sub, trace_conjTranspose, ht, trace_one]
  simp

private theorem diagonal_trace_lt (d : Fin n → ℝ) (hd : ∀ i, 0 < d i)
    (V : unitaryGroup (Fin n) 𝕜) (hne : V ≠ 1) :
    (∑ i, d i * RCLike.re (V.val i i)) < ∑ i, d i := by
  have hle (i : Fin n) : RCLike.re (V.val i i) ≤ 1 :=
    (RCLike.re_le_norm _).trans (entry_norm_bound_of_unitary V.property i i)
  have hex : ∃ i, RCLike.re (V.val i i) ≠ 1 := by
    by_contra! hall
    exact hne (unitary_eq_one_of_diag V hall)
  obtain ⟨k, hk⟩ := hex
  apply Finset.sum_lt_sum
  · exact fun i _ => mul_le_of_le_one_right (hd i).le (hle i)
  · exact ⟨k, Finset.mem_univ _, mul_lt_of_lt_one_right (hd k) ((hle k).lt_of_ne hk)⟩

/-- Strictness in the eigenbasis uses the positivity of every √λ, including the
weights of any eigenspaces on which the unitary mixes or phases the orbitals. -/
theorem trace_overlapSqrt_unitary_lt (U : unitaryGroup (Fin n) 𝕜) (hu : U ≠ 1) :
    RCLike.re (overlapSqrt h * U.val).trace < RCLike.re (overlapSqrt h).trace := by
  let W := h.1.eigenvectorUnitary
  let V := star W * U * W
  let d := fun i => Real.sqrt (h.1.eigenvalues i)
  let D := diagonal fun i => (d i : 𝕜)
  have hW : conjStarAlgAut 𝕜 _ W V.val = U.val := by
    change W.val * (star W.val * U.val * W.val) * star W.val = U.val
    simp only [mul_assoc, W.property.2, mul_one]
    rw [← mul_assoc, W.property.2, one_mul]
  have hv : V ≠ 1 := by
    intro he
    apply hu
    apply Subtype.ext
    rw [← hW, he]
    exact map_one _
  have hs : overlapSqrt h = conjStarAlgAut 𝕜 _ W D := by
    simp only [overlapSqrt, W, D, d, Function.comp_def]
  rw [hs, ← hW, ← map_mul, trace_conjugate, trace_conjugate, diagonal_trace]
  simpa [D, trace_diagonal] using diagonal_trace_lt d
    (fun i => Real.sqrt_pos.mpr (h.eigenvalues_pos i)) V hv

theorem lowdin_distance_strict (hφ : (gram 𝕜 φ).PosDef) {X : Matrix (Fin n) (Fin n) 𝕜}
    (hx : Xᴴ * gram 𝕜 φ * X = 1) (hne : X ≠ inverseSqrt hφ) :
    orbitalDistanceSq φ (inverseSqrt hφ) < orbitalDistanceSq φ X := by
  obtain ⟨U, rfl, -⟩ := (orthogonalizes_iff_unique_unitary hφ X).mp hx
  have hu : U ≠ 1 := by rintro rfl; exact hne (mul_one _)
  have hbase := distance_trace hφ 1
  simp only [OneMemClass.coe_one, mul_one] at hbase
  rw [hbase, distance_trace]
  linarith [trace_overlapSqrt_unitary_lt hφ U hu]

theorem lowdin_distance_minimal (hφ : (gram 𝕜 φ).PosDef) {X : Matrix (Fin n) (Fin n) 𝕜}
    (hx : Xᴴ * gram 𝕜 φ * X = 1) :
    orbitalDistanceSq φ (inverseSqrt hφ) ≤ orbitalDistanceSq φ X := by
  by_cases he : X = inverseSqrt hφ
  · rw [he]
  · exact (lowdin_distance_strict hφ hx he).le

/-- The orbital list is independent; its ambient space may be infinite dimensional. -/
structure ModelAssumptions (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (n : ℕ) where
  orbitals : Fin n → E
  independent : LinearIndependent 𝕜 orbitals

/-- Independent input orbitals yield a spanning orthonormal family and a unique
minimum among all changes that make the occupied orbitals orthonormal. -/
theorem modelAssumptions_bridge (M : ModelAssumptions 𝕜 E n) :
    let hφ := posDef_gram_of_linearIndependent M.independent
    let L := inverseSqrt hφ
    Orthonormal 𝕜 (mixOrbitals M.orbitals L) ∧
      Submodule.span 𝕜 (Set.range (mixOrbitals M.orbitals L)) =
        Submodule.span 𝕜 (Set.range M.orbitals) ∧
      ∀ X, Orthonormal 𝕜 (mixOrbitals M.orbitals X) → X ≠ L →
        orbitalDistanceSq M.orbitals L < orbitalDistanceSq M.orbitals X := by
  dsimp only
  refine ⟨lowdin_orthonormal _, lowdin_span _, fun X hx hne => lowdin_distance_strict _ ?_ hne⟩
  rw [← gram_mixOrbitals]
  exact gram_eq_one_iff_orthonormal.mpr hx

end

theorem modelAssumptions_nonempty :
    Nonempty (ModelAssumptions ℂ (EuclideanSpace ℂ (Fin 2)) 2) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  exact ⟨⟨b, b.orthonormal.linearIndependent⟩⟩

end ChemPaperLib.QuantumChemistry.LowdinOrthogonalization
