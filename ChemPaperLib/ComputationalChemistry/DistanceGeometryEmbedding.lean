import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith

/-! # Exact distance geometry and triangle bound propagation

The Gram matrix uses a labelled atom as origin. Bounds refer to distances,
not squared distances. A list of pivots can include repeated visits.
-/

noncomputable section

namespace ChemPaperLib.ComputationalChemistry.DistanceGeometryEmbedding

open Matrix
open scoped BigOperators RealInnerProductSpace

variable {ι : Type*}

abbrev Point := EuclideanSpace ℝ (Fin 3)

def distances {E : Type*} [PseudoMetricSpace E] (p : ι → E) : Matrix ι ι ℝ :=
  Matrix.of fun i j => dist (p i) (p j)

/-- Polarization of squared distances from a chosen origin. -/
def anchoredGram (D : Matrix ι ι ℝ) (o : ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (D i o ^ 2 + D j o ^ 2 - D i j ^ 2) / 2

def Realizable (D : Matrix ι ι ℝ) : Prop := ∃ p : ι → Point, distances p = D

theorem anchoredGram_distances {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ι → E) (o : ι) :
    anchoredGram (distances p) o = gram ℝ (fun i => p i - p o) := by
  ext i j
  change (dist (p i) (p o) ^ 2 + dist (p j) (p o) ^ 2 - dist (p i) (p j) ^ 2) / 2 = _
  simp only [dist_eq_norm, gram_apply]
  have h := norm_sub_sq_real (p i - p o) (p j - p o)
  rw [sub_sub_sub_cancel_right] at h
  linarith

theorem squared_distance_from_gram (D : Matrix ι ι ℝ) (o : ι) (hdiag : ∀ i, D i i = 0)
    (i j : ι) :
    D i j ^ 2 = anchoredGram D o i i + anchoredGram D o j j - 2 * anchoredGram D o i j := by
  simp [anchoredGram, hdiag]
  ring

theorem gram_rank_le_three [Fintype ι] (p : ι → Point) : (gram ℝ p).rank ≤ 3 := by
  let A : Matrix (Fin 3) ι ℝ := of fun k i => p i k
  have hf : gram ℝ p = Aᵀ * A := by
    ext i j
    simp [A, EuclideanSpace.inner_eq_star_dotProduct, Matrix.mul_apply, dotProduct, mul_comm]
  rw [hf, rank_transpose_mul_self]
  simpa using A.rank_le_card_height

/-- Square-root eigenvalue coordinates, padded to three dimensions. -/
theorem exists_configuration_of_psd_rank [Fintype ι] {G : Matrix ι ι ℝ}
    (h : G.PosSemidef) (hr : G.rank ≤ 3) : ∃ p : ι → Point, gram ℝ p = G := by
  classical
  let ev := h.isHermitian.eigenvalues
  let U : Matrix ι ι ℝ := h.isHermitian.eigenvectorUnitary
  let S := {k : ι // ev k ≠ 0}
  obtain ⟨e⟩ : Nonempty (S ↪ Fin 3) := Function.Embedding.nonempty_of_card_le (by
    simpa only [S, ev, ← h.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_fin] using hr)
  let v (i : ι) : EuclideanSpace ℝ S :=
    WithLp.toLp 2 fun k => Real.sqrt (ev k.val) * U i k.val
  let embed := LinearIsometry.piLpExtendByZero 2 ℝ ℝ e
  refine ⟨fun i => embed (v i), ?_⟩
  ext i j
  rw [gram_apply, embed.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
  have hentry := congrArg (fun M : Matrix ι ι ℝ => M i j) h.isHermitian.spectral_theorem
  have spectral : G i j = ∑ k, U i k * ev k * U j k := by
    rw [Unitary.conjStarAlgAut_apply] at hentry
    change G i j = (U * diagonal ev * Uᴴ : Matrix ι ι ℝ) i j at hentry
    rw [Matrix.mul_apply] at hentry
    simpa only [Matrix.mul_diagonal, conjTranspose_apply, star_trivial] using hentry
  rw [spectral]
  change (∑ k : S, (Real.sqrt (ev k.val) * U j k.val) *
      (Real.sqrt (ev k.val) * U i k.val)) = _
  calc
    _ = ∑ k : S, U i k.val * ev k.val * U j k.val := by
      apply Finset.sum_congr rfl
      intro k _
      have hs := Real.sq_sqrt (h.eigenvalues_nonneg k.val)
      change Real.sqrt (ev k.val) ^ 2 = ev k.val at hs
      calc
        _ = U i k.val * (Real.sqrt (ev k.val)) ^ 2 * U j k.val := by ring
        _ = _ := by rw [hs]
    _ = _ := by
      have hz : ∀ k : {k : ι // ¬ ev k ≠ 0}, ev k.val = 0 := fun k => not_ne_iff.mp k.property
      simpa only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero] using
        Fintype.sum_subtype_add_sum_subtype (fun k => ev k ≠ 0) (fun k => U i k * ev k * U j k)

theorem realizable_iff_gram [Fintype ι] (D : Matrix ι ι ℝ) (o : ι)
    (hdiag : ∀ i, D i i = 0) (hn : ∀ i j, 0 ≤ D i j) :
    Realizable D ↔ (anchoredGram D o).PosSemidef ∧ (anchoredGram D o).rank ≤ 3 := by
  constructor
  · rintro ⟨p, rfl⟩
    rw [anchoredGram_distances]
    exact ⟨posSemidef_gram _ _, gram_rank_le_three _⟩
  · rintro ⟨hp, hr⟩
    obtain ⟨p, he⟩ := exists_configuration_of_psd_rank hp hr
    refine ⟨p, Matrix.ext fun i j => ?_⟩
    have hs := squared_distance_from_gram D o hdiag i j
    rw [← he] at hs
    simp only [gram_apply, real_inner_self_eq_norm_sq] at hs
    change dist (p i) (p j) = D i j
    have hdist := dist_nonneg (x := p i) (y := p j)
    rw [dist_eq_norm] at hdist ⊢
    nlinarith [norm_sub_sq_real (p i) (p j), hn i j]

/-- The all-origins criterion also covers an empty atom set. -/
theorem realizable_iff_all_origins [Fintype ι] (D : Matrix ι ι ℝ)
    (hdiag : ∀ i, D i i = 0) (hn : ∀ i j, 0 ≤ D i j) :
    Realizable D ↔ ∀ o, (anchoredGram D o).PosSemidef ∧ (anchoredGram D o).rank ≤ 3 := by
  constructor
  · exact fun h o => (realizable_iff_gram D o hdiag hn).mp h
  · intro h
    cases isEmpty_or_nonempty ι with
    | inl h0 => exact ⟨fun _ => 0, Matrix.ext fun i => isEmptyElim i⟩
    | inr h1 =>
      obtain ⟨o⟩ := h1
      exact (realizable_iff_gram D o hdiag hn).mpr (h o)

structure Bounds (ι : Type*) where
  lower : Matrix ι ι ℝ
  upper : Matrix ι ι ℝ

def Compatible {E : Type*} [PseudoMetricSpace E] (B : Bounds ι) (p : ι → E) : Prop :=
  ∀ i j, B.lower i j ≤ dist (p i) (p j) ∧ dist (p i) (p j) ≤ B.upper i j

/-- One simultaneous triangle update. The orientations also allow directed input bounds. -/
def smoothStep (B : Bounds ι) (k : ι) : Bounds ι where
  lower := of fun i j => max (B.lower i j)
    (max (B.lower i k - B.upper j k) (B.lower k j - B.upper k i))
  upper := of fun i j => min (B.upper i j) (B.upper i k + B.upper k j)

def smooth (B : Bounds ι) (pivots : List ι) : Bounds ι := pivots.foldl smoothStep B

theorem smoothStep_tightens (B : Bounds ι) (k i j : ι) :
    B.lower i j ≤ (smoothStep B k).lower i j ∧ (smoothStep B k).upper i j ≤ B.upper i j :=
  ⟨le_max_left _ _, min_le_left _ _⟩

theorem smoothStep_triangle_bounds (B : Bounds ι) (k i j : ι) :
    (smoothStep B k).upper i j ≤ B.upper i k + B.upper k j ∧
    B.lower i k - B.upper j k ≤ (smoothStep B k).lower i j ∧
    B.lower k j - B.upper k i ≤ (smoothStep B k).lower i j :=
  ⟨min_le_right _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

theorem smoothStep_preserves {E : Type*} [PseudoMetricSpace E] {B : Bounds ι} {p : ι → E}
    (h : Compatible B p) (k : ι) : Compatible (smoothStep B k) p := by
  intro i j
  refine ⟨max_le (h i j).1 (max_le ?_ ?_), le_min (h i j).2 ?_⟩
  · change B.lower i k - B.upper j k ≤ dist (p i) (p j)
    linarith [(h i k).1, (h j k).2, dist_triangle (p i) (p j) (p k)]
  · change B.lower k j - B.upper k i ≤ dist (p i) (p j)
    linarith [(h k j).1, (h k i).2, dist_triangle (p k) (p i) (p j)]
  · exact (dist_triangle _ (p k) _).trans (add_le_add (h i k).2 (h k j).2)

theorem smooth_tightens (B : Bounds ι) (pivots : List ι) (i j : ι) :
    B.lower i j ≤ (smooth B pivots).lower i j ∧ (smooth B pivots).upper i j ≤ B.upper i j := by
  induction pivots generalizing B with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons k ks ih =>
    obtain ⟨hl, hu⟩ := smoothStep_tightens B k i j
    obtain ⟨hl', hu'⟩ := ih (smoothStep B k)
    exact ⟨hl.trans hl', hu'.trans hu⟩

theorem smooth_compatible_iff {E : Type*} [PseudoMetricSpace E] (B : Bounds ι) (p : ι → E)
    (pivots : List ι) : Compatible (smooth B pivots) p ↔ Compatible B p := by
  constructor
  · intro h i j
    obtain ⟨hl, hu⟩ := smooth_tightens B pivots i j
    exact ⟨hl.trans (h i j).1, (h i j).2.trans hu⟩
  · intro h
    induction pivots generalizing B with
    | nil => exact h
    | cons k ks ih => exact ih _ (smoothStep_preserves h k)

theorem smooth_intervals_nonempty {E : Type*} [PseudoMetricSpace E] {B : Bounds ι} {p : ι → E}
    (h : Compatible B p) (pivots : List ι) (i j : ι) :
    (smooth B pivots).lower i j ≤ (smooth B pivots).upper i j := by
  obtain ⟨hl, hu⟩ := ((smooth_compatible_iff B p pivots).mpr h) i j
  exact hl.trans hu

private def UpperTriangleAt (B : Bounds ι) (k : ι) : Prop :=
  ∀ i j, B.upper i j ≤ B.upper i k + B.upper k j

private theorem step_triangle_at {B : Bounds ι} (hn : ∀ i j, 0 ≤ B.upper i j) (k : ι) :
    UpperTriangleAt (smoothStep B k) k := by
  intro i j
  simp [smoothStep, hn]

private theorem step_keeps_triangle {B : Bounds ι} (hn : ∀ i j, 0 ≤ B.upper i j)
    {k : ι} (hk : UpperTriangleAt B k) (l : ι) : UpperTriangleAt (smoothStep B l) k := by
  intro i j
  let u := B.upper
  change min (u i j) (u i l + u l j) ≤
    min (u i k) (u i l + u l k) + min (u k j) (u k l + u l j)
  have hd := min_le_left (u i j) (u i l + u l j)
  have hv := min_le_right (u i j) (u i l + u l j)
  have hil : u i l ≤ u i k + u k l := hk i l
  have hlj : u l j ≤ u l k + u k j := hk l j
  have hlk : 0 ≤ u l k := hn l k
  have hkl : 0 ≤ u k l := hn k l
  simp only [← min_add_add_right, ← min_add_add_left, le_min_iff]
  exact ⟨⟨hd.trans (hk i j), by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- After a sweep, every visited pivot satisfies the triangle inequality in the final matrix. -/
theorem smooth_upper_triangle (B : Bounds ι) (hn : ∀ i j, 0 ≤ B.upper i j)
    (pivots : List ι) {k : ι} (hk : k ∈ pivots) (i j : ι) :
    (smooth B pivots).upper i j ≤ (smooth B pivots).upper i k + (smooth B pivots).upper k j := by
  suffices ∀ (C : Bounds ι), (∀ a b, 0 ≤ C.upper a b) →
      k ∈ pivots ∨ UpperTriangleAt C k → UpperTriangleAt (smooth C pivots) k by
    exact this B hn (Or.inl hk) i j
  clear hk
  induction pivots with
  | nil => simp [smooth]
  | cons l ls ih =>
    intro C hc h
    apply ih (smoothStep C l) (fun a b =>
      le_min (hc a b) (add_nonneg (hc a l) (hc l b)))
    rcases h with hmem | hprev
    · rcases List.mem_cons.mp hmem with rfl | hls
      · exact Or.inr (step_triangle_at hc _)
      · exact Or.inl hls
    · exact Or.inr (step_keeps_triangle hc hprev l)

/-- Three collinear atoms refute tightening an upper bound by two lower bounds. -/
theorem lower_sum_counterexample :
    ∃ (p : Fin 3 → Point) (B : Bounds (Fin 3)), Compatible B p ∧
      dist (p 0) (p 1) = 1 ∧ dist (p 1) (p 2) = 1 ∧ dist (p 0) (p 2) = 2 ∧
      B.lower 0 1 + B.lower 1 2 < dist (p 0) (p 2) ∧
      B.lower 0 1 + B.lower 1 2 < B.upper 0 2 := by
  let p (i : Fin 3) : Point := PiLp.single 2 0 (i.val : ℝ)
  refine ⟨p, ⟨0, distances p⟩, fun i j => ⟨dist_nonneg, le_rfl⟩, ?_⟩
  simp [p, distances, PiLp.dist_single_same, Real.dist_eq]
  norm_num

/-- All triangles can hold for exact bounds whose distances need four dimensions. -/
theorem triangle_bounds_do_not_certify_three_dimensions :
    ∃ D : Matrix (Option (Fin 4)) (Option (Fin 4)) ℝ,
      (∀ i j, 0 ≤ D i j) ∧ (∀ i, D i i = 0) ∧ (∀ i j, D i j = D j i) ∧
      (∀ i k j, D i j ≤ D i k + D k j) ∧ ¬ Realizable D := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let p : Option (Fin 4) → EuclideanSpace ℝ (Fin 4) := Option.elim' 0 b
  refine ⟨distances p, fun i j => dist_nonneg (x := p i) (y := p j),
    fun i => dist_self (p i), fun i j => dist_comm (p i) (p j),
    fun i k j => dist_triangle (p i) (p k) (p j), ?_⟩
  intro hp
  have hr := ((realizable_iff_gram (distances p) none (fun i => dist_self (p i))
    (fun i j => dist_nonneg (x := p i) (y := p j))).mp hp).2
  have hsub := (anchoredGram (distances p) none).rank_submatrix_le
    (some : Fin 4 → Option (Fin 4)) some
  have hid : (anchoredGram (distances p) none).submatrix some some = 1 := by
    rw [anchoredGram_distances]
    ext i j
    change inner ℝ (b i - 0) (b j - 0) = _
    rw [sub_zero, sub_zero, orthonormal_iff_ite.mp b.orthonormal, Matrix.one_apply]
  rw [hid, Matrix.rank_one, Fintype.card_fin] at hsub
  omega

/-- Data supplied by an exact distance model and its experimental intervals. -/
structure ModelAssumptions [Fintype ι] (D : Matrix ι ι ℝ) (B : Bounds ι) (o : ι) : Prop where
  diagonal_zero : ∀ i, D i i = 0
  nonnegative : ∀ i j, 0 ≤ D i j
  positive_semidefinite : (anchoredGram D o).PosSemidef
  rank_bound : (anchoredGram D o).rank ≤ 3
  enclosed : ∀ i j, B.lower i j ≤ D i j ∧ D i j ≤ B.upper i j

private theorem exact_configuration_model [Fintype ι] (p : ι → Point) (o : ι) :
    ModelAssumptions (distances p) ⟨distances p, distances p⟩ o := by
  constructor
  · exact fun i => dist_self (p i)
  · exact fun i j => dist_nonneg (x := p i) (y := p j)
  · rw [anchoredGram_distances]; exact posSemidef_gram _ _
  · rw [anchoredGram_distances]; exact gram_rank_le_three _
  · exact fun _ _ => ⟨le_rfl, le_rfl⟩

theorem modelAssumptions_bridge [Fintype ι] {D : Matrix ι ι ℝ} {B : Bounds ι} {o : ι}
    (h : ModelAssumptions D B o) (pivots : List ι) :
    ∃ p : ι → Point, distances p = D ∧ Compatible (smooth B pivots) p := by
  obtain ⟨p, hp⟩ := (realizable_iff_gram D o h.diagonal_zero h.nonnegative).mpr
    ⟨h.positive_semidefinite, h.rank_bound⟩
  refine ⟨p, hp, (smooth_compatible_iff B p pivots).mpr ?_⟩
  intro i j
  change B.lower i j ≤ distances p i j ∧ distances p i j ≤ B.upper i j
  rw [hp]
  exact h.enclosed i j

end ChemPaperLib.ComputationalChemistry.DistanceGeometryEmbedding

end

namespace ChemPaperLib.ComputationalChemistry.DistanceGeometryEmbedding

theorem modelAssumptions_nonempty :
    ∃ (D : Matrix Unit Unit ℝ) (B : Bounds Unit), Nonempty (ModelAssumptions D B ()) :=
  ⟨_, _, ⟨exact_configuration_model (fun _ : Unit => (0 : Point)) ()⟩⟩

end ChemPaperLib.ComputationalChemistry.DistanceGeometryEmbedding
