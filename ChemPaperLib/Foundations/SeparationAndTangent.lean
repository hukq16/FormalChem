import ChemPaperLib.Foundations.JensenConvexity
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Separation, supporting hyperplanes and Gibbs tangents

Projection gives a separator with an explicit gap in Euclidean coordinates.
Limits of normalized separators yield support even for sets with empty interior.
On the real line, left and right secants bound the possible supporting slopes.
Two contacts with the same supporting line determine an affine coexistence segment.
-/

namespace ChemPaperLib.Foundations.SeparationAndTangent

open Set Filter
open scoped Topology InnerProductSpace

noncomputable section

section Projection

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Set V}

/-- A closest point gives a normal, and the squared distance is its separation gap. -/
theorem exists_projection_normal (hc : Convex ℝ K) (hk : IsClosed K) (hne : K.Nonempty) (x : V) :
    ∃ p ∈ K, ‖x - p‖ = (⨅ y : K, ‖x - y‖) ∧
      (∀ y ∈ K, ⟪x - p, y⟫_ℝ ≤ ⟪x - p, p⟫_ℝ) ∧
      ⟪x - p, x⟫_ℝ - ⟪x - p, p⟫_ℝ = ‖x - p‖ ^ 2 := by
  obtain ⟨p, hp, hdist⟩ := hk.exists_infDist_eq_dist hne x
  refine ⟨p, hp, ?_, fun y hy => ?_, ?_⟩
  · simpa only [Metric.infDist_eq_iInf, dist_eq_norm] using hdist.symm
  · rw [← sub_nonpos, ← inner_sub_right]
    by_contra! hpos
    obtain ⟨r, hr, hsmall⟩ := exists_pos_mul_lt hpos (‖y - p‖ ^ 2)
    let t := min 1 r
    have ht : 0 < t := lt_min zero_lt_one hr
    have hstep : ‖y - p‖ ^ 2 * t < ⟪x - p, y - p⟫_ℝ :=
      (mul_le_mul_of_nonneg_left (min_le_right 1 r) (sq_nonneg _)).trans_lt hsmall
    have hz := hc hp hy (sub_nonneg.mpr (min_le_left 1 r)) ht.le (show 1 - t + t = 1 by ring)
    have hmin := Metric.infDist_le_dist_of_mem (x := x) hz
    rw [hdist, dist_eq_norm, dist_eq_norm,
      show x - ((1 - t) • p + t • y) = (x - p) - t • (y - p) by module] at hmin
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hmin 2
    rw [norm_sub_sq_real (x - p) (t • (y - p)), real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht.le] at hsq
    nlinarith only [hsq, mul_lt_mul_of_pos_right hstep ht, mul_pos hpos ht]
  · rw [← inner_sub_right, real_inner_self_eq_norm_sq]

end Projection

section Separation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Set E} {x : E}

private theorem separate_nonempty (hc : Convex ℝ K) (hk : IsClosed K) (hne : K.Nonempty)
    (hx : x ∉ K) : ∃ L : E →L[ℝ] ℝ, ∃ b : ℝ, (∀ y ∈ K, L y ≤ b) ∧ b < L x := by
  let e := toEuclidean (E := E)
  obtain ⟨p, hp, _, hsupport, hgap⟩ :=
    exists_projection_normal (hc.linear_image e.toLinearMap) (e.isClosed_image.mpr hk)
      (hne.image e) (e x)
  have hxp : e x ≠ p := by
    rintro rfl
    exact hx (e.injective.mem_set_image.mp hp)
  let L := (innerSL ℝ (e x - p)).comp e.toContinuousLinearMap
  refine ⟨L, ⟪e x - p, p⟫_ℝ, fun y hy => hsupport _ ⟨y, hy, rfl⟩, ?_⟩
  change ⟪e x - p, p⟫_ℝ < ⟪e x - p, e x⟫_ℝ
  linarith [sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxp))]

/-- A threshold strictly separates an exterior point on both sides. The functional is
nonzero whenever the ambient space is nontrivial, including for the empty set. -/
theorem strict_separation_closed_point (hc : Convex ℝ K) (hk : IsClosed K) (hx : x ∉ K) :
    ∃ L : E →L[ℝ] ℝ, ∃ a : ℝ, (Nontrivial E → L ≠ 0) ∧
      (∀ y ∈ K, L y < a) ∧ a < L x := by
  by_cases hn : Nontrivial E
  · let := hn
    obtain ⟨T, hT, hcT, hkT, hKT, hxT⟩ :
        ∃ T : Set E, T.Nonempty ∧ Convex ℝ T ∧ IsClosed T ∧ K ⊆ T ∧ x ∉ T := by
      rcases K.eq_empty_or_nonempty with rfl | hne
      · obtain ⟨z, hz⟩ := exists_ne x
        exact ⟨{z}, singleton_nonempty _, convex_singleton _, isClosed_singleton,
          empty_subset _, fun h => hz (mem_singleton_iff.mp h).symm⟩
      · exact ⟨K, hne, hc, hk, Subset.rfl, hx⟩
    obtain ⟨L, b, hb, hbx⟩ := separate_nonempty hcT hkT hT hxT
    obtain ⟨a, hba, hax⟩ := exists_between hbx
    refine ⟨L, a, ?_, fun y hy => (hb y (hKT hy)).trans_lt hba, hax⟩
    rintro _ rfl
    obtain ⟨y, hy⟩ := hT
    exact (not_lt_of_ge (hb y hy)) hbx
  · have := not_nontrivial_iff_subsingleton.mp hn
    refine ⟨0, -1, fun h => (hn h).elim, ?_, by simp⟩
    exact fun y hy => (hx (Subsingleton.elim y x ▸ hy)).elim

/-- Closed convex sets are exactly the intersections of their containing closed halfspaces. -/
theorem mem_iff_all_containing_halfspaces (hc : Convex ℝ K) (hk : IsClosed K) :
    x ∈ K ↔ ∀ (L : E →L[ℝ] ℝ) (a : ℝ), (∀ y ∈ K, L y ≤ a) → L x ≤ a := by
  refine ⟨fun hx L a h => h x hx, fun h => ?_⟩
  by_contra hx
  obtain ⟨L, a, _, hK, hax⟩ := strict_separation_closed_point hc hk hx
  exact hax.not_ge (h L a fun y hy => (hK y hy).le)

/-- Taking the closure preserves the interior of any finite-dimensional convex set. -/
theorem convex_interior_closure (hc : Convex ℝ K) : interior (closure K) = interior K := by
  by_cases hi : (interior K).Nonempty
  · exact hc.interior_closure_eq_interior_of_nonempty_interior hi
  have hspan : affineSpan ℝ (closure K) ≤ affineSpan ℝ K :=
    affineSpan_le.mpr (closure_minimal (subset_affineSpan ℝ K)
      (affineSpan ℝ K).isClosed_of_finiteDimensional)
  apply subset_antisymm _ (interior_mono subset_closure)
  intro y hy
  exact (hi (hc.interior_nonempty_iff_affineSpan_eq_top.mpr (top_unique
    ((hc.closure.interior_nonempty_iff_affineSpan_eq_top.mp ⟨y, hy⟩) ▸ hspan)))).elim

/-- At a boundary point there is a unit functional supporting the entire closure.
The set itself may be nonclosed or have empty interior. -/
theorem supporting_hyperplane_at_frontier (hc : Convex ℝ K) (hx : x ∈ frontier K) :
    ∃ L : E →L[ℝ] ℝ, ‖L‖ = 1 ∧ ∀ y ∈ closure K, L y ≤ L x := by
  have hxK : x ∈ closure K := hx.1
  have hcx : x ∈ closure (closure K)ᶜ := by
    rw [closure_compl, convex_interior_closure hc]
    exact hx.2
  obtain ⟨u, hu, hulim⟩ := mem_closure_iff_seq_limit.mp hcx
  have hunit (n : ℕ) : ∃ L : E →L[ℝ] ℝ, ‖L‖ = 1 ∧ ∀ y ∈ closure K, L y ≤ L (u n) := by
    obtain ⟨L, b, hb, hbu⟩ := separate_nonempty hc.closure isClosed_closure ⟨x, hxK⟩ (hu n)
    have hne : L ≠ 0 := by
      rintro rfl
      exact (not_lt_of_ge (hb x hxK)) hbu
    refine ⟨‖L‖⁻¹ • L, norm_smul_inv_norm (𝕜 := ℝ) hne, fun y hy => ?_⟩
    exact mul_le_mul_of_nonneg_left ((hb y hy).trans hbu.le) (inv_nonneg.mpr (norm_nonneg L))
  choose L hnorm hle using hunit
  obtain ⟨P, hP, k, hk, hlim⟩ := (isCompact_sphere (0 : E →L[ℝ] ℝ) 1).tendsto_subseq
    (fun n => (mem_sphere_zero_iff_norm).mpr (hnorm n))
  refine ⟨P, mem_sphere_zero_iff_norm.mp hP, fun y hy => ?_⟩
  have eval : Continuous (fun q : (E →L[ℝ] ℝ) × E => q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  exact le_of_tendsto_of_tendsto
    (eval.continuousAt.tendsto.comp (hlim.prodMk_nhds (tendsto_const_nhds (x := y))))
    (eval.continuousAt.tendsto.comp (hlim.prodMk_nhds (hulim.comp hk.tendsto_atTop)))
    (Eventually.of_forall fun n => hle (k n) y hy)

end Separation

section Tangents

variable {D : Set ℝ} {f : ℝ → ℝ} {x y m : ℝ}

/-- Secants on the left bound a supporting slope from below; those on the right
bound it from above. This equivalence also applies at endpoints. -/
theorem supporting_slope_iff_secant_bounds :
    (∀ z ∈ D, f x + m * (z - x) ≤ f z) ↔
      (∀ z ∈ D, z < x → slope f z x ≤ m) ∧
      (∀ z ∈ D, x < z → m ≤ slope f x z) := by
  constructor
  · intro h
    constructor
    · intro z hz hzx
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hzx)]
      linarith [h z hz, mul_sub m z x, mul_sub m x z]
    · intro z hz hxz
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxz)]
      linarith [h z hz]
  · rintro ⟨hl, hr⟩ z hz
    rcases lt_trichotomy z x with hzx | rfl | hxz
    · have h := hl z hz hzx
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hzx)] at h
      linarith [mul_sub m x z, mul_sub m z x]
    · simp
    · have h := hr z hz hxz
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxz)] at h
      linarith

/-- Exact existence criterion on an arbitrary convex domain, including its endpoints. -/
theorem exists_supporting_slope_iff_bounded_secants (hf : ConvexOn ℝ D f) :
    (∃ m : ℝ, ∀ z ∈ D, f x + m * (z - x) ≤ f z) ↔
      BddAbove ((fun z => slope f z x) '' (D ∩ Iio x)) ∧
      BddBelow (slope f x '' (D ∩ Ioi x)) := by
  let A := (fun z => slope f z x) '' (D ∩ Iio x)
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨hl, hr⟩ := supporting_slope_iff_secant_bounds.mp hm
    refine ⟨⟨m, ?_⟩, ⟨m, ?_⟩⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact hl z hz.1 hz.2
    · rintro _ ⟨z, hz, rfl⟩
      exact hr z hz.1 hz.2
  · rintro ⟨hA, b, hb⟩
    by_cases hne : A.Nonempty
    · refine ⟨sSup A, supporting_slope_iff_secant_bounds.mpr ⟨?_, ?_⟩⟩
      · exact fun z hz hzx => le_csSup hA ⟨z, ⟨hz, hzx⟩, rfl⟩
      · intro z hz hxz
        apply csSup_le hne
        rintro _ ⟨w, hw, rfl⟩
        simpa only [slope_def_field] using hf.slope_mono_adjacent hw.1 hz hw.2 hxz
    · refine ⟨b, supporting_slope_iff_secant_bounds.mpr ⟨?_, ?_⟩⟩
      · exact fun z hz hzx => (hne ⟨_, z, ⟨hz, hzx⟩, rfl⟩).elim
      · exact fun z hz hxz => hb ⟨z, ⟨hz, hxz⟩, rfl⟩

/-- Interior points have supporting lines even when a derivative does not exist. -/
theorem exists_supporting_slope_at_interior (hf : ConvexOn ℝ D f) (hx : x ∈ interior D) :
    ∃ m : ℝ, ∀ z ∈ D, f x + m * (z - x) ≤ f z := by
  obtain ⟨a, hax, ha⟩ : ∃ a, a < x ∧ a ∈ D := Eventually.exists_lt (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨b, hxb, hb⟩ : ∃ b, x < b ∧ b ∈ D := Eventually.exists_gt (mem_interior_iff_mem_nhds.mp hx)
  apply (exists_supporting_slope_iff_bounded_secants hf).mpr
  constructor
  · refine ⟨slope f x b, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simpa only [slope_def_field] using hf.slope_mono_adjacent hz.1 hb hz.2 hxb
  · refine ⟨slope f a x, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simpa only [slope_def_field] using hf.slope_mono_adjacent ha hz.1 hax hz.2

/-- A derivative relative to the domain gives a tangent below the whole graph,
with equality at the contact point. -/
theorem tangent_line_bounds_and_touches (hf : ConvexOn ℝ D f) (hx : x ∈ D)
    (hd : HasDerivWithinAt f m D x) :
    (∀ z ∈ D, f x + m * (z - x) ≤ f z) ∧ f x + m * (x - x) = f x := by
  refine ⟨supporting_slope_iff_secant_bounds.mpr ⟨?_, ?_⟩, by simp⟩
  · exact fun z hz hzx => hf.slope_le_of_hasDerivWithinAt hz hx hzx hd
  · exact fun z hz hxz => hf.le_slope_of_hasDerivWithinAt hx hz hxz hd

/-- At a differentiable interior contact, the supporting slope is unique. -/
theorem supporting_slope_eq_derivative (hx : x ∈ interior D) {d : ℝ} (hd : HasDerivAt f d x)
    (hm : ∀ z ∈ D, f x + m * (z - x) ≤ f z) : m = d := by
  have hmin : IsMinOn (fun z => f z - m * z) D x := by
    intro z hz
    change f x - m * x ≤ f z - m * z
    linarith [hm z hz, mul_sub m z x]
  have hzero := (hmin.isLocalMin (mem_interior_iff_mem_nhds.mp hx)).deriv_eq_zero
  have hder := hd.sub ((hasDerivAt_id x).const_mul m)
  have hder' : deriv (fun z => f z - m * z) x = d - m * 1 := hder.deriv
  linarith

/-- Supporting slopes at ordered contacts bound the slope of the joining chord. -/
theorem supporting_slopes_bound_chord (hx : x ∈ D) (hy : y ∈ D) (hxy : x < y)
    {n : ℝ} (hm : ∀ z ∈ D, f x + m * (z - x) ≤ f z)
    (hn : ∀ z ∈ D, f y + n * (z - y) ≤ f z) :
    m ≤ slope f x y ∧ slope f x y ≤ n :=
  ⟨(supporting_slope_iff_secant_bounds.mp hm).2 y hy hxy,
    (supporting_slope_iff_secant_bounds.mp hn).1 x hx hxy⟩

/-- A common tangent at distinct contacts has the coexistence chord's slope. -/
theorem common_tangent_slope_eq_chord (hx : x ∈ D) (hy : y ∈ D) (hxy : x < y)
    (hm : ∀ z ∈ D, f x + m * (z - x) ≤ f z)
    (hn : ∀ z ∈ D, f y + m * (z - y) ≤ f z) : m = slope f x y := by
  obtain ⟨hl, hr⟩ := supporting_slopes_bound_chord hx hy hxy hm hn
  exact hl.antisymm hr

/-- If a supporting line makes a second contact, every intermediate composition
lies on the same line and attains the two-phase mixture energy. -/
theorem common_tangent_affine_on_mixtures (hf : ConvexOn ℝ D f) (hx : x ∈ D) (hy : y ∈ D)
    (hm : ∀ z ∈ D, f x + m * (z - x) ≤ f z) (htouch : f y = f x + m * (y - x))
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    f ((1 - t) * x + t * y) = (1 - t) * f x + t * f y := by
  apply le_antisymm (JensenConvexity.secant_bound hf hx hy ht.1 ht.2)
  have hz := hf.1 hx hy (sub_nonneg.mpr ht.2) ht.1 (show 1 - t + t = 1 by ring)
  have h := hm _ hz
  simp only [smul_eq_mul] at h
  rw [htouch]
  linarith only [h, show (1 - t) * f x + t * (f x + m * (y - x)) =
    f x + m * ((1 - t) * x + t * y - x) by ring]

/-- Equal slopes and intercepts for two convex phase potentials yield one lower
bound for all mixtures, with equality for mixtures of the two contact states. -/
theorem gibbs_two_phase_common_tangent {D' : Set ℝ} {g : ℝ → ℝ}
    (hf : ConvexOn ℝ D f) (hg : ConvexOn ℝ D' g) (hx : x ∈ D) (hy : y ∈ D')
    (hd : HasDerivWithinAt f m D x) (he : HasDerivWithinAt g m D' y)
    (hi : f x - m * x = g y - m * y) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (∀ a ∈ D, ∀ b ∈ D', f x + m * ((1 - t) * a + t * b - x) ≤
      (1 - t) * f a + t * g b) ∧
    f x + m * ((1 - t) * x + t * y - x) = (1 - t) * f x + t * g y := by
  have intercept : g y = f x + m * (y - x) := by linarith [mul_sub m y x]
  constructor
  · intro a ha b hb
    have h := add_le_add
      (mul_le_mul_of_nonneg_left ((tangent_line_bounds_and_touches hf hx hd).1 a ha)
        (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left ((tangent_line_bounds_and_touches hg hy he).1 b hb) ht.1)
    rw [intercept] at h
    convert h using 1
    ring
  · rw [intercept]
    ring

/-- A continuous convex potential can have only vertical support at an endpoint:
the negative square root has no finite supporting slope at zero. -/
theorem neg_sqrt_endpoint_no_supporting_slope :
    ConvexOn ℝ (Ici 0) (fun z : ℝ => -Real.sqrt z) ∧
    Continuous (fun z : ℝ => -Real.sqrt z) ∧
    ¬ ∃ m : ℝ, ∀ z ∈ Ici (0 : ℝ), -Real.sqrt 0 + m * (z - 0) ≤ -Real.sqrt z := by
  refine ⟨Real.strictConcaveOn_sqrt.concaveOn.neg, Real.continuous_sqrt.neg, ?_⟩
  rintro ⟨m, hm⟩
  obtain ⟨u, hu, hmu⟩ := exists_pos_mul_lt (zero_lt_one : (0 : ℝ) < 1) (-m)
  have h := hm (u ^ 2) (sq_nonneg u)
  rw [Real.sqrt_zero, Real.sqrt_sq hu.le] at h
  nlinarith [mul_lt_mul_of_pos_right hmu hu]

end Tangents

/-- Two interior compositions of a convex Gibbs energy on its composition domain. -/
structure ModelAssumptions where
  domain : Set ℝ
  energy : ℝ → ℝ
  left : ℝ
  right : ℝ
  convexEnergy : ConvexOn ℝ domain energy
  leftInterior : left ∈ interior domain
  rightInterior : right ∈ interior domain
  ordered : left < right

private theorem quadratic_model_exists : Nonempty ModelAssumptions :=
  ⟨⟨univ, fun z => z ^ 2, 0, 1, JensenConvexity.convex_sq, by simp, by simp, zero_lt_one⟩⟩

/-- Two interior Gibbs states have supporting slopes bracketing their chord slope. -/
theorem modelAssumptions_bridge (M : ModelAssumptions) :
    ∃ m n : ℝ, (∀ z ∈ M.domain, M.energy M.left + m * (z - M.left) ≤ M.energy z) ∧
      (∀ z ∈ M.domain, M.energy M.right + n * (z - M.right) ≤ M.energy z) ∧
      m ≤ slope M.energy M.left M.right ∧ slope M.energy M.left M.right ≤ n := by
  obtain ⟨m, hm⟩ := exists_supporting_slope_at_interior M.convexEnergy M.leftInterior
  obtain ⟨n, hn⟩ := exists_supporting_slope_at_interior M.convexEnergy M.rightInterior
  exact ⟨m, n, hm, hn, supporting_slopes_bound_chord (interior_subset M.leftInterior)
    (interior_subset M.rightInterior) M.ordered hm hn⟩

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  quadratic_model_exists

end ChemPaperLib.Foundations.SeparationAndTangent
