import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic

/-! # Forward invariance and the positive tangent cone

Time is restricted to the interval of existence. The positive tangent cone
uses nonnegative dilations of displacements from the base point.
-/

namespace ChemPaperLib.Dynamics.NagumoTangency

open Set Filter Metric
open scoped Topology NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Set E} {F : E → E} {x y v : E}

/-- All forward solution segments starting in the set stay in it. -/
def PositivelyInvariant (S : Set E) (F : E → E) : Prop :=
  ∀ (T : ℝ), 0 < T → ∀ u : ℝ → E, u 0 ∈ S →
    (∀ t ∈ Icc 0 T, HasDerivWithinAt u (F (u t)) (Icc 0 T) t) →
    MapsTo u (Icc 0 T) S

variable [FiniteDimensional ℝ E]

/-- A local solution exists at every initial point, including boundary points. -/
theorem exists_forward_solution (hF : LocallyLipschitz F) (x : E) :
    ∃ T > (0 : ℝ), ∃ u : ℝ → E, u 0 = x ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt u (F (u t)) (Icc 0 T) t := by
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall x 1) hF.locallyLipschitzOn
  let L : ℝ≥0 := K + ‖F x‖₊ + 1
  have hL : (0 : ℝ) < L := by dsimp [L]; positivity
  let T := (L : ℝ)⁻¹
  have hT : 0 < T := inv_pos.mpr hL
  have hp : IsPicardLindelof (fun _ ↦ F) (⟨0, le_rfl, hT.le⟩ : Icc 0 T) x 1 0 L K := by
    refine IsPicardLindelof.of_time_independent ?_ (by simpa using hK) ?_
    · intro z hz
      have hz' : ‖z - x‖ ≤ 1 := by simpa [mem_closedBall, dist_eq_norm] using hz
      have hk := hK.norm_sub_le (show z ∈ closedBall x 1 by simpa using hz)
        (mem_closedBall_self (by norm_num))
      have h := norm_le_norm_sub_add (F z) (F x)
      dsimp [L]
      nlinarith [mul_le_mul_of_nonneg_left hz' K.coe_nonneg]
    · simp [T, hL.ne']
  exact ⟨T, hT, hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀⟩

omit [FiniteDimensional ℝ E] in
/-- The initial velocity of a feasible right-differentiable arc is contingent. -/
theorem solution_velocity_mem_tangent {u : ℝ → E} {T : ℝ} (hT : 0 < T)
    (hu : HasDerivWithinAt u v (Icc 0 T) 0) (hs : MapsTo u (Icc 0 T) S) :
    v ∈ posTangentConeAt S (u 0) := by
  have hd := hu.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hT)
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)).mp hd
  apply mem_tangentConeAt_of_seq (𝓝[>] (0 : ℝ))
    (fun t ↦ (Real.toNNReal t)⁻¹) (fun t ↦ u t - u 0)
  · simpa using hd.continuousWithinAt.tendsto.sub_const (u 0)
  · filter_upwards [Icc_mem_nhdsGT hT] with t ht using by simpa using hs ht
  · apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp [slope, NNReal.smul_def, Real.toNNReal_of_nonneg ht.le]

theorem tangent_of_invariant (hF : LocallyLipschitz F) (h : PositivelyInvariant S F)
    (hx : x ∈ S) : F x ∈ posTangentConeAt S x := by
  obtain ⟨T, hT, u, hu, hd⟩ := exists_forward_solution hF x
  subst x
  exact solution_velocity_mem_tangent hT (hd 0 ⟨le_rfl, hT.le⟩) (h T hT u hx hd)

omit [FiniteDimensional ℝ E] in
/-- A vector from a nearest point to the query point is a proximal normal. -/
theorem nearest_inner_nonpos (hnear : infDist x S = dist x y)
    (hv : v ∈ posTangentConeAt S y) : ⟪x - y, v⟫ ≤ 0 := by
  have hm : IsMinOn (fun z : E ↦ ‖z - x‖ ^ 2) S y := by
    intro z hz
    have h := infDist_le_dist_of_mem (x := x) hz
    rw [hnear, dist_comm x y, dist_comm x z, dist_eq_norm, dist_eq_norm] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hd := ((hasFDerivAt_id y).sub_const x).norm_sq
  have h := hm.isLocalMinOn.hasFDerivWithinAt_nonneg hd.hasFDerivWithinAt hv
  simp at h
  rwa [inner_sub_left, sub_nonpos]

/-- Proximal normal inequalities suffice even if nearest points are not unique. -/
theorem invariant_of_nearest_inner (hc : IsClosed S) (hF : LocallyLipschitz F)
    (hn : ∀ x y, y ∈ S → infDist x S = dist x y → ⟪x - y, F y⟫ ≤ 0) :
    PositivelyInvariant S F := by
  intro T hT u hu hd
  have hcont : ContinuousOn u (Icc 0 T) := fun t ht ↦ (hd t ht).continuousWithinAt
  obtain ⟨R, hR, hball⟩ := (isCompact_Icc.image_of_continuousOn hcont).isBounded.subset_closedBall_lt
    0 (u 0)
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (u 0) (2 * R)) hF.locallyLipschitzOn
  -- The integrating factor cancels the growth bound for squared distance.
  let w := fun t : ℝ ↦ Real.exp (-(2 * (K : ℝ)) * t)
  let d := fun t ↦ w t * infDist (u t) S ^ 2
  have hw (t : ℝ) : HasDerivAt w (w t * -(2 * (K : ℝ))) t := by
    simpa [w] using ((hasDerivAt_id t).const_mul (-(2 * (K : ℝ)))).exp
  have hwc : Continuous w := continuous_iff_continuousAt.mpr fun t ↦ (hw t).continuousAt
  have hdc : ContinuousOn d (Icc 0 T) :=
    hwc.continuousOn.mul
      (((continuous_infDist_pt S).comp_continuousOn hcont).pow 2)
  have hzero : d 0 ≤ 0 := by simp [d, infDist_zero_of_mem hu]
  have hbound := image_le_of_liminf_slope_right_le_deriv_boundary (B := fun _ ↦ 0)
    (B' := fun _ ↦ 0) hdc hzero continuousOn_const (fun _ _ ↦ hasDerivWithinAt_const ..)
  apply fun t ht ↦ (hc.mem_iff_infDist_zero ⟨u 0, hu⟩).2 ?_
  have h : d t ≤ 0 := by
    apply hbound _ ht
    intro s hs r hr
    obtain ⟨p, hp, heq⟩ := hc.exists_infDist_eq_dist ⟨u 0, hu⟩ (u s)
    have hsR : dist (u s) (u 0) ≤ R := hball ⟨s, Ico_subset_Icc_self hs, rfl⟩
    have hpR : dist (u s) p ≤ R := heq ▸ (infDist_le_dist_of_mem hu).trans hsR
    have hpm : p ∈ closedBall (u 0) (2 * R) := by
      change dist p (u 0) ≤ _
      linarith [dist_triangle_left p (u 0) (u s), dist_comm (u s) p]
    have hum : u s ∈ closedBall (u 0) (2 * R) := by change dist _ _ ≤ _; linarith
    have hk := hK.norm_sub_le hum hpm
    have hn' := hn (u s) p hp heq
    have hi := real_inner_le_norm (u s - p) (F (u s) - F p)
    rw [inner_sub_right] at hi
    have hv : ⟪u s - p, F (u s)⟫ ≤ (K : ℝ) * ‖u s - p‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hk (norm_nonneg (u s - p))]
    -- Holding p fixed gives a differentiable upper bound touching d at s.
    let g := fun z ↦ w z * ‖u z - p‖ ^ 2
    have hdu := (hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
    have hg := (hw s).hasDerivWithinAt.mul ((hdu.sub_const p).norm_sq)
    have hwpos : 0 < w s := Real.exp_pos _
    have hgs : d s = g s := by simp [d, g, heq, dist_eq_norm]
    have hgr := hg.liminf_right_slope_le (r := r) (by
      nlinarith only [hr, mul_le_mul_of_nonneg_left hv hwpos.le])
    apply hgr.mp
    filter_upwards [self_mem_nhdsWithin] with z (hz : s < z) hzr
    apply lt_of_le_of_lt _ hzr
    simp only [slope_def_field, hgs]
    apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hz.le)
    apply sub_le_sub_right
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    change infDist (u z) S ^ 2 ≤ ‖u z - p‖ ^ 2
    rw [← dist_eq_norm]
    exact pow_le_pow_left₀ infDist_nonneg (infDist_le_dist_of_mem hp) 2
  have hwpos : 0 < w t := Real.exp_pos _
  change w t * infDist (u t) S ^ 2 ≤ 0 at h
  nlinarith [nonpos_of_mul_nonpos_right h hwpos]

theorem invariant_iff_boundary_tangent (hc : IsClosed S) (hF : LocallyLipschitz F) :
    PositivelyInvariant S F ↔ ∀ x ∈ frontier S, F x ∈ posTangentConeAt S x := by
  refine ⟨fun h x hx ↦ tangent_of_invariant hF h (hc.frontier_subset hx), fun h ↦ ?_⟩
  apply invariant_of_nearest_inner hc hF
  intro x y hy heq
  apply nearest_inner_nonpos heq
  by_cases hi : y ∈ interior S
  · rw [posTangentConeAt, tangentConeAt_of_mem_nhds (mem_interior_iff_mem_nhds.mp hi)]
    trivial
  · exact h y ⟨subset_closure hy, hi⟩

omit [FiniteDimensional ℝ E] in
/-- At a supporting point every contingent direction lies in the inner half-space. -/
theorem support_nonpos_of_tangent (l : E →L[ℝ] ℝ) (hm : IsMaxOn l S x)
    (hv : v ∈ posTangentConeAt S x) : l v ≤ 0 :=
  hm.isLocalMaxOn.hasFDerivWithinAt_nonpos l.hasFDerivAt.hasFDerivWithinAt hv

omit [FiniteDimensional ℝ E] in
/-- Projection onto a convex set produces a supporting functional. -/
theorem nearest_supports_convex (hcv : Convex ℝ S) (hy : y ∈ S)
    (hnear : infDist x S = dist x y) : IsMaxOn (innerSL ℝ (x - y)) S y := by
  intro z hz
  have ht := sub_mem_posTangentConeAt_of_segment_subset (hcv.segment_subset hy hz)
  have h := nearest_inner_nonpos hnear ht
  change ⟪x - y, z⟫ ≤ ⟪x - y, y⟫
  rwa [inner_sub_right, sub_nonpos] at h

/-- A closed convex set is invariant exactly when all supporting functionals
are nonincreasing in the field direction at their points of support. -/
theorem invariant_iff_support (hc : IsClosed S) (hcv : Convex ℝ S) (hF : LocallyLipschitz F) :
    PositivelyInvariant S F ↔ ∀ x ∈ S, ∀ l : E →L[ℝ] ℝ, IsMaxOn l S x → l (F x) ≤ 0 := by
  refine ⟨fun h x hx l hm ↦ support_nonpos_of_tangent l hm (tangent_of_invariant hF h hx),
    fun h ↦ invariant_of_nearest_inner hc hF ?_⟩
  exact fun x y hy heq ↦ h y hy _ (nearest_supports_convex hcv hy heq)

/-- For a linear field it suffices to check each attained finite support value.
Unbounded sets may have directions in which the support is infinite. -/
theorem linear_invariant_iff_active_support (hc : IsClosed S) (hcv : Convex ℝ S) (A : E →L[ℝ] E) :
    PositivelyInvariant S A ↔ ∀ (l : E →L[ℝ] ℝ), BddAbove (l '' S) →
      ∀ x ∈ S, l x = sSup (l '' S) → l (A x) ≤ 0 := by
  rw [invariant_iff_support hc hcv A.lipschitzWith.locallyLipschitz]
  constructor
  · intro h l hb x hx heq
    apply h x hx l
    intro z hz
    exact heq ▸ le_csSup hb (mem_image_of_mem l hz)
  · intro h x hx l hm
    have hg : IsGreatest (l '' S) (l x) :=
      ⟨mem_image_of_mem l hx, by rintro _ ⟨z, hz, rfl⟩; exact hm hz⟩
    exact h l ⟨l x, hg.2⟩ x hx hg.csSup_eq.symm

variable {ι : Type*} {g : ι → E → ℝ}

/-- The simultaneous nonpositive sublevel set of the given functions. -/
def region (g : ι → E → ℝ) : Set E := {x | ∀ i, g i x ≤ 0}

omit [FiniteDimensional ℝ E] in
theorem active_derivative_nonpos (i : ι) (hi : g i x = 0)
    (hd : DifferentiableAt ℝ (g i) x) (hv : v ∈ posTangentConeAt (region g) x) :
    fderiv ℝ (g i) x v ≤ 0 := by
  have hm : IsMaxOn (g i) (region g) x := fun z hz ↦ hi ▸ hz i
  exact hm.isLocalMaxOn.hasFDerivWithinAt_nonpos hd.hasFDerivAt.hasFDerivWithinAt hv

omit [FiniteDimensional ℝ E] in
/-- Strict linearized feasibility implies feasibility along a short forward ray. -/
theorem feasible_ray_of_strict [Finite ι] (hx : x ∈ region g)
    (hd : ∀ i, DifferentiableAt ℝ (g i) x)
    (hv : ∀ i, g i x = 0 → fderiv ℝ (g i) x v < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ region g := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
  change ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, g i (x + t • v) ≤ 0
  apply Filter.eventually_all.mpr
  intro i
  have h := (hd i).hasFDerivAt
  have hh : HasDerivAt (fun t : ℝ ↦ g i (x + t • v)) (fderiv ℝ (g i) x v) 0 :=
    h.comp_hasDerivAt_of_eq 0 hline (by simp)
  rcases (hx i).lt_or_eq with hi | hi
  · have hi' : g i (x + (0 : ℝ) • v) < 0 := by simpa using hi
    exact ((hh.continuousAt.eventually_lt continuousAt_const hi').filter_mono
      nhdsWithin_le_nhds).mono fun _ ht ↦ ht.le
  · have hneg := hh.hasDerivWithinAt.limsup_slope_le' (s := Ioi 0) (by simp) (hv i hi)
    filter_upwards [hneg, self_mem_nhdsWithin] with t ht (htpos : 0 < t)
    simp only [slope_def_field, zero_smul, add_zero, hi, sub_zero] at ht
    exact (neg_of_div_neg_left ht htpos.le).le

omit [FiniteDimensional ℝ E] in
/-- A common strict descent direction for the active constraints gives the
linearized description of the contingent cone. -/
theorem tangent_iff_active_derivatives [Finite ι] (hx : x ∈ region g)
    (hd : ∀ i, DifferentiableAt ℝ (g i) x)
    (hq : ∃ d : E, ∀ i, g i x = 0 → fderiv ℝ (g i) x d < 0) :
    v ∈ posTangentConeAt (region g) x ↔ ∀ i, g i x = 0 → fderiv ℝ (g i) x v ≤ 0 := by
  refine ⟨fun ht i hi ↦ active_derivative_nonpos i hi (hd i) ht, fun hv ↦ ?_⟩
  obtain ⟨d, hd'⟩ := hq
  have hc : IsClosed (posTangentConeAt (region g) x) := by
    rw [posTangentConeAt, tangentConeAt_eq_biInter_closure]
    exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_closure
  have hlim : Tendsto (fun e : ℝ ↦ v + e • d) (𝓝[>] 0) (𝓝 v) := by
    have h : Continuous (fun e : ℝ ↦ v + e • d) := by fun_prop
    simpa using h.continuousAt.continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  apply hc.mem_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
  apply mem_posTangentConeAt_of_frequently_mem
  apply (feasible_ray_of_strict hx hd ?_).frequently
  intro i hi
  simp only [map_add, map_smul, smul_eq_mul]
  exact add_neg_of_nonpos_of_neg (hv i hi) (mul_neg_of_pos_of_neg he (hd' i hi))

/-- The active-constraint criterion under the Mangasarian-Fromovitz
qualification at each boundary point. Convexity is unnecessary here. -/
theorem invariant_iff_active_derivatives [Finite ι] (hF : LocallyLipschitz F)
    (hd : ∀ i, Differentiable ℝ (g i))
    (hq : ∀ x ∈ frontier (region g), ∃ d : E, ∀ i, g i x = 0 → fderiv ℝ (g i) x d < 0) :
    PositivelyInvariant (region g) F ↔ ∀ x ∈ region g, ∀ i, g i x = 0 →
      fderiv ℝ (g i) x (F x) ≤ 0 := by
  have hc : IsClosed (region g) := by
    have heq : region g = ⋂ i, (g i) ⁻¹' Iic 0 := by ext; simp [region]
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_Iic.preimage (hd i).continuous
  refine ⟨fun h x hx i hi ↦ active_derivative_nonpos i hi (hd i x)
    (tangent_of_invariant hF h hx), fun h ↦ (invariant_iff_boundary_tangent hc hF).2 ?_⟩
  intro x hx
  exact (tangent_iff_active_derivatives (hc.frontier_subset hx) (fun i ↦ hd i x)
    (hq x hx)).2 (h x (hc.frontier_subset hx))

/-- The constraint x squared at most zero has zero orbital derivative on its
whole feasible set, but unit velocity immediately leaves the set. -/
theorem singular_constraint_counterexample :
    let S := {x : ℝ | x ^ 2 ≤ 0}
    IsClosed S ∧ Convex ℝ S ∧ (∀ x ∈ S, deriv (fun z : ℝ ↦ z ^ 2) x * 1 = 0) ∧
      ¬ PositivelyInvariant S (fun _ ↦ 1) := by
  dsimp only
  have heq : {x : ℝ | x ^ 2 ≤ 0} = {0} := by
    ext x
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor <;> intro h <;> nlinarith [sq_nonneg x]
  rw [heq]
  refine ⟨isClosed_singleton, convex_singleton _, ?_, ?_⟩
  · rintro x (rfl : x = 0)
    simp
  · intro h
    have hf := h 1 zero_lt_one id (by simp) (fun t _ ↦ hasDerivWithinAt_id t _)
    have := hf (right_mem_Icc.mpr zero_le_one)
    norm_num at this

/-- Geometric and analytic data for the closed convex model. -/
structure ModelAssumptions (S : Set E) (F : E → E) : Prop where
  closed : IsClosed S
  convex : Convex ℝ S
  regular : LocallyLipschitz F

example : ModelAssumptions (Iic (0 : ℝ)) (fun _ ↦ (1 : ℝ)) :=
  ⟨isClosed_Iic, convex_Iic _, LocallyLipschitz.const _⟩

theorem modelAssumptions_bridge (h : ModelAssumptions S F) :
    (PositivelyInvariant S F ↔ ∀ x ∈ frontier S, F x ∈ posTangentConeAt S x) ∧
    (PositivelyInvariant S F ↔ ∀ x ∈ S, ∀ l : E →L[ℝ] ℝ, IsMaxOn l S x → l (F x) ≤ 0) :=
  ⟨invariant_iff_boundary_tangent h.closed h.regular, invariant_iff_support h.closed h.convex h.regular⟩

end ChemPaperLib.Dynamics.NagumoTangency

namespace ChemPaperLib.Dynamics.NagumoTangency

theorem modelAssumptions_nonempty :
    Nonempty (ModelAssumptions (Set.Iic (0 : ℝ)) (fun _ => (1 : ℝ))) :=
  ⟨⟨isClosed_Iic, convex_Iic _, LocallyLipschitz.const _⟩⟩

end ChemPaperLib.Dynamics.NagumoTangency
