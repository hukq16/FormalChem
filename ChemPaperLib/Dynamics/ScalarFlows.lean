import ChemPaperLib.Dynamics.Flow
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Scalar autonomous flows

The phase line and the time domain may both be intervals. Stability is local
at an interior equilibrium. A scalar state is represented by one coordinate
when using the forward continuation and stability predicates from Dynamics.Flow.

Reference: Hirsch, M.W., Smale, S. and Devaney, R.L., Differential Equations,
Dynamical Systems, and an Introduction to Chaos (3rd ed., 2013), Ch. 1.
-/

namespace ChemPaperLib.Dynamics.ScalarFlows

open Set Filter Metric
open scoped Topology

/-- The differential equation on a time set, including one-sided endpoints. -/
def SolvesOn (f x : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, HasDerivWithinAt x (f (x t)) J t

/-- Coordinatewise scalar field in the one-coordinate state space. -/
def scalarField (f : ℝ → ℝ) (z : Unit → ℝ) : Unit → ℝ := fun i => f (z i)

/-- The finite-segment interface in scalar coordinates. -/
theorem forwardSegment_iff {f x : ℝ → ℝ} {z T : ℝ} :
    IsForwardSolutionSegment (scalarField f) (fun _ => z) (fun t _ => x t) T ↔
      x 0 = z ∧ SolvesOn f x (Icc 0 T) := by
  constructor
  · intro h
    exact ⟨congrFun h.1 (), fun t ht => hasDerivWithinAt_pi.mp (h.2 t ht) ()⟩
  · intro h
    exact ⟨funext fun _ => h.1, fun t ht => hasDerivWithinAt_pi.mpr fun _ => h.2 t ht⟩

private theorem eqOn_segment {f x y : ℝ → ℝ} {D J : Set ℝ} {l r : ℝ}
    (hD : Convex ℝ D) (hf : ContDiffOn ℝ 1 f D) (hsub : Icc l r ⊆ J)
    (hx : SolvesOn f x J) (hy : SolvesOn f y J) (hX : MapsTo x J D) (hY : MapsTo y J D)
    (h : x l = y l ∨ x r = y r) : EqOn x y (Icc l r) := by
  have dx t (ht : t ∈ Icc l r) := (hx t (hsub ht)).mono hsub
  have dy t (ht : t ∈ Icc l r) := (hy t (hsub ht)).mono hsub
  have cx := HasDerivWithinAt.continuousOn dx
  have cy := HasDerivWithinAt.continuousOn dy
  let U := x '' Icc l r ∪ y '' Icc l r
  have hU : IsCompact U := (isCompact_Icc.image_of_continuousOn cx).union
    (isCompact_Icc.image_of_continuousOn cy)
  have sub : U ⊆ D := union_subset ((hX.mono_left hsub).image_subset)
    ((hY.mono_left hsub).image_subset)
  obtain ⟨K, hK⟩ := ((hf.locallyLipschitzOn hD).mono sub).exists_lipschitzOnWith_of_compact hU
  have mx t (ht : t ∈ Icc l r) : x t ∈ U := Or.inl (mem_image_of_mem _ ht)
  have my t (ht : t ∈ Icc l r) : y t ∈ U := Or.inr (mem_image_of_mem _ ht)
  rcases h with h | h
  · apply ODE_solution_unique_of_mem_Icc_right (v := fun _ => f) (s := fun _ => U)
      (fun _ _ => hK) cx _ (fun t ht => mx t (Ico_subset_Icc_self ht)) cy _
      (fun t ht => my t (Ico_subset_Icc_self ht)) h
    · exact fun t ht => (dx t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht)
    · exact fun t ht => (dy t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht)
  · apply ODE_solution_unique_of_mem_Icc_left (v := fun _ => f) (s := fun _ => U)
      (fun _ _ => hK) cx _ (fun t ht => mx t (Ioc_subset_Icc_self ht)) cy _
      (fun t ht => my t (Ioc_subset_Icc_self ht)) h
    · exact fun t ht => (dx t (Ioc_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ht)
    · exact fun t ht => (dy t (Ioc_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ht)

section PhaseLine

variable {f x y : ℝ → ℝ} {D J : Set ℝ} (hD : Convex ℝ D) (hf : ContDiffOn ℝ 1 f D)
    (hJ : Convex ℝ J) (hx : SolvesOn f x J) (hX : MapsTo x J D)
include hD hf hJ hx hX

/-- Meeting at any one time forces equality throughout the common time interval. -/
theorem trajectories_eqOn_of_meet (hy : SolvesOn f y J) (hY : MapsTo y J D)
    {s : ℝ} (hs : s ∈ J) (he : x s = y s) : EqOn x y J := by
  intro t ht
  rcases le_total s t with h | h
  · exact eqOn_segment hD hf (hJ.ordConnected.out hs ht) hx hy hX hY (.inl he) ⟨h, le_rfl⟩
  · exact eqOn_segment hD hf (hJ.ordConnected.out ht hs) hx hy hX hY (.inr he) ⟨le_rfl, h⟩

/-- Strict spatial order at one time persists in both time directions. -/
theorem trajectories_preserve_order (hy : SolvesOn f y J) (hY : MapsTo y J D)
    {s : ℝ} (hs : s ∈ J) (hlt : x s < y s) : ∀ t ∈ J, x t < y t := by
  intro t ht
  by_contra! hn
  obtain ⟨u, hu, he⟩ := hJ.isPreconnected.intermediate_value₂ hs ht
    (HasDerivWithinAt.continuousOn hx) (HasDerivWithinAt.continuousOn hy) hlt.le hn
  exact hlt.ne (trajectories_eqOn_of_meet hD hf hJ hx hX hy hY hu he hs)

/-- An orbit through a zero of the field is stationary. -/
theorem stationary_of_reaches_zero {s : ℝ} (hs : s ∈ J) (hz : f (x s) = 0) :
    EqOn x (fun _ => x s) J := by
  apply trajectories_eqOn_of_meet hD hf hJ hx hX (s := s) _ (fun _ _ => hX hs) hs rfl
  exact fun t _ => hz ▸ (hasDerivWithinAt_const t J (x s))

/-- Every orbit is stationary, strictly increasing, or strictly decreasing. -/
theorem orbit_trichotomy {s : ℝ} (hs : s ∈ J) :
    EqOn x (fun _ => x s) J ∨ StrictMonoOn x J ∨ StrictAntiOn x J := by
  by_cases hz : ∃ u ∈ J, f (x u) = 0
  · obtain ⟨u, hu, h0⟩ := hz
    have hc := stationary_of_reaches_zero hD hf hJ hx hX hu h0
    exact Or.inl fun _ ht => (hc ht).trans (hc hs).symm
  have cn := hf.continuousOn.comp (HasDerivWithinAt.continuousOn hx) hX
  have pos (hp : 0 < f (x s)) (t : ℝ) (ht : t ∈ J) : 0 < f (x t) := by
    by_contra! h
    obtain ⟨u, hu, he⟩ := hJ.isPreconnected.intermediate_value₂ ht hs cn
      (continuousOn_const (c := (0 : ℝ))) h hp.le
    exact hz ⟨u, hu, he⟩
  have neg (hn : f (x s) ≤ 0) (t : ℝ) (ht : t ∈ J) : f (x t) < 0 := by
    by_contra! h
    obtain ⟨u, hu, he⟩ := hJ.isPreconnected.intermediate_value₂ hs ht cn
      (continuousOn_const (c := (0 : ℝ))) hn h
    exact hz ⟨u, hu, he⟩
  by_cases h : 0 < f (x s)
  · right; left
    apply strictMonoOn_of_deriv_pos hJ (HasDerivWithinAt.continuousOn hx)
    intro t ht
    rw [((hx t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).deriv]
    exact pos h t (interior_subset ht)
  · right; right
    apply strictAntiOn_of_deriv_neg hJ (HasDerivWithinAt.continuousOn hx)
    intro t ht
    rw [((hx t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).deriv]
    exact neg (le_of_not_gt h) t (interior_subset ht)

/-- Weak monotonicity also covers stationary orbits. -/
theorem orbit_monotone_or_antitone : MonotoneOn x J ∨ AntitoneOn x J := by
  rcases J.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
  · simp [MonotoneOn]
  rcases orbit_trichotomy hD hf hJ hx hX hs with c | m | m
  · exact Or.inl fun _ hi _ hj _ => ((c hi).trans (c hj).symm).le
  · exact Or.inl m.monotoneOn
  · exact Or.inr m.antitoneOn

/-- Returning to a previous value forces stationarity on the whole interval. -/
theorem stationary_of_return {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hlt : s < t)
    (he : x t = x s) : EqOn x (fun _ => x s) J := by
  rcases orbit_trichotomy hD hf hJ hx hX hs with c | m | m
  · exact c
  · exact ((m hs ht hlt).ne he.symm).elim
  · exact ((m hs ht hlt).ne he).elim

end PhaseLine

/-- Periodic scalar orbits are constant, even without isolation of the zeros. -/
theorem periodic_trajectory_constant {D : Set ℝ} {f x : ℝ → ℝ} {p : ℝ}
    (hD : Convex ℝ D) (hf : ContDiffOn ℝ 1 f D) (hx : ∀ t, HasDerivAt x (f (x t)) t)
    (hX : ∀ t, x t ∈ D) (hp : 0 < p) (hper : Function.Periodic x p) : ∀ t, x t = x 0 :=
  fun _ => stationary_of_return hD hf convex_univ (fun t _ => (hx t).hasDerivWithinAt)
    (fun t _ => hX t) (mem_univ 0) (mem_univ p) hp (by simpa using hper 0) (mem_univ _)

/-- A simple zero is isolated. -/
theorem simple_zero_isolated {f : ℝ → ℝ} {a d : ℝ} (ha : f a = 0)
    (hd : HasDerivAt f d a) (hne : d ≠ 0) : ∀ᶠ z in 𝓝[≠] a, f z ≠ 0 := by
  have h := hd.tendsto_nhdsNE hne
  rw [ha] at h
  exact h self_mem_nhdsWithin

/-- Lyapunov stability quantifies over all finite forward solution segments. -/
def LyapunovStable (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ (x : ℝ → ℝ) (T : ℝ), 0 < T → SolvesOn f x (Icc 0 T) →
    |x 0 - a| < δ → ∀ t ∈ Icc 0 T, |x t - a| < ε

private theorem exp_weight_le_one {k t : ℝ} (hk : k ≤ 0) (ht : 0 ≤ t) :
    Real.exp (k * t) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hk ht)

/-- Nearby solutions obey an exponential envelope up to every finite terminal time. -/
theorem local_exponential_estimate {f : ℝ → ℝ} {a d : ℝ} (ha : f a = 0)
    (hd : HasDerivAt f d a) (hn : d < 0) :
    ∃ r > 0, ∀ b ∈ Ioo 0 r, ∀ (x : ℝ → ℝ) (T : ℝ), SolvesOn f x (Icc 0 T) →
      |x 0 - a| ≤ b → ∀ t ∈ Icc 0 T, |x t - a| ≤ b * Real.exp (d / 2 * t) := by
  have hc := continuousAt_dslope_same.mpr hd.differentiableAt
  have he : ∀ᶠ z in 𝓝 a, dslope f a z < d / 2 :=
    hc.eventually_lt continuousAt_const (by rw [dslope_same, hd.deriv]; linarith)
  obtain ⟨r, hr, hq⟩ := Metric.eventually_nhds_iff_ball.mp he
  refine ⟨r, hr, ?_⟩
  intro b hb x T hx hi t ht
  let B := fun u : ℝ => b * Real.exp (d / 2 * u)
  have dB (u : ℝ) : HasDerivAt B (d / 2 * B u) u := by
    convert (((hasDerivAt_id u).const_mul (d / 2)).exp.const_mul b) using 1 <;> dsimp [B]
    ring
  have bound (s : ℝ) (hs : |s| = 1) : s * (x t - a) ≤ B t := by
    let w := fun u => s * (x u - a)
    have dw u (hu : u ∈ Icc 0 T) : HasDerivWithinAt w (s * f (x u)) (Icc 0 T) u :=
      ((hx u hu).sub_const a).const_mul s
    apply image_le_of_deriv_right_lt_deriv_boundary (HasDerivWithinAt.continuousOn dw)
      (fun u hu => (dw u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hu)) (B := B) (x := t) _ dB _ ht
    · calc
        w 0 ≤ |s * (x 0 - a)| := le_abs_self _
        _ = |x 0 - a| := by rw [abs_mul, hs, one_mul]
        _ ≤ B 0 := by simpa [B] using hi
    · intro u hu heq
      have hpos : 0 < B u := mul_pos hb.1 (Real.exp_pos _)
      have hab : |x u - a| = B u := by simpa [w, abs_mul, hs, abs_of_pos hpos] using congrArg abs heq
      have hbr : B u ≤ b := by
        simpa [B] using mul_le_mul_of_nonneg_left
          (exp_weight_le_one (by linarith : d / 2 ≤ 0) hu.1) hb.1.le
      have hlt := hq (x u) (show x u ∈ ball a r by
        rw [mem_ball, Real.dist_eq, hab]; exact hbr.trans_lt hb.2)
      have hid : (x u - a) * dslope f a (x u) = f (x u) := sub_smul_dslope_of_zero ha _
      change s * (x u - a) = B u at heq
      rw [← hid, ← mul_assoc, heq, mul_comm]
      exact mul_lt_mul_of_pos_right hlt hpos
  exact abs_le.mpr ⟨by linarith [bound (-1) (by norm_num)], by simpa using bound 1 (by norm_num)⟩

/-- The negative derivative test implies Lyapunov stability on arbitrary finite segments. -/
theorem lyapunovStable_of_deriv_neg {f : ℝ → ℝ} {a d : ℝ} (ha : f a = 0)
    (hd : HasDerivAt f d a) (hn : d < 0) : LyapunovStable f a := by
  obtain ⟨r, hr, h⟩ := local_exponential_estimate ha hd hn
  intro ε hε
  let b := min ε r / 2
  have hb : 0 < b := half_pos (lt_min hε hr)
  have he : b < ε := by dsimp [b]; linarith [min_le_left ε r]
  have hbr : b < r := by dsimp [b]; linarith [min_le_right ε r]
  refine ⟨b, hb, fun x T _ hx hi t ht => ?_⟩
  exact (h b ⟨hb, hbr⟩ x T hx hi.le t ht).trans_lt ((mul_le_of_le_one_right hb.le
    (exp_weight_le_one (by linarith : d / 2 ≤ 0) ht.1)).trans_lt he)

/-- A positive continuous change of clock, with speed bounded below by one. -/
private theorem inverse_clock {g : ℝ → ℝ} (hg : Continuous g) (hl : ∀ t, 1 ≤ g t) :
    ∃ u : ℝ ≃o ℝ, u 0 = 0 ∧ ∀ t, HasDerivAt u (g (u t))⁻¹ t := by
  let H := fun t : ℝ => ∫ v in (0 : ℝ)..t, g v
  have hH t : HasDerivAt H (g t) t := intervalIntegral.integral_hasDerivAt_right
    (hg.intervalIntegrable _ _) hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have h0 : H 0 = 0 := by simp [H]
  have hm := strictMono_of_deriv_pos (f := H) fun t => by rw [(hH t).deriv]; linarith [hl t]
  have lower {x y : ℝ} (h : x ≤ y) : y - x ≤ H y - H x := by
    simpa only [one_mul] using mul_sub_le_image_sub_of_le_deriv (C := (1 : ℝ))
      (fun t => (hH t).differentiableAt) (fun t => by rw [(hH t).deriv]; exact hl t) h
  have sur : Function.Surjective H := by
    intro y
    have h₁ := lower (min_le_left 0 y)
    have h₂ := lower (le_max_left 0 y)
    rw [h0] at h₁ h₂
    exact intermediate_value_univ (min 0 y) (max 0 y) (continuous_iff_continuousAt.mpr fun t => (hH t).continuousAt)
      (show y ∈ Icc _ _ from ⟨by linarith [min_le_right 0 y], by linarith [le_max_right 0 y]⟩)
  let e := hm.orderIsoOfSurjective H sur
  have he (t : ℝ) : H (e.symm t) = t := e.apply_symm_apply t
  exact ⟨e.symm, by calc
    e.symm 0 = e.symm (H 0) := congrArg _ h0.symm
    _ = 0 := e.symm_apply_apply 0, fun t =>
    (hH (e.symm t)).of_local_left_inverse e.symm.continuous.continuousAt
      (by linarith [hl (e.symm t)]) (Eventually.of_forall he)⟩

/-- Construct nearby forward solutions by inverting the travel time along an
exponential parametrization. Only continuity near the simple zero is used. -/
theorem nearby_forward_existence {D : Set ℝ} {f : ℝ → ℝ} {a d : ℝ} (hD : D ∈ 𝓝 a)
    (hf : ContinuousOn f D) (ha : f a = 0) (hd : HasDerivAt f d a) (hn : d < 0) :
    ∃ r > 0, ∀ z : ℝ, |z - a| < r → ∃ x : ℝ → ℝ, x 0 = z ∧
      ∀ t ≥ 0, HasDerivAt x (f (x t)) t := by
  let q := dslope f a
  have hqc : ContinuousAt q a := continuousAt_dslope_same.mpr hd.differentiableAt
  have hqa : q a = d := (dslope_same f a).trans hd.deriv
  have ev : ∀ᶠ w in 𝓝 a, w ∈ D ∧ 2 * d < q w ∧ q w < 0 :=
    (show ∀ᶠ w in 𝓝 a, w ∈ D from hD).and ((continuousAt_const.eventually_lt hqc (by rw [hqa]; linarith)).and
      (hqc.eventually_lt continuousAt_const (by rwa [hqa])))
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp ev
  refine ⟨r, hr, ?_⟩
  intro z hz
  let k := 2 * d
  let y := fun s : ℝ => a + (z - a) * Real.exp (k * s)
  have dy s : HasDerivAt y ((y s - a) * k) s := by
    convert ((((hasDerivAt_id s).const_mul k).exp.const_mul (z - a)).const_add a) using 1
    · ext; dsimp [y]
    · dsimp [y]; ring
  have hy (s : ℝ) (hs : 0 ≤ s) : y s ∈ ball a r := by
    have hw := exp_weight_le_one (by dsimp [k]; linarith : k ≤ 0) hs
    rw [mem_ball, Real.dist_eq]
    simp only [y, add_sub_cancel_left, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) hw).trans_lt hz
  let v := fun s : ℝ => y (max 0 s)
  have hv (s : ℝ) := h _ (hy _ (le_max_left 0 s))
  have cv : Continuous v := (continuous_iff_continuousAt.mpr fun s => (dy s).continuousAt).comp
    (continuous_const.max continuous_id)
  have cq : Continuous (q ∘ v) := ((continuousOn_dslope hD).mpr ⟨hf, hd.differentiableAt⟩).comp_continuous
    cv (fun s => (hv s).1)
  let g := fun s => k / q (v s)
  have cg : Continuous g := continuous_const.div cq fun s => (hv s).2.2.ne
  have lg (s : ℝ) : 1 ≤ g s := (le_div_iff_of_neg (hv s).2.2).mpr (by
    simpa [k] using (hv s).2.1.le)
  obtain ⟨u, hu, du⟩ := inverse_clock cg lg
  refine ⟨y ∘ u, by simp [y, hu], ?_⟩
  intro t ht
  have ut : 0 ≤ u t := hu ▸ u.monotone ht
  have qne := (hv (u t)).2.2.ne
  have hk : k ≠ 0 := by dsimp [k]; linarith
  have eqv : v (u t) = y (u t) := by simp [v, max_eq_right ut]
  rw [max_eq_right ut] at qne
  convert (dy (u t)).comp t (du t) using 1
  change f (y (u t)) = (y (u t) - a) * k * (k / q (v (u t)))⁻¹
  rw [eqv, ← sub_smul_dslope_of_zero ha (y (u t))]
  change (y (u t) - a) * q (y (u t)) = _
  field_simp

private theorem splice_forward {x y f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hx : SolvesOn f x (Icc 0 T)) (hy : ∀ t ≥ 0, HasDerivAt y (f (y t)) t) (he : y 0 = x T) :
    ∃ w, SolvesOn f w (Ici 0) ∧ EqOn w x (Icc 0 T) := by
  let w := fun t => if t ≤ T then x t else y (t - T)
  have left : EqOn w x (Icc 0 T) := fun t ht => ite_eq_left ht.2
  have right : EqOn w (fun t => y (t - T)) (Ici T) := by
    intro t ht
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | h
    · simp [w, he]
    · exact ite_eq_right h.not_ge
  have dl t (ht : t ∈ Icc 0 T) : HasDerivWithinAt w (f (w t)) (Icc 0 T) t := by
    rw [left ht]
    exact (hx t ht).congr_of_mem left ht
  have dr t (ht : t ∈ Ici T) : HasDerivWithinAt w (f (w t)) (Ici T) t := by
    rw [right ht]
    have hh := (hy (t - T) (sub_nonneg.mpr ht)).comp t ((hasDerivAt_id t).sub_const T)
    simpa using hh.hasDerivWithinAt.congr_of_mem right ht
  refine ⟨w, ?_, left⟩
  intro t ht
  rcases lt_trichotomy t T with h | rfl | h
  · exact (dl t ⟨ht, h.le⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds h)))
  · rw [← Icc_union_Ici_eq_Ici hT]
    exact (dl _ ⟨hT, le_rfl⟩).union (dr _ (mem_Ici.mpr le_rfl))
  · exact (dr t h.le).mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds h))

private theorem orbit_tendsto {x : ℝ → ℝ} {a b d : ℝ} (hn : d < 0)
    (hbnd : ∀ t ≥ 0, |x t - a| ≤ b * Real.exp (d / 2 * t)) : Tendsto x atTop (𝓝 a) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have decay : Tendsto (fun t : ℝ => Real.exp (d / 2 * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : d / 2 < 0))
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => by simpa [Real.dist_eq] using hbnd t ht)
  simpa using decay.const_mul b

private theorem coord_dist (z : Unit → ℝ) (a : ℝ) : dist z (fun _ => a) = |z () - a| := by
  exact (dist_pi_const (β := Unit) (z ()) a).trans (Real.dist_eq _ _)

private theorem lift_forward {f x : ℝ → ℝ} {z : Unit → ℝ} (h0 : x 0 = z ())
    (hx : SolvesOn f x (Ici 0)) :
    IsGlobalForwardSolution (scalarField f) z (fun t _ => x t) := by
  apply (isGlobalForwardSolution_iff_ici ..).mpr
  exact ⟨funext fun _ => h0, fun t ht => hasDerivWithinAt_pi.mpr fun _ => hx t ht⟩

/-- Negative derivative gives stability, continuation of every finite segment,
and attraction in the forward-solution interface of Dynamics.Flow. -/
theorem asymptoticallyStable_of_deriv_neg {D : Set ℝ} {f : ℝ → ℝ} {a d : ℝ}
    (hD : D ∈ 𝓝 a) (hf : ContinuousOn f D) (ha : f a = 0) (hd : HasDerivAt f d a) (hn : d < 0) :
    LocallyAsymptoticallyStableWithin {z : Unit → ℝ | z () ∈ D}
      (scalarField f) (fun _ => a) := by
  obtain ⟨R, hR, ex⟩ := nearby_forward_existence hD hf ha hd hn
  obtain ⟨r, hr, est⟩ := local_exponential_estimate ha hd hn
  obtain ⟨s, hs, sub⟩ := Metric.mem_nhds_iff.mp hD
  refine ⟨(show a ∈ D from mem_of_mem_nhds hD), funext (fun _ => ha), ?_, ?_⟩
  · intro ε hε
    obtain ⟨δ, hδ, h⟩ := lyapunovStable_of_deriv_neg ha hd hn (min s ε) (lt_min hs hε)
    refine ⟨δ, hδ, ?_⟩
    intro z _ hz T hT x hx t ht
    have hi : |x 0 () - a| < δ := by simpa only [hx.1, coord_dist] using hz
    have bound := h (fun t => x t ()) T hT
      (fun u hu => hasDerivWithinAt_pi.mp (hx.2 u hu) ()) hi t ht
    rw [coord_dist]
    exact ⟨sub (by rw [mem_ball, Real.dist_eq]; exact (lt_min_iff.mp bound).1),
      (lt_min_iff.mp bound).2⟩
  · let b := min r R / 2
    have hb : 0 < b := half_pos (lt_min hr hR)
    have br : b < r := by dsimp [b]; linarith [min_le_left r R]
    have bR : b < R := by dsimp [b]; linarith [min_le_right r R]
    refine ⟨b, hb, ?_⟩
    intro z _ hz
    rw [coord_dist] at hz
    obtain ⟨x, x0, dx⟩ := ex (z ()) (hz.trans bR)
    refine ⟨⟨⟨_, lift_forward x0 (fun t ht => (dx t ht).hasDerivWithinAt)⟩, ?_⟩, ?_⟩
    · intro T hT y hy
      let v := fun t => y t ()
      have dv : SolvesOn f v (Icc 0 T) := fun u hu => hasDerivWithinAt_pi.mp (hy.2 u hu) ()
      have vi : |v 0 - a| ≤ b := by simpa [v, hy.1] using hz.le
      have vt := est b ⟨hb, br⟩ v T dv vi T ⟨hT.le, le_rfl⟩
      have bnd := mul_le_of_le_one_right hb.le (exp_weight_le_one (by linarith : d / 2 ≤ 0) hT.le)
      obtain ⟨w, w0, dw⟩ := ex (v T) ((vt.trans bnd).trans_lt bR)
      obtain ⟨u, du, uy⟩ := splice_forward hT.le dv dw w0
      have hu0 : u 0 = z () := (uy ⟨le_rfl, hT.le⟩).trans (congrFun hy.1 ())
      exact ⟨_, lift_forward hu0 du, fun t ht => funext fun _ => uy ht⟩
    · intro y hy
      apply tendsto_pi_nhds.mpr
      intro i
      apply orbit_tendsto (b := b) hn
      intro t ht
      exact est b ⟨hb, br⟩ (fun u => y u i) t
        (fun u hu => (hasDerivWithinAt_pi.mp (hy.1.2 u hu.1) i).mono Icc_subset_Ici_self)
        (by simpa [hy.1.1] using hz.le) t ⟨ht, le_rfl⟩

/-- Positive derivative violates Lyapunov stability. Time reversal of an
attracting orbit supplies actual escaping finite segments. -/
theorem unstable_of_deriv_pos {D : Set ℝ} {f : ℝ → ℝ} {a d : ℝ}
    (hD : D ∈ 𝓝 a) (hf : ContinuousOn f D) (ha : f a = 0) (hd : HasDerivAt f d a) (hp : 0 < d) :
    ¬ LyapunovStable f a := by
  let g := fun w => -f w
  have g0 : g a = 0 := by simp [g, ha]
  have dg : HasDerivAt g (-d) a := hd.neg
  have hn := neg_lt_zero.mpr hp
  obtain ⟨R, hR, ex⟩ := nearby_forward_existence hD hf.neg g0 dg hn
  obtain ⟨r, hr, est⟩ := local_exponential_estimate g0 dg hn
  let b := min R r / 2
  have hb : 0 < b := half_pos (lt_min hR hr)
  have bR : b < R := by dsimp [b]; linarith [min_le_left R r]
  have br : b < r := by dsimp [b]; linarith [min_le_right R r]
  obtain ⟨x, hi, dx⟩ := ex (a + b) (by simpa [abs_of_pos hb] using bR)
  have hx : Tendsto x atTop (𝓝 a) := by
    apply orbit_tendsto (b := b) hn
    intro t ht
    exact est b ⟨hb, br⟩ x t (fun u hu => (dx u hu.1).hasDerivWithinAt)
      (by simp [hi, abs_of_pos hb]) t ⟨ht, le_rfl⟩
  intro stable
  obtain ⟨δ, hδ, hs⟩ := stable b hb
  obtain ⟨T, hT, hδT⟩ := ((eventually_gt_atTop (0 : ℝ)).and (hx (ball_mem_nhds a hδ))).exists
  let y := fun t => x (T - t)
  have dy : SolvesOn f y (Icc 0 T) := by
    intro t ht
    have h := (dx (T - t) (sub_nonneg.mpr ht.2)).comp t ((hasDerivAt_id t).const_sub T)
    simpa [y, g, Function.comp_def] using h.hasDerivWithinAt (s := Icc 0 T)
  have hi' : |y 0 - a| < δ := by simpa [y, mem_ball, Real.dist_eq] using hδT
  have hh := hs y T hT dy hi' T ⟨hT.le, le_rfl⟩
  simp [y, hi, abs_of_pos hb] at hh

/-- A simple equilibrium is asymptotically stable exactly for negative derivative. -/
theorem asymptoticallyStable_iff_deriv_neg {D : Set ℝ} {f : ℝ → ℝ} {a d : ℝ}
    (hD : D ∈ 𝓝 a) (hf : ContinuousOn f D) (ha : f a = 0) (hd : HasDerivAt f d a) (hne : d ≠ 0) :
    LocallyAsymptoticallyStableWithin {z : Unit → ℝ | z () ∈ D}
      (scalarField f) (fun _ => a) ↔ d < 0 := by
  refine ⟨?_, asymptoticallyStable_of_deriv_neg hD hf ha hd⟩
  intro h
  by_contra! hp
  apply unstable_of_deriv_pos hD hf ha hd (lt_of_le_of_ne hp hne.symm)
  intro ε hε
  obtain ⟨δ, hδ, hs⟩ := h.2.2.1 ε hε
  obtain ⟨s, hs0, sub⟩ := Metric.mem_nhds_iff.mp hD
  refine ⟨min δ s, lt_min hδ hs0, ?_⟩
  intro x T hT hx hi t ht
  have h0 := lt_min_iff.mp hi
  have hz : x 0 ∈ D := sub (by simpa [mem_ball, Real.dist_eq] using h0.2)
  have hseg := forwardSegment_iff.mpr ⟨rfl, hx⟩
  simpa only [coord_dist] using
    (hs (fun _ => x 0) hz (by rw [coord_dist]; exact h0.1) T hT _ hseg t ht).2

/-- Local physical hypotheses for a simple rest point on the phase line. -/
structure ModelAssumptions (D : Set ℝ) (f : ℝ → ℝ) (a d : ℝ) : Prop where
  interiorPoint : D ∈ 𝓝 a
  continuousField : ContinuousOn f D
  equilibrium : f a = 0
  linearization : HasDerivAt f d a
  simple : d ≠ 0

/-- The model gives an isolated rest point and its forward stability classification. -/
theorem modelAssumptions_bridge {D : Set ℝ} {f : ℝ → ℝ} {a d : ℝ}
    (h : ModelAssumptions D f a d) :
    (∀ᶠ z in 𝓝[≠] a, f z ≠ 0) ∧
      (LocallyAsymptoticallyStableWithin {z : Unit → ℝ | z () ∈ D}
        (scalarField f) (fun _ => a) ↔ d < 0) :=
  ⟨simple_zero_isolated h.equilibrium h.linearization h.simple,
   asymptoticallyStable_iff_deriv_neg h.interiorPoint h.continuousField h.equilibrium
     h.linearization h.simple⟩

private theorem linear_model : ModelAssumptions univ (id : ℝ → ℝ) 0 1 :=
  ⟨univ_mem, continuous_id.continuousOn, rfl, hasDerivAt_id 0, one_ne_zero⟩

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions univ (id : ℝ → ℝ) 0 1) :=
  ⟨linear_model⟩

end ChemPaperLib.Dynamics.ScalarFlows
