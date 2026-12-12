import ChemPaperLib.Dynamics.Flow
import ChemPaperLib.EnvironmentalAndGeochemistry.ContaminantTransport
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Streeter–Phelps oxygen sag in a river

## ModelAssumptions

A fully mixed parcel moves at constant positive velocity without dispersion. First-order
oxidation of its remaining biochemical oxygen demand supplies the oxygen deficit, and
first-order atmospheric reaeration removes it. Temperature and rates are constant.
Both rates are positive and both initial concentrations are nonnegative.
Time zero is the mixing section. The analysis excludes photosynthesis, sediment demand,
and downstream inputs. Following Streeter and Phelps, *Public Health Bulletin* 146 (1925).
-/

namespace ChemPaperLib.EnvironmentalAndGeochemistry.StreeterPhelps

open Real Set Filter ChemPaperLib.Dynamics
open scoped Topology

noncomputable section

/-- Plug-flow transit is the nonsorbing case of the advective arrival time. -/
def travelTime (x u : ℝ) : ℝ := ContaminantTransport.arrivalTime x u 1 0 0

theorem travelTime_eq (x u : ℝ) : travelTime x u = x / u := by
  simp [travelTime, ContaminantTransport.arrivalTime_eq, ContaminantTransport.retardation]

/-- The exponential divided difference, continuously extended at the origin. -/
def expRatio : ℝ → ℝ := dslope exp 0

private theorem ratio_zero : expRatio 0 = 1 := by simp [expRatio, dslope_same]

private theorem ratio_ne {x : ℝ} (hx : x ≠ 0) : expRatio x = (exp x - 1) / x := by
  simp [expRatio, dslope_of_ne _ hx, slope, div_eq_inv_mul]

private theorem ratio_analytic (x : ℝ) : AnalyticAt ℝ expRatio x := by
  exact analyticAt_rexp.dslope 0

private theorem ratio_pos (x : ℝ) : 0 < expRatio x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [ratio_ne h.ne]
    exact div_pos_of_neg_of_neg (sub_neg.mpr (exp_lt_one_iff.mpr h)) h
  · rw [ratio_zero]; norm_num
  · rw [ratio_ne h.ne']
    exact div_pos (sub_pos.mpr (one_lt_exp_iff.mpr h)) h

/-- Remaining ultimate biochemical oxygen demand. -/
def bod (d l t : ℝ) : ℝ := l * exp (-d * t)

/-- Oxygen deficit for deoxygenation rate d, reaeration rate a, and initial load and
deficit l and z. The divided difference covers coincident rate constants. -/
def deficit (d a l z t : ℝ) : ℝ :=
  d * l * exp (-d * t) * t * expRatio ((d - a) * t) + z * exp (-a * t)

theorem deficit_equal (d l z t : ℝ) :
    deficit d d l z t = (d * l * t + z) * exp (-d * t) := by
  simp [deficit, ratio_zero]; ring

theorem deficit_distinct {d a : ℝ} (h : a ≠ d) (l z t : ℝ) :
    deficit d a l z t =
      d * l / (a - d) * (exp (-d * t) - exp (-a * t)) + z * exp (-a * t) := by
  by_cases ht : t = 0
  · simp [ht, deficit]
  have he : exp (-d * t) * exp ((d - a) * t) = exp (-a * t) := by
    rw [← exp_add]; congr 1; ring
  rw [deficit, ratio_ne (mul_ne_zero (sub_ne_zero.mpr h.symm) ht)]
  field_simp [sub_ne_zero.mpr h, sub_ne_zero.mpr h.symm, ht]
  ring_nf at he ⊢
  linear_combination (d * l * (a - d)) * he

theorem deficit_rate_limit (d l z t : ℝ) :
    Tendsto (fun a => deficit d a l z t) (𝓝 d) (𝓝 ((d * l * t + z) * exp (-d * t))) := by
  rw [← deficit_equal]
  apply ContinuousAt.tendsto
  unfold deficit
  have hr := (ratio_analytic ((d - d) * t)).continuousAt
  fun_prop (disch := assumption)

/-- Limit of the distinct-rate formula itself as reaeration tends to deoxygenation. -/
theorem deficit_distinct_limit (d l z t : ℝ) :
    Tendsto (fun a => d * l / (a - d) * (exp (-d * t) - exp (-a * t)) + z * exp (-a * t))
      (𝓝[≠] d) (𝓝 ((d * l * t + z) * exp (-d * t))) := by
  apply ((deficit_rate_limit d l z t).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin (a := d) (s := {d}ᶜ)] with a ha
  exact deficit_distinct ha l z t

private theorem exp_linear (c t : ℝ) :
    HasDerivAt (fun s => exp (c * s)) (c * exp (c * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id t).const_mul c).exp

theorem bod_hasDerivAt (d l t : ℝ) : HasDerivAt (bod d l) (-d * bod d l t) t := by
  exact ((exp_linear (-d) t).const_mul l).congr_deriv (by unfold bod; ring)

/-- The biochemical sink in the BOD balance is the source in the oxygen-deficit balance. -/
theorem deficit_hasDerivAt (d a l z t : ℝ) :
    HasDerivAt (deficit d a l z) (d * bod d l t - a * deficit d a l z t) t := by
  by_cases h : a = d
  · subst a
    rw [show deficit d d l z = _ from funext (deficit_equal d l z)]
    apply (((((hasDerivAt_id t).const_mul (d * l)).add_const z).mul
      (exp_linear (-d) t))).congr_deriv
    dsimp [bod]; ring
  · rw [show deficit d a l z = _ from funext (deficit_distinct h l z)]
    apply ((((exp_linear (-d) t).sub (exp_linear (-a) t)).const_mul
      (d * l / (a - d))).add ((exp_linear (-a) t).const_mul z)).congr_deriv
    dsimp [bod]; field_simp [sub_ne_zero.mpr h]; ring

theorem deficit_nonneg {d l z t : ℝ} (a : ℝ) (hd : 0 ≤ d) (hl : 0 ≤ l) (hz : 0 ≤ z)
    (ht : 0 ≤ t) : 0 ≤ deficit d a l z t := by
  unfold deficit
  have := ratio_pos ((d - a) * t)
  positivity

theorem deficit_pos {d l z t : ℝ} (a : ℝ) (hd : 0 < d) (hl : 0 ≤ l) (hz : 0 ≤ z)
    (ht : 0 < t) (hn : 0 < l ∨ 0 < z) : 0 < deficit d a l z t := by
  unfold deficit
  have := ratio_pos ((d - a) * t)
  rcases hn with h | h <;> positivity

theorem deficit_recovery {d a : ℝ} (hd : 0 < d) (ha : 0 < a) (l z : ℝ) :
    Tendsto (deficit d a l z) atTop (𝓝 0) := by
  have hlim (k : ℝ) (hk : 0 < k) : Tendsto (fun t => exp (-k * t)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 k hk
  by_cases h : a = d
  · subst a
    have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 d hd
    have hp : Tendsto (fun t => t * exp (-d * t)) atTop (𝓝 0) := by simpa using ht
    convert (hp.const_mul (d * l)).add ((hlim d hd).const_mul z) using 1
    · funext t; rw [deficit_equal]; ring
    · simp
  · simpa only [zero_sub, neg_zero, mul_zero, add_zero, ← funext (deficit_distinct h l z)] using
      (((hlim d hd).sub (hlim a ha)).const_mul (d * l / (a - d))).add ((hlim a ha).const_mul z)

/-- Coordinates are remaining BOD (true) and oxygen deficit (false). -/
def state (l z : ℝ) : Bool → ℝ := fun i => if i then l else z

def balances (d a : ℝ) (y : Bool → ℝ) : Bool → ℝ :=
  state (-d * y true) (d * y true - a * y false)

def trajectory (d a l z t : ℝ) : Bool → ℝ := state (bod d l t) (deficit d a l z t)

theorem trajectory_solves (d a l z : ℝ) :
    IsGlobalForwardSolution (balances d a) (state l z) (trajectory d a l z) := by
  apply (isGlobalForwardSolution_iff_ici ..).2
  refine ⟨by simp [trajectory, bod, deficit], fun t _ => ?_⟩
  apply hasDerivWithinAt_pi.mpr
  intro i
  cases i
  · exact (deficit_hasDerivAt d a l z t).hasDerivWithinAt
  · exact (bod_hasDerivAt d l t).hasDerivWithinAt

private theorem homogeneous_zero {f : ℝ → ℝ} {k : ℝ} (h0 : f 0 = 0)
    (hf : ∀ t ≥ 0, HasDerivWithinAt f (-k * f t) (Ici 0) t) {t : ℝ} (ht : 0 ≤ t) :
    f t = 0 := by
  have hh (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt
      (fun r => f r * exp (k * r)) 0 (Ici 0) s :=
    ((hf s hs).mul (exp_linear k s).hasDerivWithinAt).congr_deriv (by ring)
  have hc := constant_of_has_deriv_right_zero (a := 0) (b := t)
    (fun s hs => (hh s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs => (hh s hs.1).mono (Ici_subset_Ici.mpr hs.1)) t ⟨ht, le_rfl⟩
  simpa [h0, exp_ne_zero] using hc

theorem trajectory_unique {d a l z : ℝ} {y : ℝ → Bool → ℝ}
    (hy : IsGlobalForwardSolution (balances d a) (state l z) y) :
    EqOn y (trajectory d a l z) (Ici 0) := by
  have hL (t : ℝ) (ht : 0 ≤ t) : y t true = bod d l t := by
    apply sub_eq_zero.mp (homogeneous_zero (f := fun s => y s true - bod d l s) (k := d) ?_ ?_ ht)
    · simp [hy.1.1, state, bod]
    · intro s hs
      apply (((hasDerivWithinAt_pi.mp (hy.1.2 s hs)) true).sub
        (bod_hasDerivAt d l s).hasDerivWithinAt).congr_deriv
      simp [balances, state]; ring
  intro t ht
  funext i
  cases i
  · change y t false = deficit d a l z t
    apply sub_eq_zero.mp (homogeneous_zero (f := fun s => y s false - deficit d a l z s)
      (k := a) ?_ ?_ ht)
    · simp [hy.1.1, state, deficit]
    · intro s hs
      apply (((hasDerivWithinAt_pi.mp (hy.1.2 s hs)) false).sub
        (deficit_hasDerivAt d a l z s).hasDerivWithinAt).congr_deriv
      simp [balances, state, hL s hs]; ring
  · exact hL t ht

/-- Steady plug flow with constant positive velocity and rates. The parcel balances
start at the fully mixed section with nonnegative initial BOD and oxygen deficit. -/
structure ModelAssumptions (d a l z u : ℝ) (y : ℝ → Bool → ℝ) : Prop where
  velocity_pos : 0 < u
  deoxygenation_pos : 0 < d
  reaeration_pos : 0 < a
  initial_bod_nonneg : 0 ≤ l
  initial_deficit_nonneg : 0 ≤ z
  parcel_balances : IsGlobalForwardSolution (balances d a) (state l z) y

/-- At every downstream station the parcel has the exact BOD and oxygen deficit
at travel time x/u. Its oxygen deficit remains nonnegative. -/
theorem modelAssumptions_bridge {d a l z u x : ℝ} {y : ℝ → Bool → ℝ}
    (M : ModelAssumptions d a l z u y) (hx : 0 ≤ x) :
    y (travelTime x u) = state (bod d l (x / u)) (deficit d a l z (x / u)) ∧
      0 ≤ y (travelTime x u) false := by
  have ht := div_nonneg hx M.velocity_pos.le
  rw [travelTime_eq, trajectory_unique M.parcel_balances ht]
  exact ⟨rfl, deficit_nonneg a M.deoxygenation_pos.le M.initial_bod_nonneg M.initial_deficit_nonneg ht⟩

/-- The critical time in the initially rising regime. -/
def criticalTime (d a l z : ℝ) : ℝ :=
  if a = d then 1 / d - z / (d * l)
  else log (a / d * (1 - z * (a - d) / (d * l))) / (a - d)

def criticalDeficit (d a l z : ℝ) : ℝ := deficit d a l z (criticalTime d a l z)

private def scaledSlope (d a l z t : ℝ) : ℝ :=
  exp (a * t) * (d * bod d l t - a * deficit d a l z t)

/-- Multiplying the deficit slope by the reaeration integrating factor makes it
strictly decreasing for a positive load, even when the unscaled slope changes sign. -/
private theorem scaledSlope_anti {d l : ℝ} (a z : ℝ) (hd : 0 < d) (hl : 0 < l) :
    StrictAnti (scaledSlope d a l z) := by
  apply strictAnti_of_deriv_neg
  intro t
  have h := (exp_linear a t).mul (((bod_hasDerivAt d l t).const_mul d).sub
    ((deficit_hasDerivAt d a l z t).const_mul a))
  change deriv (fun s => exp (a * s) * (d * bod d l s - a * deficit d a l z s)) t < 0
  apply lt_of_eq_of_lt h.deriv
  have hp : 0 < exp (a * t) * d ^ 2 * bod d l t := by unfold bod; positivity
  dsimp
  convert neg_neg_of_pos hp using 1
  ring

private theorem load_pos {d a l z : ℝ} (hd : 0 < d) (ha : 0 < a) (hz : 0 ≤ z)
    (hr : a * z < d * l) : 0 < l :=
  pos_of_mul_pos_right ((mul_nonneg ha.le hz).trans_lt hr) hd.le

private theorem logArg_pos {d a l z : ℝ} (hd : 0 < d) (ha : 0 < a) (hz : 0 ≤ z)
    (hr : a * z < d * l) : 0 < a / d * (1 - z * (a - d) / (d * l)) := by
  have hl := load_pos hd ha hz hr
  apply mul_pos (div_pos ha hd) (sub_pos.mpr ((div_lt_one (mul_pos hd hl)).mpr ?_))
  nlinarith [mul_nonneg hz hd.le]

theorem critical_stationary {d a l z : ℝ} (hd : 0 < d) (ha : 0 < a) (hz : 0 ≤ z)
    (hr : a * z < d * l) :
    d * bod d l (criticalTime d a l z) - a * criticalDeficit d a l z = 0 := by
  have hl := load_pos hd ha hz hr
  unfold criticalDeficit
  by_cases h : a = d
  · subst a
    rw [deficit_equal]
    simp [criticalTime, bod]
    field_simp [hd.ne', hl.ne']; ring
  · let t := criticalTime d a l z
    have he : exp ((a - d) * t) = a / d * (1 - z * (a - d) / (d * l)) := by
      simp only [t, criticalTime, ite_eq_right h]
      rw [mul_div_cancel₀ _ (sub_ne_zero.mpr h), exp_log (logArg_pos hd ha hz hr)]
    have he' : exp (-d * t) = exp (-a * t) * (a / d * (1 - z * (a - d) / (d * l))) := by
      rw [← he, ← exp_add]; congr 1; ring
    change d * bod d l t - a * deficit d a l z t = 0
    rw [bod, deficit_distinct h, he']
    field_simp [sub_ne_zero.mpr h]; ring

theorem criticalTime_pos {d a l z : ℝ} (hd : 0 < d) (ha : 0 < a) (hz : 0 ≤ z)
    (hr : a * z < d * l) : 0 < criticalTime d a l z := by
  by_contra! hn
  have h := (scaledSlope_anti a z hd (load_pos hd ha hz hr)).antitone hn
  have hc := critical_stationary hd ha hz hr
  unfold criticalDeficit at hc
  simp only [scaledSlope, hc, mul_zero] at h
  simp [bod, deficit] at h
  linarith

theorem criticalDeficit_eq {d a l z : ℝ} (hd : 0 < d) (ha : 0 < a) (hz : 0 ≤ z)
    (hr : a * z < d * l) :
    criticalDeficit d a l z = d / a * l * exp (-d * criticalTime d a l z) := by
  have h := critical_stationary hd ha hz hr
  unfold bod at h
  field_simp
  ring_nf at h ⊢
  linarith only [h]

private theorem deficit_cont (d a l z : ℝ) : Continuous (deficit d a l z) :=
  continuous_iff_continuousAt.mpr fun t => (deficit_hasDerivAt d a l z t).continuousAt

private theorem scaledSlope_eq (d a l z t : ℝ) :
    scaledSlope d a l z t = exp (a * t) * deriv (deficit d a l z) t := by
  rw [(deficit_hasDerivAt ..).deriv]; rfl

theorem stationary_iff_criticalTime {d a l z t : ℝ} (hd : 0 < d) (ha : 0 < a) (hz : 0 ≤ z)
    (hr : a * z < d * l) :
    deriv (deficit d a l z) t = 0 ↔ t = criticalTime d a l z := by
  have hc : deriv (deficit d a l z) (criticalTime d a l z) = 0 :=
    (deficit_hasDerivAt ..).deriv.trans (critical_stationary hd ha hz hr)
  refine ⟨fun ht => (scaledSlope_anti a z hd (load_pos hd ha hz hr)).injective ?_, fun h => h ▸ hc⟩
  simp only [scaledSlope_eq, ht, hc, mul_zero]

/-- The interior stationary point strictly dominates every other travel time. -/
theorem critical_strict_max {d a l z : ℝ} (hd : 0 < d) (ha : 0 < a) (hz : 0 ≤ z)
    (hr : a * z < d * l) {t : ℝ} (hne : t ≠ criticalTime d a l z) :
    deficit d a l z t < criticalDeficit d a l z := by
  let c := criticalTime d a l z
  have hc : scaledSlope d a l z c = 0 := by
    unfold scaledSlope
    rw [show d * bod d l c - a * deficit d a l z c = 0 from critical_stationary hd ha hz hr,
      mul_zero]
  have hm := scaledSlope_anti a z hd (load_pos hd ha hz hr)
  rcases lt_or_gt_of_ne hne with h | h
  · apply strictMonoOn_of_deriv_pos (convex_Iic c) (deficit_cont .. |>.continuousOn) _ h.le (by simp [c]) h
    intro s hs
    have hp := hm (show s < c by simpa using hs)
    rw [hc, scaledSlope_eq] at hp
    exact pos_of_mul_pos_right hp (exp_pos _).le
  · apply strictAntiOn_of_deriv_neg (convex_Ici c) (deficit_cont .. |>.continuousOn) _ (by simp [c]) h.le h
    intro s hs
    have hp := hm (show c < s by simpa using hs)
    rw [hc, scaledSlope_eq] at hp
    exact neg_of_mul_neg_right hp (exp_pos _).le

theorem deficit_strictAnti_of_nonrising {d a l z : ℝ} (hd : 0 < d) (ha : 0 < a)
    (hl : 0 ≤ l) (_hz : 0 ≤ z) (hn : 0 < l ∨ 0 < z) (hr : d * l ≤ a * z) :
    StrictAntiOn (deficit d a l z) (Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 0) (deficit_cont .. |>.continuousOn)
  intro t ht
  have ht' : 0 < t := by simpa using ht
  rcases hl.eq_or_lt with h | h
  · subst l
    have hz' : 0 < z := hn.resolve_left (lt_irrefl _)
    rw [(deficit_hasDerivAt ..).deriv]
    simp [bod, deficit]
    positivity
  · have hh := scaledSlope_anti a z hd h ht'
    have h0 : scaledSlope d a l z 0 ≤ 0 := by simpa [scaledSlope, bod, deficit] using sub_nonpos.mpr hr
    rw [scaledSlope_eq] at hh
    exact neg_of_mul_neg_right (hh.trans_le h0) (exp_pos _).le

theorem deficit_zero_data (d a t : ℝ) : deficit d a 0 0 t = 0 := by simp [deficit]

theorem boundary_max {d a l z t : ℝ} (hd : 0 < d) (ha : 0 < a) (hl : 0 ≤ l)
    (hz : 0 ≤ z) (hr : d * l ≤ a * z) (ht : 0 ≤ t) : deficit d a l z t ≤ z := by
  by_cases hn : 0 < l ∨ 0 < z
  · have hm := (deficit_strictAnti_of_nonrising hd ha hl hz hn hr).antitoneOn
    simpa [deficit] using hm (show (0 : ℝ) ∈ Ici 0 by simp) ht ht
  · push Not at hn
    simp [hn.1.antisymm hl, hn.2.antisymm hz, deficit]

/-- Differentiate x E(x) = exp(x) - 1 twice to resolve the removable singularity
in the derivative of the exponential divided difference. -/
private theorem ratio_deriv_identity (x : ℝ) :
    expRatio x + x * deriv expRatio x = exp x := by
  have heq : (fun y : ℝ => y * expRatio y) = fun y => exp y - 1 := by
    funext y
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · rw [ratio_ne hy]; field_simp
  have hh : HasDerivAt (fun y => y * expRatio y) _ x :=
    (hasDerivAt_id x).mul (ratio_analytic x).differentiableAt.hasDerivAt
  rw [heq] at hh
  simpa using hh.unique ((hasDerivAt_exp x).sub_const 1)

theorem expRatio_deriv (x : ℝ) : deriv expRatio x =
    if x = 0 then 1 / 2 else (1 + (x - 1) * exp x) / x ^ 2 := by
  by_cases hx : x = 0
  · subst x
    simp only [↓reduceIte]
    have hh : HasDerivAt (fun y => expRatio y + y * deriv expRatio y) _ 0 :=
      (ratio_analytic 0).differentiableAt.hasDerivAt.add ((hasDerivAt_id (0 : ℝ)).mul
        (ratio_analytic 0).deriv.differentiableAt.hasDerivAt)
    rw [funext ratio_deriv_identity] at hh
    have h := hh.unique (hasDerivAt_exp 0)
    simp at h
    linarith
  · rw [ite_eq_right hx]
    have h := ratio_deriv_identity x
    rw [ratio_ne hx] at h
    field_simp [hx] at h ⊢
    linarith only [h]

private theorem ratio_deriv_pos (x : ℝ) : 0 < deriv expRatio x := by
  rw [expRatio_deriv]
  split_ifs with hx
  · norm_num
  · apply div_pos _ (sq_pos_of_ne_zero hx)
    have h := mul_lt_mul_of_pos_right (one_sub_lt_exp_neg hx) (exp_pos x)
    rw [← exp_add, neg_add_cancel, exp_zero] at h
    linarith

/-- The logarithm divided difference removes the apparent singularity in the
critical travel time. This also permits differentiation through equal rates. -/
private def timeFactor (d a l z : ℝ) : ℝ := (d * l - a * z) / (d ^ 2 * l)

private theorem time_smooth_form {d l : ℝ} (hd : d ≠ 0) (hl : l ≠ 0) (a z : ℝ) :
    criticalTime d a l z = timeFactor d a l z *
      dslope log 1 (1 + (a - d) * timeFactor d a l z) := by
  have he : 1 + (a - d) * timeFactor d a l z = a / d * (1 - z * (a - d) / (d * l)) := by
    unfold timeFactor; field_simp; ring
  by_cases ha : a = d
  · subst a
    simp [criticalTime, dslope_same, timeFactor]
    field_simp
  · rw [criticalTime, ite_eq_right ha, ← he]
    by_cases hb : timeFactor d a l z = 0
    · simp [hb]
    · have hn : 1 + (a - d) * timeFactor d a l z ≠ 1 := by
        have := mul_ne_zero (sub_ne_zero.mpr ha) hb
        intro h; apply this; linarith
      rw [dslope_of_ne _ hn, slope_def_field, log_one, sub_zero, add_sub_cancel_left]
      field_simp [hb, sub_ne_zero.mpr ha]

private theorem time_differentiable {d a l z : ℝ} (hd : 0 < d) (ha : 0 < a) (hz : 0 ≤ z)
    (hr : a * z < d * l) : DifferentiableAt ℝ
      (fun p : ℝ × ℝ => criticalTime d p.1 p.2 z) (a, l) := by
  have hl := load_pos hd ha hz hr
  let B := fun p : ℝ × ℝ => timeFactor d p.1 p.2 z
  have hb : DifferentiableAt ℝ B (a, l) := by dsimp [B, timeFactor]; fun_prop (disch := positivity)
  have he : 1 + (a - d) * B (a,l) = a / d * (1 - z * (a - d) / (d * l)) := by
    dsimp [B, timeFactor]; field_simp; ring
  have hp : 0 < 1 + (a - d) * B (a,l) := he ▸ logArg_pos hd ha hz hr
  have hg := ((analyticAt_log hp).dslope 1).differentiableAt
  apply DifferentiableAt.congr_of_eventuallyEq
      (f := fun p : ℝ × ℝ => B p * dslope log 1 (1 + (p.1 - d) * B p))
  · have hj : DifferentiableAt ℝ (fun p : ℝ × ℝ => 1 + (p.1 - d) * B p) (a, l) := by
      fun_prop (disch := assumption)
    exact hb.mul (hg.comp (a, l) hj)
  · have hn : ∀ᶠ p : ℝ × ℝ in 𝓝 (a,l), p.2 ≠ 0 :=
      continuous_snd.continuousAt.eventually_ne hl.ne'
    filter_upwards [hn] with p hp'
    exact time_smooth_form hd.ne' hp' p.1 z

/-- Chain rule along a differentiable stationary branch. Only the partial
derivative in the parameter direction contributes to the derivative of the peak. -/
private theorem envelope {F : ℝ × ℝ → ℝ} {T : ℝ → ℝ} {p v : ℝ}
    (hF : DifferentiableAt ℝ F (p, T p)) (hT : DifferentiableAt ℝ T p)
    (hp : HasDerivAt (fun q => F (q, T p)) v p)
    (ht : HasDerivAt (fun s => F (p, s)) 0 (T p)) :
    HasDerivAt (fun q => F (q, T q)) v p := by
  let A := fderiv ℝ F (p, T p)
  have hp' : A (1, 0) = v := (hF.hasFDerivAt.comp_hasDerivAt p
    ((hasDerivAt_id p).prodMk (hasDerivAt_const p (T p)))).unique hp
  have ht' : A (0, 1) = 0 := (hF.hasFDerivAt.comp_hasDerivAt (T p)
    ((hasDerivAt_const (T p) p).prodMk (hasDerivAt_id (T p)))).unique ht
  apply (hF.hasFDerivAt.comp_hasDerivAt p ((hasDerivAt_id p).prodMk hT.hasDerivAt)).congr_deriv
  change A (1, deriv T p) = v
  rw [show ((1, deriv T p) : ℝ × ℝ) = (1, 0) + deriv T p • (0, 1) by ext <;> simp,
    map_add, map_smul, hp', ht', smul_zero, add_zero]

private theorem peak_time_deriv {d a l z : ℝ} (hd : 0 < d) (ha : 0 < a) (hz : 0 ≤ z)
    (hr : a * z < d * l) : HasDerivAt (deficit d a l z) 0 (criticalTime d a l z) :=
  (deficit_hasDerivAt ..).congr_deriv (critical_stationary hd ha hz hr)

/-- Marginal peak oxygen deficit per unit of initial BOD at fixed rates. -/
theorem criticalDeficit_load_deriv {d a l z : ℝ} (hd : 0 < d) (ha : 0 < a) (hz : 0 ≤ z)
    (hr : a * z < d * l) :
    let t := criticalTime d a l z
    HasDerivAt (fun q => criticalDeficit d a q z)
      (d * exp (-d * t) * t * expRatio ((d - a) * t)) l := by
  let t := criticalTime d a l z
  apply envelope (F := fun p => deficit d a p.1 z p.2) (T := fun q => criticalTime d a q z)
  · unfold deficit
    have h := (ratio_analytic ((d - a) * t)).differentiableAt
    fun_prop (disch := assumption)
  · exact (time_differentiable hd ha hz hr).comp l ((differentiableAt_const a).prodMk
      differentiableAt_id)
  · exact ((((((hasDerivAt_id l).const_mul d).mul_const (exp (-d * t))).mul_const t).mul_const
      (expRatio ((d - a) * t))).add_const (z * exp (-a * t))).congr_deriv (by simp [t])
  · exact peak_time_deriv hd ha hz hr

/-- Marginal peak oxygen deficit per unit of reaeration, including at equal rates.
The derivative of the divided difference is given by expRatio_deriv. -/
theorem criticalDeficit_rate_deriv {d a l z : ℝ} (hd : 0 < d) (ha : 0 < a) (hz : 0 ≤ z)
    (hr : a * z < d * l) :
    let t := criticalTime d a l z
    HasDerivAt (fun q => criticalDeficit d q l z)
      (-(d * l * exp (-d * t) * t ^ 2 * deriv expRatio ((d - a) * t) +
        z * t * exp (-a * t))) a := by
  let t := criticalTime d a l z
  apply envelope (F := fun p => deficit d p.1 l z p.2) (T := fun q => criticalTime d q l z)
  · unfold deficit
    have h := (ratio_analytic ((d - a) * t)).differentiableAt
    fun_prop (disch := assumption)
  · have h : DifferentiableAt ℝ (fun q : ℝ => (q, l)) a := by fun_prop
    exact (time_differentiable hd ha hz hr).comp a h
  · have h := (ratio_analytic ((d - a) * t)).differentiableAt.hasDerivAt.comp a
      (((hasDerivAt_id a).const_sub d).mul_const t)
    apply ((h.const_mul (d * l * exp (-d * t) * t)).add
      ((((hasDerivAt_id a).neg.mul_const t).exp).const_mul z)).congr_deriv
    dsimp; ring
  · exact peak_time_deriv hd ha hz hr

/-- The two envelope sensitivities have strict signs throughout the interior-peak regime. -/
theorem criticalDeficit_sensitivity_signs {d a l z : ℝ} (hd : 0 < d) (ha : 0 < a)
    (hz : 0 ≤ z) (hr : a * z < d * l) :
    0 < deriv (fun q => criticalDeficit d a q z) l ∧
      deriv (fun q => criticalDeficit d q l z) a < 0 := by
  have hl := load_pos hd ha hz hr
  have ht := criticalTime_pos hd ha hz hr
  rw [(criticalDeficit_load_deriv hd ha hz hr).deriv, (criticalDeficit_rate_deriv hd ha hz hr).deriv]
  exact ⟨mul_pos (mul_pos (mul_pos hd (exp_pos _)) ht) (ratio_pos _),
    neg_neg_of_pos (add_pos_of_pos_of_nonneg
      (mul_pos (mul_pos (mul_pos (mul_pos hd hl) (exp_pos _)) (sq_pos_of_pos ht)) (ratio_deriv_pos _))
      (mul_nonneg (mul_nonneg hz ht.le) (exp_pos _).le))⟩

theorem criticalDeficit_load_strictMono {d a z : ℝ} (hd : 0 < d) (ha : 0 < a) (hz : 0 ≤ z) :
    StrictMonoOn (fun l => criticalDeficit d a l z) {l | a * z < d * l} := by
  intro x hx y _ hxy
  have hr (s : ℝ) (hs : s ∈ Icc x y) : a * z < d * s :=
    lt_of_lt_of_le hx (mul_le_mul_of_nonneg_left hs.1 hd.le)
  apply strictMonoOn_of_deriv_pos (convex_Icc x y)
    (fun s hs => (criticalDeficit_load_deriv hd ha hz (hr s hs)).continuousAt.continuousWithinAt)
    _ (left_mem_Icc.mpr hxy.le) (right_mem_Icc.mpr hxy.le) hxy
  intro s hs
  have hh := hr s (interior_subset hs)
  exact (criticalDeficit_sensitivity_signs hd ha hz hh).1

theorem criticalDeficit_rate_strictAnti {d l z : ℝ} (hd : 0 < d) (hz : 0 ≤ z) :
    StrictAntiOn (fun a => criticalDeficit d a l z) {a | 0 < a ∧ a * z < d * l} := by
  intro x hx y hy hxy
  have ha (s : ℝ) (hs : s ∈ Icc x y) : 0 < s := lt_of_lt_of_le hx.1 hs.1
  have hr (s : ℝ) (hs : s ∈ Icc x y) : s * z < d * l :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs.2 hz) hy.2
  apply strictAntiOn_of_deriv_neg (convex_Icc x y)
    (fun s hs => (criticalDeficit_rate_deriv hd (ha s hs) hz (hr s hs)).continuousAt.continuousWithinAt)
    _ (left_mem_Icc.mpr hxy.le) (right_mem_Icc.mpr hxy.le) hxy
  intro s hs
  have hs' := interior_subset hs
  have hh := hr s hs'
  have hp := ha s hs'
  exact (criticalDeficit_sensitivity_signs hd hp hz hh).2

/-- The steady downstream deficit recovers along a river of positive velocity. -/
theorem downstream_recovery {d a u : ℝ} (hd : 0 < d) (ha : 0 < a) (hu : 0 < u) (l z : ℝ) :
    Tendsto (fun x => deficit d a l z (travelTime x u)) atTop (𝓝 0) := by
  simpa only [travelTime_eq, Function.comp_def, id_eq] using
    (deficit_recovery hd ha l z).comp (tendsto_id.atTop_div_const hu)

end

theorem modelAssumptions_nonempty :
    Nonempty (ModelAssumptions 1 2 1 0 1 (trajectory 1 2 1 0)) := by
  exact ⟨⟨zero_lt_one, zero_lt_one, by norm_num, zero_le_one, le_rfl,
    trajectory_solves 1 2 1 0⟩⟩

end ChemPaperLib.EnvironmentalAndGeochemistry.StreeterPhelps
