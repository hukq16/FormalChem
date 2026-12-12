import ChemPaperLib.Dynamics.Flow
import ChemPaperLib.Kinetics.ArrheniusLaw
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Catalyst deactivation on stream

Time starts at fresh, unit activity. At each time the well-mixed reactor is
in quasi-steady material balance. For the separate yield calculation the
reactant concentration is held fixed, so activity multiplies the fresh
first-order production rate. Temperature compensation holds the deactivation
constant fixed while varying the intrinsic reaction rate.

Reference: O. Levenspiel, Chemical Reaction Engineering, 3rd ed. (1999), Ch. 21.
-/

namespace ChemPaperLib.SurfaceAndCatalysis.Deactivation

open Set Filter
open scoped Topology
open ChemPaperLib.Kinetics.ArrheniusLaw

noncomputable section

/-- Normalized activity and a first-order loss law over forward operating times. -/
structure ModelAssumptions (k : ℝ) (a : ℝ → ℝ) : Prop where
  fresh : a 0 = 1
  loss : ∀ t ≥ 0, HasDerivAt a (-k * a t) t

/-- The exponential trajectory realizes the initial condition and loss law. -/
theorem firstOrder_exp_solution (k : ℝ) :
    ModelAssumptions k (fun t => Real.exp (-k * t)) := by
  refine ⟨by simp, fun t _ => ?_⟩
  simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-k)).exp

/-- The integrating factor determines every solution on the physical half-line. -/
theorem firstOrder_unique {k : ℝ} {a : ℝ → ℝ} (h : ModelAssumptions k a)
    {t : ℝ} (ht : 0 ≤ t) : a t = Real.exp (-k * t) := by
  let f := fun s => a s * Real.exp (k * s)
  have hf (s : ℝ) (hs : 0 ≤ s) : HasDerivAt f 0 s := by
    apply ((h.loss s hs).fun_mul ((hasDerivAt_id s).const_mul k).exp).congr_deriv
    dsimp
    ring
  have heq := constant_of_has_deriv_right_zero
    (f := f) (a := 0) (b := t)
    (fun s hs => (hf s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hf s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  have hprod : a t * Real.exp (k * t) = 1 := by simpa [f, h.fresh] using heq
  rw [neg_mul, Real.exp_neg, ← one_div, eq_div_iff (Real.exp_pos _).ne']
  exact hprod

/-- Embed a scalar activity trajectory in the single-coordinate forward flow. -/
theorem firstOrder_forwardSolution {k : ℝ} {a : ℝ → ℝ} (h : ModelAssumptions k a) :
    Dynamics.IsGlobalForwardSolution (fun (x : Unit → ℝ) i => -k * x i)
      (fun _ => 1) (fun t _ => a t) := by
  apply (Dynamics.isGlobalForwardSolution_iff_ici _ _ _).mpr
  exact ⟨by simp [h.fresh], fun t ht =>
    hasDerivWithinAt_pi.mpr fun _ => (h.loss t ht).hasDerivWithinAt⟩

theorem firstOrder_strictAnti {k : ℝ} {a : ℝ → ℝ} (h : ModelAssumptions k a)
    (hk : 0 < k) : StrictAntiOn a (Ici 0) := by
  intro s hs t ht hst
  rw [firstOrder_unique h ht, firstOrder_unique h hs]
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hst (neg_lt_zero.mpr hk))

/-- The half-life is the unique forward time at half the fresh activity. -/
theorem firstOrder_halfLife_iff {k t : ℝ} {a : ℝ → ℝ} (h : ModelAssumptions k a)
    (hk : 0 < k) (ht : 0 ≤ t) : a t = 1 / 2 ↔ t = Real.log 2 / k := by
  rw [firstOrder_unique h ht, ← Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2),
    Real.exp_eq_exp, Real.log_div (by norm_num) (by norm_num), Real.log_one, eq_div_iff hk.ne']
  constructor <;> intro heq <;> linarith

/-- Unit initial activity and the quadratic loss law for the reciprocal trajectory. -/
theorem secondOrder_solution {k : ℝ} (hk : 0 ≤ k) :
    (1 + k * (0 : ℝ))⁻¹ = 1 ∧ ∀ t ≥ 0,
      HasDerivAt (fun s : ℝ => (1 + k * s)⁻¹) (-k * ((1 + k * t)⁻¹) ^ 2) t := by
  refine ⟨by simp, fun t ht => ?_⟩
  have hd : 1 + k * t ≠ 0 := by positivity
  apply (((hasDerivAt_id t).const_mul k).const_add 1).inv hd |>.congr_deriv
  dsimp
  field_simp

/-- Polynomial vector fields are Lipschitz on each compact ball containing both paths. -/
theorem secondOrder_unique {k t : ℝ} {a : ℝ → ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t)
    (h0 : a 0 = 1) (ha : ∀ s ≥ 0, HasDerivAt a (-k * a s ^ 2) s) :
    a t = (1 + k * t)⁻¹ := by
  let b := fun s : ℝ => (1 + k * s)⁻¹
  have hb := (secondOrder_solution hk).2
  have ca : ContinuousOn a (Icc 0 t) := fun s hs => (ha s hs.1).continuousAt.continuousWithinAt
  have cb : ContinuousOn b (Icc 0 t) := fun s hs => (hb s hs.1).continuousAt.continuousWithinAt
  obtain ⟨r, hr⟩ := ((isCompact_Icc.image_of_continuousOn ca).union
    (isCompact_Icc.image_of_continuousOn cb)).isBounded.subset_closedBall 0
  have smooth : ContDiffOn ℝ 1 (fun x : ℝ => -k * x ^ 2) (Metric.closedBall 0 r) := by fun_prop
  obtain ⟨K, hK⟩ := smooth.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall _ _) (isCompact_closedBall _ _)
  apply ODE_solution_unique_of_mem_Icc_right (v := fun _ x => -k * x ^ 2)
    (fun _ _ => hK) ca (fun s hs => (ha s hs.1).hasDerivWithinAt)
    (fun s hs => hr (Or.inl ⟨s, mem_Icc_of_Ico hs, rfl⟩)) cb
    (fun s hs => (hb s hs.1).hasDerivWithinAt)
    (fun s hs => hr (Or.inr ⟨s, mem_Icc_of_Ico hs, rfl⟩)) _ ⟨ht, le_rfl⟩
  simp [b, h0]

/-- X = d * a * (1 - X) is the normalized CSTR balance, with d the fresh Damkohler number. -/
theorem conversion_of_balance {d u X : ℝ} (hd : 0 ≤ d) (hu : 0 ≤ u)
    (hbal : X = d * u * (1 - X)) : X = d * u / (1 + d * u) := by
  apply (eq_div_iff (by positivity)).2
  linarith only [hbal]

theorem exitConversion_strictAnti {d k : ℝ} {a X : ℝ → ℝ} (h : ModelAssumptions k a)
    (hd : 0 < d) (hk : 0 < k) (hbal : ∀ t ≥ 0, X t = d * a t * (1 - X t)) :
    StrictAntiOn X (Ici 0) := by
  have pos (t : ℝ) (ht : 0 ≤ t) : 0 < a t := firstOrder_unique h ht ▸ Real.exp_pos _
  intro s hs t ht hst
  rw [conversion_of_balance hd.le (pos t ht).le (hbal t ht),
    conversion_of_balance hd.le (pos s hs).le (hbal s hs)]
  apply (div_lt_div_iff₀ (by have := pos t ht; positivity) (by have := pos s hs; positivity)).2
  linarith only [mul_lt_mul_of_pos_left (firstOrder_strictAnti h hk hs ht hst) hd]

/-- Product accumulated at a fixed reactant concentration and fresh rate r. -/
def cumulativeYield (r : ℝ) (a : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in 0..t, r * a s

private theorem yield_integral {k r t : ℝ} {a : ℝ → ℝ} (h : ModelAssumptions k a)
    (ht : 0 ≤ t) : cumulativeYield r a t = ∫ s in 0..t, r * Real.exp (-k * s) := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  exact fun s hs => congrArg (r * ·) (firstOrder_unique h hs.1)

theorem cumulativeYield_eq {k r t : ℝ} {a : ℝ → ℝ} (h : ModelAssumptions k a)
    (hk : k ≠ 0) (ht : 0 ≤ t) :
    cumulativeYield r a t = (r / k) * (1 - Real.exp (-k * t)) := by
  rw [yield_integral h ht, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hk), integral_exp]
  simp [smul_eq_mul, div_eq_mul_inv]
  ring

/-- Compare two ODE trajectories at the same positive duration and initial production rate. -/
theorem cumulativeYield_strictAnti {k₁ k₂ r t : ℝ} {a b : ℝ → ℝ}
    (ha : ModelAssumptions k₁ a) (hb : ModelAssumptions k₂ b)
    (hk : k₁ < k₂) (hr : 0 < r) (ht : 0 < t) : cumulativeYield r b t < cumulativeYield r a t := by
  rw [yield_integral hb ht.le, yield_integral ha ht.le]
  have lt (s : ℝ) (hs : 0 < s) : r * Real.exp (-k₂ * s) < r * Real.exp (-k₁ * s) :=
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg hk) hs)) hr
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt ht
    (by fun_prop) (by fun_prop) (fun s hs => (lt s hs.1).le) ⟨t, ⟨ht.le, le_rfl⟩, lt t ht⟩

theorem cumulativeYield_tendsto {k r : ℝ} {a : ℝ → ℝ} (h : ModelAssumptions k a)
    (hk : 0 < k) : Tendsto (cumulativeYield r a) atTop (𝓝 (r / k)) := by
  have decay : Tendsto (fun t : ℝ => Real.exp (-k * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hk))
  have lim := (tendsto_const_nhds (x := (1 : ℝ))).sub decay
  apply Tendsto.congr' _ (by simpa using lim.const_mul (r / k))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simpa only [neg_mul] using (cumulativeYield_eq (r := r) h hk.ne' ht).symm

/-- Constant effective rate fixes the required reciprocal temperature. -/
theorem constantRate_iff_reciprocalTemperature {A E R T₀ T k t : ℝ} {a : ℝ → ℝ}
    (h : ModelAssumptions k a) (ht : 0 ≤ t) (hA : 0 < A) (hE : 0 < E)
    (hR : 0 < R) (hT₀ : 0 < T₀) (hT : 0 < T) :
    a t * arrhenius A E R T = arrhenius A E R T₀ ↔
      1 / T = 1 / T₀ - k * t / (E / R) := by
  have hq := arrhenius_two_temperatures (Ea := E) hA hR hT₀ hT
  have hbase := arrhenius_pos (Ea := E) (R := R) (T := T₀) hA
  have hcur := arrhenius_pos (Ea := E) (R := R) (T := T) hA
  rw [firstOrder_unique h ht, neg_mul, Real.exp_neg, inv_mul_eq_div, div_eq_iff (Real.exp_pos _).ne']
  have hequiv : arrhenius A E R T = arrhenius A E R T₀ * Real.exp (k * t) ↔
      Real.log (arrhenius A E R T / arrhenius A E R T₀) = k * t := by
    rw [← Real.exp_eq_exp (x := Real.log _) (y := k * t), Real.exp_log (div_pos hcur hbase),
      div_eq_iff hbase.ne', mul_comm (Real.exp (k * t))]
  rw [hequiv, hq]
  have hn := (div_pos hE hR).ne'
  have equiv : k * t / (E / R) = 1 / T₀ - 1 / T ↔ 1 / T = 1 / T₀ - k * t / (E / R) := by
    constructor <;> intro he <;> linarith only [he]
  rw [← equiv, div_eq_iff hn]
  constructor <;> intro he <;> linarith only [he]

/-- A finite positive operating temperature exists exactly before reciprocal temperature vanishes. -/
theorem constantRate_feasible_iff {A E R T₀ k t : ℝ} {a : ℝ → ℝ}
    (h : ModelAssumptions k a) (ht : 0 ≤ t) (hA : 0 < A) (hE : 0 < E)
    (hR : 0 < R) (hT₀ : 0 < T₀) :
    (∃ T > 0, a t * arrhenius A E R T = arrhenius A E R T₀) ↔
      0 < 1 / T₀ - k * t / (E / R) := by
  constructor
  · rintro ⟨T, hT, he⟩
    rw [← (constantRate_iff_reciprocalTemperature h ht hA hE hR hT₀ hT).mp he]
    positivity
  · intro hp
    refine ⟨_, inv_pos.mpr hp, (constantRate_iff_reciprocalTemperature h ht hA hE hR hT₀
      (inv_pos.mpr hp)).mpr ?_⟩
    simp

theorem constantRate_temperature_strictMono {A E R T₀ k : ℝ} {a T : ℝ → ℝ} {times : Set ℝ}
    (h : ModelAssumptions k a) (hk : 0 < k) (hA : 0 < A) (hE : 0 < E)
    (hR : 0 < R) (hT₀ : 0 < T₀) (hs : times ⊆ Ici 0) (hpos : ∀ t ∈ times, 0 < T t)
    (hrate : ∀ t ∈ times, a t * arrhenius A E R (T t) = arrhenius A E R T₀) :
    StrictMonoOn T times := by
  have recip (t : ℝ) (ht : t ∈ times) :=
    (constantRate_iff_reciprocalTemperature h (hs ht) hA hE hR hT₀ (hpos t ht)).mp (hrate t ht)
  intro s hst t htt hlt
  apply (one_div_lt_one_div (hpos t htt) (hpos s hst)).mp
  rw [recip t htt, recip s hst]
  exact sub_lt_sub_left (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt hk) (div_pos hE hR)) _

/-- Use the initial condition and differential law to identify the trajectory and its half-life. -/
theorem modelAssumptions_bridge {k : ℝ} {a : ℝ → ℝ} (h : ModelAssumptions k a) (hk : 0 < k) :
    EqOn a (fun t => Real.exp (-k * t)) (Ici 0) ∧ a (Real.log 2 / k) = 1 / 2 :=
  ⟨fun _ ht => firstOrder_unique h ht,
    (firstOrder_halfLife_iff h hk (div_nonneg (Real.log_nonneg (by norm_num)) hk.le)).mpr rfl⟩

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions 1 (fun t => Real.exp (-1 * t))) :=
  ⟨firstOrder_exp_solution 1⟩

end ChemPaperLib.SurfaceAndCatalysis.Deactivation
