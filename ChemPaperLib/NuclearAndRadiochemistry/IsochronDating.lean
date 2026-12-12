import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Isochron dating

A stable reference isotope has constant inventory. Each parent decay removes one
parent atom and produces one daughter atom. The balance laws below apply after
closure. All ratios refer to the same reference isotope within each sample.

The lines used to test for a common initial ratio pass through the measured
points with the slope dictated by the common age. Fitting a line to noisy data
and estimating its slope error are statistical steps outside these balance laws.
The uncertainty calculation propagates a supplied slope error at fixed decay rate.
-/

namespace ChemPaperLib.NuclearAndRadiochemistry.IsochronDating

open Set

/-- Inventories in a closed sample with one parent-daughter decay channel. -/
structure Sample (rate : ℝ) where
  parent : ℝ → ℝ
  daughter : ℝ → ℝ
  reference : ℝ
  reference_pos : 0 < reference
  parent_law : ∀ t ∈ Ici 0, HasDerivWithinAt parent (-(rate * parent t)) (Ici 0) t
  daughter_law : ∀ t ∈ Ici 0, HasDerivWithinAt daughter (rate * parent t) (Ici 0) t

noncomputable section

variable {rate t : ℝ} {ι : Type*}

def Sample.parentRatio (s : Sample rate) (u : ℝ) : ℝ := s.parent u / s.reference

def Sample.daughterRatio (s : Sample rate) (u : ℝ) : ℝ := s.daughter u / s.reference

private theorem constant_on_elapsed_time {f : ℝ → ℝ}
    (hf : ∀ u ∈ Ici 0, HasDerivWithinAt f 0 (Ici 0) u) (ht : 0 ≤ t) : f t = f 0 := by
  apply constant_of_has_deriv_right_zero (a := 0) (b := t) _ _ t ⟨ht, le_rfl⟩
  · exact fun u hu => ((hf u hu.1).continuousWithinAt).mono Icc_subset_Ici_self
  · exact fun u hu => (hf u hu.1).mono (Ici_subset_Ici.mpr hu.1)

/-- Integrating the parent balance reconstructs the inventory at closure. -/
theorem parent_at_closure (s : Sample rate) (ht : 0 ≤ t) :
    s.parent 0 = s.parent t * Real.exp (rate * t) := by
  have h := constant_on_elapsed_time (f := fun u => s.parent u * Real.exp (rate * u))
    (fun u hu => by
      have he := ((hasDerivAt_id u).const_mul rate).exp
      convert (s.parent_law u hu).mul he.hasDerivWithinAt using 1 <;> simp [Pi.mul_def]
      ring) ht
  simpa using h.symm

/-- Conservation follows by adding the opposing balance laws. -/
theorem total_inventory_conserved (s : Sample rate) (ht : 0 ≤ t) :
    s.parent t + s.daughter t = s.parent 0 + s.daughter 0 := by
  apply constant_on_elapsed_time (f := fun u => s.parent u + s.daughter u) _ ht
  intro u hu
  simpa only [Pi.add_def, neg_add_cancel] using (s.parent_law u hu).add (s.daughter_law u hu)

theorem daughter_ingrowth (s : Sample rate) (ht : 0 ≤ t) :
    s.daughter t - s.daughter 0 = s.parent t * (Real.exp (rate * t) - 1) := by
  have h := total_inventory_conserved s ht
  rw [parent_at_closure s ht] at h
  linarith only [h]

theorem isotope_ratio_affine (s : Sample rate) (ht : 0 ≤ t) :
    s.daughterRatio t = s.daughterRatio 0 + (Real.exp (rate * t) - 1) * s.parentRatio t := by
  unfold Sample.daughterRatio Sample.parentRatio
  field_simp [s.reference_pos.ne']
  linarith only [daughter_ingrowth s ht]

theorem suite_isochron_iff (s : ι → Sample rate) (ht : 0 ≤ t) (b : ℝ) :
    (∀ i, (s i).daughterRatio 0 = b) ↔
      ∀ i, (s i).daughterRatio t = b + (Real.exp (rate * t) - 1) * (s i).parentRatio t := by
  simp only [isotope_ratio_affine _ ht, add_left_inj]

/-- The line through each observation with the physical slope is evaluated at x = 0. -/
theorem common_intercept_iff (s : ι → Sample rate) (ht : 0 ≤ t) (b : ℝ) :
    (∀ i, (s i).daughterRatio 0 = b) ↔
      ∀ i, (fun x : ℝ => (s i).daughterRatio t +
        (Real.exp (rate * t) - 1) * (x - (s i).parentRatio t)) 0 = b := by
  simp only [isotope_ratio_affine _ ht, zero_sub, mul_neg, add_neg_cancel_right]

/-- A secant through two different parent ratios determines the physical slope. -/
theorem slope_from_two_samples (a b : Sample rate) (ht : 0 ≤ t)
    (hc : a.daughterRatio 0 = b.daughterRatio 0) (hx : a.parentRatio t ≠ b.parentRatio t) :
    (a.daughterRatio t - b.daughterRatio t) / (a.parentRatio t - b.parentRatio t) =
      Real.exp (rate * t) - 1 := by
  rw [div_eq_iff (sub_ne_zero.mpr hx), isotope_ratio_affine a ht, isotope_ratio_affine b ht, hc]
  ring

theorem slope_nonneg_iff (hr : 0 < rate) :
    0 ≤ Real.exp (rate * t) - 1 ↔ 0 ≤ t := by
  rw [sub_nonneg, Real.one_le_exp_iff, mul_nonneg_iff_of_pos_left hr]

/-- Solve the slope equation before differentiating its inverse. -/
theorem age_from_slope_iff {m : ℝ} (hr : 0 < rate) (hm : 0 < 1 + m) :
    Real.exp (rate * t) - 1 = m ↔ t = Real.log (1 + m) / rate := by
  rw [eq_div_iff hr.ne']
  constructor
  · intro h
    rw [show 1 + m = Real.exp (rate * t) by linarith, Real.log_exp, mul_comm]
  · intro h
    rw [mul_comm, h, Real.exp_log hm]
    ring

theorem age_from_two_samples (a b : Sample rate) (hr : 0 < rate) (ht : 0 ≤ t)
    (hc : a.daughterRatio 0 = b.daughterRatio 0) (hx : a.parentRatio t ≠ b.parentRatio t) :
    t = Real.log (1 + (a.daughterRatio t - b.daughterRatio t) /
      (a.parentRatio t - b.parentRatio t)) / rate := by
  rw [slope_from_two_samples a b ht hc hx]
  exact (age_from_slope_iff hr (by linarith [Real.exp_pos (rate * t)])).1 rfl

theorem age_hasDerivAt {m : ℝ} (hr : 0 < rate) (hm : 0 < 1 + m) :
    HasDerivAt (fun x : ℝ => Real.log (1 + x) / rate) (1 / (rate * (1 + m))) m := by
  have h := ((((hasDerivAt_id m).const_add 1).log hm.ne').div_const rate)
  convert h using 1
  · rfl
  · change 1 / (rate * (1 + m)) = 1 / (1 + m) / rate
    field_simp [hr.ne', hm.ne']

/-- Absolute first-order propagation for a nonnegative slope uncertainty. -/
theorem first_order_age_uncertainty {m sigma : ℝ} (hr : 0 < rate) (hm : 0 < 1 + m)
    (hs : 0 ≤ sigma) :
    |deriv (fun x : ℝ => Real.log (1 + x) / rate) m * sigma| = sigma / (rate * (1 + m)) := by
  rw [(age_hasDerivAt hr hm).deriv, abs_of_nonneg (mul_nonneg (by positivity) hs)]
  ring

theorem finite_age_change {m delta : ℝ} (hm : 0 < 1 + m) (hd : 0 < 1 + (m + delta)) :
    Real.log (1 + (m + delta)) / rate - Real.log (1 + m) / rate =
      Real.log ((1 + (m + delta)) / (1 + m)) / rate := by
  rw [Real.log_div hd.ne' hm.ne', sub_div]

/-- Every strictly positive finite slope increment gives less than its tangent estimate. -/
theorem finite_age_change_lt_linear {m delta : ℝ} (hr : 0 < rate) (hm : 0 < 1 + m)
    (hd : 0 < delta) :
    Real.log (1 + (m + delta)) / rate - Real.log (1 + m) / rate <
      delta / (rate * (1 + m)) := by
  rw [finite_age_change hm (by linarith only [hd, hm])]
  have hq : 1 < (1 + (m + delta)) / (1 + m) := by
    rw [lt_div_iff₀ hm]
    linarith
  have hlog := Real.log_lt_sub_one_of_pos (lt_trans zero_lt_one hq) hq.ne'
  calc
    _ < ((1 + (m + delta)) / (1 + m) - 1) / rate := div_lt_div_of_pos_right hlog hr
    _ = _ := by field_simp; ring

/-- A suite with a common initial ratio and an identifiable two-point slope. -/
structure ModelAssumptions (ι : Type*) where
  rate : ℝ
  age : ℝ
  intercept : ℝ
  samples : ι → Sample rate
  rate_pos : 0 < rate
  age_nonneg : 0 ≤ age
  common_initial : ∀ i, (samples i).daughterRatio 0 = intercept
  first : ι
  second : ι
  distinct_parent : (samples first).parentRatio age ≠ (samples second).parentRatio age

private def closedSample (p d : ℝ) : Sample 1 where
  parent := fun u => p * Real.exp (-u)
  daughter := fun u => d + p - p * Real.exp (-u)
  reference := 1
  reference_pos := zero_lt_one
  parent_law := fun u _ => by
    convert (((hasDerivAt_id u).neg.exp.const_mul p).hasDerivWithinAt) using 1 <;> simp
  daughter_law := fun u _ => by
    convert ((hasDerivAt_const u (d + p)).sub
      ((hasDerivAt_id u).neg.exp.const_mul p)).hasDerivWithinAt using 1 <;> simp [Pi.sub_def]

/-- Even an exact line through arbitrarily many points can have a nonphysical slope. -/
theorem collinearity_without_common_initial :
    ∃ s : ℕ → Sample 1, (∀ n, (s n).daughterRatio 0 = 1 + (s n).parentRatio 0) ∧
      (∀ i j, (s i).parentRatio 0 = (s j).parentRatio 0 → i = j) ∧
      ¬ ∃ b, ∀ n, (s n).daughterRatio 0 = b := by
  refine ⟨fun n => closedSample n (1 + n), ?_, ?_, ?_⟩
  · simp [closedSample, Sample.daughterRatio, Sample.parentRatio]
  · simp [closedSample, Sample.parentRatio]
  · rintro ⟨b, hb⟩
    have h0 := hb 0
    have h1 := hb 1
    norm_num [closedSample, Sample.daughterRatio] at h0 h1
    linarith

private theorem model_nonempty : Nonempty (ModelAssumptions ℕ) := by
  refine ⟨{ rate := 1, age := 1, intercept := 2, samples := fun n => closedSample (n + 1) 2,
            rate_pos := zero_lt_one, age_nonneg := zero_le_one, common_initial := ?_,
            first := 0, second := 1, distinct_parent := ?_ }⟩
  · simp [Sample.daughterRatio, closedSample]
  · norm_num [Sample.parentRatio, closedSample]

theorem modelAssumptions_bridge (M : ModelAssumptions ι) :
    let m := ((M.samples M.first).daughterRatio M.age - (M.samples M.second).daughterRatio M.age) /
      ((M.samples M.first).parentRatio M.age - (M.samples M.second).parentRatio M.age)
    (∀ i, (M.samples i).daughterRatio M.age = M.intercept + m * (M.samples i).parentRatio M.age) ∧
      0 ≤ m ∧ M.age = Real.log (1 + m) / M.rate ∧
      ∀ sigma : ℝ, 0 ≤ sigma →
        |deriv (fun x : ℝ => Real.log (1 + x) / M.rate) m * sigma| = sigma / (M.rate * (1 + m)) := by
  dsimp only
  rw [slope_from_two_samples _ _ M.age_nonneg
    ((M.common_initial M.first).trans (M.common_initial M.second).symm) M.distinct_parent]
  have hm := (slope_nonneg_iff M.rate_pos).2 M.age_nonneg
  have hp : 0 < 1 + (Real.exp (M.rate * M.age) - 1) := by linarith
  exact ⟨(suite_isochron_iff _ M.age_nonneg _).1 M.common_initial, hm,
    (age_from_slope_iff M.rate_pos hp).1 rfl, fun _ => first_order_age_uncertainty M.rate_pos hp⟩

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions ℕ) :=
  model_nonempty

end ChemPaperLib.NuclearAndRadiochemistry.IsochronDating
