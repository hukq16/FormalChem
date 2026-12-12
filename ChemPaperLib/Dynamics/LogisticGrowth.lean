import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic

/-!
# Logistic growth: closed form, equilibria and stability

The scalar logistic equation with positive rate and positive carrying capacity has the
closed form obtained by separating variables. The form used here is
`K x₀ e^{rt} / (K + x₀ (e^{rt} - 1))`, whose denominator is at least `K` for `x₀ ≥ 0`
and `t ≥ 0`, so the solution exists for all non-negative times including the degenerate
initial datum `x₀ = 0`, where it is identically zero. On the positive half-line the vector
field is positive between `0` and `K` and negative above `K`, so solutions with
`0 < x₀ < K` increase monotonically towards `K`, while solutions with `x₀ > K` decrease
monotonically towards `K`; the catalogue phrase "monotone increasing for all positive
initial conditions" is therefore false above the carrying capacity and is corrected here.
Positive solutions of the initial-value problem are unique: the quotient
`(K / x - 1) e^{rt}` has zero derivative and is therefore constant. Delay, stochastic and
spatially extended variants are excluded.
-/

namespace ChemPaperLib.Dynamics.LogisticGrowth

noncomputable section

open Filter Topology

/-- Parameters of a scalar logistic model with initial datum below the capacity. -/
structure ModelAssumptions where
  K : ℝ
  K_pos : 0 < K
  r : ℝ
  r_pos : 0 < r
  x0 : ℝ
  x0_pos : 0 < x0
  x0_lt_K : x0 < K

/-- Right-hand side of the logistic equation. -/
noncomputable def rhs (r K x : ℝ) : ℝ := r * x * (1 - x / K)

/-- Logistic solution in the singularity-free form `K x₀ e^{rt} / (K + x₀ (e^{rt} - 1))`. -/
noncomputable def logistic (K r x0 t : ℝ) : ℝ :=
  K * x0 * Real.exp (r * t) / (K + x0 * (Real.exp (r * t) - 1))

/-- Denominator of the closed form. -/
noncomputable def logisticDenominator (K x0 t : ℝ) : ℝ :=
  K + x0 * (Real.exp t - 1)

theorem logisticDenominator_pos {K r x0 t : ℝ} (hK : 0 < K) (hr : 0 < r) (hx0 : 0 ≤ x0)
    (ht : 0 ≤ t) : 0 < logisticDenominator K x0 (r * t) := by
  have hKpos : 0 < K := hK
  unfold logisticDenominator
  have h1 : 1 ≤ Real.exp (r * t) := Real.one_le_exp (mul_nonneg hr.le ht)
  have h2 : 0 ≤ x0 * (Real.exp (r * t) - 1) := mul_nonneg hx0 (by linarith)
  linarith [hKpos, h1, h2]

/-- The denominator never falls below the carrying capacity on the non-negative half-line. -/
theorem logisticDenominator_ge {K r x0 t : ℝ} (hK : 0 < K) (hr : 0 < r) (hx0 : 0 ≤ x0)
    (ht : 0 ≤ t) : K ≤ logisticDenominator K x0 (r * t) := by
  have hKpos : 0 < K := hK
  unfold logisticDenominator
  have h1 : 1 ≤ Real.exp (r * t) := Real.one_le_exp (mul_nonneg hr.le ht)
  have h2 : 0 ≤ x0 * (Real.exp (r * t) - 1) := mul_nonneg hx0 (by linarith)
  linarith [hKpos, h1, h2]

theorem logistic_denominator_pos {K r x0 t : ℝ} (hK : 0 < K) (hr : 0 < r) (hx0 : 0 < x0)
    (ht : 0 ≤ t) : 0 < K + x0 * (Real.exp (r * t) - 1) := by
  simpa [logisticDenominator] using logisticDenominator_pos hK hr hx0.le ht

theorem logistic_zero {K r x0 : ℝ} (hK : K ≠ 0) : logistic K r x0 0 = x0 := by
  unfold logistic
  rw [mul_zero, Real.exp_zero, mul_one, sub_self, mul_zero, add_zero]
  exact mul_div_cancel_left₀ x0 hK

/-- For vanishing initial datum the solution is identically zero. -/
theorem logistic_eq_zero_of_x0_eq_zero {K r x0 t : ℝ} (hx0 : x0 = 0) :
    logistic K r x0 t = 0 := by
  subst hx0
  unfold logistic
  ring

/-- For initial datum at the capacity the solution is constant. -/
theorem logistic_eq_capacity {K r t : ℝ} (hK : 0 < K) :
    logistic K r K t = K := by
  unfold logistic
  have _he : 0 < Real.exp (r * t) := Real.exp_pos _
  field_simp
  ring

theorem logistic_pos {K r x0 t : ℝ} (hK : 0 < K) (hr : 0 < r) (hx0 : 0 < x0)
    (ht : 0 ≤ t) : 0 < logistic K r x0 t := by
  unfold logistic
  have hden := logistic_denominator_pos hK hr hx0 ht
  exact div_pos (mul_pos (mul_pos hK hx0) (Real.exp_pos _)) hden

theorem logistic_lt_capacity {K r x0 t : ℝ} (hK : 0 < K) (hx0 : 0 < x0) (h : x0 < K) :
    logistic K r x0 t < K := by
  unfold logistic
  have he : 0 < Real.exp (r * t) := Real.exp_pos _
  have hden : 0 < K + x0 * (Real.exp (r * t) - 1) := by
    have h1 : 0 < x0 * Real.exp (r * t) := mul_pos hx0 he
    nlinarith
  rw [div_lt_iff₀ hden]
  nlinarith

theorem logistic_gt_capacity {K r x0 t : ℝ} (hK : 0 < K) (hr : 0 < r) (h : K < x0)
    (ht : 0 ≤ t) : K < logistic K r x0 t := by
  unfold logistic
  have _he : 0 < Real.exp (r * t) := Real.exp_pos _
  have hden := logistic_denominator_pos hK hr (hK.trans h) ht
  rw [lt_div_iff₀ hden]
  nlinarith

/-- The closed form is identical to the deviation form `K / (1 + ((K - x₀)/x₀) e^{-rt})`. -/
theorem logistic_eq_deviation_form {K r x0 t : ℝ} (hK : K ≠ 0) (hx0 : x0 ≠ 0) :
    logistic K r x0 t = K / (1 + ((K - x0) / x0) * Real.exp (-(r * t))) := by
  unfold logistic
  have _he : 0 < Real.exp (r * t) := Real.exp_pos _
  have he' : Real.exp (-(r * t)) = (Real.exp (r * t))⁻¹ := by
    rw [← Real.exp_neg]
  rw [he']
  field_simp
  ring

/-- The closed-form solution satisfies the logistic differential equation. -/
theorem logistic_hasDerivAt {K r x0 t : ℝ} (hK : 0 < K) (hx0 : 0 ≤ x0) (hr : 0 < r)
    (ht : 0 ≤ t) :
    HasDerivAt (logistic K r x0) (rhs r K (logistic K r x0 t)) t := by
  have hDpos : 0 < K + x0 * (Real.exp (r * t) - 1) := by
    simpa [logisticDenominator] using logisticDenominator_pos hK hr hx0 ht
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (r * s)) (Real.exp (r * t) * r) t := by
    have h1 : HasDerivAt (fun s : ℝ => r * s) r t := by
      simpa using (hasDerivAt_id t).const_mul r
    have h2 := (Real.hasDerivAt_exp (r * t)).comp t h1
    simpa [Function.comp_def] using h2
  have hden : HasDerivAt (fun s : ℝ => K + x0 * (Real.exp (r * s) - 1))
      (x0 * (Real.exp (r * t) * r)) t := by
    have h := ((hexp.sub_const 1).const_mul x0).const_add K
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  have hnum : HasDerivAt (fun s : ℝ => K * x0 * Real.exp (r * s))
      (K * x0 * (Real.exp (r * t) * r)) t := by
    have h := hexp.const_mul (K * x0)
    simpa [mul_assoc] using h
  have hquot := HasDerivAt.div hnum hden hDpos.ne'
  have hval : (K * x0 * (Real.exp (r * t) * r) * (K + x0 * (Real.exp (r * t) - 1)) -
      K * x0 * Real.exp (r * t) * (x0 * (Real.exp (r * t) * r))) /
      (K + x0 * (Real.exp (r * t) - 1)) ^ 2 = rhs r K (logistic K r x0 t) := by
    unfold rhs logistic
    have _he : 0 < Real.exp (r * t) := Real.exp_pos _
    field_simp
  convert hquot using 1
  · funext s
    rfl
  · exact hval.symm

theorem rhs_pos_of_between {r K x : ℝ} (hr : 0 < r) (hK : 0 < K) (hx : 0 < x) (h : x < K) :
    0 < rhs r K x := by
  unfold rhs
  have h1 : 0 < 1 - x / K := by
    rw [sub_pos, div_lt_one hK]
    exact h
  exact mul_pos (mul_pos hr hx) h1

theorem rhs_neg_above {r K x : ℝ} (hr : 0 < r) (hK : 0 < K) (h : K < x) :
    rhs r K x < 0 := by
  unfold rhs
  have h1 : 1 - x / K < 0 := by
    rw [sub_neg, one_lt_div hK]
    exact h
  have hx : 0 < x := hK.trans h
  exact mul_neg_of_pos_of_neg (mul_pos hr hx) h1

/-- With `0 < x₀ < K` the solution increases strictly on the non-negative half-line. -/
theorem logistic_strictMono {K r x0 : ℝ} (hK : 0 < K) (hr : 0 < r) (hx0 : 0 < x0)
    (h : x0 < K) : StrictMonoOn (logistic K r x0) (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  · intro s hs
    exact (logistic_hasDerivAt hK hx0.le hr hs).continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    rw [(logistic_hasDerivAt hK hx0.le hr (le_of_lt hs)).deriv]
    exact rhs_pos_of_between hr hK (logistic_pos hK hr hx0 (le_of_lt hs))
      (logistic_lt_capacity hK hx0 h)

/-- With `x₀ > K` the solution decreases strictly on the non-negative half-line. -/
theorem logistic_strictAnti {K r x0 : ℝ} (hK : 0 < K) (hr : 0 < r) (h : K < x0) :
    StrictAntiOn (logistic K r x0) (Set.Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 0)
  · intro s hs
    exact (logistic_hasDerivAt hK (le_of_lt (hK.trans h)) hr hs).continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    rw [(logistic_hasDerivAt hK (le_of_lt (hK.trans h)) hr (le_of_lt hs)).deriv]
    exact rhs_neg_above hr hK (logistic_gt_capacity hK hr h (le_of_lt hs))

theorem logistic_tendsto {K r x0 : ℝ} (hr : 0 < r) (hK : K ≠ 0) (hx0 : x0 ≠ 0) :
    Tendsto (logistic K r x0) atTop (nhds K) := by
  have hexp : Tendsto (fun t : ℝ => Real.exp (-(r * t))) atTop (nhds 0) := by
    have h1 : Tendsto (fun t : ℝ => -(r * t)) atTop atBot := by
      have h2 : Tendsto (fun t : ℝ => r * t) atTop atTop :=
        tendsto_id.const_mul_atTop hr
      exact tendsto_neg_atTop_atBot.comp h2
    simpa [Function.comp_def] using Real.tendsto_exp_atBot.comp h1
  have hden : Tendsto (fun t : ℝ => 1 + ((K - x0) / x0) * Real.exp (-(r * t))) atTop
      (nhds 1) := by
    have hm : Tendsto (fun t : ℝ => ((K - x0) / x0) * Real.exp (-(r * t))) atTop
        (nhds (((K - x0) / x0) * 0)) := tendsto_const_nhds.mul hexp
    simpa using hm.const_add 1
  have hfun : (logistic K r x0) =
      (fun _ : ℝ => K) / (fun t : ℝ => 1 + ((K - x0) / x0) * Real.exp (-(r * t))) := by
    funext t
    exact logistic_eq_deviation_form hK hx0
  rw [hfun]
  have hlim := Filter.Tendsto.div (tendsto_const_nhds (x := K)) hden one_ne_zero
  simpa using hlim

theorem equilibrium_zero (r K : ℝ) : rhs r K 0 = 0 := by
  unfold rhs
  ring

theorem equilibrium_capacity (r K : ℝ) (hK : K ≠ 0) : rhs r K K = 0 := by
  unfold rhs
  field_simp
  ring

theorem rhs_zero_iff {r K x : ℝ} (hr : r ≠ 0) (hK : K ≠ 0) :
    rhs r K x = 0 ↔ x = 0 ∨ x = K := by
  unfold rhs
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hr
      · exact Or.inl h2
    · right
      have hx : x / K = 1 := by linarith
      rw [div_eq_one_iff_eq hK] at hx
      exact hx
  · rintro (rfl | rfl)
    · ring
    · field_simp
      ring

/-- Every positive forward solution of the logistic initial-value problem agrees with the
closed form on the non-negative half-line: the quotient `(K / x - 1) e^{rt}` has vanishing
derivative and is therefore constant there.

Only the forward time domain is required. A globally positive solution of the logistic
equation need not exist: for `K = r = 1` and `x₀ = 2` the closed form itself blows up at
`t = -log 2`, so the singularity-free forward formulation is the correct one. -/
theorem solution_unique {K r x0 : ℝ} (hK : 0 < K) (hx0 : 0 < x0)
    {y : ℝ → ℝ} (hy_pos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < y t) (hy0 : y 0 = x0)
    (hyd : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt y (rhs r K (y t)) (Set.Ici 0) t) :
    Set.EqOn y (logistic K r x0) (Set.Ici (0 : ℝ)) := by
  set w : ℝ → ℝ := fun s => (K * (y s)⁻¹ - 1) * Real.exp (r * s) with hw
  have hexp : ∀ s : ℝ, HasDerivAt (fun t : ℝ => Real.exp (r * t))
      (Real.exp (r * s) * r) s := by
    intro s
    have h1 : HasDerivAt (fun t : ℝ => r * t) r s := by
      simpa using (hasDerivAt_id s).const_mul r
    have h2 := (Real.hasDerivAt_exp (r * s)).comp s h1
    simpa [Function.comp_def] using h2
  have hwderiv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt w 0 (Set.Ici 0) s := by
    intro s hs
    have hy : HasDerivWithinAt y (rhs r K (y s)) (Set.Ici 0) s := hyd s hs
    have hyne : y s ≠ 0 := (hy_pos s hs).ne'
    have hinv := hy.inv hyne
    have hsub := (hinv.const_mul K).sub_const 1
    have hprod := hsub.mul (hexp s).hasDerivWithinAt
    rw [hw]
    convert hprod using 1
    unfold rhs
    field_simp [hyne, hK.ne']
    have hyK : y s * (K * y⁻¹ s - 1) = K - y s := by
      change y s * (K * (y s)⁻¹ - 1) = K - y s
      field_simp
    rw [hyK]
    ring
  have hconstIoi : ∃ c, ∀ s ∈ Set.Ioi (0 : ℝ), w s = c := by
    refine isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi ?_ ?_
    · intro s hs
      exact ((hwderiv s (Set.Ioi_subset_Ici_self hs)).hasDerivAt
        (Ici_mem_nhds hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      exact ((hwderiv s (Set.Ioi_subset_Ici_self hs)).hasDerivAt (Ici_mem_nhds hs)).deriv
  obtain ⟨c, hc⟩ := hconstIoi
  have hcont : ContinuousOn w (Set.Ici (0 : ℝ)) := by
    intro s hs
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ s from hs) with rfl | hs'
    · exact (hwderiv 0 (by simp)).continuousWithinAt
    · exact ((hwderiv s hs).hasDerivAt (Ici_mem_nhds hs')).continuousAt.continuousWithinAt
  have hconst : ∀ s ∈ Set.Ici (0 : ℝ), w s = w 0 := by
    have hEqIci : Set.EqOn w (fun _ => c) (Set.Ici (0 : ℝ)) :=
      Set.EqOn.of_subset_closure (fun s hs => hc s hs) hcont continuousOn_const
        Set.Ioi_subset_Ici_self (by rw [closure_Ioi])
    intro s hs
    rw [hEqIci hs, hEqIci (by simp)]
  intro s hs
  have _hw0 : w 0 = (K - x0) / x0 := by
    simp only [hw, hy0, mul_zero, Real.exp_zero, mul_one]
    field_simp [hx0.ne']
  have hkey : (K * (y s)⁻¹ - 1) * Real.exp (r * s) = (K - x0) / x0 := by
    have hh := hconst s hs
    simp only [hw] at hh
    rw [hy0] at hh
    rw [mul_zero, Real.exp_zero, mul_one] at hh
    have hx : K * x0⁻¹ - 1 = (K - x0) / x0 := by field_simp
    rw [hx] at hh
    exact hh
  have h1 : K / y s - 1 = ((K - x0) / x0) * Real.exp (-(r * s)) := by
    rw [div_eq_mul_inv]
    have hE : Real.exp (r * s) ≠ 0 := (Real.exp_pos _).ne'
    have h2 : K * (y s)⁻¹ - 1 = ((K - x0) / x0) / Real.exp (r * s) :=
      (eq_div_iff hE).mpr hkey
    rw [h2]
    have hexpneg : Real.exp (-(r * s)) = (Real.exp (r * s))⁻¹ := by
      rw [← Real.exp_neg]
    rw [hexpneg, div_eq_mul_inv]
  have h2 : K / y s = 1 + ((K - x0) / x0) * Real.exp (-(r * s)) := by linarith
  have hden : 1 + ((K - x0) / x0) * Real.exp (-(r * s)) ≠ 0 := by
    intro hzero
    rw [hzero] at h2
    exact div_ne_zero hK.ne' (hy_pos s hs).ne' h2
  rw [logistic_eq_deviation_form hK.ne' hx0.ne', eq_div_iff hden, mul_comm]
  rw [div_eq_iff (hy_pos s hs).ne'] at h2
  exact h2.symm

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    0 < rhs M.r M.K M.x0 ∧ logistic M.K M.r M.x0 0 = M.x0 ∧
      logistic M.K M.r M.x0 0 < M.K ∧
      HasDerivAt (logistic M.K M.r M.x0) (rhs M.r M.K (logistic M.K M.r M.x0 0)) 0 ∧
      Tendsto (logistic M.K M.r M.x0) atTop (nhds M.K) := by
  have h0 := logistic_zero (K := M.K) (r := M.r) (x0 := M.x0) M.K_pos.ne'
  refine ⟨rhs_pos_of_between M.r_pos M.K_pos M.x0_pos M.x0_lt_K, h0, ?_,
    logistic_hasDerivAt M.K_pos M.x0_pos.le M.r_pos le_rfl,
    logistic_tendsto M.r_pos M.K_pos.ne' M.x0_pos.ne'⟩
  rw [h0]
  exact M.x0_lt_K

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨2, by norm_num, 1, zero_lt_one, 1, zero_lt_one, by norm_num⟩⟩

end ChemPaperLib.Dynamics.LogisticGrowth
