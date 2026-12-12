import ChemPaperLib.Kinetics.ArrheniusLaw

/-!
# First-order batch kinetics

In a closed, constant-volume batch at fixed temperature, a single irreversible
first-order step consumes reactant at rate k times its concentration. Time is
extended to the real line, with the initial measurement at zero. Multiplying
the differential balance by an integrating factor gives the integrated law.
-/

namespace ChemPaperLib.Kinetics.FirstOrderRateLaws

open Filter Topology

/-- The differential balance for a concentration trajectory at fixed rate constant. -/
def IsSolution (k : ℝ) (c : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt c (-k * c t) t

/-- A decaying batch with a positive initial concentration. -/
structure ModelAssumptions where
  k : ℝ
  c : ℝ → ℝ
  rate_pos : 0 < k
  initial_pos : 0 < c 0
  balance : IsSolution k c

variable {k : ℝ} {c : ℝ → ℝ}

private theorem exp_linear_hasDerivAt (a t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (a * s)) (Real.exp (a * t) * a) t := by
  simpa using ((hasDerivAt_id t).const_mul a).exp

/-- The integrating factor cancels the loss term for every solution. -/
theorem integrating_factor_constant (hc : IsSolution k c) (t : ℝ) :
    c t * Real.exp (k * t) = c 0 := by
  have h (s : ℝ) : HasDerivAt (fun x => c x * Real.exp (k * x)) 0 s := by
    apply ((hc s).fun_mul (exp_linear_hasDerivAt k s)).congr_deriv
    ring
  simpa using is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt)
    (fun x => (h x).deriv) t 0

theorem integrated_rate_law (hc : IsSolution k c) (t : ℝ) :
    c t = c 0 * Real.exp (-k * t) := by
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, eq_div_iff (Real.exp_pos _).ne']
  exact integrating_factor_constant hc t

/-- Every initial value determines exactly one differentiable trajectory. -/
theorem solution_existsUnique (k c₀ : ℝ) :
    ∃! c : ℝ → ℝ, IsSolution k c ∧ c 0 = c₀ := by
  refine ⟨fun t => c₀ * Real.exp (-k * t), ⟨?_, by simp⟩, ?_⟩
  · intro t
    apply ((exp_linear_hasDerivAt (-k) t).const_mul c₀).congr_deriv
    ring
  · intro c h
    funext t
    rw [integrated_rate_law h.1 t, h.2]

theorem concentration_after_interval (hc : IsSolution k c) (s t : ℝ) :
    c (s + t) = c s * Real.exp (-k * t) := by
  rw [integrated_rate_law hc (s + t), mul_add, Real.exp_add, ← mul_assoc,
    ← integrated_rate_law hc s]

theorem concentration_pos (hc : IsSolution k c) (h₀ : 0 < c 0) (t : ℝ) : 0 < c t := by
  rw [integrated_rate_law hc t]
  exact mul_pos h₀ (Real.exp_pos _)

theorem concentration_strictAnti (hc : IsSolution k c) (hk : 0 < k) (h₀ : 0 < c 0) :
    StrictAnti c := by
  apply strictAnti_of_deriv_neg
  intro t
  rw [(hc t).deriv]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hk) (concentration_pos hc h₀ t)

theorem concentration_tendsto_zero (hc : IsSolution k c) (hk : 0 < k) :
    Tendsto c atTop (𝓝 0) := by
  have h := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_id.const_mul_atTop hk))
  simpa [Function.comp_def, ← neg_mul, ← integrated_rate_law hc] using h.const_mul (c 0)

theorem log_concentration_affine (hc : IsSolution k c) (h₀ : 0 < c 0) (t : ℝ) :
    Real.log (c t) = Real.log (c 0) - k * t := by
  rw [integrated_rate_law hc t, Real.log_mul h₀.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

theorem log_concentration_hasDerivAt (hc : IsSolution k c) (h₀ : 0 < c 0) (t : ℝ) :
    HasDerivAt (fun s => Real.log (c s)) (-k) t := by
  have ht := (concentration_pos hc h₀ t).ne'
  exact ((hc t).log ht).congr_deriv (mul_div_cancel_right₀ _ ht)

/-- Two distinct sampling times recover the same rate as the local log slope. -/
theorem rate_eq_neg_log_secant (hc : IsSolution k c) (h₀ : 0 < c 0) {s t : ℝ}
    (hne : t ≠ s) : k = -((Real.log (c t) - Real.log (c s)) / (t - s)) := by
  rw [log_concentration_affine hc h₀ t, log_concentration_affine hc h₀ s]
  field_simp [sub_ne_zero.mpr hne]
  ring

theorem concentration_after_half_life (hc : IsSolution k c) (hk : 0 < k) (s : ℝ) :
    c (s + Real.log 2 / k) = c s / 2 := by
  rw [concentration_after_interval hc, neg_mul, ← mul_div_assoc, mul_div_cancel_left₀ _ hk.ne',
    Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv]

/-- A positive concentration reaches half its starting value at exactly one delay. -/
theorem half_life_iff (hc : IsSolution k c) (hk : 0 < k) (h₀ : 0 < c 0) (s d : ℝ) :
    c (s + d) = c s / 2 ↔ d = Real.log 2 / k := by
  rw [← concentration_after_half_life hc hk s,
    (concentration_strictAnti hc hk h₀).injective.eq_iff, add_right_inj]

theorem half_life_independent_of_initial {b : ℝ → ℝ} (hc : IsSolution k c)
    (hb : IsSolution k b) (hk : 0 < k) (hc₀ : 0 < c 0) (hb₀ : 0 < b 0) (d : ℝ) :
    c d = c 0 / 2 ↔ b d = b 0 / 2 := by
  simpa using (half_life_iff hc hk hc₀ 0 d).trans (half_life_iff hb hk hb₀ 0 d).symm

theorem concentration_after_n_half_lives (hc : IsSolution k c) (hk : 0 < k) (s : ℝ) (n : ℕ) :
    c (s + n * (Real.log 2 / k)) = c s / 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, concentration_after_half_life hc hk,
      ih, div_div, pow_succ]

/-- A fixed-temperature Arrhenius rate fixes the halving time of its batch. -/
theorem half_life_iff_arrhenius {A Ea R T : ℝ} (hA : 0 < A)
    (hc : IsSolution (ArrheniusLaw.arrhenius A Ea R T) c) (h₀ : 0 < c 0) (s d : ℝ) :
    c (s + d) = c s / 2 ↔ d = Real.log 2 / ArrheniusLaw.arrhenius A Ea R T :=
  half_life_iff hc (ArrheniusLaw.arrhenius_pos hA) h₀ s d

theorem modelAssumptions_bridge (M : ModelAssumptions) (t : ℝ) :
    M.c t = M.c 0 * Real.exp (-M.k * t) ∧
    (M.c t = M.c 0 / 2 ↔ t = Real.log 2 / M.k) ∧
    HasDerivAt (fun s => Real.log (M.c s)) (-M.k) t := by
  refine ⟨integrated_rate_law M.balance t, ?_, log_concentration_hasDerivAt M.balance M.initial_pos t⟩
  simpa using half_life_iff M.balance M.rate_pos M.initial_pos 0 t

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions := by
  obtain ⟨c, hc, h₀⟩ := (solution_existsUnique 1 1).exists
  exact ⟨⟨1, c, zero_lt_one, h₀.symm ▸ zero_lt_one, hc⟩⟩

end ChemPaperLib.Kinetics.FirstOrderRateLaws
