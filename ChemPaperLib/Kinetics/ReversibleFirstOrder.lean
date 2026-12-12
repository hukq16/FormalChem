import ChemPaperLib.Kinetics.FirstOrderRateLaws

/-!
# Reversible first-order reaction and approach to equilibrium

## ModelAssumptions

In a closed batch at constant volume and temperature, A and B interconvert with
constant positive forward and reverse rate coefficients. Each directional flux is
first order in its source concentration. The equilibrium ratio uses concentrations.
Time is extended to ℝ, with the initial measurement at zero and physical evolution
for nonnegative time.

Reference: K. J. Laidler, *Chemical Kinetics*, 3rd ed. (1987), Ch. 1–2.
-/

namespace ChemPaperLib.Kinetics.ReversibleFirstOrder

noncomputable section
open Filter Topology

/-- Positive rate coefficients for the forward and reverse steps. -/
structure ModelAssumptions where
  kf : ℝ
  kr : ℝ
  forward_pos : 0 < kf
  reverse_pos : 0 < kr

variable (M : ModelAssumptions)

/-- Coupled material balances for A ⇌ B. -/
def IsSolution (A B : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt A (-M.kf * A t + M.kr * B t) t ∧
    HasDerivAt B (M.kf * A t - M.kr * B t) t

/-- Both production rates vanish at an equilibrium state. -/
def IsEquilibrium (a b : ℝ) : Prop :=
  -M.kf * a + M.kr * b = 0 ∧ M.kf * a - M.kr * b = 0

/-- The pair of equilibrium concentrations at total concentration C. -/
def equilibrium (C : ℝ) : ℝ × ℝ :=
  (M.kr * C / (M.kf + M.kr), M.kf * C / (M.kf + M.kr))

private theorem rate_pos : 0 < M.kf + M.kr := add_pos M.forward_pos M.reverse_pos

variable {M} {A B : ℝ → ℝ}

theorem total_conserved (h : IsSolution M A B) (t : ℝ) : A t + B t = A 0 + B 0 := by
  have hd (s : ℝ) : HasDerivAt (fun x => A x + B x) 0 s := by
    apply ((h s).1.add (h s).2).congr_deriv
    ring
  exact is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) t 0

theorem equilibrium_iff_derivatives_zero (h : IsSolution M A B) (t : ℝ) :
    IsEquilibrium M (A t) (B t) ↔ deriv A t = 0 ∧ deriv B t = 0 := by
  rw [(h t).1.deriv, (h t).2.deriv]
  rfl

/-- The stationary balances and total concentration determine both species uniquely. -/
theorem equilibrium_iff {a b C : ℝ} :
    IsEquilibrium M a b ∧ a + b = C ↔ (a, b) = equilibrium M C := by
  have hn := (rate_pos M).ne'
  constructor
  · rintro ⟨⟨hA, _⟩, rfl⟩
    apply Prod.ext <;> apply (eq_div_iff hn).2 <;> dsimp <;> linarith only [hA]
  · intro hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    unfold IsEquilibrium
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> field_simp [hn] <;> ring

private theorem equilibrium_balances (M : ModelAssumptions) (C : ℝ) :
    IsEquilibrium M (equilibrium M C).1 (equilibrium M C).2 ∧
      (equilibrium M C).1 + (equilibrium M C).2 = C :=
  equilibrium_iff.mpr rfl

theorem equilibrium_existsUnique (M : ModelAssumptions) (C : ℝ) :
    ∃! p : ℝ × ℝ, IsEquilibrium M p.1 p.2 ∧ p.1 + p.2 = C :=
  ⟨equilibrium M C, equilibrium_balances M C, fun _ hp => equilibrium_iff.mp hp⟩

/-- For a positive total, the concentration equilibrium constant is the rate ratio. -/
theorem equilibrium_ratio {a b C : ℝ} (he : IsEquilibrium M a b) (hc : a + b = C)
    (hC : 0 < C) : b / a = M.kf / M.kr := by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (equilibrium_iff.mp ⟨he, hc⟩)
  field_simp [M.reverse_pos.ne', hC.ne', (rate_pos M).ne']

private theorem deviation_balances (h : IsSolution M A B) :
    FirstOrderRateLaws.IsSolution (M.kf + M.kr)
        (fun t => A t - (equilibrium M (A 0 + B 0)).1) ∧
    FirstOrderRateLaws.IsSolution (M.kf + M.kr)
        (fun t => B t - (equilibrium M (A 0 + B 0)).2) := by
  let e := equilibrium M (A 0 + B 0)
  obtain ⟨⟨ha, hb⟩, hs⟩ := equilibrium_balances M (A 0 + B 0)
  change -M.kf * e.1 + M.kr * e.2 = 0 at ha
  change M.kf * e.1 - M.kr * e.2 = 0 at hb
  change e.1 + e.2 = _ at hs
  constructor <;> intro t
  · apply ((h t).1.sub_const e.1).congr_deriv
    change _ = -(M.kf + M.kr) * (A t - e.1)
    linear_combination M.kr * (total_conserved h t - hs) + ha
  · apply ((h t).2.sub_const e.2).congr_deriv
    change _ = -(M.kf + M.kr) * (B t - e.2)
    linear_combination M.kf * (total_conserved h t - hs) + hb

/-- The scalar integrating factor makes the centered A trajectory constant. -/
theorem integrating_factor_hasDerivAt (h : IsSolution M A B) (t : ℝ) :
    HasDerivAt (fun s => Real.exp ((M.kf + M.kr) * s) *
      (A s - (equilibrium M (A 0 + B 0)).1)) 0 t := by
  have hc := (deviation_balances h).1
  have he := ((hasDerivAt_id t).const_mul (M.kf + M.kr)).exp
  apply (he.fun_mul (hc t)).congr_deriv
  dsimp
  ring

theorem deviation_decay (h : IsSolution M A B) (t : ℝ) :
    let e := equilibrium M (A 0 + B 0)
    A t - e.1 = (A 0 - e.1) * Real.exp (-(M.kf + M.kr) * t) ∧
    B t - e.2 = (B 0 - e.2) * Real.exp (-(M.kf + M.kr) * t) := by
  have hd := integrating_factor_hasDerivAt h
  have hc := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) t 0
  constructor
  · rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, eq_div_iff (Real.exp_pos _).ne']
    simpa [mul_comm] using hc
  · exact FirstOrderRateLaws.integrated_rate_law (deviation_balances h).2 t

/-- Every initial pair determines exactly one solution to the coupled balances. -/
theorem solution_existsUnique (M : ModelAssumptions) (a b : ℝ) :
    ∃! p : (ℝ → ℝ) × (ℝ → ℝ), IsSolution M p.1 p.2 ∧ p.1 0 = a ∧ p.2 0 = b := by
  let e := equilibrium M (a + b)
  obtain ⟨⟨ha, hb⟩, hs⟩ := equilibrium_balances M (a + b)
  change -M.kf * e.1 + M.kr * e.2 = 0 at ha
  change M.kf * e.1 - M.kr * e.2 = 0 at hb
  change e.1 + e.2 = a + b at hs
  obtain ⟨d, ⟨hd, h₀⟩, hu⟩ := FirstOrderRateLaws.solution_existsUnique (M.kf + M.kr) (a - e.1)
  refine ⟨(fun t => e.1 + d t, fun t => e.2 - d t), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro t
    constructor
    · apply ((hd t).const_add e.1).congr_deriv
      dsimp
      linear_combination -ha
    · apply ((hd t).const_sub e.2).congr_deriv
      dsimp
      linear_combination -hb
  · dsimp
    rw [h₀]
    ring
  · dsimp
    rw [h₀]
    linarith only [hs]
  · rintro ⟨A, B⟩ ⟨h, hA, hB⟩
    change IsSolution M A B at h
    change A 0 = a at hA
    change B 0 = b at hB
    have hc := (deviation_balances h).1
    rw [hA, hB] at hc
    have he := hu (fun t => A t - e.1) ⟨hc, congrArg (fun x => x - e.1) hA⟩
    apply Prod.ext <;> funext t
    · have := congrFun he t
      dsimp at this ⊢
      linarith only [this]
    · have htotal := total_conserved h t
      rw [hA, hB] at htotal
      have := congrFun he t
      change A t - e.1 = d t at this
      change B t = e.2 - d t
      linarith only [this, hs, htotal]

theorem concentrations_nonneg (h : IsSolution M A B) (hA : 0 ≤ A 0) (hB : 0 ≤ B 0)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ A t ∧ 0 ≤ B t := by
  let w := Real.exp (-(M.kf + M.kr) * t)
  have hw : 0 ≤ w := (Real.exp_pos _).le
  have hw₁ : w ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (rate_pos M).le) ht)
  have mix {x x₀ e : ℝ} (hx : x - e = (x₀ - e) * w) (h₀ : 0 ≤ x₀) (he : 0 ≤ e) :
      0 ≤ x := by
    calc
      0 ≤ x₀ * w + e * (1 - w) := add_nonneg (mul_nonneg h₀ hw) (mul_nonneg he (sub_nonneg.mpr hw₁))
      _ = x := by linarith only [hx]
  obtain ⟨ha, hb⟩ := deviation_decay h t
  have hC := add_nonneg hA hB
  exact ⟨mix ha hA (div_nonneg (mul_nonneg M.reverse_pos.le hC) (rate_pos M).le),
    mix hb hB (div_nonneg (mul_nonneg M.forward_pos.le hC) (rate_pos M).le)⟩

theorem concentrations_tendsto_equilibrium (h : IsSolution M A B) :
    Tendsto A atTop (𝓝 (equilibrium M (A 0 + B 0)).1) ∧
    Tendsto B atTop (𝓝 (equilibrium M (A 0 + B 0)).2) := by
  obtain ⟨ha, hb⟩ := deviation_balances h
  have restore {f : ℝ → ℝ} {e : ℝ}
      (hd : FirstOrderRateLaws.IsSolution (M.kf + M.kr) (fun t => f t - e)) :
      Tendsto f atTop (𝓝 e) := by
    simpa using (FirstOrderRateLaws.concentration_tendsto_zero hd (rate_pos M)).add_const e
  exact ⟨restore ha, restore hb⟩

/-- AM–GM bounds the relaxation rate, with equality precisely at equal rates. -/
theorem relaxation_rate_bound (M : ModelAssumptions) :
    2 * Real.sqrt (M.kf * M.kr) ≤ M.kf + M.kr ∧
    (2 * Real.sqrt (M.kf * M.kr) = M.kf + M.kr ↔ M.kf = M.kr) := by
  rw [Real.sqrt_mul M.forward_pos.le]
  have hf := Real.sq_sqrt M.forward_pos.le
  have hr := Real.sq_sqrt M.reverse_pos.le
  constructor
  · nlinarith only [hf, hr, sq_nonneg (Real.sqrt M.kf - Real.sqrt M.kr)]
  · constructor
    · intro h
      have hs : (Real.sqrt M.kf - Real.sqrt M.kr) ^ 2 = 0 := by nlinarith only [hf, hr, h]
      have he := sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hs)
      calc
        M.kf = Real.sqrt M.kf ^ 2 := hf.symm
        _ = Real.sqrt M.kr ^ 2 := by rw [he]
        _ = M.kr := hr
    · intro h
      rw [h]
      nlinarith only [hr]

theorem relaxation_time_bound (M : ModelAssumptions) :
    1 / (M.kf + M.kr) ≤ 1 / (2 * Real.sqrt (M.kf * M.kr)) :=
  one_div_le_one_div_of_le (mul_pos (by norm_num) (Real.sqrt_pos.2
    (mul_pos M.forward_pos M.reverse_pos))) (relaxation_rate_bound M).1

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨2, 1, by norm_num, zero_lt_one⟩⟩

end
end ChemPaperLib.Kinetics.ReversibleFirstOrder
