import Mathlib
import ChemPaperLib.AnalyticalChemistry.AcidBase

/-!
# Metal-ligand speciation and conditional formation constants

A single metal binds up to N copies of one monodentate ligand in an ideal
aqueous solution. Index zero denotes the free metal. The beta coefficients
are cumulative formation constants. In the side-reaction model, primed
concentrations include the uncomplexed pool in all its side-reaction forms.

Reference: Stumm and Morgan, Aquatic Chemistry, 3rd ed. (1996), Ch. 6.
-/

namespace ChemPaperLib.EnvironmentalAndGeochemistry.MetalSpeciation

open Finset Filter
open scoped Topology

noncomputable section

structure ModelAssumptions (N : ℕ) (β : ℕ → ℝ) : Prop where
  capacity_pos : 0 < N
  free_normalized : β 0 = 1
  complex_pos : ∀ i, 0 < i → i ≤ N → 0 < β i

/-- Binding polynomial for the given coefficients. -/
def bindingSum (N : ℕ) (β : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ range (N + 1), β i * x ^ i

/-- Normalized equilibrium weight of species i. -/
def alpha (N : ℕ) (β : ℕ → ℝ) (x : ℝ) (i : ℕ) : ℝ :=
  β i * x ^ i / bindingSum N β x

def mean (N : ℕ) (β : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ range (N + 1), (i : ℝ) * alpha N β x i

def variance (N : ℕ) (β : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ range (N + 1), ((i : ℝ) - mean N β x) ^ 2 * alpha N β x i

variable {N : ℕ} {β : ℕ → ℝ}

private theorem coeff_pos (h : ModelAssumptions N β) {i : ℕ} (hi : i ≤ N) : 0 < β i := by
  cases i with
  | zero => simp [h.free_normalized]
  | succ i => exact h.complex_pos _ (Nat.succ_pos _) hi

private theorem weight_pos (h : ModelAssumptions N β) {x : ℝ} (hx : 0 < x)
    {i : ℕ} (hi : i ∈ range (N + 1)) : 0 < β i * x ^ i :=
  mul_pos (coeff_pos h (Nat.le_of_lt_succ (mem_range.mp hi))) (pow_pos hx _)

private theorem binding_pos (h : ModelAssumptions N β) {x : ℝ} (hx : 0 < x) :
    0 < bindingSum N β x :=
  sum_pos' (fun _ hi => (weight_pos h hx hi).le)
    ⟨0, by simp, weight_pos h hx (by simp : 0 ∈ range (N + 1))⟩

/-- Factor the measured total using conservation and the formation equilibria. -/
theorem total_eq_free_mul_bindingSum (h : ModelAssumptions N β) {c : ℕ → ℝ} {total x : ℝ}
    (balance : total = c 0 + ∑ k ∈ range N, c (k + 1))
    (formation : ∀ i, 0 < i → i ≤ N → c i = β i * c 0 * x ^ i) :
    total = c 0 * bindingSum N β x := by
  rw [balance, bindingSum, sum_range_succ', h.free_normalized]
  simp only [pow_zero, mul_one, mul_add, mul_sum]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [formation _ (Nat.succ_pos _) (mem_range.mp hi)]
  ac_rfl

/-- The measured concentration fraction equals the normalized binding weight. -/
theorem fraction_eq_alpha (h : ModelAssumptions N β) {c : ℕ → ℝ} {total x : ℝ}
    (hc : 0 < c 0) (hx : 0 < x) (balance : total = c 0 + ∑ k ∈ range N, c (k + 1))
    (formation : ∀ i, 0 < i → i ≤ N → c i = β i * c 0 * x ^ i)
    {i : ℕ} (hi : i ≤ N) : c i / total = alpha N β x i := by
  have heq : c i = β i * c 0 * x ^ i := by
    cases i with
    | zero => simp [h.free_normalized]
    | succ k => exact formation _ (Nat.succ_pos _) hi
  rw [total_eq_free_mul_bindingSum h balance formation, heq, alpha]
  field_simp [hc.ne', (binding_pos h hx).ne']

theorem alpha_mem_Ioo (h : ModelAssumptions N β) {x : ℝ} (hx : 0 < x)
    {i : ℕ} (hi : i ≤ N) : alpha N β x i ∈ Set.Ioo 0 1 := by
  have hi' : i ∈ range (N + 1) := mem_range.mpr (Nat.lt_succ_of_le hi)
  obtain ⟨j, hj, hji⟩ : ∃ j ∈ range (N + 1), j ≠ i := by
    by_cases he : i = 0
    · exact ⟨1, mem_range.mpr (by have := h.capacity_pos; omega), by omega⟩
    · exact ⟨0, by simp, Ne.symm he⟩
  refine ⟨div_pos (weight_pos h hx hi') (binding_pos h hx), ?_⟩
  exact (div_lt_one (binding_pos h hx)).mpr
    (single_lt_sum hji hi' hj (weight_pos h hx hj) fun _ hk _ => (weight_pos h hx hk).le)

theorem sum_alpha (h : ModelAssumptions N β) {x : ℝ} (hx : 0 < x) :
    ∑ i ∈ range (N + 1), alpha N β x i = 1 := by
  simp only [alpha, ← sum_div]
  exact div_self (binding_pos h hx).ne'

private theorem weighted_alpha (f : ℕ → ℝ) (x : ℝ) :
    ∑ i ∈ range (N + 1), f i * alpha N β x i =
      bindingSum N (fun i => f i * β i) x / bindingSum N β x := by
  simp only [alpha, bindingSum, mul_div_assoc, mul_assoc, sum_div]

private theorem mean_eq_ratio (x : ℝ) :
    mean N β x = bindingSum N (fun i => i * β i) x / bindingSum N β x :=
  weighted_alpha _ x

private theorem variance_eq_moments (h : ModelAssumptions N β) {x : ℝ} (hx : 0 < x) :
    variance N β x = (∑ i ∈ range (N + 1), (i : ℝ) ^ 2 * alpha N β x i) -
      mean N β x ^ 2 := by
  let m := mean N β x
  change (∑ i ∈ range (N + 1), ((i : ℝ) - m) ^ 2 * alpha N β x i) = _
  calc
    _ = ∑ i ∈ range (N + 1), ((i : ℝ) ^ 2 * alpha N β x i -
          (2 * m) * (i * alpha N β x i) + m ^ 2 * alpha N β x i) := by
            apply sum_congr rfl; intro i _; ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_alpha h hx]
      change _ - 2 * m * m + m ^ 2 * 1 = _ - m ^ 2
      ring

/-- At least one of the occupied states zero and one differs from the mean. -/
theorem variance_pos (h : ModelAssumptions N β) {x : ℝ} (hx : 0 < x) :
    0 < variance N β x := by
  apply sum_pos'
  · intro i hi
    exact mul_nonneg (sq_nonneg _) (alpha_mem_Ioo h hx (Nat.le_of_lt_succ (mem_range.mp hi))).1.le
  · obtain ⟨i, hi, hd⟩ : ∃ i : ℕ, i ≤ N ∧ (i : ℝ) ≠ mean N β x := by
      by_cases hz : mean N β x = 0
      · exact ⟨1, h.capacity_pos, by simp [hz]⟩
      · exact ⟨0, Nat.zero_le _, by simpa using Ne.symm hz⟩
    exact ⟨i, mem_range.mpr (Nat.lt_succ_of_le hi),
      mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hd)) (alpha_mem_Ioo h hx hi).1⟩

private theorem binding_log_deriv (a : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (fun s => bindingSum N a (Real.exp s))
      (bindingSum N (fun i => i * a i) (Real.exp t)) t := by
  unfold bindingSum
  apply HasDerivAt.fun_sum
  intro i _
  simp only [← Real.exp_nat_mul]
  apply ((((hasDerivAt_id t).const_mul (i : ℝ)).exp).const_mul (a i)).congr_deriv
  simp only [id_eq, mul_one]
  ring

/-- Differentiate with respect to log free ligand, writing x = exp(t). -/
theorem hasDerivAt_mean_log (h : ModelAssumptions N β) (t : ℝ) :
    HasDerivAt (fun s => mean N β (Real.exp s)) (variance N β (Real.exp t)) t := by
  have hx := Real.exp_pos t
  have hn := (binding_pos h hx).ne'
  simp only [mean_eq_ratio]
  apply ((binding_log_deriv (N := N) (fun i => (i : ℝ) * β i) t).div (binding_log_deriv β t) hn).congr_deriv
  rw [variance_eq_moments h hx, weighted_alpha, mean_eq_ratio]
  have hs : (fun i : ℕ => (i : ℝ) * (i * β i)) = (fun i : ℕ => (i : ℝ) ^ 2 * β i) := by
    funext i; ring
  rw [hs]
  field_simp

theorem strictMonoOn_mean (h : ModelAssumptions N β) : StrictMonoOn (mean N β) (Set.Ioi 0) := by
  have hm : StrictMono (fun t => mean N β (Real.exp t)) := by
    apply strictMono_of_deriv_pos
    intro t
    rw [(hasDerivAt_mean_log h t).deriv]
    exact variance_pos h (Real.exp_pos t)
  intro x hx y hy hxy
  simpa only [Real.exp_log hx, Real.exp_log hy] using hm (Real.strictMonoOn_log hx hy hxy)

private theorem binding_zero (a : ℕ → ℝ) : bindingSum N a 0 = a 0 := by
  unfold bindingSum
  rw [sum_eq_single 0] <;> simp +contextual

theorem tendsto_mean_zero (h : ModelAssumptions N β) :
    Tendsto (mean N β) (𝓝[>] 0) (𝓝 0) := by
  have hc (a : ℕ → ℝ) : Continuous (bindingSum N a) := by
    unfold bindingSum; fun_prop
  have hl (a : ℕ → ℝ) : Tendsto (bindingSum N a) (𝓝[>] 0) (𝓝 (a 0)) := by
    rw [← binding_zero (N := N) a]
    exact (hc a).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [show mean N β = bindingSum N (fun i => (i : ℝ) * β i) / bindingSum N β from
    funext mean_eq_ratio]
  simpa only [Nat.cast_zero, zero_mul, zero_div] using
    (hl (fun i => (i : ℝ) * β i)).div (hl β) (coeff_pos h (Nat.zero_le _)).ne'

/-- Divide by the highest power. The reversed polynomial is continuous at 1/x = 0. -/
private theorem scaled_binding_limit (a : ℕ → ℝ) :
    Tendsto (fun x => bindingSum N a x / x ^ N) atTop (𝓝 (a N)) := by
  let rev := fun y : ℝ => ∑ i ∈ range (N + 1), a i * y ^ (N - i)
  have hc : Continuous rev := by dsimp [rev]; fun_prop
  have hzero : rev 0 = a N := by
    dsimp [rev]
    rw [sum_eq_single N]
    · simp
    · intro i hi hne
      have hij := mem_range.mp hi
      simp [show N - i ≠ 0 by omega]
    · simp
  rw [← hzero]
  apply ((hc.continuousAt.tendsto).comp tendsto_inv_atTop_zero).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  change rev x⁻¹ = bindingSum N a x / x ^ N
  rw [bindingSum, sum_div]
  apply sum_congr rfl
  intro i hi
  have hij := mem_range.mp hi
  have hp : x ^ N = x ^ i * x ^ (N - i) := by
    rw [← pow_add, show i + (N - i) = N by omega]
  rw [hp, inv_pow]
  field_simp [hx.ne']

theorem tendsto_mean_atTop (h : ModelAssumptions N β) :
    Tendsto (mean N β) atTop (𝓝 (N : ℝ)) := by
  have hn := (coeff_pos h (Nat.le_refl N)).ne'
  have hl := (scaled_binding_limit (N := N) (fun i => (i : ℝ) * β i)).div
    (scaled_binding_limit (N := N) β) hn
  rw [mul_div_cancel_right₀ _ hn] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Pi.div_apply, mean_eq_ratio, div_div_div_cancel_right₀ (pow_ne_zero N hx.ne')]

theorem alpha_ratio (h : ModelAssumptions N β) {x : ℝ} (hx : 0 < x)
    {i j : ℕ} (hij : i < j) (hj : j ≤ N) :
    alpha N β x j / alpha N β x i = (β j / β i) * x ^ (j - i) := by
  rw [alpha, alpha, div_div_div_cancel_right₀ (binding_pos h hx).ne']
  have hp : x ^ j = x ^ i * x ^ (j - i) := by
    rw [← pow_add, show i + (j - i) = j by omega]
  rw [hp]
  field_simp [hx.ne', (coeff_pos h (hij.le.trans hj)).ne']

/-- The ratio increases strictly and crosses one at a unique positive concentration. -/
theorem dominance_shift (h : ModelAssumptions N β) {i j : ℕ} (hij : i < j) (hj : j ≤ N) :
    StrictMonoOn (fun x => alpha N β x j / alpha N β x i) (Set.Ioi 0) ∧
      ∃! x : ℝ, 0 < x ∧ alpha N β x j = alpha N β x i := by
  have hiβ := coeff_pos h (hij.le.trans hj)
  have hjβ := coeff_pos h hj
  have hd : j - i ≠ 0 := by omega
  have hm : StrictMonoOn (fun x => alpha N β x j / alpha N β x i) (Set.Ioi 0) := by
    intro x hx y hy hxy
    simp only [alpha_ratio h hx hij hj, alpha_ratio h hy hij hj]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy (le_of_lt hx) hd) (div_pos hjβ hiβ)
  refine ⟨hm, ?_⟩
  let x := (β i / β j) ^ (((j - i : ℕ) : ℝ)⁻¹)
  have hx : 0 < x := Real.rpow_pos_of_pos (div_pos hiβ hjβ) _
  have hp : x ^ (j - i) = β i / β j := by
    dsimp [x]
    rw [← Real.rpow_mul_natCast (div_pos hiβ hjβ).le,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd), Real.rpow_one]
  have he : alpha N β x j / alpha N β x i = 1 := by
    rw [alpha_ratio h hx hij hj, hp]
    field_simp
  refine ⟨x, ⟨hx, (div_eq_one_iff_eq (alpha_mem_Ioo h hx (hij.le.trans hj)).1.ne').mp he⟩, ?_⟩
  rintro y ⟨hy, heq⟩
  apply hm.injOn hy hx
  change alpha N β y j / alpha N β y i = alpha N β x j / alpha N β x i
  rw [he, heq, div_self (alpha_mem_Ioo h hy (hij.le.trans hj)).1.ne']

/-- The side-reaction balances convert free-species mass action to primed pools. -/
theorem conditional_cumulative {i : ℕ} {b m l c m' l' aM aL : ℝ}
    (hm : 0 < m) (hl : 0 < l) (haM : 0 < aM) (haL : 0 < aL)
    (metal : m' = m / aM) (ligand : l' = l / aL) (formation : c = b * m * l ^ i) :
    c / (m' * l' ^ i) = b * aM * aL ^ i := by
  rw [metal, ligand, formation, div_pow]
  field_simp [hm.ne', hl.ne', haM.ne', haL.ne']

theorem conditional_formation {K m l c m' l' aM aL : ℝ}
    (hm : 0 < m) (hl : 0 < l) (haM : 0 < aM) (haL : 0 < aL)
    (metal : m' = m / aM) (ligand : l' = l / aL) (formation : c = K * m * l) :
    c / (m' * l') = K * aM * aL := by
  simpa using conditional_cumulative (i := 1) hm hl haM haL metal ligand (by simpa using formation)

theorem conditional_formation_le {K m l c m' l' aM aL : ℝ} (hK : 0 ≤ K)
    (hm : 0 < m) (hl : 0 < l) (haM : aM ∈ Set.Ioc 0 1) (haL : aL ∈ Set.Ioc 0 1)
    (metal : m' = m / aM) (ligand : l' = l / aL) (formation : c = K * m * l) :
    c / (m' * l') ≤ K := by
  rw [conditional_formation hm hl haM.1 haL.1 metal ligand formation]
  exact (mul_le_of_le_one_right (mul_nonneg hK haM.1.le) haL.2).trans
    (mul_le_of_le_one_right hK haM.2)

/-- For a monoprotic ligand, dissociation and conservation in the unbound pool
supply the ligand availability factor used in the conditional constant. -/
theorem conditional_monoprotic {K Ka H m l protonated c m' l' aM : ℝ}
    (hKa : 0 < Ka) (hH : 0 < H) (hm : 0 < m) (hl : 0 < l) (haM : 0 < aM)
    (metal : m' = m / aM) (pool : l' = l + protonated)
    (acid : Ka * protonated = H * l) (formation : c = K * m * l) :
    c / (m' * l') = K * aM * AnalyticalChemistry.AcidBase.alpha1 Ka H := by
  apply conditional_formation hm hl haM _ metal _ formation
  · exact div_pos hKa (add_pos hH hKa)
  · rw [pool, AnalyticalChemistry.AcidBase.alpha1]
    field_simp [hKa.ne', (add_pos hH hKa).ne']
    nlinarith [acid]

/-- Under the model assumptions every measured fraction is occupied, lies
strictly below one, and agrees with its normalized equilibrium prediction. -/
theorem modelAssumptions_bridge (h : ModelAssumptions N β) {c : ℕ → ℝ} {total x : ℝ}
    (hc : 0 < c 0) (hx : 0 < x) (balance : total = c 0 + ∑ k ∈ range N, c (k + 1))
    (formation : ∀ i, 0 < i → i ≤ N → c i = β i * c 0 * x ^ i) :
    ∀ i ≤ N, c i / total = alpha N β x i ∧ c i / total ∈ Set.Ioo 0 1 := by
  intro i hi
  have hf := fraction_eq_alpha h hc hx balance formation hi
  exact ⟨hf, hf ▸ alpha_mem_Ioo h hx hi⟩

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions 1 (fun _ => 1)) :=
  ⟨⟨by decide, rfl, fun _ _ _ => zero_lt_one⟩⟩

end ChemPaperLib.EnvironmentalAndGeochemistry.MetalSpeciation
