import ChemPaperLib.ChemicalEngineering.HeatExchangerLMTD
import Mathlib.Analysis.Calculus.DSlope

/-!
# Effectiveness of a single-pass heat exchanger

Incropera and DeWitt, Fundamentals of Heat and Mass Transfer, 6th ed., Ch. 11.
Use constant U and capacity rates, with no external heat loss. Orient the
coordinate x = U A / Cmin along the minimum-capacity stream, labelled hot
(by stream exchange and temperature sign reversal if necessary). Its energy
balance is H' = -(H-C). The other balance is C' = s (H-C), where s is the
signed capacity ratio: positive for parallel flow, negative for counterflow.
The zero ratio represents an isothermal reservoir as a limiting model.
-/

namespace ChemPaperLib.ChemicalEngineering.EffectivenessNTU

noncomputable section
open Set Filter Topology Real

def Balances (n s : ℝ) (H C : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc 0 n, HasDerivAt H (-(H x - C x)) x ∧ HasDerivAt C (s * (H x - C x)) x

/-- Actual duty divided by maximum duty; the common factor Cmin cancels. -/
def effectiveness (hotIn hotOut coldIn : ℝ) := (hotIn - hotOut) / (hotIn - coldIn)

def parallel (n r : ℝ) := (1 - exp (-(1 + r) * n)) / (1 + r)

def counter (n r : ℝ) :=
  if r = 1 then n / (1 + n)
  else (1 - exp (-(1 - r) * n)) / (1 - r * exp (-(1 - r) * n))

/-- A constant local slope determines the endpoint increment. -/
private theorem endpoint {f : ℝ → ℝ} {n d : ℝ} (hn : 0 < n)
    (hd : ∀ x ∈ Icc 0 n, HasDerivAt f d x) : f n - f 0 = n * d := by
  obtain ⟨_, _, h⟩ := exists_hasDerivAt_eq_slope f (fun _ => d) hn
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x ⟨hx.1.le, hx.2.le⟩)
  rw [sub_zero, eq_div_iff hn.ne'] at h
  linarith

private theorem expLinear (k x : ℝ) :
    HasDerivAt (fun t => exp (k * t)) (k * exp (k * x)) x := by
  simpa [mul_comm] using ((hasDerivAt_id x).const_mul k).exp

/-- Integrate the gap balance with the factor exp ((1 + s) * (x - n)). -/
theorem terminal_gap {H C : ℝ → ℝ} {n s : ℝ} (hn : 0 < n) (h : Balances n s H C) :
    H n - C n = (H 0 - C 0) * exp (-(1 + s) * n) := by
  let k := 1 + s
  have e := endpoint (f := fun x => (H x - C x) * exp (k * (x - n))) (d := 0) hn (by
    intro x hx
    obtain ⟨a, b⟩ := h x hx
    apply ((a.sub b).mul (((hasDerivAt_id x).sub_const n).const_mul k).exp).congr_deriv
    dsimp [k]
    ring)
  simpa only [k, sub_self, mul_zero, exp_zero, mul_one, zero_sub, mul_neg, neg_mul, sub_eq_zero] using e

private theorem conservation {H C : ℝ → ℝ} {n s : ℝ} (hn : 0 < n)
    (h : Balances n s H C) : C n - C 0 = s * (H 0 - H n) := by
  have e := endpoint (f := fun x => C x + s * H x) (d := 0) hn (by
    intro x hx
    obtain ⟨a, b⟩ := h x hx
    exact (b.add (a.const_mul s)).congr_deriv (by ring))
  linarith

private theorem denom {n r : ℝ} (hn : 0 ≤ n) (hr : 0 ≤ r) (hlt : r < 1) :
    0 < 1 - r * exp (-(1 - r) * n) := by
  have he : exp (-(1 - r) * n) ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hn)
  linarith [mul_le_mul_of_nonneg_left he hr]

theorem parallel_of_balances {H C : ℝ → ℝ} {n r : ℝ} (hn : 0 < n) (hr : 0 ≤ r)
    (h : Balances n r H C) (hin : C 0 < H 0) :
    effectiveness (H 0) (H n) (C 0) = parallel n r := by
  have gap := terminal_gap hn h
  have cons := conservation hn h
  unfold effectiveness parallel
  rw [div_eq_div_iff (sub_ne_zero.mpr hin.ne') (by linarith)]
  linear_combination -gap - cons

theorem balanced_of_balances {H C : ℝ → ℝ} {n : ℝ} (hn : 0 < n)
    (h : Balances n (-1) H C) (hin : C n < H 0) :
    effectiveness (H 0) (H n) (C n) = n / (1 + n) := by
  have Cst (x : ℝ) (hx : x ∈ Icc 0 n) : H x - C x = H 0 - C 0 := by
    rcases hx.1.eq_or_lt with he | hp
    · rw [← he]
    · simpa using terminal_gap hp (s := (-1)) (H := H) (C := C)
        (fun y hy => h y ⟨hy.1, hy.2.trans hx.2⟩)
  have e := endpoint (f := H) hn (fun x hx => (h x hx).1.congr_deriv (congrArg Neg.neg (Cst x hx)))
  have g := Cst n ⟨hn.le, le_rfl⟩
  unfold effectiveness
  rw [div_eq_div_iff (sub_ne_zero.mpr hin.ne') (by linarith)]
  linear_combination -e - n * g

theorem counter_of_balances {H C : ℝ → ℝ} {n r : ℝ} (hn : 0 < n)
    (hr : 0 ≤ r) (hle : r ≤ 1) (h : Balances n (-r) H C) (hin : C n < H 0) :
    effectiveness (H 0) (H n) (C n) = counter n r := by
  rcases hle.lt_or_eq with hlt | rfl
  · have gap := terminal_gap hn h
    rw [← sub_eq_add_neg] at gap
    have cons := conservation hn h
    simp only [effectiveness, counter, ite_eq_right hlt.ne]
    rw [div_eq_div_iff (sub_ne_zero.mpr hin.ne') (denom hn.le hr hlt).ne']
    linear_combination -gap - exp (-(1 - r) * n) * cons
  · simpa [counter] using balanced_of_balances hn h hin

theorem counter_unbalanced {n r : ℝ} (hr : r < 1) :
    counter n r = (1 - exp (-(1 - r) * n)) / (1 - r * exp (-(1 - r) * n)) := by simp [counter, hr.ne]

theorem counter_balanced (n : ℝ) : counter n 1 = n / (1 + n) := by simp [counter]

theorem reservoir_value (n : ℝ) : counter n 0 = 1 - exp (-n) ∧ parallel n 0 = 1 - exp (-n) := by
  simp [counter, parallel]

/-- The continuous divided difference at unit ratio removes the singularity. -/
theorem balanced_limit {n : ℝ} (hn : 0 ≤ n) :
    Tendsto (counter n) (𝓝 1) (𝓝 (n / (1 + n))) := by
  let f := fun r : ℝ => exp (-(1 - r) * n)
  have hf : HasDerivAt f n 1 := by
    apply ((((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 1)).neg).mul_const n).exp.congr_deriv
    simp
  let S := dslope f 1
  have hs : S 1 = n := by simp [S, hf.deriv]
  have hc : ContinuousAt S 1 := continuousAt_dslope_same.mpr hf.differentiableAt
  have lim := hc.div (continuousAt_const.add (continuousAt_id.mul hc))
    (show (1 : ℝ) + 1 * S 1 ≠ 0 by rw [hs]; linarith)
  have eqn (r : ℝ) : counter n r = S r / (1 + r * S r) := by
    rcases eq_or_ne r 1 with rfl | hr
    · simp [counter, hs]
    · have hsub := sub_ne_zero.mpr hr
      rw [counter, ite_eq_right hr]
      simp only [S, dslope_of_ne f hr, slope_def_field, f, sub_self, neg_zero, zero_mul, exp_zero]
      rw [show 1 + r * ((exp (-(1 - r) * n) - 1) / (r - 1)) =
          (r * exp (-(1 - r) * n) - 1) / (r - 1) by field_simp; ring,
          div_div_div_cancel_right₀ hsub]
      rw [← neg_div_neg_eq]
      simp
  rw [show counter n = (fun r => S r / (1 + r * S r)) from funext eqn]
  simpa only [hs, one_mul, Pi.div_def, Pi.add_def, Pi.mul_def, id_eq] using lim.tendsto

theorem reservoir_limit (n : ℝ) :
    Tendsto (counter n) (𝓝 0) (𝓝 (1 - exp (-n))) ∧
    Tendsto (parallel n) (𝓝 0) (𝓝 (1 - exp (-n))) := by
  constructor
  · have hc : ContinuousAt (fun r : ℝ => (1 - exp (-(1 - r) * n)) / (1 - r * exp (-(1 - r) * n))) 0 := by
      fun_prop (disch := norm_num)
    apply (by simpa using hc.tendsto : Tendsto _ _ (𝓝 (1 - exp (-n)))).congr'
    filter_upwards [eventually_ne_nhds (zero_ne_one : (0 : ℝ) ≠ 1)] with r hr
    simp [counter, hr]
  · have hc : ContinuousAt (parallel n) 0 := by unfold parallel; fun_prop (disch := norm_num)
    simpa [parallel] using hc.tendsto

theorem effectiveness_bounds {n r : ℝ} (hn : 0 < n) (hr : 0 ≤ r) (hle : r ≤ 1) :
    parallel n r ∈ Ioo 0 1 ∧ counter n r ∈ Ioo 0 1 := by
  have hp : 0 < 1 + r := by linarith
  have ep : exp (-(1 + r) * n) < 1 := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith) hn)
  constructor
  · exact ⟨div_pos (sub_pos.mpr ep) hp, (div_lt_one hp).mpr (by linarith [exp_pos (-(1 + r) * n)])⟩
  rcases hle.lt_or_eq with hl | rfl
  · rw [counter_unbalanced hl]
    have he : exp (-(1 - r) * n) < 1 := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith) hn)
    exact ⟨div_pos (sub_pos.mpr he) (denom hn.le hr hl), (div_lt_one (denom hn.le hr hl)).mpr
      (by linarith [mul_lt_mul_of_pos_right hl (exp_pos (-(1 - r) * n))])⟩
  · rw [counter_balanced]
    exact ⟨div_pos hn (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

private theorem parallel_deriv {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    HasDerivAt (fun n => parallel n r) (1 - (1 + r) * parallel x r) x := by
  have hd := ((hasDerivAt_const x (1 : ℝ)).sub (expLinear (-(1 + r)) x)).div_const (1 + r)
  apply hd.congr_deriv
  unfold parallel
  field_simp [show 1 + r ≠ 0 by linarith]
  ring

private theorem balanced_deriv {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun n : ℝ => n / (1 + n)) (1 / (1 + x) ^ 2) x := by
  apply ((hasDerivAt_id x).div ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x))
    (by dsimp; linarith)).congr_deriv
  dsimp
  ring

private theorem counter_deriv {r x : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (hle : r ≤ 1) :
    HasDerivAt (fun n => counter n r) ((1 - counter x r) * (1 - r * counter x r)) x := by
  rcases hle.lt_or_eq with hl | rfl
  · simp only [counter_unbalanced hl]
    have e := expLinear (-(1 - r)) x
    apply (((hasDerivAt_const x (1 : ℝ)).sub e).div
      ((hasDerivAt_const x (1 : ℝ)).sub (e.const_mul r)) (denom hx hr hl).ne').congr_deriv
    dsimp only [Pi.sub_apply, Pi.mul_apply]
    set z := exp (-(1 - r) * x)
    have hz : 1 - r * z ≠ 0 := (denom hx hr hl).ne'
    field_simp [hz]
    ring
  · simp only [counter_balanced, one_mul]
    apply (balanced_deriv hx).congr_deriv
    field_simp [show 1 + x ≠ 0 by linarith]
    ring

theorem effectiveness_strictMono {r : ℝ} (hr : 0 ≤ r) (hle : r ≤ 1) :
    StrictMonoOn (fun n => parallel n r) (Ici 0) ∧ StrictMonoOn (fun n => counter n r) (Ici 0) := by
  constructor
  · apply strictMonoOn_of_deriv_pos (convex_Ici _) (fun x _ => (parallel_deriv hr x).continuousAt.continuousWithinAt)
    intro x _
    rw [(parallel_deriv hr x).deriv]
    unfold parallel
    field_simp [show 0 < 1 + r by linarith]
    linarith [exp_pos (-((1 + r) * x))]
  · apply strictMonoOn_of_deriv_pos (convex_Ici _) (fun x hx => (counter_deriv hx hr hle).continuousAt.continuousWithinAt)
    intro x hx
    have hp : 0 < x := by simpa using hx
    rw [(counter_deriv hp.le hr hle).deriv]
    obtain ⟨hc, hl⟩ := (effectiveness_bounds hp hr hle).2
    exact mul_pos (sub_pos.mpr hl) (by linarith [mul_le_mul_of_nonneg_right hle hc.le])

theorem balanced_strictConcave : StrictConcaveOn ℝ (Ici 0) (fun n => counter n 1) := by
  simp only [counter_balanced]
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici _) (fun x hx => (balanced_deriv hx).continuousAt.continuousWithinAt)
  intro a ha b hb hab
  rw [interior_Ici] at ha hb
  change 0 < a at ha
  change 0 < b at hb
  rw [(balanced_deriv ha.le).deriv, (balanced_deriv hb.le).deriv]
  apply one_div_lt_one_div_of_lt (sq_pos_of_pos (by positivity))
  exact (sq_lt_sq₀ (by positivity) (by positivity)).mpr (by linarith)

/-- The integrating factor leaves a strictly positive source r * counter ^ 2. -/
theorem parallel_lt_counter {n r : ℝ} (hn : 0 < n) (hr : 0 < r) (hle : r ≤ 1) :
    parallel n r < counter n r := by
  let g := fun x => exp ((1 + r) * x) * (counter x r - parallel x r)
  have hd (x : ℝ) (hx : 0 ≤ x) : HasDerivAt g (exp ((1 + r) * x) * r * (counter x r) ^ 2) x := by
    apply ((expLinear (1 + r) x).mul ((counter_deriv hx hr.le hle).sub (parallel_deriv hr.le x))).congr_deriv
    dsimp only [Pi.sub_apply]
    ring
  obtain ⟨t, ht, e⟩ := exists_hasDerivAt_eq_slope g _ hn
    (fun x hx => (hd x hx.1).continuousAt.continuousWithinAt) (fun x hx => hd x hx.1.le)
  have hzero : g 0 = 0 := by simp [g, counter, parallel]
  rw [hzero, sub_zero, sub_zero, eq_div_iff hn.ne'] at e
  have hp := mul_pos (mul_pos (mul_pos (exp_pos ((1 + r) * t)) hr)
    (sq_pos_of_pos (effectiveness_bounds ht.1 hr.le hle).2.1)) hn
  rw [e] at hp
  exact sub_pos.mp (pos_of_mul_pos_right hp (exp_pos _).le)

theorem counter_tendsto_one {r : ℝ} (hle : r ≤ 1) :
    Tendsto (fun n => counter n r) atTop (𝓝 1) := by
  rcases hle.lt_or_eq with hl | rfl
  · have he := tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (sub_pos.mpr hl))
    have hz : Tendsto (fun n => exp (-(1 - r) * n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, neg_mul] using he
    simpa only [counter_unbalanced hl, Pi.div_def, Pi.sub_def, Pi.mul_def, mul_zero, sub_zero, div_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hz).div
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (hz.const_mul r)) (by simp)
  · have hi : Tendsto (fun n : ℝ => (1 + n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ tendsto_id)
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hi
    apply (by simpa using h : Tendsto _ _ (𝓝 (1 : ℝ))).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [counter_balanced]
    field_simp [show 1 + x ≠ 0 by linarith]
    ring

/-- At fixed positive U / Cmin, approaching unit effectiveness requires unbounded area. -/
theorem counter_area_limit_iff {ι : Type*} {l : Filter ι} {A : ι → ℝ} {k r : ℝ}
    (hk : 0 < k) (hr : 0 ≤ r) (hle : r ≤ 1) (hA : ∀ᶠ i in l, 0 ≤ A i) :
    Tendsto (fun i => counter (k * A i) r) l (𝓝 1) ↔ Tendsto A l atTop := by
  constructor
  · intro h
    apply tendsto_atTop.2
    intro b
    let B := max b 1
    have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have ht := h.eventually (lt_mem_nhds (effectiveness_bounds (mul_pos hk hB) hr hle).2.2)
    filter_upwards [hA, ht] with i hi ht
    by_contra! hb
    have hleB : A i ≤ B := hb.le.trans (le_max_left _ _)
    exact ht.not_ge ((effectiveness_strictMono hr hle).2.monotoneOn (mul_nonneg hk.le hi)
      (mul_nonneg hk.le hB.le) (mul_le_mul_of_nonneg_left hleB hk.le))
  · exact fun h => (counter_tendsto_one hle).comp (h.const_mul_atTop hk)

structure ModelAssumptions where
  U : ℝ
  area : ℝ
  Cmin : ℝ
  Cmax : ℝ
  U_pos : 0 < U
  area_pos : 0 < area
  Cmin_pos : 0 < Cmin
  ordered : Cmin ≤ Cmax

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    let n := M.U * M.area / M.Cmin
    let r := M.Cmin / M.Cmax
    0 < parallel n r ∧ parallel n r < counter n r ∧ counter n r < 1 := by
  have hn := div_pos (mul_pos M.U_pos M.area_pos) M.Cmin_pos
  have hmax := M.Cmin_pos.trans_le M.ordered
  have hr := div_pos M.Cmin_pos hmax
  have hle := (div_le_one hmax).mpr M.ordered
  exact ⟨(effectiveness_bounds hn hr.le hle).1.1, parallel_lt_counter hn hr hle,
    (effectiveness_bounds hn hr.le hle).2.2⟩

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨1, 1, 1, 2, zero_lt_one, zero_lt_one, zero_lt_one, by norm_num⟩⟩

end
end ChemPaperLib.ChemicalEngineering.EffectivenessNTU
