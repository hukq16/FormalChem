import ChemPaperLib.Dynamics.Flow
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-!
# Consecutive first-order reactions

The three coordinates are A, B and C. Time is batch time or plug-flow residence
time. Constant rate constants and fixed volume give the autonomous balances below.
Only A is present initially. Peak yield uses unit feed and time in units of 1/k1.
-/

namespace ChemPaperLib.ChemicalEngineering.ConsecutiveReactions

open Set Filter Real ChemPaperLib.Dynamics
open scoped Topology
noncomputable section

abbrev State := Fin 3 → ℝ

def balances (k l : ℝ) (z : State) : State :=
  ![-k * z 0, k * z 0 - l * z 1, l * z 1]

def IsSolution (c k l : ℝ) (x : ℝ → State) : Prop :=
  IsGlobalForwardSolution (balances k l) ![c, 0, 0] x

structure ModelAssumptions (c k l : ℝ) (x : ℝ → State) : Prop where
  feed_pos : 0 < c
  first_pos : 0 < k
  second_pos : 0 < l
  solution : IsSolution c k l x

/-- A strict maximum among all physically admissible times. -/
def PeaksAt (x : ℝ → State) (u : ℝ) : Prop :=
  0 ≤ u ∧ ∀ t ≥ 0, t ≠ u → x t 1 < x u 1

/-- Supremum of attainable intermediate concentrations for a unit feed. -/
def peakYield (r : ℝ) : ℝ :=
  sSup {b | ∃ x : ℝ → State, IsSolution 1 1 r x ∧ ∃ t ≥ 0, b = x t 1}

private theorem expRate (a t : ℝ) :
    HasDerivAt (fun s => exp (a * s)) (a * exp (a * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id t).const_mul a).exp

private theorem components {c k l : ℝ} {x : ℝ → State} (h : IsSolution c k l x)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => x s 0) (-k * x t 0) (Ici 0) t ∧
    HasDerivWithinAt (fun s => x s 1) (k * x t 0 - l * x t 1) (Ici 0) t := by
  have hd := hasDerivWithinAt_pi.mp (h.1.2 t ht)
  exact ⟨hd 0, hd 1⟩

private theorem firstDeriv (c k t : ℝ) :
    HasDerivAt (fun s => c * exp (-k * s)) (-k * (c * exp (-k * t))) t := by
  exact ((expRate (-k) t).const_mul c).congr_deriv (by ring)

private theorem unequalDeriv (c k l t : ℝ) (hne : l ≠ k) :
    HasDerivAt (fun s => c * k / (l - k) * (exp (-k * s) - exp (-l * s)))
      (k * (c * exp (-k * t)) - l * (c * k / (l - k) * (exp (-k * t) - exp (-l * t)))) t := by
  apply (((expRate (-k) t).sub (expRate (-l) t)).const_mul _).congr_deriv
  field_simp [sub_ne_zero.mpr hne]
  ring

private theorem equalDeriv (c k t : ℝ) :
    HasDerivAt (fun s => c * k * s * exp (-k * s))
      (k * (c * exp (-k * t)) - k * (c * k * t * exp (-k * t))) t := by
  exact (((hasDerivAt_id t).const_mul (c * k)).mul (expRate (-k) t)).congr_deriv (by dsimp; ring)

private theorem assemble {c k l : ℝ} {b : ℝ → ℝ} (hb : b 0 = 0)
    (hd : ∀ t, HasDerivAt b (k * (c * exp (-k * t)) - l * b t) t) :
    IsSolution c k l (fun t => ![c * exp (-k * t), b t, c - c * exp (-k * t) - b t]) := by
  apply (isGlobalForwardSolution_iff_ici _ _ _).mpr
  constructor
  · simp [hb]
  · intro t _
    apply HasDerivAt.hasDerivWithinAt
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact firstDeriv c k t
    · exact hd t
    · apply (((hasDerivAt_const t c).sub (firstDeriv c k t)).sub (hd t)).congr_deriv
      change _ = l * b t
      ring

theorem solution_exists (c k l : ℝ) : ∃ x, IsSolution c k l x := by
  by_cases he : l = k
  · subst l
    exact ⟨_, assemble (b := fun s => c * k * s * exp (-k * s)) (by simp) (equalDeriv c k)⟩
  · exact ⟨_, assemble (b := fun s => c * k / (l - k) * (exp (-k * s) - exp (-l * s)))
      (by simp) (fun t => unequalDeriv c k l t he)⟩

/-- The integrating factor makes the difference of two solutions constant. -/
private theorem linearUnique {f g q : ℝ → ℝ} {a : ℝ} (hi : f 0 = g 0)
    (hf : ∀ t ≥ 0, HasDerivWithinAt f (q t - a * f t) (Ici 0) t)
    (hg : ∀ t ≥ 0, HasDerivWithinAt g (q t - a * g t) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) : f t = g t := by
  let w := fun s => exp (a * s) * (f s - g s)
  have hw (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt w 0 (Ici 0) s := by
    apply ((expRate a s).hasDerivWithinAt.mul ((hf s hs).sub (hg s hs))).congr_deriv
    dsimp
    ring
  have hzero := eq_of_has_deriv_right_eq (f := w) (g := fun _ => (0 : ℝ))
    (f' := fun _ => 0) (a := 0) (b := t)
    (fun s hs => (hw s hs.1).mono (Ici_subset_Ici.mpr hs.1))
    (fun s _ => (hasDerivAt_const s 0).hasDerivWithinAt)
    (fun s hs => (hw s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    continuousOn_const (by simp [w, hi]) t ⟨ht, le_rfl⟩
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (exp_pos _).ne')

variable {c k l t : ℝ} {x : ℝ → State}

/-- All forward solutions of the balances have the same reactant component. -/
theorem reactant_concentration (h : IsSolution c k l x) (ht : 0 ≤ t) :
    x t 0 = c * exp (-k * t) := by
  apply linearUnique (f := fun s => x s 0) (g := fun s => c * exp (-k * s))
    (q := fun _ => 0) (a := k) _ _ _ ht
  · simp [h.1.1]
  · intro s hs
    simpa using (components h hs).1
  · intro s _
    simpa using (firstDeriv c k s).hasDerivWithinAt

private theorem intermediateUnique (h : IsSolution c k l x) {b : ℝ → ℝ} (hb : b 0 = 0)
    (hd : ∀ s, HasDerivAt b (k * (c * exp (-k * s)) - l * b s) s) (ht : 0 ≤ t) :
    x t 1 = b t := by
  apply linearUnique (q := fun s => k * (c * exp (-k * s))) (a := l) _ _ _ ht
  · simp [h.1.1, hb]
  · intro s hs
    simpa only [← reactant_concentration h hs] using (components h hs).2
  · exact fun s _ => (hd s).hasDerivWithinAt

theorem intermediate_unequal (h : IsSolution c k l x) (hne : l ≠ k) (ht : 0 ≤ t) :
    x t 1 = c * k / (l - k) * (exp (-k * t) - exp (-l * t)) :=
  intermediateUnique h (b := fun s => c * k / (l - k) * (exp (-k * s) - exp (-l * s)))
    (by simp) (fun s => unequalDeriv c k l s hne) ht

theorem intermediate_equal (h : IsSolution c k k x) (ht : 0 ≤ t) :
    x t 1 = c * k * t * exp (-k * t) :=
  intermediateUnique h (b := fun s => c * k * s * exp (-k * s)) (by simp) (equalDeriv c k) ht

/-- With zero feed the intermediate vanishes and a strict peak is impossible. -/
theorem zero_feed_degeneracy (h : IsSolution 0 k l x) :
    (∀ t ≥ 0, x t 1 = 0) ∧ ¬ ∃ u, PeaksAt x u := by
  have hz (t : ℝ) (ht : 0 ≤ t) : x t 1 = 0 := by
    rcases eq_or_ne l k with rfl | hne
    · simpa using intermediate_equal h ht
    · simpa using intermediate_unequal h hne ht
  refine ⟨hz, ?_⟩
  rintro ⟨u, hu⟩
  have ht : 0 ≤ u + 1 := by linarith [hu.1]
  have hlt := hu.2 (u + 1) ht (by linarith)
  simp only [hz (u + 1) ht, hz u hu.1, lt_self_iff_false] at hlt

/-- The removable singularity in the unequal-rate solution has the equal-rate value. -/
theorem intermediate_coalescing_rates (c k t : ℝ) :
    Tendsto (fun l => c * k / (l - k) * (exp (-k * t) - exp (-l * t)))
      (𝓝[≠] k) (𝓝 (c * k * t * exp (-k * t))) := by
  have hd := (expRate (-t) k).tendsto_slope.const_mul (-(c * k))
  convert hd using 1
  · ext l
    simp only [slope_def_field]
    rw [show - k * t = -t * k by ring, show - l * t = -t * l by ring]
    ring
  · congr 1
    rw [show - k * t = -t * k by ring]
    ring

private theorem optimal_time_pos (hk : 0 < k) (hl : 0 < l) (hne : l ≠ k) :
    0 < log (l / k) / (l - k) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact div_pos_of_neg_of_neg (log_neg (div_pos hl hk) ((div_lt_one hk).2 h)) (sub_neg.2 h)
  · exact div_pos (log_pos ((one_lt_div hk).2 h)) (sub_pos.2 h)

private theorem peakOfSigns {u : ℝ} (h : IsSolution c k l x) (hu : 0 < u)
    (hleft : ∀ s, 0 < s → s < u → 0 < k * x s 0 - l * x s 1)
    (hright : ∀ s, u < s → k * x s 0 - l * x s 1 < 0) : PeaksAt x u := by
  have hc : ContinuousOn (fun s => x s 1) (Ici 0) :=
    fun _ ht => (components h ht).2.continuousWithinAt
  have hd (s : ℝ) (hs : 0 < s) :
      deriv (fun v => x v 1) s = k * x s 0 - l * x s 1 :=
    ((components h hs.le).2.hasDerivAt (Ici_mem_nhds hs)).deriv
  refine ⟨hu.le, fun s hs hne => ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · apply strictMonoOn_of_deriv_pos (convex_Icc 0 u) (hc.mono Icc_subset_Ici_self) _
      (show s ∈ Icc 0 u from ⟨hs, hlt.le⟩) (right_mem_Icc.mpr hu.le) hlt
    intro v hv
    rw [interior_Icc] at hv
    rw [hd v hv.1]
    exact hleft v hv.1 hv.2
  · apply strictAntiOn_of_deriv_neg (convex_Ici u) (hc.mono (Ici_subset_Ici.mpr hu.le)) _
      self_mem_Ici hgt.le hgt
    intro v hv
    rw [interior_Ici] at hv
    rw [hd v (hu.trans hv)]
    exact hright v hv

private theorem rateRatioAtPeak (hk : 0 < k) (hl : 0 < l) (hne : l ≠ k) :
    exp ((l - k) * (log (l / k) / (l - k))) = l / k := by
  rw [show (l - k) * (log (l / k) / (l - k)) = log (l / k) by field_simp [sub_ne_zero.mpr hne],
    exp_log (div_pos hl hk)]

private theorem expQuotientPos {a s u : ℝ} (ha : a ≠ 0) (h : s < u) :
    0 < (exp (a * u) - exp (a * s)) / a := by
  rcases lt_or_gt_of_ne ha with hn | hp
  · exact div_pos_of_neg_of_neg (sub_neg.mpr (exp_lt_exp.mpr (mul_lt_mul_of_neg_left h hn))) hn
  · exact div_pos (sub_pos.mpr (exp_lt_exp.mpr (mul_lt_mul_of_pos_left h hp))) hp

private theorem splitExp (k l t : ℝ) : exp (-k * t) = exp (-l * t) * exp ((l - k) * t) := by
  rw [← exp_add]
  congr 1
  ring

theorem peak_time_unequal (h : IsSolution c k l x) (hc : 0 < c) (hk : 0 < k)
    (hl : 0 < l) (hne : l ≠ k) : PeaksAt x (log (l / k) / (l - k)) := by
  let u := log (l / k) / (l - k)
  have factor (s : ℝ) (hs : 0 ≤ s) :
      k * x s 0 - l * x s 1 =
        c * k * k * exp (-l * s) * ((exp ((l - k) * u) - exp ((l - k) * s)) / (l - k)) := by
    rw [reactant_concentration h hs, intermediate_unequal h hne hs, splitExp k l s,
      show exp ((l - k) * u) = l / k from rateRatioAtPeak hk hl hne]
    field_simp [sub_ne_zero.mpr hne, hk.ne']
    ring
  have hu : 0 < u := optimal_time_pos hk hl hne
  apply peakOfSigns h hu
  · intro s hs hsu
    rw [factor s hs.le]
    exact mul_pos (by positivity) (expQuotientPos (sub_ne_zero.mpr hne) hsu)
  · intro s hus
    rw [factor s (hu.trans hus).le, ← neg_sub (exp ((l - k) * s)) (exp ((l - k) * u)), neg_div]
    exact mul_neg_of_pos_of_neg (by positivity) (neg_neg_of_pos (expQuotientPos
      (sub_ne_zero.mpr hne) hus))

theorem peak_concentration_unequal (h : IsSolution c k l x) (hk : 0 < k)
    (hl : 0 < l) (hne : l ≠ k) :
    x (log (l / k) / (l - k)) 1 = c * (k / l) ^ (l / (l - k)) := by
  let u := log (l / k) / (l - k)
  change x u 1 = _
  rw [intermediate_unequal h hne (optimal_time_pos hk hl hne).le, splitExp k l u,
    show exp ((l - k) * u) = l / k from rateRatioAtPeak hk hl hne]
  have he : (k / l) ^ (l / (l - k)) = exp (-l * u) := by
    rw [rpow_def_of_pos (div_pos hk hl), log_div hk.ne' hl.ne']
    dsimp [u]
    rw [log_div hl.ne' hk.ne']
    congr 1
    ring
  rw [he]
  dsimp [u]
  field_simp [hk.ne', sub_ne_zero.mpr hne]

theorem peak_time_equal (h : IsSolution c k k x) (hc : 0 < c) (hk : 0 < k) :
    PeaksAt x (1 / k) := by
  have factor (s : ℝ) (hs : 0 ≤ s) :
      k * x s 0 - k * x s 1 = c * k * exp (-k * s) * (1 - k * s) := by
    rw [reactant_concentration h hs, intermediate_equal h hs]
    ring
  apply peakOfSigns h (one_div_pos.mpr hk)
  · intro s hs hsu
    rw [factor s hs.le]
    exact mul_pos (by positivity) (sub_pos.mpr (by simpa [mul_comm] using (lt_div_iff₀ hk).mp hsu))
  · intro s hus
    rw [factor s ((one_div_pos.mpr hk).trans hus).le]
    exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr (by
      simpa [mul_comm] using (div_lt_iff₀ hk).mp hus))

theorem peak_concentration_equal (h : IsSolution c k k x) (hk : 0 < k) :
    x (1 / k) 1 = c * exp (-1) := by
  rw [intermediate_equal h (one_div_pos.mpr hk).le]
  simp [hk.ne']

private theorem sameIntermediate {y : ℝ → State} (hx : IsSolution c k l x)
    (hy : IsSolution c k l y) (ht : 0 ≤ t) : x t 1 = y t 1 := by
  by_cases he : l = k
  · subst l
    rw [intermediate_equal hx ht, intermediate_equal hy ht]
  · rw [intermediate_unequal hx he ht, intermediate_unequal hy he ht]

private theorem yieldAtPeak {r u : ℝ} (h : IsSolution 1 1 r x) (hp : PeaksAt x u) :
    peakYield r = x u 1 := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨x, h, u, hp.1, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, t, ht, rfl⟩
  rw [sameIntermediate hy h ht]
  rcases eq_or_ne t u with rfl | hne
  · exact le_rfl
  · exact (hp.2 t ht hne).le

theorem peakYield_unequal {r : ℝ} (hr : 0 < r) (hne : r ≠ 1) :
    peakYield r = (1 / r) ^ (r / (r - 1)) := by
  obtain ⟨y, hy⟩ := solution_exists 1 1 r
  rw [yieldAtPeak hy (peak_time_unequal hy one_pos one_pos hr hne),
    peak_concentration_unequal hy one_pos hr hne, one_mul]

theorem peakYield_equal : peakYield 1 = exp (-1) := by
  obtain ⟨y, hy⟩ := solution_exists 1 1 1
  rw [yieldAtPeak hy (peak_time_equal hy one_pos one_pos), peak_concentration_equal hy one_pos,
    one_mul]

private theorem existsPeak (h : IsSolution c k l x) (hc : 0 < c) (hk : 0 < k) (hl : 0 < l) :
    ∃ u > 0, PeaksAt x u := by
  rcases eq_or_ne l k with rfl | hne
  · exact ⟨_, one_div_pos.mpr hk, peak_time_equal h hc hk⟩
  · exact ⟨_, optimal_time_pos hk hl hne, peak_time_unequal h hc hk hl hne⟩

/-- Positive forcing of an initially empty compartment gives positive inventory. -/
private theorem forcedPositive {b q : ℝ → ℝ} {a : ℝ} (hzero : b 0 = 0)
    (hd : ∀ s ≥ 0, HasDerivWithinAt b (q s - a * b s) (Ici 0) s)
    (hq : ∀ s > 0, 0 < q s) (ht : 0 < t) : 0 < b t := by
  let w := fun s => exp (a * s) * b s
  have hw (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt w (exp (a * s) * q s) (Ici 0) s := by
    apply ((expRate a s).hasDerivWithinAt.mul (hd s hs)).congr_deriv
    ring
  have hm : StrictMonoOn w (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (fun s hs => (hw s hs).continuousWithinAt)
    intro s hs
    rw [interior_Ici] at hs
    rw [((hw s hs.le).hasDerivAt (Ici_mem_nhds hs)).deriv]
    exact mul_pos (exp_pos _) (hq s hs)
  have hpos := hm self_mem_Ici (mem_Ici.mpr ht.le) ht
  simp only [w, hzero, mul_zero] at hpos
  exact pos_of_mul_pos_right hpos (exp_pos _).le

/-- Faster intermediate consumption strictly lowers the peak, also across equal rates. -/
theorem peakYield_strictAntiOn : StrictAntiOn peakYield (Ioi 0) := by
  intro r hr s hs hrs
  obtain ⟨x, hx⟩ := solution_exists 1 1 r
  obtain ⟨y, hy⟩ := solution_exists 1 1 s
  obtain ⟨u, hu, hpu⟩ := existsPeak hy one_pos one_pos hs
  obtain ⟨v, _, hpv⟩ := existsPeak hx one_pos one_pos hr
  have hypos (t : ℝ) (ht : 0 < t) : 0 < y t 1 := by
    apply forcedPositive (b := fun z => y z 1) (q := fun z => 1 * y z 0) (a := s)
      (by simp [hy.1.1]) (fun _ hz => (components hy hz).2) _ ht
    intro z hz
    rw [reactant_concentration hy hz.le]
    positivity
  have hdiff : 0 < x u 1 - y u 1 := by
    apply forcedPositive (b := fun z => x z 1 - y z 1) (q := fun z => (s - r) * y z 1)
      (a := r) (by simp [hx.1.1, hy.1.1]) _ (fun z hz => mul_pos (sub_pos.mpr hrs) (hypos z hz)) hu
    intro z hz
    apply ((components hx hz).2.sub (components hy hz).2).congr_deriv
    rw [reactant_concentration hx hz, reactant_concentration hy hz]
    ring
  rw [yieldAtPeak hy hpu, yieldAtPeak hx hpv]
  apply (sub_pos.mp hdiff).trans_le
  rcases eq_or_ne u v with rfl | hne
  · exact le_rfl
  · exact (hpv.2 u hu.le hne).le

theorem peakYield_tendsto_one : Tendsto peakYield (𝓝[>] 0) (𝓝 1) := by
  have hd : ContinuousAt (fun r : ℝ => (1 : ℝ) - r) 0 := continuousAt_const.sub continuousAt_id
  have hc := Real.continuous_exp.continuousAt.comp
    ((Real.continuous_mul_log.continuousAt (x := 0)).div hd (by norm_num))
  have ht : Tendsto (fun r : ℝ => exp ((r * log r) / (1 - r))) (𝓝[>] 0) (𝓝 1) := by
    simpa [ContinuousWithinAt, Function.comp_def] using hc.continuousWithinAt (s := Ioi 0)
  apply ht.congr'
  have hltOne : Iio (1 : ℝ) ∈ 𝓝[>] 0 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin, hltOne] with r hr hlt
  rw [peakYield_unequal (mem_Ioi.mp hr) (mem_Iio.mp hlt).ne,
    rpow_def_of_pos (one_div_pos.mpr (mem_Ioi.mp hr)), one_div, log_inv]
  congr 1
  rw [show 1 - r = -(r - 1) by ring, div_neg]
  ring

private theorem peakUnique {u v : ℝ} (hu : PeaksAt x u) (hv : PeaksAt x v) : u = v := by
  by_contra hne
  exact (hu.2 v hv.1 (Ne.symm hne)).not_gt (hv.2 u hu.1 hne)

/-- The peak fraction of the feed depends only on the ratio of rate constants. -/
theorem peak_concentration_scaled (h : IsSolution c k l x) (hc : 0 < c) (hk : 0 < k)
    (hl : 0 < l) {u : ℝ} (hp : PeaksAt x u) : x u 1 = c * peakYield (l / k) := by
  rcases eq_or_ne l k with rfl | hne
  · rw [peakUnique hp (peak_time_equal h hc hk), peak_concentration_equal h hk,
      div_self hk.ne', peakYield_equal]
  · have hn : l / k ≠ 1 := fun he => hne (by simpa using (div_eq_iff hk.ne').mp he)
    rw [peakUnique hp (peak_time_unequal h hc hk hl hne), peak_concentration_unequal h hk hl hne,
      peakYield_unequal (div_pos hl hk) hn]
    congr 2
    · simp
    · field_simp [hk.ne', sub_ne_zero.mpr hne]

theorem modelAssumptions_bridge (m : ModelAssumptions c k l x) :
    ∃ u > 0, PeaksAt x u ∧ x u 1 = c * peakYield (l / k) := by
  obtain ⟨u, hu, hpeak⟩ := existsPeak m.solution m.feed_pos m.first_pos m.second_pos
  exact ⟨u, hu, hpeak,
    peak_concentration_scaled m.solution m.feed_pos m.first_pos m.second_pos hpeak⟩

theorem modelAssumptions_nonempty :
    Nonempty (ModelAssumptions 1 1 2 (solution_exists 1 1 2).choose) :=
  ⟨⟨zero_lt_one, zero_lt_one, by norm_num, (solution_exists 1 1 2).choose_spec⟩⟩

end
end ChemPaperLib.ChemicalEngineering.ConsecutiveReactions
