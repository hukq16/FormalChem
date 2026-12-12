import ChemPaperLib.SurfaceAndCatalysis.CompetitiveLangmuir
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Langmuir-Hinshelwood bimolecular surface kinetics

Quasi-equilibrated A and B compete for a single type of site. The rate of the
single rate-determining surface step is proportional to the product of their
coverages. The rate constant is coverage-independent. The model excludes
adsorbate ordering and product inhibition beyond explicit site competition.

Reference: I. Chorkendorff and J. W. Niemantsverdriet, Concepts of Modern
Catalysis and Kinetics (2003), Wiley-VCH, Chapter 4.
-/

namespace ChemPaperLib.SurfaceAndCatalysis.LangmuirHinshelwood

noncomputable section

open Filter Topology
open CompetitiveLangmuir (coverage1 coverage2)

/-- Mass action for the elementary step on the competitive adsorption surface. -/
def rate (k KA KB pA pB : ℝ) : ℝ :=
  k * coverage1 KA KB pA pB * coverage2 KA KB pA pB

def optimalPressure (KA KB pB : ℝ) : ℝ := (1 + KB * pB) / KA

/-- Pressure elasticity, evaluated at fixed B pressure. -/
def apparentOrder (k KA KB pA pB : ℝ) : ℝ :=
  pA * deriv (fun p => rate k KA KB p pB) pA / rate k KA KB pA pB

structure ModelAssumptions where
  k : ℝ
  KA : ℝ
  KB : ℝ
  pA : ℝ
  pB : ℝ
  k_pos : 0 < k
  KA_pos : 0 < KA
  KB_pos : 0 < KB
  pA_nonneg : 0 ≤ pA
  pB_pos : 0 < pB

variable {k KA KB pA pB : ℝ}

theorem rate_eq :
    rate k KA KB pA pB = k * KA * KB * pA * pB / (1 + KA * pA + KB * pB)^2 := by
  unfold rate coverage1 coverage2
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

/-- Site conservation and the two adsorption balances suffice to eliminate both coverages. -/
theorem rate_eq_of_siteBalance {ka kd p theta : Fin 2 → ℝ} {vacancy : ℝ}
    (hkd : ∀ i, kd i ≠ 0) (hsite : (∑ i, theta i) + vacancy = 1)
    (hbal : ∀ i, ka i * p i * vacancy = kd i * theta i) :
    k * theta 0 * theta 1 =
      k * (ka 0 / kd 0) * (ka 1 / kd 1) * p 0 * p 1 /
        (1 + (ka 0 / kd 0) * p 0 + (ka 1 / kd 1) * p 1)^2 := by
  rw [CompetitiveLangmuir.coverage1_eq_of_siteBalance hkd hsite hbal,
    CompetitiveLangmuir.coverage2_eq_of_siteBalance hkd hsite hbal]
  exact rate_eq

theorem rate_pos (hk : 0 < k) (ha : 0 < KA) (hb : 0 < KB) (hx : 0 < pA) (hy : 0 < pB) :
    0 < rate k KA KB pA pB := by
  rw [rate_eq]
  positivity

theorem rate_hasDerivAt (ha : 0 < KA) (hb : 0 < KB) (hx : 0 ≤ pA) (hy : 0 < pB) :
    HasDerivAt (fun p => rate k KA KB p pB)
      (k * KA * KB * pB * (1 + KB * pB - KA * pA) / (1 + KA * pA + KB * pB)^3) pA := by
  have hd : 1 + KA * pA + KB * pB ≠ 0 := by positivity
  have hlin : HasDerivAt (fun p : ℝ => KA * p) KA pA := by
    simpa using (hasDerivAt_id pA).const_mul KA
  have hn : HasDerivAt (fun p : ℝ => k * KA * KB * p) (k * KA * KB) pA := by
    simpa using (hasDerivAt_id pA).const_mul (k * KA * KB)
  simp only [rate_eq]
  convert ((hn.mul_const pB).div (((hlin.const_add 1).add_const (KB * pB)).pow 2)
    (pow_ne_zero 2 hd)) using 1
  dsimp
  field_simp [hd]
  ring

theorem rate_strictMonoOn (hk : 0 < k) (ha : 0 < KA) (hb : 0 < KB) (hy : 0 < pB) :
    StrictMonoOn (fun p => rate k KA KB p pB) (Set.Icc 0 (optimalPressure KA KB pB)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..)
  · exact fun x hx => (rate_hasDerivAt ha hb hx.1 hy).continuousAt.continuousWithinAt
  intro x hx
  rw [interior_Icc] at hx
  have hx0 := hx.1
  have hs := (lt_div_iff₀ ha).mp hx.2
  rw [(rate_hasDerivAt ha hb hx0.le hy).deriv]
  exact div_pos (mul_pos (by positivity) (by linarith)) (by positivity)

theorem rate_strictAntiOn (hk : 0 < k) (ha : 0 < KA) (hb : 0 < KB) (hy : 0 < pB) :
    StrictAntiOn (fun p => rate k KA KB p pB) (Set.Ici (optimalPressure KA KB pB)) := by
  have hopt : 0 < optimalPressure KA KB pB := by unfold optimalPressure; positivity
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · exact fun x hx => (rate_hasDerivAt ha hb (hopt.le.trans hx) hy).continuousAt.continuousWithinAt
  intro x hx
  rw [interior_Ici] at hx
  have hx0 := hopt.trans hx
  have hs : 1 + KB * pB < x * KA := (div_lt_iff₀ ha).mp hx
  rw [(rate_hasDerivAt ha hb hx0.le hy).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by linarith)) (by positivity)

/-- Strict global peak on all nonnegative A pressures, including zero. -/
theorem rate_lt_at_optimalPressure (hk : 0 < k) (ha : 0 < KA) (hb : 0 < KB)
    (hx : 0 ≤ pA) (hy : 0 < pB) (hne : pA ≠ optimalPressure KA KB pB) :
    rate k KA KB pA pB < rate k KA KB (optimalPressure KA KB pB) pB := by
  rcases lt_or_gt_of_ne hne with hl | hr
  · exact rate_strictMonoOn hk ha hb hy ⟨hx, hl.le⟩ ⟨hx.trans hl.le, le_rfl⟩ hl
  · exact rate_strictAntiOn hk ha hb hy (show optimalPressure KA KB pB ≤ optimalPressure KA KB pB from le_rfl) hr.le hr

theorem rate_maximal_iff (hk : 0 < k) (ha : 0 < KA) (hb : 0 < KB)
    (hx : 0 ≤ pA) (hy : 0 < pB) :
    (∀ p ≥ 0, rate k KA KB p pB ≤ rate k KA KB pA pB) ↔ KA * pA = 1 + KB * pB := by
  have hopt : 0 < optimalPressure KA KB pB := by unfold optimalPressure; positivity
  have heq : pA = optimalPressure KA KB pB ↔ KA * pA = 1 + KB * pB := by
    rw [optimalPressure, eq_div_iff ha.ne', mul_comm]
  constructor
  · intro hm
    apply heq.mp
    by_contra hn
    exact (rate_lt_at_optimalPressure hk ha hb hx hy hn).not_ge (hm _ hopt.le)
  · intro he p hp
    rw [← heq] at he
    subst pA
    rcases eq_or_ne p (optimalPressure KA KB pB) with rfl | hn
    · exact le_rfl
    · exact (rate_lt_at_optimalPressure hk ha hb hp hy hn).le

theorem coverage1_at_optimalPressure (ha : 0 < KA) (hb : 0 < KB) (hy : 0 < pB) :
    coverage1 KA KB (optimalPressure KA KB pB) pB = 1 / 2 := by
  unfold coverage1 optimalPressure
  rw [mul_div_cancel₀ _ ha.ne']
  apply (div_eq_div_iff (by positivity) (by norm_num)).2
  ring

theorem rate_at_optimalPressure (ha : 0 < KA) (hb : 0 < KB) (hy : 0 < pB) :
    rate k KA KB (optimalPressure KA KB pB) pB = k * KB * pB / (4 * (1 + KB * pB)) := by
  rw [rate, coverage1_at_optimalPressure ha hb hy]
  unfold coverage2 optimalPressure
  rw [mul_div_cancel₀ _ ha.ne']
  field_simp [show 1 + (1 + KB * pB) + KB * pB ≠ 0 by positivity,
    show 1 + KB * pB ≠ 0 by positivity]
  ring

theorem rate_lt_quarter (hk : 0 < k) (ha : 0 < KA) (hb : 0 < KB)
    (hx : 0 ≤ pA) (hy : 0 < pB) : rate k KA KB pA pB < k / 4 := by
  have hpeak : rate k KA KB pA pB ≤ rate k KA KB (optimalPressure KA KB pB) pB := by
    rcases eq_or_ne pA (optimalPressure KA KB pB) with rfl | hn
    · exact le_rfl
    · exact (rate_lt_at_optimalPressure hk ha hb hx hy hn).le
  apply hpeak.trans_lt
  rw [rate_at_optimalPressure ha hb hy]
  apply (div_lt_div_iff₀ (by positivity) (by norm_num)).2
  linarith

theorem apparentOrder_eq (hk : 0 < k) (ha : 0 < KA) (hb : 0 < KB)
    (hx : 0 < pA) (hy : 0 < pB) :
    apparentOrder k KA KB pA pB = (1 + KB * pB - KA * pA) / (1 + KA * pA + KB * pB) := by
  rw [apparentOrder, (rate_hasDerivAt ha hb hx.le hy).deriv, rate_eq]
  field_simp [show 1 + KA * pA + KB * pB ≠ 0 by positivity, hk.ne', ha.ne', hb.ne', hx.ne', hy.ne']

theorem apparentOrder_tendsto_low (hk : 0 < k) (ha : 0 < KA) (hb : 0 < KB) (hy : 0 < pB) :
    Tendsto (fun p => apparentOrder k KA KB p pB) (𝓝[>] 0) (𝓝 1) := by
  have hc : ContinuousAt (fun p : ℝ => (1 + KB * pB - KA * p) / (1 + KA * p + KB * pB)) 0 := by
    apply ContinuousAt.div
    · change ContinuousAt (fun p : ℝ => 1 + KB * pB - KA * p) 0
      fun_prop
    · change ContinuousAt (fun p : ℝ => 1 + KA * p + KB * pB) 0
      fun_prop
    · change 1 + KA * 0 + KB * pB ≠ 0
      positivity
  have hl : Tendsto (fun p : ℝ => (1 + KB * pB - KA * p) / (1 + KA * p + KB * pB))
      (𝓝[>] 0) (𝓝 1) := by
    simpa [ContinuousWithinAt, div_self (show 1 + KB * pB ≠ 0 by positivity)] using
      hc.continuousWithinAt (s := Set.Ioi 0)
  apply Filter.Tendsto.congr' _ hl
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact (apparentOrder_eq hk ha hb hp hy).symm

theorem apparentOrder_at_optimalPressure (hk : 0 < k) (ha : 0 < KA) (hb : 0 < KB) (hy : 0 < pB) :
    apparentOrder k KA KB (optimalPressure KA KB pB) pB = 0 := by
  have hx : 0 < optimalPressure KA KB pB := by unfold optimalPressure; positivity
  rw [apparentOrder_eq hk ha hb hx hy, optimalPressure, mul_div_cancel₀ _ ha.ne', sub_self, zero_div]

theorem apparentOrder_tendsto_high (hk : 0 < k) (ha : 0 < KA) (hb : 0 < KB) (hy : 0 < pB) :
    Tendsto (fun p => apparentOrder k KA KB p pB) atTop (𝓝 (-1)) := by
  have hd : Tendsto (fun p : ℝ => 1 + KA * p + KB * pB) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_left _ _
      ((tendsto_const_mul_atTop_of_pos ha).2 tendsto_id))
  have hl := ((tendsto_inv_atTop_zero.comp hd).const_mul (2 * (1 + KB * pB))).sub_const 1
  rw [mul_zero, zero_sub] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
  rw [apparentOrder_eq hk ha hb hp hy]
  change 2 * (1 + KB * pB) * (1 + KA * p + KB * pB)⁻¹ - 1 = _
  field_simp [show 1 + KA * p + KB * pB ≠ 0 by positivity]
  ring

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    rate M.k M.KA M.KB M.pA M.pB < M.k / 4 ∧
      ((∀ p ≥ 0, rate M.k M.KA M.KB p M.pB ≤ rate M.k M.KA M.KB M.pA M.pB) ↔
        M.KA * M.pA = 1 + M.KB * M.pB) :=
  ⟨rate_lt_quarter M.k_pos M.KA_pos M.KB_pos M.pA_nonneg M.pB_pos,
    rate_maximal_iff M.k_pos M.KA_pos M.KB_pos M.pA_nonneg M.pB_pos⟩

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨1, 1, 2, 1, 1, one_pos, one_pos, by norm_num, zero_le_one, one_pos⟩⟩

end
end ChemPaperLib.SurfaceAndCatalysis.LangmuirHinshelwood
