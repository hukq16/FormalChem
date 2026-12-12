import ChemPaperLib.AnalyticalChemistry.AcidBase
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Net protein charge, buffering and the isoelectric point

Each list entry is the model pKa of one independent monoprotic site in ideal
solution. Repeated entries represent distinct sites. Relative to the fully
protonated molecule, each dissociation removes one elementary charge. A
protonated basic site carries charge +1 and a protonated acidic site is neutral.
The pKa values are fixed across pH; interactions and conformational changes
are outside this model.

Reference: Cantor and Schimmel, Biophysical Chemistry Part I (1980), Ch. 2.
-/

namespace ChemPaperLib.Biochemistry.ProteinChargeIsoelectricPoint

open ChemPaperLib.AnalyticalChemistry.AcidBase
open Filter Topology

noncomputable section

/-- Dissociated fraction from monoprotic equilibrium and site conservation. -/
def deprotonated (k p : ℝ) : ℝ := alpha1 (hOfPH k) (hOfPH p)

/-- Charge in elementary-charge units, counting protons lost from all sites. -/
def netCharge (acids bases : List ℝ) (p : ℝ) : ℝ :=
  bases.length - ((bases ++ acids).map (fun k => deprotonated k p)).sum

/-- Site contributions to differential buffer capacity per molecule and pH unit. -/
def bufferCapacity (acids bases : List ℝ) (p : ℝ) : ℝ :=
  ((bases ++ acids).map (fun k =>
    Real.log 10 * deprotonated k p * (1 - deprotonated k p))).sum

/-- A polyampholyte has at least one acidic and one basic site. -/
structure ModelAssumptions (acids bases : List ℝ) : Prop where
  acidicSite : acids ≠ []
  basicSite : bases ≠ []

private theorem log_ten_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)

theorem deprotonated_hendersonHasselbalch (k p : ℝ) :
    p = k + Real.logb 10 (deprotonated k p / (1 - deprotonated k p)) := by
  simpa only [deprotonated, show pKa = pH from rfl, pH_hOfPH] using
    henderson_hasselbalch (hOfPH_pos k) (hOfPH_pos p)

private theorem fraction_bounds (k p : ℝ) :
    0 < deprotonated k p ∧ deprotonated k p < 1 := by
  have hk := hOfPH_pos k
  have hp := hOfPH_pos p
  unfold deprotonated alpha1
  exact ⟨div_pos hk (add_pos hp hk), (div_lt_one (add_pos hp hk)).2 (by linarith)⟩

/-- Inverting the Henderson-Hasselbalch log odds gives the site titration curve. -/
theorem deprotonated_eq_sigmoid (k p : ℝ) :
    deprotonated k p = Real.sigmoid (Real.log 10 * (p - k)) := by
  let d := deprotonated k p
  have hb := fraction_bounds k p
  have hc : 0 < 1 - d := sub_pos.mpr hb.2
  have hlog : Real.logb 10 (d / (1 - d)) = p - k := by
    linarith [deprotonated_hendersonHasselbalch k p]
  have h := (Real.logb_eq_iff_rpow_eq (by norm_num : (0 : ℝ) < 10)
    (by norm_num) (div_pos hb.1 hc)).mp hlog
  rw [Real.rpow_def_of_pos (by norm_num)] at h
  change Real.exp (Real.log 10 * (p - k)) = d / (1 - d) at h
  change d = _
  rw [Real.sigmoid_def, Real.exp_neg, h, inv_div]
  have hd : d ≠ 0 := hb.1.ne'
  have hden : 1 + (1 - d) / d ≠ 0 := (add_pos zero_lt_one (div_pos hc hb.1)).ne'
  rw [← one_div]
  apply (eq_div_iff hden).2
  field_simp [hd]
  ring

/-- Equivalently, sum protonated bases and subtract dissociated acids. -/
theorem netCharge_eq_occupancySums (acids bases : List ℝ) (p : ℝ) :
    netCharge acids bases p =
      (bases.map (fun k => 1 - deprotonated k p)).sum -
      (acids.map (fun k => deprotonated k p)).sum := by
  induction bases with
  | nil => simp [netCharge]
  | cons k ks ih =>
    simp only [netCharge, List.length_cons, Nat.cast_add, Nat.cast_one, List.cons_append,
      List.map_cons, List.sum_cons] at ih ⊢
    linarith

private theorem site_derivative (k p : ℝ) :
    HasDerivAt (deprotonated k)
      (Real.log 10 * deprotonated k p * (1 - deprotonated k p)) p := by
  have ha := ((hasDerivAt_id p).sub_const k).const_mul (Real.log 10)
  have h := (Real.hasDerivAt_sigmoid _).comp p ha
  simp only [deprotonated_eq_sigmoid, Function.comp_def, id_eq, mul_one] at h ⊢
  convert! h using 1
  · exact funext (deprotonated_eq_sigmoid k)
  · ring

private theorem site_sum_derivative (sites : List ℝ) (p : ℝ) :
    HasDerivAt (fun x => (sites.map (fun k => deprotonated k x)).sum)
      ((sites.map (fun k => Real.log 10 * deprotonated k p * (1 - deprotonated k p))).sum) p := by
  induction sites with
  | nil => simpa using hasDerivAt_const p (0 : ℝ)
  | cons k ks ih => exact (site_derivative k p).add ih

theorem hasDerivAt_netCharge (acids bases : List ℝ) (p : ℝ) :
    HasDerivAt (netCharge acids bases) (-bufferCapacity acids bases p) p := by
  unfold netCharge bufferCapacity
  simpa only [zero_sub] using!
    (hasDerivAt_const p (bases.length : ℝ)).sub (site_sum_derivative (bases ++ acids) p)

theorem bufferCapacity_eq_neg_deriv (acids bases : List ℝ) (p : ℝ) :
    bufferCapacity acids bases p = -deriv (netCharge acids bases) p := by
  rw [(hasDerivAt_netCharge acids bases p).deriv, neg_neg]

private theorem site_capacity_pos (k p : ℝ) :
    0 < Real.log 10 * deprotonated k p * (1 - deprotonated k p) :=
  let hb := fraction_bounds k p
  mul_pos (mul_pos log_ten_pos hb.1) (sub_pos.mpr hb.2)

theorem bufferCapacity_pos {acids bases : List ℝ} (hs : bases ++ acids ≠ []) (p : ℝ) :
    0 < bufferCapacity acids bases p := by
  unfold bufferCapacity
  cases h : bases ++ acids with
  | nil => exact (hs h).elim
  | cons k ks =>
    simp only [List.map_cons, List.sum_cons]
    apply add_pos_of_pos_of_nonneg (site_capacity_pos k p)
    apply List.sum_nonneg
    intro y hy
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    exact (site_capacity_pos j p).le

theorem netCharge_strictAnti {acids bases : List ℝ} (hs : bases ++ acids ≠ []) :
    StrictAnti (netCharge acids bases) := by
  apply strictAnti_of_deriv_neg
  intro p
  rw [(hasDerivAt_netCharge acids bases p).deriv]
  exact neg_neg_of_pos (bufferCapacity_pos hs p)

private theorem site_sum_limit (sites : List ℝ) {l : Filter ℝ} {v : ℝ}
    (h : ∀ k, Tendsto (deprotonated k) l (𝓝 v)) :
    Tendsto (fun p => (sites.map (fun k => deprotonated k p)).sum) l (𝓝 (sites.length * v)) := by
  induction sites with
  | nil => simpa using (tendsto_const_nhds (x := (0 : ℝ)) (f := l))
  | cons k ks ih =>
    simpa only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm (ks.length * v)] using (h k).add ih

theorem netCharge_tendsto_atBot (acids bases : List ℝ) :
    Tendsto (netCharge acids bases) atBot (𝓝 (bases.length : ℝ)) := by
  have h (k : ℝ) : Tendsto (deprotonated k) atBot (𝓝 0) := by
    have ht := tendsto_atBot_add_const_right atBot (-k) tendsto_id
    change Tendsto (fun p => deprotonated k p) _ _
    simp_rw [deprotonated_eq_sigmoid]
    simpa only [Function.comp_def, id_eq, sub_eq_add_neg] using
      Real.tendsto_sigmoid_atBot.comp (ht.const_mul_atBot log_ten_pos)
  unfold netCharge
  simpa using
    (tendsto_const_nhds (x := (bases.length : ℝ))).sub (site_sum_limit (bases ++ acids) h)

theorem netCharge_tendsto_atTop (acids bases : List ℝ) :
    Tendsto (netCharge acids bases) atTop (𝓝 (-(acids.length : ℝ))) := by
  have h (k : ℝ) : Tendsto (deprotonated k) atTop (𝓝 1) := by
    have ht := tendsto_atTop_add_const_right atTop (-k) tendsto_id
    change Tendsto (fun p => deprotonated k p) _ _
    simp_rw [deprotonated_eq_sigmoid]
    simpa only [Function.comp_def, id_eq, sub_eq_add_neg] using
      Real.tendsto_sigmoid_atTop.comp (ht.const_mul_atTop log_ten_pos)
  unfold netCharge
  simpa using
    (tendsto_const_nhds (x := (bases.length : ℝ))).sub (site_sum_limit (bases ++ acids) h)

/-- Continuity and the opposite limiting charges bracket a unique zero. -/
theorem existsUnique_isoelectricPoint {acids bases : List ℝ} (ha : acids ≠ []) (hb : bases ≠ []) :
    ∃! p, netCharge acids bases p = 0 := by
  have ha' : 0 < (acids.length : ℝ) := by exact_mod_cast List.length_pos_iff.mpr ha
  have hb' : 0 < (bases.length : ℝ) := by exact_mod_cast List.length_pos_iff.mpr hb
  have hc : Continuous (netCharge acids bases) :=
    continuous_iff_continuousAt.mpr fun p => (hasDerivAt_netCharge acids bases p).continuousAt
  obtain ⟨p, hp⟩ := intermediate_value_univ₂_eventually₂ hc (continuous_const (y := (0 : ℝ)))
    (((netCharge_tendsto_atTop acids bases).eventually (gt_mem_nhds (neg_neg_of_pos ha'))).mono
      (fun _ hx => hx.le))
    (((netCharge_tendsto_atBot acids bases).eventually (lt_mem_nhds hb')).mono (fun _ hx => hx.le))
  exact ⟨p, hp, fun q hq => (netCharge_strictAnti (by simp [hb])).injective (hq.trans hp.symm)⟩

theorem netCharge_pos_below {acids bases : List ℝ} (hs : bases ++ acids ≠ [])
    {p pI : ℝ} (hz : netCharge acids bases pI = 0) (hp : p < pI) :
    0 < netCharge acids bases p := hz ▸ netCharge_strictAnti hs hp

theorem netCharge_neg_above {acids bases : List ℝ} (hs : bases ++ acids ≠ [])
    {p pI : ℝ} (hz : netCharge acids bases pI = 0) (hp : pI < p) :
    netCharge acids bases p < 0 := hz ▸ netCharge_strictAnti hs hp

theorem netCharge_add_basic (acids bases : List ℝ) (k p : ℝ) :
    netCharge acids (k :: bases) p = netCharge acids bases p + (1 - deprotonated k p) := by
  simp only [netCharge_eq_occupancySums, List.map_cons, List.sum_cons]
  ring

/-- Adding one basic site of any pKa strictly raises the isoelectric point. -/
theorem isoelectricPoint_lt_add_basic {acids bases : List ℝ} (k : ℝ) {p q : ℝ}
    (hp : netCharge acids bases p = 0) (hq : netCharge acids (k :: bases) q = 0) : p < q := by
  apply lt_of_not_ge
  intro hle
  have h := (netCharge_strictAnti (acids := acids) (bases := k :: bases) (by simp)).antitone hle
  rw [hq, netCharge_add_basic, hp, zero_add] at h
  exact (not_le_of_gt (sub_pos.mpr (fraction_bounds k p).2)) h

/-- With one acidic and one basic site, charge cancellation occurs at the mean pKa. -/
theorem twoSite_isoelectricPoint_iff (a b p : ℝ) :
    netCharge [a] [b] p = 0 ↔ p = (a + b) / 2 := by
  have hm : netCharge [a] [b] ((a + b) / 2) = 0 := by
    rw [netCharge_eq_occupancySums]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      deprotonated_eq_sigmoid]
    rw [show Real.log 10 * ((a + b) / 2 - b) = -(Real.log 10 * ((a + b) / 2 - a)) by ring,
      Real.sigmoid_neg]
    ring
  exact ⟨fun hp => (netCharge_strictAnti (acids := [a]) (bases := [b]) (by simp)).injective
    (hp.trans hm.symm), fun hp => hp ▸ hm⟩

theorem modelAssumptions_bridge {acids bases : List ℝ} (h : ModelAssumptions acids bases) :
    ∃! p, netCharge acids bases p = 0 :=
  existsUnique_isoelectricPoint h.acidicSite h.basicSite

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions [4] [9]) :=
  ⟨⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩⟩

end ChemPaperLib.Biochemistry.ProteinChargeIsoelectricPoint
