import ChemPaperLib.AnalyticalChemistry.AcidBase
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Active-site ionisation and pH-rate profiles

The two ionisable groups are described by fixed successive dissociation
constants for EH2 <-> EH <-> E. Proton transfer is in rapid equilibrium
at fixed substrate conditions on a common activity scale. Only EH contributes
to the single rate-limiting step. Its population fraction therefore scales either the rate
or the specificity constant. The intrinsic scale is independent of pH.
Substrate ionisation, conformational changes and diffusion are excluded.

Reference: Cornish-Bowden, Fundamentals of Enzyme Kinetics, 4th ed., Ch. 5.
-/

namespace ChemPaperLib.Biochemistry.PHRateProfile

open ChemPaperLib.AnalyticalChemistry.AcidBase
open Filter
open scoped Topology

noncomputable section

/-- Positive parameters and mass-action balances for the two proton transfers. -/
structure ModelAssumptions (a b V h eh2 eh e : ℝ) : Prop where
  first_pos : 0 < a
  second_pos : 0 < b
  scale_pos : 0 < V
  hydrogen_pos : 0 < h
  active_pos : 0 < eh
  first_balance : a * eh2 = h * eh
  second_balance : b * eh = h * e

def denominator (a b h : ℝ) : ℝ := 1 + h / a + b / h
def rate (a b V h : ℝ) : ℝ := V / denominator a b h
def optimum (a b : ℝ) : ℝ := Real.sqrt (a * b)
def logRate (a b V p : ℝ) : ℝ := Real.logb 10 (rate a b V (hOfPH p))

private theorem den_pos {a b h : ℝ} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) :
    0 < denominator a b h := by unfold denominator; positivity

private theorem opt_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < optimum a b :=
  Real.sqrt_pos.2 (mul_pos ha hb)

private theorem opt_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    optimum a b ^ 2 = a * b := Real.sq_sqrt (mul_pos ha hb).le

theorem rate_from_mass_action {a b V h eh2 eh e : ℝ} (ha : 0 < a) (hh : 0 < h)
    (heh : 0 < eh) (hfirst : a * eh2 = h * eh) (hsecond : b * eh = h * e) :
    V * (eh / (eh2 + eh + e)) = rate a b V h := by
  have htotal : eh2 + eh + e = denominator a b h * eh := by
    unfold denominator
    field_simp
    linear_combination h * hfirst - a * hsecond
  rw [htotal, rate, mul_comm (denominator a b h) eh, ← div_div, div_self heh.ne']
  ring

theorem hasDerivAt_rate {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (V : ℝ)
    {h : ℝ} (hh : 0 < h) :
    HasDerivAt (rate a b V)
      (V * (a * b - h ^ 2) / (a * h ^ 2 * denominator a b h ^ 2)) h := by
  have hi := hasDerivAt_id h
  have hd := (((hi.div_const a).const_add 1).add ((hasDerivAt_const h b).div hi hh.ne'))
  apply ((hasDerivAt_const h V).div hd (den_pos ha hb hh).ne').congr_deriv
  change (0 * denominator a b h - V * _) / denominator a b h ^ 2 = _
  field_simp [ha.ne', hh.ne', (den_pos ha hb hh).ne']
  dsimp
  ring

theorem stationary_iff {a b V h : ℝ} (ha : 0 < a) (hb : 0 < b) (hV : 0 < V)
    (hh : 0 < h) : deriv (rate a b V) h = 0 ↔ h = optimum a b := by
  rw [(hasDerivAt_rate ha hb V hh).deriv]
  have hd : 0 < a * h ^ 2 * denominator a b h ^ 2 := by positivity [den_pos ha hb hh]
  simp only [div_eq_zero_iff, hd.ne', or_false, mul_eq_zero, hV.ne', false_or, sub_eq_zero]
  rw [← opt_sq ha hb]
  constructor
  · intro heq
    nlinarith [opt_pos ha hb]
  · rintro rfl
    rfl

/-- Every other positive hydrogen activity lies strictly below the peak. -/
theorem strict_global_maximum {a b V h : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hV : 0 < V) (hh : 0 < h) (hne : h ≠ optimum a b) :
    rate a b V h < rate a b V (optimum a b) := by
  have hs := opt_pos ha hb
  have hs2 := opt_sq ha hb
  have hc {l u : ℝ} (hl : 0 < l) : ContinuousOn (rate a b V) (Set.Icc l u) :=
    fun x hx => (hasDerivAt_rate ha hb V (hl.trans_le hx.1)).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · apply strictMonoOn_of_deriv_pos (convex_Icc h (optimum a b)) (hc hh) ?_
        (Set.left_mem_Icc.mpr hlt.le) (Set.right_mem_Icc.mpr hlt.le) hlt
    intro x hx
    rw [interior_Icc] at hx
    have hx0 := hh.trans hx.1
    rw [(hasDerivAt_rate ha hb V hx0).deriv]
    have : 0 < a * b - x ^ 2 := by nlinarith [sq_lt_sq' (by linarith : -optimum a b < x) hx.2]
    positivity [den_pos ha hb hx0]
  · apply strictAntiOn_of_deriv_neg (convex_Icc (optimum a b) h) (hc hs) ?_
        (Set.left_mem_Icc.mpr hgt.le) (Set.right_mem_Icc.mpr hgt.le) hgt
    intro x hx
    rw [interior_Icc] at hx
    have hx0 := hs.trans hx.1
    rw [(hasDerivAt_rate ha hb V hx0).deriv]
    have hneg : a * b - x ^ 2 < 0 := by nlinarith [sq_lt_sq' (by linarith : -x < optimum a b) hx.1]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hV hneg) (by positivity [den_pos ha hb hx0])

theorem optimum_pH {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    pH (optimum a b) = (pKa a + pKa b) / 2 := by
  have heq := congrArg (Real.logb 10) (opt_sq ha hb)
  rw [Real.logb_pow, Real.logb_mul ha.ne' hb.ne'] at heq
  unfold pH pKa
  norm_num at heq
  linarith

theorem symmetric_about_optimum {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (V d : ℝ) :
    rate a b V (hOfPH (pH (optimum a b) + d)) =
      rate a b V (hOfPH (pH (optimum a b) - d)) := by
  have hp : hOfPH (pH (optimum a b) + d) * hOfPH (pH (optimum a b) - d) = a * b := by
    unfold hOfPH
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 10)]
    rw [show -(pH (optimum a b) + d) + -(pH (optimum a b) - d) =
      -pH (optimum a b) + -pH (optimum a b) by ring, Real.rpow_add (by norm_num)]
    change hOfPH (pH _) * hOfPH (pH _) = _
    rw [hOfPH_pH (opt_pos ha hb), ← sq, opt_sq ha hb]
  generalize hOfPH (pH (optimum a b) + d) = x at hp ⊢
  generalize hOfPH (pH (optimum a b) - d) = y at hp ⊢
  have hxy : x * y ≠ 0 := hp.trans_ne (mul_pos ha hb).ne'
  unfold rate denominator
  congr 1
  field_simp [ha.ne', left_ne_zero_of_mul hxy, right_ne_zero_of_mul hxy]
  linear_combination (x - y) * hp

theorem peak_lt_intrinsic {a b V : ℝ} (ha : 0 < a) (hb : 0 < b) (hV : 0 < V) :
    rate a b V (optimum a b) < V := by
  have hs := opt_pos ha hb
  have hd : 1 < denominator a b (optimum a b) := by
    unfold denominator
    linarith [div_pos hs ha, div_pos hb hs]
  exact (div_lt_self hV hd)

private theorem peak_formula {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (V : ℝ) :
    rate a b V (optimum a b) = V / (1 + 2 * optimum a b / a) := by
  unfold rate denominator
  congr 1
  field_simp [ha.ne', (opt_pos ha hb).ne']
  nlinarith [opt_sq ha hb]

/-- Set b/a = t^2. As the pKa separation grows, the rates at both pKa
values approach one half of the actual peak, in relative units. -/
theorem separated_pKa_half_peak {a V : ℝ} (ha : 0 < a) (hV : 0 < V) :
    let relative := fun t h => rate a (a * t ^ 2) V h /
      rate a (a * t ^ 2) V (optimum a (a * t ^ 2))
    Tendsto (fun t => relative t a) (𝓝[>] 0) (𝓝 (1 / 2)) ∧
      Tendsto (fun t => relative t (a * t ^ 2)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  dsimp only
  have hlim : Tendsto (fun t : ℝ => (1 + 2 * t) / (2 + t ^ 2)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have hc : ContinuousAt (fun t : ℝ => (1 + 2 * t) / (2 + t ^ 2)) 0 := by fun_prop (disch := norm_num)
    simpa using (hc.continuousWithinAt (s := Set.Ioi 0)).tendsto
  have opt {t : ℝ} (ht : 0 < t) : optimum a (a * t ^ 2) = a * t := by
    unfold optimum
    rw [show a * (a * t ^ 2) = (a * t) ^ 2 by ring, Real.sqrt_sq (mul_pos ha ht).le]
  constructor <;> apply hlim.congr' <;>
    filter_upwards [eventually_mem_nhdsWithin] with t ht
  all_goals
    change 0 < t at ht
    have hb : 0 < a * t ^ 2 := by positivity
    rw [peak_formula ha hb V, opt ht]
    unfold rate denominator
    field_simp [ha.ne', ht.ne', hV.ne']
    ring

private theorem log_ten_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)

def logSlope (a b h : ℝ) : ℝ := (h ^ 2 - a * b) / (h ^ 2 + a * h + a * b)

theorem hasDerivAt_logRate {a b V : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hV : 0 < V) (p : ℝ) : HasDerivAt (logRate a b V) (logSlope a b (hOfPH p)) p := by
  let h := hOfPH p
  have hh : 0 < h := hOfPH_pos p
  have hd := den_pos ha hb hh
  have hr : 0 < rate a b V h := div_pos hV hd
  have hc := (hasDerivAt_rate ha hb V hh).comp p (hasDerivAt_hOfPH p)
  apply ((hc.log hr.ne').div_const (Real.log 10)).congr_deriv
  change (_ * (-Real.log 10 * h) / rate a b V h / Real.log 10) = _
  have hpoly : 0 < h ^ 2 + a * h + a * b := by positivity
  unfold rate logSlope
  change _ = (h ^ 2 - a * b) / (h ^ 2 + a * h + a * b)
  field_simp [log_ten_pos.ne', hV.ne', hd.ne', ha.ne', hh.ne', hpoly.ne']
  unfold denominator
  field_simp [ha.ne', hh.ne']
  ring

/-- The limiting derivatives are with respect to pH on a base-ten log-rate plot. -/
theorem asymptotic_log_slopes {a b V : ℝ} (ha : 0 < a) (hb : 0 < b) (hV : 0 < V) :
    Tendsto (deriv (logRate a b V)) atBot (𝓝 1) ∧
      Tendsto (deriv (logRate a b V)) atTop (𝓝 (-1)) := by
  have hs : deriv (logRate a b V) = fun p => logSlope a b (hOfPH p) :=
    funext fun p => (hasDerivAt_logRate ha hb hV p).deriv
  rw [hs]
  have hpow := tendsto_rpow_atTop_of_base_gt_one (10 : ℝ) (by norm_num)
  have hbot : Tendsto hOfPH atBot atTop := hpow.comp tendsto_neg_atBot_atTop
  have htop : Tendsto hOfPH atTop (𝓝 0) := by
    exact hpow.inv_tendsto_atTop.congr fun p => (Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 10) p).symm
  constructor
  · let f := fun x : ℝ => (1 - a * b * x ^ 2) / (1 + a * x + a * b * x ^ 2)
    have hc : ContinuousAt f 0 := by unfold f; fun_prop (disch := norm_num)
    have hl := hc.tendsto.comp hbot.inv_tendsto_atTop
    have heq (p : ℝ) : f (hOfPH p)⁻¹ = logSlope a b (hOfPH p) := by
      unfold f logSlope
      field_simp [(hOfPH_pos p).ne']
    change Tendsto (fun p => f (hOfPH p)⁻¹) atBot (𝓝 (f 0)) at hl
    simpa [f] using hl.congr heq
  · have hc : ContinuousAt (logSlope a b) 0 := by
      unfold logSlope
      fun_prop (disch := simpa using mul_ne_zero ha.ne' hb.ne')
    simpa [logSlope, ha.ne', hb.ne', Function.comp_def] using hc.tendsto.comp htop

/-- Sum of the two half-height hydrogen activities. -/
def halfSum (a b : ℝ) : ℝ := a + 4 * optimum a b
def halfDiscriminantRoot (a b : ℝ) : ℝ := Real.sqrt (halfSum a b ^ 2 - 4 * a * b)
def halfLow (a b : ℝ) : ℝ := (halfSum a b - halfDiscriminantRoot a b) / 2
def halfHigh (a b : ℝ) : ℝ := (halfSum a b + halfDiscriminantRoot a b) / 2

private theorem half_root_facts {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < halfLow a b ∧ halfLow a b < halfHigh a b ∧
    halfDiscriminantRoot a b ^ 2 = halfSum a b ^ 2 - 4 * a * b := by
  have hs := opt_pos ha hb
  have hs2 := opt_sq ha hb
  have hc : 0 < halfSum a b := by unfold halfSum; positivity
  have hdisc : 0 < halfSum a b ^ 2 - 4 * a * b := by
    unfold halfSum
    nlinarith [mul_pos ha hs, sq_nonneg a, mul_pos ha hb]
  have hd : 0 < halfDiscriminantRoot a b := Real.sqrt_pos.2 hdisc
  have hd2 := Real.sq_sqrt hdisc.le
  change halfDiscriminantRoot a b ^ 2 = _ at hd2
  have hlt : halfDiscriminantRoot a b < halfSum a b := by nlinarith [mul_pos ha hb]
  exact ⟨by unfold halfLow; linarith, by unfold halfLow halfHigh; linarith, hd2⟩

theorem half_height_iff {a b V h : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hV : 0 < V) (hh : 0 < h) :
    rate a b V h = rate a b V (optimum a b) / 2 ↔ h = halfLow a b ∨ h = halfHigh a b := by
  obtain ⟨_, _, hd2⟩ := half_root_facts ha hb
  have hpeak : 0 < 1 + 2 * optimum a b / a := by positivity [opt_pos ha hb]
  rw [peak_formula ha hb V]
  calc
    rate a b V h = V / (1 + 2 * optimum a b / a) / 2 ↔
        h ^ 2 - halfSum a b * h + a * b = 0 := by
      rw [rate, div_div, div_eq_div_iff (den_pos ha hb hh).ne'
        (mul_ne_zero hpeak.ne' (by norm_num)), mul_right_inj' hV.ne']
      unfold denominator halfSum
      field_simp [ha.ne', hh.ne']
      constructor <;> intro heq <;> nlinarith only [heq]
    _ ↔ (h - halfLow a b) * (h - halfHigh a b) = 0 := by
      suffices heq : (h - halfLow a b) * (h - halfHigh a b) =
          h ^ 2 - halfSum a b * h + a * b by rw [heq]
      unfold halfLow halfHigh
      linear_combination -hd2 / 4
    _ ↔ _ := by simp only [mul_eq_zero, sub_eq_zero]

/-- The two half-height pH values in increasing order, and their full width. -/
theorem full_width_half_maximum {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    pH (halfHigh a b) < pH (halfLow a b) ∧
    pH (halfLow a b) - pH (halfHigh a b) =
      Real.logb 10 ((halfSum a b + halfDiscriminantRoot a b) /
        (halfSum a b - halfDiscriminantRoot a b)) := by
  obtain ⟨hl, hlt, _⟩ := half_root_facts ha hb
  constructor
  · exact neg_lt_neg (Real.logb_lt_logb (by norm_num) hl hlt)
  · have hratio : (halfSum a b + halfDiscriminantRoot a b) /
        (halfSum a b - halfDiscriminantRoot a b) = halfHigh a b / halfLow a b := by
      unfold halfHigh halfLow
      field_simp
    rw [hratio, Real.logb_div (hl.trans hlt).ne' hl.ne']
    unfold pH
    ring

/-- Fraction active when only the deprotonated state of one group is active. -/
def singleFraction (k p : ℝ) : ℝ := alpha1 k (hOfPH p)

def singleSlope (k p : ℝ) : ℝ :=
  k * Real.log 10 * hOfPH p / (hOfPH p + k) ^ 2

theorem hasDerivAt_singleFraction {k : ℝ} (hk : 0 < k) (p : ℝ) :
    HasDerivAt (singleFraction k) (singleSlope k p) p := by
  apply ((hasDerivAt_const p k).div ((hasDerivAt_hOfPH p).add_const k)
    (add_pos (hOfPH_pos p) hk).ne').congr_deriv
  unfold singleSlope
  ring

theorem singleFraction_strictMono {k : ℝ} (hk : 0 < k) : StrictMono (singleFraction k) := by
  apply strictMono_of_hasDerivAt_pos (hasDerivAt_singleFraction hk)
  intro p
  unfold singleSlope
  positivity [log_ten_pos, hOfPH_pos p]

/-- The pH curvature changes sign exactly once, at pKa. -/
theorem singleFraction_inflection {k : ℝ} (hk : 0 < k) (p : ℝ) :
    (0 < deriv (deriv (singleFraction k)) p ↔ p < pKa k) ∧
    (deriv (deriv (singleFraction k)) p = 0 ↔ p = pKa k) ∧
    (deriv (deriv (singleFraction k)) p < 0 ↔ pKa k < p) := by
  have hh := hOfPH_pos p
  have hsum := add_pos hh hk
  have hd := hasDerivAt_hOfPH p
  have hcurv : HasDerivAt (singleSlope k)
      ((k * Real.log 10 ^ 2 * hOfPH p / (hOfPH p + k) ^ 3) * (hOfPH p - k)) p := by
    apply ((hd.const_mul (k * Real.log 10)).div ((hd.add_const k).pow 2)
      (pow_ne_zero 2 hsum.ne')).congr_deriv
    dsimp
    field_simp [hsum.ne']
    ring
  have hfirst : deriv (singleFraction k) = singleSlope k :=
    funext fun q => (hasDerivAt_singleFraction hk q).deriv
  have hcoef : 0 < k * Real.log 10 ^ 2 * hOfPH p / (hOfPH p + k) ^ 3 := by
    positivity [log_ten_pos]
  have hanti : StrictAnti hOfPH := fun x y hxy =>
    (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 10)).2 (neg_lt_neg hxy)
  have hpk : hOfPH (pKa k) = k := hOfPH_pH hk
  rw [hfirst, hcurv.deriv]
  simp only [mul_pos_iff_of_pos_left hcoef, mul_neg_iff, hcoef, hcoef.not_gt,
    true_and, false_and, or_false, mul_eq_zero, hcoef.ne', false_or,
    sub_pos, sub_neg, sub_eq_zero]
  simpa only [hpk] using
    And.intro (hanti.lt_iff_gt (a := pKa k) (b := p))
      (And.intro (hanti.injective.eq_iff (a := p) (b := pKa k))
        (hanti.lt_iff_gt (a := p) (b := pKa k)))

theorem modelAssumptions_bridge {a b V h eh2 eh e : ℝ}
    (m : ModelAssumptions a b V h eh2 eh e) :
    V * (eh / (eh2 + eh + e)) = rate a b V h ∧
    0 < rate a b V h ∧ rate a b V (optimum a b) < V := by
  exact ⟨rate_from_mass_action m.first_pos m.hydrogen_pos m.active_pos
      m.first_balance m.second_balance,
    div_pos m.scale_pos (den_pos m.first_pos m.second_pos m.hydrogen_pos),
    peak_lt_intrinsic m.first_pos m.second_pos m.scale_pos⟩

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions 1 1 1 1 1 1 1) :=
  ⟨⟨zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, rfl, rfl⟩⟩

end ChemPaperLib.Biochemistry.PHRateProfile
