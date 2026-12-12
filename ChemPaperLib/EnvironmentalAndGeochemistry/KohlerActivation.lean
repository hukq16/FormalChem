import ChemPaperLib.PolymerAndSoftMatter.WettingCapillarity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Köhler activation of a spherical solution droplet

In the dilute model the water occupies the spherical volume and the logarithm of
its activity is minus the ratio of effective solute moles to water moles.
Thus the exponential saturation ratio is exact *within this model*. Its logarithm
equals the conventional excess saturation ratio to first order at saturation.

Reference: H. Köhler, *The nucleus in and the growth of hygroscopic droplets*,
Trans. Faraday Soc. 32 (1936), 1152–1161. DOI 10.1039/TF9363201152.

stage2_catalog_fix: KT1: ln S = A/r - B/r³; the Raoult term lowers saturation.
KT2: r_c = √(3B/A), s_c = √(4A³/(27B)). At fixed A and composition these
scale as the square root and inverse square root of dry solute volume, respectively.
-/

namespace ChemPaperLib.EnvironmentalAndGeochemistry.KohlerActivation

open ChemPaperLib.PolymerAndSoftMatter.WettingCapillarity
open Set Filter
open scoped Topology
noncomputable section

def kelvinCoefficient (γ M ρ R T : ℝ) : ℝ := 2 * γ * M / (ρ * R * T)

def soluteCoefficient (i n M ρ : ℝ) : ℝ := 3 * i * n * M / (4 * Real.pi * ρ)

def logSupersaturation (A B r : ℝ) : ℝ := A / r - B / r ^ 3

/-- With q effective solute moles per mole of water, ideal Raoult activity
is the water mole fraction 1/(1+q). Its logarithm has linear term -q. -/
theorem raoultLog_firstOrder :
    Real.log (1 / (1 + (0 : ℝ))) = 0 ∧
    HasDerivAt (fun q : ℝ => Real.log (1 / (1 + q))) (-1) 0 := by
  refine ⟨by simp, ?_⟩
  have h : HasDerivAt (fun q : ℝ => 1 + q) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
  simpa using (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_div h (by norm_num)).log (by norm_num))

/-- Local equilibrium and dilute composition at one wet radius. -/
structure ModelAssumptions where
  γ : ℝ
  M : ℝ
  ρ : ℝ
  R : ℝ
  T : ℝ
  i : ℝ
  n : ℝ
  r : ℝ
  dp : ℝ
  waterMoles : ℝ
  γ_pos : 0 < γ
  M_pos : 0 < M
  ρ_pos : 0 < ρ
  R_pos : 0 < R
  T_pos : 0 < T
  i_pos : 0 < i
  n_pos : 0 < n
  r_pos : 0 < r
  stationary : deriv (normalEnergy γ dp (1 / r) (1 / r)) 0 = 0
  water_content : waterMoles = (4 * Real.pi * r ^ 3 / 3) * ρ / M
  kelvinFactor : ℝ
  waterActivity : ℝ
  saturationRatio : ℝ
  kelvin_law : kelvinFactor = Real.exp (dp * M / (ρ * R * T))
  dilute_raoult : waterActivity = Real.exp (-(i * n / waterMoles))
  equilibrium : saturationRatio = kelvinFactor * waterActivity

theorem kohlerCurve (m : ModelAssumptions) :
    let A := kelvinCoefficient m.γ m.M m.ρ m.R m.T
    let B := soluteCoefficient m.i m.n m.M m.ρ
    0 < A ∧ 0 < B ∧ m.kelvinFactor = Real.exp (A / m.r) ∧
      m.waterActivity = Real.exp (-(B / m.r ^ 3)) ∧
      m.saturationRatio = Real.exp (A / m.r - B / m.r ^ 3) ∧
      Real.log m.saturationRatio = logSupersaturation A B m.r := by
  dsimp only
  have hk := youngLaplace_sphere m.r_pos m.stationary
  have hK : m.kelvinFactor = _ := calc
    _ = Real.exp ((2 * m.γ / m.r) * m.M / (m.ρ * m.R * m.T)) := by rw [m.kelvin_law, hk]
    _ = Real.exp (kelvinCoefficient m.γ m.M m.ρ m.R m.T / m.r) := by
      congr 1
      unfold kelvinCoefficient
      ring
  have hw : m.waterActivity = _ := calc
    _ = Real.exp (-(m.i * m.n / ((4 * Real.pi * m.r ^ 3 / 3) * m.ρ / m.M))) := by
      rw [m.dilute_raoult, m.water_content]
    _ = Real.exp (-(soluteCoefficient m.i m.n m.M m.ρ / m.r ^ 3)) := by
      unfold soluteCoefficient
      congr 2
      field_simp [m.M_pos.ne', m.r_pos.ne', m.ρ_pos.ne', Real.pi_ne_zero]
  have hs := m.equilibrium.trans (congrArg₂ (· * ·) hK hw)
  rw [← Real.exp_add, ← sub_eq_add_neg] at hs
  refine ⟨?_, ?_, hK, hw, hs, ?_⟩
  · exact div_pos (mul_pos (mul_pos (by norm_num) m.γ_pos) m.M_pos)
      (mul_pos (mul_pos m.ρ_pos m.R_pos) m.T_pos)
  · exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) m.i_pos) m.n_pos) m.M_pos)
      (mul_pos (mul_pos (by norm_num) Real.pi_pos) m.ρ_pos)
  · rw [hs, Real.log_exp, logSupersaturation]

/-- The ordinary supersaturation exp(s) - 1 has linear term s at s = 0. -/
theorem excessSaturation_firstOrder :
    HasDerivAt (fun s : ℝ => Real.exp s - 1) 1 0 := by
  simpa using (Real.hasDerivAt_exp (0 : ℝ)).sub_const 1

def criticalRadius (A B : ℝ) : ℝ := Real.sqrt (3 * B / A)

def criticalSupersaturation (A B : ℝ) : ℝ := Real.sqrt (4 * A ^ 3 / (27 * B))

theorem logSupersaturation_hasDerivAt (A B : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (logSupersaturation A B) (-A / r ^ 2 + 3 * B / r ^ 4) r := by
  have hd := ((hasDerivAt_const r A).div (hasDerivAt_id r) hr.ne').sub
    ((hasDerivAt_const r B).div (hasDerivAt_pow 3 r) (pow_ne_zero 3 hr.ne'))
  apply hd.congr_deriv
  simp only [id_eq, Nat.cast_ofNat]
  field_simp [hr.ne']
  ring

theorem logSupersaturation_deriv (A B : ℝ) {r : ℝ} (hr : 0 < r) :
    deriv (logSupersaturation A B) r = (3 * B - A * r ^ 2) / r ^ 4 := by
  rw [(logSupersaturation_hasDerivAt A B hr).deriv]
  field_simp [hr.ne']
  ring

variable {A B : ℝ}

private theorem radius_pos (hA : 0 < A) (hB : 0 < B) : 0 < criticalRadius A B := by
  unfold criticalRadius
  positivity

private theorem radius_sq (hA : 0 < A) (hB : 0 < B) :
    A * criticalRadius A B ^ 2 = 3 * B := by
  rw [criticalRadius, Real.sq_sqrt (by positivity)]
  field_simp

private theorem slope_sign (hA : 0 < A) (hB : 0 < B) {r : ℝ} (hr : 0 < r) :
    (0 < deriv (logSupersaturation A B) r ↔ r < criticalRadius A B) ∧
    (deriv (logSupersaturation A B) r < 0 ↔ criticalRadius A B < r) := by
  rw [logSupersaturation_deriv A B hr, ← radius_sq hA hB]
  have fac : A * criticalRadius A B ^ 2 - A * r ^ 2 =
      (criticalRadius A B - r) * (A * (criticalRadius A B + r)) := by ring
  have hp := mul_pos hA (add_pos (radius_pos hA hB) hr)
  simp [fac, div_pos_iff_of_pos_right (pow_pos hr 4), div_lt_iff₀ (pow_pos hr 4),
    mul_pos_iff_of_pos_right hp, mul_neg_iff, hp, hp.not_gt]

theorem stationary_iff (hA : 0 < A) (hB : 0 < B) {r : ℝ} (hr : 0 < r) :
    deriv (logSupersaturation A B) r = 0 ↔ r = criticalRadius A B := by
  obtain ⟨hp, hn⟩ := slope_sign hA hB hr
  grind

theorem strictBranches (hA : 0 < A) (hB : 0 < B) :
    StrictMonoOn (logSupersaturation A B) (Ioc 0 (criticalRadius A B)) ∧
    StrictAntiOn (logSupersaturation A B) (Ici (criticalRadius A B)) := by
  have hc (r : ℝ) (hr : 0 < r) := (logSupersaturation_hasDerivAt A B hr).continuousAt
  constructor
  · apply strictMonoOn_of_deriv_pos (convex_Ioc ..) (fun r hr => (hc r hr.1).continuousWithinAt)
    intro r hr
    rw [interior_Ioc] at hr
    exact (slope_sign hA hB hr.1).1.mpr hr.2
  · apply strictAntiOn_of_deriv_neg (convex_Ici _) (fun r hr =>
      (hc r ((radius_pos hA hB).trans_le hr)).continuousWithinAt)
    intro r hr
    rw [interior_Ici] at hr
    exact (slope_sign hA hB ((radius_pos hA hB).trans hr)).2.mpr hr

theorem criticalValue (hA : 0 < A) (hB : 0 < B) :
    logSupersaturation A B (criticalRadius A B) = criticalSupersaturation A B ∧
    criticalSupersaturation A B = 2 * A / (3 * criticalRadius A B) ∧
    0 < criticalSupersaturation A B ∧ 1 < Real.exp (criticalSupersaturation A B) := by
  have hc := radius_pos hA hB
  have hsq := radius_sq hA hB
  have h₁ : logSupersaturation A B (criticalRadius A B) = 2 * A / (3 * criticalRadius A B) := by
    unfold logSupersaturation
    field_simp [hc.ne']
    linear_combination hsq
  have h₂ : criticalSupersaturation A B = 2 * A / (3 * criticalRadius A B) := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    field_simp [hc.ne', hB.ne']
    linear_combination 36 * hsq
  have hp : 0 < criticalSupersaturation A B := by rw [h₂]; positivity
  exact ⟨h₁.trans h₂.symm, h₂, hp, Real.one_lt_exp_iff.mpr hp⟩

theorem strictGlobalMaximum (hA : 0 < A) (hB : 0 < B) {r : ℝ} (hr : 0 < r)
    (hne : r ≠ criticalRadius A B) : logSupersaturation A B r < criticalSupersaturation A B := by
  rw [← (criticalValue hA hB).1]
  obtain ⟨hm, ha⟩ := strictBranches hA hB
  rcases lt_or_gt_of_ne hne with h | h
  · exact hm ⟨hr, h.le⟩ ⟨radius_pos hA hB, le_rfl⟩ h
  · exact ha (self_mem_Ici) h.le h

/-- At fixed composition the dry molar density converts dry volume to solute moles. -/
theorem soluteCoefficient_volume (i molarDensity V M ρ : ℝ) :
    soluteCoefficient i (molarDensity * V) M ρ = soluteCoefficient i molarDensity M ρ * V := by
  unfold soluteCoefficient
  ring

/-- A factor k in solute moles or dry volume, at fixed curvature coefficient. -/
theorem soluteScaling (A B : ℝ) {k : ℝ} (hk : 0 < k) :
    criticalRadius A (k * B) = Real.sqrt k * criticalRadius A B ∧
    criticalSupersaturation A (k * B) = criticalSupersaturation A B / Real.sqrt k := by
  constructor
  · unfold criticalRadius
    rw [← Real.sqrt_mul hk.le]
    congr 1
    ring
  · unfold criticalSupersaturation
    rw [← Real.sqrt_div' _ hk.le]
    congr 1
    ring

theorem curvatureScaling (A B : ℝ) {k : ℝ} (hk : 0 < k) :
    criticalRadius (k * A) B = criticalRadius A B / Real.sqrt k := by
  unfold criticalRadius
  rw [← Real.sqrt_div' _ hk.le]
  congr 1
  ring

/-- Scaling the dry spherical radius by k scales its volume by k³. -/
theorem dryRadiusScaling (A b d : ℝ) {k : ℝ} (hk : 0 < k) :
    criticalRadius A (b * (k * d) ^ 3) =
      k ^ (3 / 2 : ℝ) * criticalRadius A (b * d ^ 3) ∧
    criticalSupersaturation A (b * (k * d) ^ 3) =
      k ^ (-(3 / 2 : ℝ)) * criticalSupersaturation A (b * d ^ 3) := by
  have hs : Real.sqrt (k ^ 3) = k ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul hk.le]
    norm_num
  rw [show b * (k * d) ^ 3 = k ^ 3 * (b * d ^ 3) by ring]
  obtain ⟨hr, hc⟩ := soluteScaling A (b * d ^ 3) (pow_pos hk 3)
  rw [hs] at hr hc
  exact ⟨hr, by rw [hc, Real.rpow_neg hk.le, div_eq_inv_mul]⟩

theorem criticalSupersaturation_strictAnti (hA : 0 < A) :
    StrictAntiOn (criticalSupersaturation A) (Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  unfold criticalSupersaturation
  apply Real.sqrt_lt_sqrt (by positivity)
  exact div_lt_div_of_pos_left (by positivity) (by positivity)
    (mul_lt_mul_of_pos_left hxy (by norm_num))

def growthRate (A B G ambient r : ℝ) : ℝ := G * (ambient - logSupersaturation A B r)

private theorem branch_roots (hA : 0 < A) (hB : 0 < B) {ambient : ℝ}
    (h₀ : 0 < ambient) (hlt : ambient < criticalSupersaturation A B) :
    ∃ x ∈ Ioo 0 (criticalRadius A B), ∃ y ∈ Ioi (criticalRadius A B),
      logSupersaturation A B x = ambient ∧ logSupersaturation A B y = ambient := by
  let c := criticalRadius A B
  have hc : 0 < c := radius_pos hA hB
  have hsq : A * c ^ 2 = 3 * B := radius_sq hA hB
  have hpeak : ambient < logSupersaturation A B c := (criticalValue hA hB).1.symm ▸ hlt
  have hleft : logSupersaturation A B (c / 2) < 0 := by
    unfold logSupersaturation
    apply sub_neg.mpr
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hc hB, congrArg (· * c) hsq]
  let u := max c (A / ambient) + 1
  have hcu : c < u := lt_add_of_le_of_pos (le_max_left ..) one_pos
  have hu : 0 < u := hc.trans hcu
  have hur : A / ambient < u := lt_add_of_le_of_pos (le_max_right ..) one_pos
  have hright : logSupersaturation A B u < ambient := by
    have h : A / u < ambient := (div_lt_iff₀ hu).mpr (by
      simpa [mul_comm] using (div_lt_iff₀ h₀).mp hur)
    exact (sub_lt_self _ (div_pos hB (pow_pos hu 3))).trans h
  have cont {l v : ℝ} (hl : 0 < l) : ContinuousOn (logSupersaturation A B) (Icc l v) :=
    fun r hr => (logSupersaturation_hasDerivAt A B (hl.trans_le hr.1)).continuousAt.continuousWithinAt
  obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc (show c / 2 ≤ c by linarith)
    (cont (by positivity)) (show ambient ∈ Icc _ _ from ⟨(hleft.trans h₀).le, hpeak.le⟩)
  obtain ⟨y, hy, hye⟩ := intermediate_value_Icc' hcu.le (cont hc)
    (show ambient ∈ Icc _ _ from ⟨hright.le, hpeak.le⟩)
  exact ⟨x, ⟨lt_of_lt_of_le (by positivity : 0 < c / 2) hx.1,
    hx.2.lt_of_ne (fun e => hpeak.ne' (e ▸ hxe))⟩,
    y, hy.1.lt_of_ne (fun e => hpeak.ne' (e.symm ▸ hye)), hxe, hye⟩

/-- The two equilibria and the signs of the growth field on all three open intervals. -/
theorem subcriticalEquilibria (hA : 0 < A) (hB : 0 < B) {G ambient : ℝ} (hG : 0 < G)
    (h₀ : 0 < ambient) (hlt : ambient < criticalSupersaturation A B) :
    ∃ x ∈ Ioo 0 (criticalRadius A B), ∃ y ∈ Ioi (criticalRadius A B),
      (∀ r > 0, growthRate A B G ambient r = 0 ↔ r = x ∨ r = y) ∧
      0 < deriv (logSupersaturation A B) x ∧ deriv (logSupersaturation A B) y < 0 ∧
      (∀ r ∈ Ioo 0 x, 0 < growthRate A B G ambient r) ∧
      (∀ r ∈ Ioo x y, growthRate A B G ambient r < 0) ∧
      (∀ r > y, 0 < growthRate A B G ambient r) := by
  obtain ⟨x, hx, y, hy, hex, hey⟩ := branch_roots hA hB h₀ hlt
  obtain ⟨inc, dec⟩ := strictBranches hA hB
  have hx' : x ∈ Ioc 0 (criticalRadius A B) := ⟨hx.1, hx.2.le⟩
  change criticalRadius A B < y at hy
  have hy' := hy.le
  refine ⟨x, hx, y, hy, ?_, (slope_sign hA hB hx.1).1.mpr hx.2,
    (slope_sign hA hB ((radius_pos hA hB).trans hy)).2.mpr hy, ?_, ?_, ?_⟩
  · intro r hr
    simp only [growthRate, mul_eq_zero, hG.ne', false_or, sub_eq_zero]
    constructor
    · intro h
      by_cases hl : r ≤ criticalRadius A B
      · exact Or.inl (inc.injOn ⟨hr, hl⟩ hx' (h.symm.trans hex.symm))
      · exact Or.inr (dec.injOn (mem_Ici.mpr (le_of_not_ge hl)) hy' (h.symm.trans hey.symm))
    · rintro (rfl | rfl)
      · exact hex.symm
      · exact hey.symm
  · intro r hr
    exact mul_pos hG (sub_pos.mpr ((inc ⟨hr.1, hr.2.le.trans hx.2.le⟩ hx' hr.2).trans_eq hex))
  · intro r hr
    apply mul_neg_of_pos_of_neg hG (sub_neg.mpr ?_)
    by_cases hl : r ≤ criticalRadius A B
    · exact hex ▸ inc hx' ⟨hx.1.trans hr.1, hl⟩ hr.1
    · exact hey ▸ dec (mem_Ici.mpr (le_of_not_ge hl)) hy' hr.2
  · intro r hr
    exact mul_pos hG (sub_pos.mpr ((dec hy' (hy'.trans hr.le) hr).trans_eq hey))

theorem supercriticalGap (hA : 0 < A) (hB : 0 < B) {ambient r : ℝ}
    (hamb : criticalSupersaturation A B < ambient) (hr : 0 < r) :
    0 < ambient - criticalSupersaturation A B ∧
    ambient - criticalSupersaturation A B ≤ ambient - logSupersaturation A B r := by
  refine ⟨sub_pos.mpr hamb, sub_le_sub_left ?_ _⟩
  rcases eq_or_ne r (criticalRadius A B) with rfl | h
  · exact (criticalValue hA hB).1.le
  · exact (strictGlobalMaximum hA hB hr h).le

/-- Integration of the uniform growth bound along a positive forward solution. -/
theorem supercriticalGrowth (hA : 0 < A) (hB : 0 < B) {ambient G : ℝ} (hG : 0 < G)
    (hamb : criticalSupersaturation A B < ambient) {r : ℝ → ℝ}
    (hr : ∀ t ≥ 0, 0 < r t)
    (ode : ∀ t ∈ Ici 0, HasDerivWithinAt r (growthRate A B G ambient (r t)) (Ici 0) t) :
    (∀ t ≥ 0, r 0 + G * (ambient - criticalSupersaturation A B) * t ≤ r t) ∧
      Tendsto r atTop atTop := by
  let v := G * (ambient - criticalSupersaturation A B)
  have hv : 0 < v := mul_pos hG (sub_pos.mpr hamb)
  have hd (t : ℝ) (ht : t ∈ interior (Ici (0 : ℝ))) :
      HasDerivAt r (growthRate A B G ambient (r t)) t :=
    (ode t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)
  have bound (t : ℝ) (ht : 0 ≤ t) : r 0 + v * t ≤ r t := by
    have h := (convex_Ici (0 : ℝ)).mul_sub_le_image_sub_of_le_deriv
      (fun x hx => (ode x hx).continuousWithinAt)
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (C := v) (fun x hx => by
        rw [(hd x hx).deriv]
        exact mul_le_mul_of_nonneg_left (supercriticalGap hA hB hamb (hr x (interior_subset hx))).2 hG.le)
      0 self_mem_Ici t ht ht
    linarith
  refine ⟨bound, tendsto_atTop.2 fun b => ?_⟩
  filter_upwards [eventually_ge_atTop (max 0 ((b - r 0) / v))] with t ht
  have h := (div_le_iff₀ hv).mp ((le_max_right ..).trans ht)
  linarith [bound t ((le_max_left ..).trans ht)]

/-- For each initial radius, invert the travel time obtained by integrating
the reciprocal speed. Below the initial radius the auxiliary speed is held
constant, so the travel-time map has an inverse on the whole real line. -/
theorem exists_supercriticalTrajectory (hA : 0 < A) (hB : 0 < B) {ambient G initial : ℝ}
    (hG : 0 < G) (hamb : criticalSupersaturation A B < ambient) (hi : 0 < initial) :
    ∃ r : ℝ → ℝ, r 0 = initial ∧
      (∀ t ≥ 0, HasDerivAt r (growthRate A B G ambient (r t)) t) ∧
      (∀ t ≥ 0, initial + G * (ambient - criticalSupersaturation A B) * t ≤ r t) ∧
      Tendsto r atTop atTop := by
  let speed (x : ℝ) := growthRate A B G ambient (max initial x)
  have hx (x : ℝ) : 0 < max initial x := hi.trans_le (le_max_left ..)
  have hspeed (x : ℝ) : 0 < speed x := by
    obtain ⟨h, h'⟩ := supercriticalGap hA hB hamb (hx x)
    exact mul_pos hG (h.trans_le h')
  have hc : Continuous speed := by
    unfold speed growthRate logSupersaturation
    have hm : Continuous (fun x : ℝ => max initial x) := continuous_const.max continuous_id
    exact continuous_const.mul (continuous_const.sub ((continuous_const.div hm fun x => (hx x).ne').sub
      (continuous_const.div (hm.pow 3) fun x => pow_ne_zero 3 (hx x).ne')))
  let upper := G * (ambient + B / initial ^ 3)
  have hu (x : ℝ) : speed x ≤ upper := by
    apply mul_le_mul_of_nonneg_left _ hG.le
    have hs := div_le_div_of_nonneg_left hB.le (pow_pos hi 3)
      (pow_le_pow_left₀ hi.le (le_max_left initial x) 3)
    have hk := div_pos hA (hx x)
    unfold logSupersaturation
    linarith
  have hu₀ := (hspeed initial).trans_le (hu initial)
  let time (x : ℝ) := ∫ y in initial..x, (speed y)⁻¹
  have ht (x : ℝ) : HasDerivAt time (speed x)⁻¹ x :=
    ((hc.inv₀ fun y => (hspeed y).ne').integral_hasStrictDerivAt initial x).hasDerivAt
  have hi₀ : time initial = 0 := by simp [time]
  have hm : StrictMono time := strictMono_of_deriv_pos fun x => (ht x).deriv ▸ inv_pos.mpr (hspeed x)
  have hdiff : Differentiable ℝ time := fun x => (ht x).differentiableAt
  have span {x y : ℝ} (hxy : x ≤ y) : upper⁻¹ * (y - x) ≤ time y - time x :=
    mul_sub_le_image_sub_of_le_deriv hdiff (fun z => (ht z).deriv ▸
      inv_anti₀ (hspeed z) (hu z)) hxy
  have hs : Function.Surjective time := by
    intro t
    let w := |t| * upper
    have hw : 0 ≤ w := mul_nonneg (abs_nonneg _) hu₀.le
    have hlo := span (show initial - w ≤ initial by linarith)
    have hhi := span (show initial ≤ initial + w by linarith)
    rw [hi₀] at hlo hhi
    have hw' : upper⁻¹ * w = |t| := by dsimp [w]; field_simp
    obtain ⟨x, _, he⟩ := intermediate_value_Icc (show initial - w ≤ initial + w by linarith)
      hdiff.continuous.continuousOn (show t ∈ Icc _ _ from
        ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩)
    exact ⟨x, he⟩
  let e := hm.orderIsoOfSurjective time hs
  have he : e initial = 0 := hi₀
  have start : e.symm 0 = initial := by rw [← he, e.symm_apply_apply]
  have above {t : ℝ} (ht₀ : 0 ≤ t) : initial ≤ e.symm t := start ▸ e.symm.monotone ht₀
  have sol (t : ℝ) (ht₀ : 0 ≤ t) : HasDerivAt e.symm (growthRate A B G ambient (e.symm t)) t := by
    have hd := (ht (e.symm t)).of_local_left_inverse e.symm.continuous.continuousAt
      (inv_ne_zero (hspeed _).ne') (Eventually.of_forall e.apply_symm_apply)
    simpa only [inv_inv, speed, max_eq_right (above ht₀)] using hd
  obtain ⟨bound, limit⟩ := supercriticalGrowth hA hB hG hamb
    (fun t ht₀ => hi.trans_le (above ht₀ : initial ≤ e.symm t))
    (fun t ht₀ => (sol t ht₀).hasDerivWithinAt)
  exact ⟨e.symm, start, sol, start ▸ bound, limit⟩

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions := by
  let water := 4 * Real.pi / 3
  refine ⟨{
    γ := 1, M := 1, ρ := 1, R := 1, T := 1, i := 1, n := 1, r := 1
    dp := 2, waterMoles := water
    γ_pos := zero_lt_one, M_pos := zero_lt_one, ρ_pos := zero_lt_one
    R_pos := zero_lt_one, T_pos := zero_lt_one, i_pos := zero_lt_one
    n_pos := zero_lt_one, r_pos := zero_lt_one
    stationary := (youngLaplace_iff_stationary ..).2 (by norm_num)
    water_content := by simp [water]
    kelvinFactor := Real.exp 2
    waterActivity := Real.exp (-(1 / water))
    saturationRatio := Real.exp 2 * Real.exp (-(1 / water))
    kelvin_law := by norm_num
    dilute_raoult := by simp
    equilibrium := rfl
  }⟩

end ChemPaperLib.EnvironmentalAndGeochemistry.KohlerActivation
