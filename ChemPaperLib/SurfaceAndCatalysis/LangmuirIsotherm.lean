import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import ChemPaperLib.Dynamics.ScalarFlows
import ChemPaperLib.StatisticalMechanics.BoltzmannGibbs

/-!
# Langmuir adsorption at isothermal equilibrium

A balance of adsorption and desorption rates on homogeneous sites determines the coverage when
each site holds at most one molecule. The model gives a strictly increasing, strictly concave
isotherm and identifies the monolayer capacity from the reciprocal amount. The conserved quantity
here is the number of surface sites. The steady-state enzyme model conserves total enzyme.
Lateral interactions, multilayer adsorption and surface restructuring are outside the model.
-/

namespace ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm

noncomputable section
open Filter Topology

structure ModelAssumptions where
  ka : ℝ
  ka_pos : 0 < ka
  kd : ℝ
  kd_pos : 0 < kd
  nMax : ℝ
  nMax_pos : 0 < nMax
  p : ℝ
  p_pos : 0 < p

noncomputable def langmuirK (ka kd : ℝ) : ℝ := ka / kd

noncomputable def coverage (K p : ℝ) : ℝ := K * p / (1 + K * p)

noncomputable def adsorbedAmount (nMax K p : ℝ) : ℝ := nMax * coverage K p

noncomputable def competitiveCoverage {n : ℕ} (K p : Fin n → ℝ) (i : Fin n) : ℝ :=
  K i * p i / (1 + ∑ j, K j * p j)

theorem coverage_eq_of_site_balance {ka kd theta thetaV p : ℝ} (hkd : kd ≠ 0)
    (hsite : theta + thetaV = 1) (hbal : ka * p * thetaV = kd * theta) :
    theta = coverage (langmuirK ka kd) p := by
  have hr : (ka / kd * p) * thetaV = theta := by
    field_simp
    linear_combination hbal
  have hv : (1 + ka / kd * p) * thetaV = 1 := by
    rw [add_mul, one_mul, hr, add_comm, hsite]
  unfold coverage langmuirK
  apply (eq_div_iff (left_ne_zero_of_mul_eq_one hv)).2
  rw [← hr]
  linear_combination (ka / kd * p) * hv

theorem coverage_pos {K p : ℝ} (hK : 0 < K) (hp : 0 < p) : 0 < coverage K p := by
  unfold coverage
  positivity

theorem coverage_lt_one {K p : ℝ} (hK : 0 < K) (hp : 0 < p) : coverage K p < 1 := by
  unfold coverage
  exact (div_lt_one (by positivity)).2 (by linarith)

theorem coverage_half_saturation_unique {K p : ℝ} (hK : 0 < K) :
    coverage K p = 1 / 2 ↔ p = 1 / K := by
  unfold coverage
  constructor
  · intro h
    by_cases hd : 1 + K * p = 0
    · simp [hd] at h
    · apply (eq_div_iff hK.ne').2
      linarith [((div_eq_div_iff hd (by norm_num)).1 h)]
  · rintro rfl
    simp [div_eq_mul_inv, hK.ne', one_add_one_eq_two]

theorem coverage_strictMonoOn {K : ℝ} (hK : 0 < K) : StrictMonoOn (coverage K) (Set.Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  unfold coverage
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [mul_lt_mul_of_pos_left hxy hK]

theorem coverage_tendsto_zero {K : ℝ} (hK : 0 < K) :
    Tendsto (coverage K) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hlin : Tendsto (fun p : ℝ => K * p) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero] using hid.const_mul K
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlin
  · filter_upwards [self_mem_nhdsWithin] with p hp using (coverage_pos hK hp).le
  · filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
    exact div_le_self (mul_nonneg hK.le hp.le) (by nlinarith [mul_pos hK hp])

theorem coverage_tendsto_one {K : ℝ} (hK : 0 < K) : Tendsto (coverage K) atTop (nhds 1) := by
  have hd : Tendsto (fun p : ℝ => 1 + K * p) atTop atTop :=
    tendsto_atTop_add_const_left _ _ ((tendsto_const_mul_atTop_of_pos hK).2 tendsto_id)
  have h := (tendsto_inv_atTop_zero.comp hd).const_sub 1
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
  change 1 - (1 + K * p)⁻¹ = K * p / (1 + K * p)
  field_simp [show 1 + K * p ≠ 0 by positivity]
  ring

theorem coverage_strictConcaveOn {K : ℝ} (hK : 0 < K) :
    StrictConcaveOn ℝ (Set.Ioi 0) (coverage K) := by
  have slope {a b : ℝ} (ha : 0 < a) (hab : a < b) :
      (coverage K b - coverage K a) / (b - a) = K / ((1 + K * b) * (1 + K * a)) := by
    have hb := ha.trans hab
    unfold coverage
    field_simp [show 1 + K * a ≠ 0 by positivity, show 1 + K * b ≠ 0 by positivity,
      (sub_pos.mpr hab).ne']
    ring
  apply strictConcaveOn_of_slope_strict_anti_adjacent (convex_Ioi 0)
  intro x y z (hx : 0 < x) _ hxy hyz
  have hy := hx.trans hxy
  rw [slope hy hyz, slope hx hxy, mul_comm (1 + K * z)]
  apply div_lt_div_of_pos_left hK (by positivity)
  exact mul_lt_mul_of_pos_left (by nlinarith [mul_lt_mul_of_pos_left (hxy.trans hyz) hK])
    (by positivity)

theorem inv_coverage_eq {K p : ℝ} (hK : 0 < K) (hp : 0 < p) :
    1 / coverage K p = 1 + 1 / (K * p) := by
  unfold coverage
  field_simp
  ring

theorem coverage_over_vacancy {K p : ℝ} (hK : 0 < K) (hp : 0 < p) :
    coverage K p / (1 - coverage K p) = K * p := by
  apply (div_eq_iff (sub_pos.mpr (coverage_lt_one hK hp)).ne').2
  unfold coverage
  field_simp
  ring

theorem adsorbedAmount_lineweaverBurk {nMax K p : ℝ} (hn : 0 < nMax) (hK : 0 < K) (hp : 0 < p) :
    1 / adsorbedAmount nMax K p = 1 / nMax + (1 / (nMax * K)) * (1 / p) := by
  unfold adsorbedAmount coverage
  field_simp
  ring

theorem lineweaverBurk_identifies_capacity {nMax₁ K₁ nMax₂ K₂ : ℝ} (h₁ : 0 < nMax₁) (hK₁ : 0 < K₁)
    (h₂ : 0 < nMax₂) (hK₂ : 0 < K₂)
    (h : ∀ p : ℝ, 0 < p → adsorbedAmount nMax₁ K₁ p = adsorbedAmount nMax₂ K₂ p) :
    nMax₁ = nMax₂ := by
  have affine (p : ℝ) (hp : 0 < p) :
      1 / nMax₁ + (1 / (nMax₁ * K₁)) * (1 / p) =
      1 / nMax₂ + (1 / (nMax₂ * K₂)) * (1 / p) := by
    rw [← adsorbedAmount_lineweaverBurk h₁ hK₁ hp, h p hp, adsorbedAmount_lineweaverBurk h₂ hK₂ hp]
  have intercept : 1 / nMax₁ = 1 / nMax₂ := by
    linarith [affine 1 (by norm_num), affine 2 (by norm_num)]
  simpa using intercept

theorem competitive_coverage_eq_of_site_balance {n : ℕ} (ka kd p : Fin n → ℝ) (theta : Fin n → ℝ)
    (thetaV : ℝ) (hkd : ∀ i, kd i ≠ 0) (hsite : (∑ i, theta i) + thetaV = 1)
    (hbal : ∀ i, ka i * p i * thetaV = kd i * theta i) :
    ∀ i, theta i = competitiveCoverage (fun i => ka i / kd i) p i := by
  have hr (i : Fin n) : ka i / kd i * p i * thetaV = theta i := by
    field_simp [hkd i]
    linear_combination hbal i
  have hv : (1 + ∑ i, ka i / kd i * p i) * thetaV = 1 := by
    rw [add_mul, one_mul, Finset.sum_mul]
    simpa only [hr, add_comm thetaV] using hsite
  intro i
  apply (eq_div_iff (left_ne_zero_of_mul_eq_one hv)).2
  rw [← hr i]
  linear_combination (ka i / kd i * p i) * hv

theorem competitiveCoverage_sum_lt_one {n : ℕ} {K p : Fin n → ℝ} (hK : ∀ i, 0 < K i)
    (hp : ∀ i, 0 < p i) : ∑ i, competitiveCoverage K p i < 1 := by
  unfold competitiveCoverage
  rw [← Finset.sum_div]
  have hs : 0 ≤ ∑ i, K i * p i := Finset.sum_nonneg fun i _ => (mul_pos (hK i) (hp i)).le
  exact (div_lt_one (by positivity)).2 (by linarith)

theorem tendsto_inv_adsorbedAmount_eq_intercept {nMax K : ℝ} (hn : 0 < nMax) (hK : 0 < K) :
    Tendsto (fun p : ℝ => 1 / adsorbedAmount nMax K p) atTop (nhds (1 / nMax)) := by
  have hq : Tendsto (adsorbedAmount nMax K) atTop (𝓝 nMax) := by
    change Tendsto (fun p => nMax * coverage K p) atTop (𝓝 nMax)
    simpa only [mul_one] using (coverage_tendsto_one hK).const_mul nMax
  exact tendsto_const_nhds.div hq hn.ne'

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    0 < coverage (langmuirK M.ka M.kd) M.p ∧
      coverage (langmuirK M.ka M.kd) M.p < 1 ∧
      1 / adsorbedAmount M.nMax (langmuirK M.ka M.kd) M.p =
        1 / M.nMax + (1 / (M.nMax * langmuirK M.ka M.kd)) * (1 / M.p) := by
  have hK : 0 < langmuirK M.ka M.kd := div_pos M.ka_pos M.kd_pos
  exact ⟨coverage_pos hK M.p_pos, coverage_lt_one hK M.p_pos,
    adsorbedAmount_lineweaverBurk M.nMax_pos hK M.p_pos⟩

/-! ### Relaxation at fixed gas pressure -/

/-- Net rate of adsorption onto vacant sites minus desorption from occupied sites. -/
def adsorptionField (ka kd p theta : ℝ) : ℝ :=
  ka * p * (1 - theta) - kd * theta

theorem adsorptionField_eq_zero_iff {ka kd p theta : ℝ}
    (hka : 0 < ka) (hkd : 0 < kd) (hp : 0 < p) :
    adsorptionField ka kd p theta = 0 ↔ theta = coverage (langmuirK ka kd) p := by
  constructor
  · intro h
    exact coverage_eq_of_site_balance hkd.ne' (thetaV := 1 - theta) (by ring) (sub_eq_zero.mp h)
  · rintro rfl
    unfold adsorptionField coverage langmuirK
    field_simp
    ring

private theorem adsorptionField_centered {ka kd p : ℝ}
    (hka : 0 < ka) (hkd : 0 < kd) (hp : 0 < p) (x : ℝ) :
    adsorptionField ka kd p x = -(ka * p + kd) * (x - coverage (langmuirK ka kd) p) := by
  have he := (adsorptionField_eq_zero_iff hka hkd hp).2 rfl
  unfold adsorptionField at he ⊢
  linarith only [he]

private theorem exp_mul_hasDerivAt (r t : ℝ) :
    HasDerivAt (fun s => Real.exp (r * s)) (Real.exp (r * t) * r) t := by
  simpa using ((hasDerivAt_id t).const_mul r).exp

/-- The integrating factor makes the displacement from equilibrium constant in time. -/
theorem adsorptionODE_solution_formula {ka kd p : ℝ} {theta : ℝ → ℝ}
    (hka : 0 < ka) (hkd : 0 < kd) (hp : 0 < p)
    (hode : ∀ t, HasDerivAt theta (adsorptionField ka kd p (theta t)) t) (t : ℝ) :
    theta t = coverage (langmuirK ka kd) p +
      (theta 0 - coverage (langmuirK ka kd) p) * Real.exp (-(ka * p + kd) * t) := by
  let r := ka * p + kd
  let e := coverage (langmuirK ka kd) p
  let f := fun s => (theta s - e) * Real.exp (r * s)
  have hf (s : ℝ) : HasDerivAt f 0 s := by
    apply (((hode s).sub_const e).mul (exp_mul_hasDerivAt r s)).congr_deriv
    rw [adsorptionField_centered hka hkd hp]
    change -r * (theta s - e) * Real.exp (r * s) + (theta s - e) * (Real.exp (r * s) * r) = 0
    ring
  have hc := is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt)
    (fun s => (hf s).deriv) t 0
  change (theta t - e) * Real.exp (r * t) = (theta 0 - e) * Real.exp (r * 0) at hc
  simp only [mul_zero, Real.exp_zero, mul_one] at hc
  change theta t = e + (theta 0 - e) * Real.exp (-r * t)
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, ← (eq_div_iff (Real.exp_pos _).ne').2 hc]
  ring

theorem adsorptionODE_existsUnique {ka kd p theta0 : ℝ}
    (hka : 0 < ka) (hkd : 0 < kd) (hp : 0 < p) :
    ∃! theta : ℝ → ℝ, theta 0 = theta0 ∧
      ∀ t, HasDerivAt theta (adsorptionField ka kd p (theta t)) t := by
  let r := ka * p + kd
  let e := coverage (langmuirK ka kd) p
  let f := fun t => e + (theta0 - e) * Real.exp (-r * t)
  refine ⟨f, ⟨by simp [f], ?_⟩, ?_⟩
  · intro t
    apply (((exp_mul_hasDerivAt (-r) t).const_mul (theta0 - e)).const_add e).congr_deriv
    rw [adsorptionField_centered hka hkd hp]
    change (theta0 - e) * (Real.exp (-r * t) * -r) = -r * (f t - e)
    dsimp [f]
    ring
  · rintro y ⟨hy, hode⟩
    funext t
    simpa only [hy] using adsorptionODE_solution_formula hka hkd hp hode t

theorem adsorptionODE_tendsto_coverage {ka kd p : ℝ} {theta : ℝ → ℝ}
    (hka : 0 < ka) (hkd : 0 < kd) (hp : 0 < p)
    (hode : ∀ t, HasDerivAt theta (adsorptionField ka kd p (theta t)) t) :
    Tendsto theta atTop (𝓝 (coverage (langmuirK ka kd) p)) := by
  let e := coverage (langmuirK ka kd) p
  have hr : 0 < ka * p + kd := by positivity
  have he := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr))
  have hl := (he.const_mul (theta 0 - e)).const_add e
  simp only [mul_zero, add_zero] at hl
  exact hl.congr fun t => (adsorptionODE_solution_formula hka hkd hp hode t).symm

theorem adsorptionODE_asymptoticallyStable {ka kd p : ℝ}
    (hka : 0 < ka) (hkd : 0 < kd) (hp : 0 < p) :
    Dynamics.LocallyAsymptoticallyStableWithin Set.univ
      (Dynamics.ScalarFlows.scalarField (adsorptionField ka kd p))
      (fun _ => coverage (langmuirK ka kd) p) := by
  let e := coverage (langmuirK ka kd) p
  have hd : HasDerivAt (adsorptionField ka kd p) (-(ka * p + kd)) e := by
    rw [funext (adsorptionField_centered hka hkd hp)]
    simpa using (((hasDerivAt_id e).sub_const e).const_mul (-(ka * p + kd)))
  have hc : Continuous (adsorptionField ka kd p) := by
    unfold adsorptionField
    fun_prop
  simpa using Dynamics.ScalarFlows.asymptoticallyStable_of_deriv_neg
    (D := Set.univ) Filter.univ_mem hc.continuousOn ((adsorptionField_eq_zero_iff hka hkd hp).2 rfl)
    hd (by linarith [mul_pos hka hp])

/-! ### Single-site grand partition function -/

open StatisticalMechanics.BoltzmannGibbs

/-- The empty site has zero grand energy. An occupied site exchanges one molecule with the gas. -/
def singleSiteGrandEnergy (eps μ : ℝ) (occupied : Bool) : ℝ :=
  if occupied then eps - μ else 0

/-- The site can be vacant or occupied by one molecule of a single species. -/
def competitiveSiteGrandEnergy {n : ℕ} (eps μ : Fin n → ℝ) : Option (Fin n) → ℝ
  | none => 0
  | some i => eps i - μ i

private theorem idealGas_site_weight {β μ μ0 eps p0 p : ℝ}
    (hβ : 0 < β) (hp0 : 0 < p0) (hp : 0 < p)
    (hμ : μ = μ0 + (1 / β) * Real.log (p / p0)) :
    Real.exp (-(β * (eps - μ))) = (Real.exp (-(β * (eps - μ0))) / p0) * p := by
  have h : -(β * (eps - μ)) = -(β * (eps - μ0)) + Real.log (p / p0) := by
    rw [hμ]
    field_simp
    ring
  rw [h, Real.exp_add, Real.exp_log (div_pos hp hp0)]
  ring

private theorem singleSite_Z (β eps μ : ℝ) :
    Z β (singleSiteGrandEnergy eps μ) = Real.exp (-(β * (eps - μ))) + 1 := by
  unfold Z
  rw [Fintype.sum_bool]
  change Real.exp (-(β * (eps - μ))) + Real.exp (-(β * 0)) = _
  simp

theorem singleSite_boltzmann_eq_coverage {β μ μ0 eps p0 p : ℝ}
    (hβ : 0 < β) (hp0 : 0 < p0) (hp : 0 < p)
    (hμ : μ = μ0 + (1 / β) * Real.log (p / p0)) :
    boltz β (singleSiteGrandEnergy eps μ) true =
      coverage ((1 / p0) * Real.exp (β * (μ0 - eps))) p := by
  unfold boltz coverage
  rw [singleSite_Z]
  change Real.exp (-(β * (eps - μ))) / _ = _
  rw [idealGas_site_weight hβ hp0 hp hμ, show -(β * (eps - μ0)) = β * (μ0 - eps) by ring]
  ring

/-- Differentiating the scaled log partition function with respect to chemical potential
recovers the occupied fraction. -/
theorem grandPotential_hasDerivAt_coverage {β μ μ0 eps p0 p : ℝ}
    (hβ : 0 < β) (hp0 : 0 < p0) (hp : 0 < p)
    (hμ : μ = μ0 + (1 / β) * Real.log (p / p0)) :
    HasDerivAt (fun u => (1 / β) * Real.log (Z β (singleSiteGrandEnergy eps u)))
      (coverage ((1 / p0) * Real.exp (β * (μ0 - eps))) p) μ := by
  rw [← singleSite_boltzmann_eq_coverage hβ hp0 hp hμ, boltz]
  simp_rw [singleSite_Z]
  have hd : HasDerivAt (fun u => -(β * (eps - u))) β μ := by
    simpa using (((hasDerivAt_id μ).const_sub eps).const_mul β).fun_neg
  apply (((hd.exp.add_const 1).log (by positivity)).const_mul (1 / β)).congr_deriv
  change 1 / β * (Real.exp _ * β / _) = Real.exp (-(β * (eps - μ))) / _
  field_simp

theorem competitiveCoverage_eq_boltzmann_site {n : ℕ} {β p0 : ℝ} {eps μ μ0 p : Fin n → ℝ}
    (hβ : 0 < β) (hp0 : 0 < p0) (hp : ∀ i, 0 < p i)
    (hμ : ∀ i, μ i = μ0 i + (1 / β) * Real.log (p i / p0)) (i : Fin n) :
    let K := fun j => Real.exp (-(β * (eps j - μ0 j))) / p0
    boltz β (competitiveSiteGrandEnergy eps μ) (some i) = competitiveCoverage K p i := by
  dsimp only
  unfold boltz Z competitiveCoverage
  rw [Fintype.sum_option]
  change Real.exp (-(β * (eps i - μ i))) /
    (Real.exp (-(β * 0)) + ∑ j, Real.exp (-(β * (eps j - μ j)))) = _
  simp only [mul_zero, neg_zero, Real.exp_zero,
    fun j => idealGas_site_weight (eps := eps j) hβ hp0 (hp j) (hμ j)]

/-- A site with rate ratio two at unit pressure has coverage two thirds by both derivations. -/
theorem firstPrinciples_langmuir_witness :
    adsorptionField 2 1 1 (2 / 3) = 0 ∧
    boltz 1 (singleSiteGrandEnergy 0 (Real.log 2)) true = 2 / 3 ∧
    coverage (langmuirK 2 1) 1 = 2 / 3 := by
  have hμ : Real.log 2 = Real.log 2 + (1 / 1 : ℝ) * Real.log (1 / 1) := by simp
  rw [singleSite_boltzmann_eq_coverage (by norm_num) (by norm_num) (by norm_num) hμ]
  unfold adsorptionField coverage langmuirK
  norm_num [Real.exp_log]

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨1, one_pos, 1, one_pos, 1, one_pos, 1, one_pos⟩⟩

end
end ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm
