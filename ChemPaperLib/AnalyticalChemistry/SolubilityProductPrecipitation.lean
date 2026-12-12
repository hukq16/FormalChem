import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic
import ChemPaperLib.Kinetics.MassAction
import Mathlib.Topology.Order.IntermediateValue

/-!
# Solubility products and selective precipitation

In the ideal dilute model, concentrations represent activities and the dissolved ions
form no complexes. At saturation the ion product equals the solubility product.
For two 1:1 salts sharing a precipitant, the separation criterion characterizes the
existence of a precipitant concentration between their respective thresholds.
-/

namespace ChemPaperLib.AnalyticalChemistry.SolubilityProductPrecipitation

noncomputable section
open Filter Topology

structure ModelAssumptions where
  Ksp : ℝ
  Ksp_pos : 0 < Ksp
  a : ℕ
  b : ℕ
  a_pos : 0 < a
  b_pos : 0 < b

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨1, zero_lt_one, 1, 2, by decide, by decide⟩⟩

/-- Molar solubility of an `a:b` salt in pure water by the solubility product alone. -/
noncomputable def molarSolubility (Ksp : ℝ) (a b : ℕ) : ℝ :=
  (Ksp / ((a : ℝ) ^ a * (b : ℝ) ^ b)) ^ (1 / ((a : ℝ) + (b : ℝ)))

/-- Molar solubility of a 1:1 salt with added common-ion concentration `c`. -/
noncomputable def solubilityOneOne (Ksp c : ℝ) : ℝ :=
  (-c + Real.sqrt (c ^ 2 + 4 * Ksp)) / 2

/-- Residual fraction of the limiting ion left in solution at common-ion concentration `c`. -/
noncomputable def residualFraction (Ksp c : ℝ) : ℝ :=
  solubilityOneOne Ksp c / solubilityOneOne Ksp 0

theorem molarSolubility_rpow {Ksp : ℝ} {a b : ℕ} (hK : 0 < Ksp) (ha : 0 < a) (hb : 0 < b) :
    molarSolubility Ksp a b ^ (a + b) = Ksp / ((a : ℝ) ^ a * (b : ℝ) ^ b) := by
  unfold molarSolubility
  rw [one_div, ← Nat.cast_add]
  exact Real.rpow_inv_natCast_pow (by positivity) (by omega)

theorem molarSolubility_pos {Ksp : ℝ} {a b : ℕ} (hK : 0 < Ksp) (ha : 0 < a) (hb : 0 < b) :
    0 < molarSolubility Ksp a b := by
  exact Real.rpow_pos_of_pos (by positivity) _

theorem molarSolubility_unique {Ksp : ℝ} {a b : ℕ} (hK : 0 < Ksp) (ha : 0 < a) (hb : 0 < b)
    {s : ℝ} (hs : 0 < s) (h : s ^ (a + b) = Ksp / ((a : ℝ) ^ a * (b : ℝ) ^ b)) :
    s = molarSolubility Ksp a b :=
  (pow_left_inj₀ hs.le (molarSolubility_pos hK ha hb).le (by omega : a + b ≠ 0)).mp
    (h.trans (molarSolubility_rpow hK ha hb).symm)

theorem ionProduct_eq {Ksp s : ℝ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : s ^ (a + b) = Ksp / ((a : ℝ) ^ a * (b : ℝ) ^ b)) :
    ((a : ℝ) * s) ^ a * ((b : ℝ) * s) ^ b = Ksp := by
  have hprod := (eq_div_iff (by positivity)).mp h
  rw [pow_add] at hprod
  simpa only [mul_pow, mul_comm, mul_left_comm, mul_assoc] using hprod

theorem commonIon_strictAnti_general {Ksp c₀₁ c₀₂ s₁ s₂ : ℝ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h₁ : 0 ≤ c₀₁) (h₁₂ : c₀₁ < c₀₂) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (heq₁ : ((a : ℝ) * s₁) ^ a * ((b : ℝ) * s₁ + c₀₁) ^ b = Ksp)
    (heq₂ : ((a : ℝ) * s₂) ^ a * ((b : ℝ) * s₂ + c₀₂) ^ b = Ksp) : s₂ < s₁ := by
  by_contra! hle
  have hcat : ((a : ℝ) * s₁) ^ a ≤ ((a : ℝ) * s₂) ^ a := by gcongr
  have han : ((b : ℝ) * s₁ + c₀₁) ^ b < ((b : ℝ) * s₂ + c₀₂) ^ b := by
    apply pow_lt_pow_left₀ _ (by positivity) hb.ne'
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg b)) h₁₂
  have hprod := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hcat han (by positivity) (by positivity)
  exact (heq₁.trans heq₂.symm).not_lt hprod

private theorem log_ionProduct {x y Ksp : ℝ} {a b : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : x ^ a * y ^ b = Ksp) :
    (a : ℝ) * Real.log x + (b : ℝ) * Real.log y = Real.log Ksp := by
  rw [← h, Real.log_mul (pow_pos hx a).ne' (pow_pos hy b).ne', Real.log_pow, Real.log_pow]

/-- Strict convexity of the general `a:b` solubility curve in the added common-ion
concentration: a saturation state at the interpolated concentration lies strictly below the
chord between two saturation states. -/
theorem commonIon_strictConvex_general {Ksp c₀₁ c₀₂ s₁ s₂ : ℝ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h₁ : 0 ≤ c₀₁) (h₁₂ : c₀₁ < c₀₂) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (heq₁ : ((a : ℝ) * s₁) ^ a * ((b : ℝ) * s₁ + c₀₁) ^ b = Ksp)
    (heq₂ : ((a : ℝ) * s₂) ^ a * ((b : ℝ) * s₂ + c₀₂) ^ b = Ksp)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) {s : ℝ} (hs : 0 < s)
    (heq : ((a : ℝ) * s) ^ a * ((b : ℝ) * s + ((1 - t) * c₀₁ + t * c₀₂)) ^ b = Ksp) :
    s < (1 - t) * s₁ + t * s₂ := by
  have hu := sub_pos.mpr ht1
  have hw : (1 - t) + t = 1 := sub_add_cancel _ _
  have h₂ := h₁.trans h₁₂.le
  have hcat₁ : 0 < (a : ℝ) * s₁ := by positivity
  have hcat₂ : 0 < (a : ℝ) * s₂ := by positivity
  have han₁ : 0 < (b : ℝ) * s₁ + c₀₁ := by positivity
  have han₂ : 0 < (b : ℝ) * s₂ + c₀₂ := by positivity
  have hlt := commonIon_strictAnti_general ha hb h₁ h₁₂ hs₁ hs₂ heq₁ heq₂
  have hne := (mul_lt_mul_of_pos_left hlt (Nat.cast_pos.mpr ha : (0 : ℝ) < a)).ne'
  have hcat := strictConcaveOn_log_Ioi.2 (x := (a : ℝ) * s₁) (y := (a : ℝ) * s₂)
    hcat₁ hcat₂ hne hu ht hw
  have han := strictConcaveOn_log_Ioi.concaveOn.2
    (x := (b : ℝ) * s₁ + c₀₁) (y := (b : ℝ) * s₂ + c₀₂) han₁ han₂ hu.le ht.le hw
  simp only [smul_eq_mul] at hcat han
  -- Above the chord, both concentrations would dominate their weighted endpoint means.
  by_contra! hle
  have cat_le : (1 - t) * ((a : ℝ) * s₁) + t * (a * s₂) ≤ a * s := by
    convert mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg a) using 1
    ring
  have an_le : (1 - t) * ((b : ℝ) * s₁ + c₀₁) + t * (b * s₂ + c₀₂) ≤
      b * s + ((1 - t) * c₀₁ + t * c₀₂) := by
    convert add_le_add_right (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg b))
      ((1 - t) * c₀₁ + t * c₀₂) using 1 <;> ring
  have strict := mul_lt_mul_of_pos_left
    (hcat.trans_le (Real.log_le_log (by positivity) cat_le)) (Nat.cast_pos.mpr ha)
  have weak := mul_le_mul_of_nonneg_left
    (han.trans (Real.log_le_log (by positivity) an_le)) (Nat.cast_nonneg b)
  have log₁ := log_ionProduct hcat₁ han₁ heq₁
  have log₂ := log_ionProduct hcat₂ han₂ heq₂
  have log_t := log_ionProduct (by positivity) (by positivity) heq
  have hlog := add_lt_add_of_lt_of_le strict weak
  rw [log_t] at hlog
  apply hlog.not_ge
  apply le_of_eq
  linear_combination -(1 - t) * log₁ - t * log₂

theorem solubilityOneOne_pos {Ksp c : ℝ} (hK : 0 < Ksp) (hc : 0 ≤ c) :
    0 < solubilityOneOne Ksp c := by
  have hroot : c < Real.sqrt (c ^ 2 + 4 * Ksp) := by
    rw [Real.lt_sqrt hc]
    linarith
  unfold solubilityOneOne
  linarith

private theorem solubilityOneOne_product {Ksp c : ℝ} (hK : 0 < Ksp) :
    solubilityOneOne Ksp c * (solubilityOneOne Ksp c + c) = Ksp := by
  unfold solubilityOneOne
  nlinarith only [Real.sq_sqrt (show 0 ≤ c ^ 2 + 4 * Ksp by positivity)]

theorem solubilityOneOne_eq_iff {Ksp c s : ℝ} (hK : 0 < Ksp) (hc : 0 ≤ c) (hs : 0 < s) :
    solubilityOneOne Ksp c = s ↔ s * (s + c) = Ksp := by
  have hprod := solubilityOneOne_product (c := c) hK
  constructor
  · rintro rfl
    exact hprod
  · intro h
    have hfactor : (solubilityOneOne Ksp c - s) * (solubilityOneOne Ksp c + s + c) = 0 := by
      nlinarith only [hprod, h]
    have hpos := solubilityOneOne_pos hK hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right (by positivity))

theorem solubilityOneOne_strictAntiOn {Ksp : ℝ} (hK : 0 < Ksp) :
    StrictAntiOn (solubilityOneOne Ksp) (Set.Ici 0) := by
  intro x hx y hy hxy
  apply commonIon_strictAnti_general (a := 1) (b := 1) (Ksp := Ksp) (by decide) (by decide)
    hx hxy (solubilityOneOne_pos hK hx) (solubilityOneOne_pos hK hy) <;>
    simpa using solubilityOneOne_product hK

theorem solubilityOneOne_strictConvexOn {Ksp : ℝ} (hK : 0 < Ksp) :
    StrictConvexOn ℝ (Set.Ici 0) (solubilityOneOne Ksp) := by
  apply LinearOrder.strictConvexOn_of_lt (convex_Ici _)
  intro x hx y hy hxy u t hu ht hw
  obtain rfl : u = 1 - t := by linarith
  have hmid : 0 ≤ (1 - t) * x + t * y :=
    add_nonneg (mul_nonneg hu.le hx) (mul_nonneg ht.le hy)
  apply commonIon_strictConvex_general (a := 1) (b := 1) (Ksp := Ksp) (by decide) (by decide)
    hx hxy (solubilityOneOne_pos hK hx) (solubilityOneOne_pos hK hy) _ _ ht
    (by linarith) (solubilityOneOne_pos hK hmid) <;> simpa using solubilityOneOne_product hK

theorem solubilityOneOne_tendsto_zero {Ksp : ℝ} (hK : 0 < Ksp) :
    Tendsto (solubilityOneOne Ksp) atTop (nhds 0) := by
  apply squeeze_zero' _ _ (tendsto_const_nhds.div_atTop tendsto_id :
    Tendsto (fun c : ℝ => Ksp / c) atTop (𝓝 0))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with c hc using (solubilityOneOne_pos hK hc).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    apply (le_div_iff₀ hc).mpr
    nlinarith only [solubilityOneOne_product (c := c) hK, sq_nonneg (solubilityOneOne Ksp c)]

theorem solubilityOneOne_at_zero {Ksp : ℝ} : solubilityOneOne Ksp 0 = Real.sqrt Ksp := by
  norm_num [solubilityOneOne, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]

theorem residualFraction_lt_one {Ksp c : ℝ} (hK : 0 < Ksp) (hc : 0 < c) :
    residualFraction Ksp c < 1 := by
  apply (div_lt_one (solubilityOneOne_pos hK le_rfl)).mpr
  exact solubilityOneOne_strictAntiOn hK (show (0 : ℝ) ≤ 0 from le_rfl) hc.le hc

private theorem separation_ratio_iff {Ksp₁ Ksp₂ cRes cB : ℝ} (h₁ : 0 < Ksp₁) (h₂ : 0 < Ksp₂)
    (hres : 0 < cRes) (hcB : 0 < cB) :
    Ksp₁ / cRes < Ksp₂ / cB ↔ cB / cRes < Ksp₂ / Ksp₁ := by
  -- Normalize each comparison by its positive upper bound.
  rw [← div_lt_one (div_pos h₂ hcB), ← div_lt_one (div_pos h₂ h₁)]
  field_simp

theorem separationCriterion_necessary {Ksp₁ Ksp₂ cRes cB aX : ℝ} (h₁ : 0 < Ksp₁)
    (h₂ : 0 < Ksp₂) (hres : 0 < cRes) (hcB : 0 < cB)
    (hlow : Ksp₁ / cRes ≤ aX) (hhigh : aX < Ksp₂ / cB) : cB / cRes < Ksp₂ / Ksp₁ :=
  (separation_ratio_iff h₁ h₂ hres hcB).mp (hlow.trans_lt hhigh)

theorem separationCriterion_sufficient {Ksp₁ Ksp₂ cRes cB : ℝ} (h₁ : 0 < Ksp₁) (h₂ : 0 < Ksp₂)
    (hres : 0 < cRes) (hcB : 0 < cB) (h : cB / cRes < Ksp₂ / Ksp₁) :
    ∃ aX : ℝ, Ksp₁ / cRes ≤ aX ∧ aX < Ksp₂ / cB :=
  ⟨Ksp₁ / cRes, le_rfl, (separation_ratio_iff h₁ h₂ hres hcB).mpr h⟩

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    0 < molarSolubility M.Ksp M.a M.b ∧
      molarSolubility M.Ksp M.a M.b ^ (M.a + M.b) =
        M.Ksp / ((M.a : ℝ) ^ M.a * (M.b : ℝ) ^ M.b) :=
  ⟨molarSolubility_pos M.Ksp_pos M.a_pos M.b_pos,
   molarSolubility_rpow M.Ksp_pos M.a_pos M.b_pos⟩

/-- The pure solid has unit activity and is represented by the empty aqueous complex.
The forward channel dissolves one formula unit into `a` cations and `b` anions. -/
def dissolutionNetwork (a b : ℕ) : Kinetics.ReactionNetwork Bool Bool Bool where
  complexVec c i := if c then (if i then a else b) else 0
  source r := !r
  target r := r

/-- Rate constants for the dissolution (true) and precipitation (false) channels. -/
def dissolutionRates (kd kp : ℝ) : Kinetics.Rates Bool :=
  fun r => if r then kd else kp

/-- Gibbs energy of dissolution from the ideal ionic potentials and the pure-solid potential. -/
def dissolutionGibbs (a b : ℕ) (R T mu0A mu0B mu0S cA cB : ℝ) : ℝ :=
  (a : ℝ) * (mu0A + R * T * Real.log cA) + (b : ℝ) * (mu0B + R * T * Real.log cB) - mu0S

theorem dissolutionNetwork_detailedBalance_iff {a b : ℕ} {kd kp : ℝ} {x : Bool → ℝ}
    (hkp : 0 < kp) (hx : Kinetics.IsPos x) :
    (dissolutionNetwork a b).IsChannelDetailedBalanced (!·) (dissolutionRates kd kp) x ↔
      x true ^ a * x false ^ b = kd / kp := by
  rw [eq_div_iff hkp.ne', mul_comm _ kp]
  let flux := kp * ∏ i : Bool, x i ^ (if i then a else b)
  let solidFlux := kd * ∏ i : Bool, x i ^ (0 : ℕ)
  have balance : flux = solidFlux ↔ kp * (x true ^ a * x false ^ b) = kd := by
    simp [flux, solidFlux]
  constructor
  · intro h
    exact balance.mp (h.2.2 true).2.2.symm
  · intro h
    have heq := balance.mpr h
    refine ⟨hx, Bool.not_not, ?_⟩
    intro r
    cases r with
    | false => exact ⟨rfl, rfl, heq⟩
    | true => exact ⟨rfl, rfl, heq.symm⟩

theorem ksp_of_chemicalPotential_equilibrium {a b : ℕ} {R T mu0A mu0B mu0S cA cB : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hA : 0 < cA) (hB : 0 < cB) :
    let dG0 := (a : ℝ) * mu0A + (b : ℝ) * mu0B - mu0S
    let Ksp := Real.exp (-(dG0 / (R * T)))
    (dissolutionGibbs a b R T mu0A mu0B mu0S cA cB = 0 ↔ cA ^ a * cB ^ b = Ksp) ∧
    (0 < dissolutionGibbs a b R T mu0A mu0B mu0S cA cB ↔ Ksp < cA ^ a * cB ^ b) := by
  intro dG0 Ksp
  let Q := cA ^ a * cB ^ b
  have hQ : 0 < Q := mul_pos (pow_pos hA _) (pow_pos hB _)
  have hK : 0 < Ksp := Real.exp_pos _
  have hRT := mul_pos hR hT
  have energy : dissolutionGibbs a b R T mu0A mu0B mu0S cA cB =
      R * T * (Real.log Q - Real.log Ksp) := by
    dsimp [dissolutionGibbs, Q, Ksp, dG0]
    rw [Real.log_exp, Real.log_mul (pow_pos hA a).ne' (pow_pos hB b).ne',
      Real.log_pow, Real.log_pow]
    field_simp
    ring
  rw [energy, mul_eq_zero, or_iff_right hRT.ne', sub_eq_zero, mul_pos_iff_of_pos_left hRT,
    sub_pos, Real.log_lt_log_iff hK hQ]
  exact ⟨⟨fun h => Real.log_injOn_pos hQ hK h, congrArg Real.log⟩, Iff.rfl⟩

theorem molarSolubility_of_dissolution_equilibrium {a b : ℕ} {kd kp s : ℝ} {x : Bool → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hkd : 0 < kd) (hkp : 0 < kp) (hs : 0 < s)
    (hdb : (dissolutionNetwork a b).IsChannelDetailedBalanced (!·) (dissolutionRates kd kp) x)
    (hA : x true = (a : ℝ) * s) (hB : x false = (b : ℝ) * s) :
    s = molarSolubility (kd / kp) a b := by
  have h := (dissolutionNetwork_detailedBalance_iff hkp hdb.1).mp hdb
  rw [hA, hB] at h
  apply molarSolubility_unique (div_pos hkd hkp) ha hb hs
  apply (eq_div_iff (by positivity)).mpr
  simpa only [pow_add, mul_pow, mul_comm, mul_left_comm, mul_assoc] using h

theorem solubilityOneOne_of_commonIon_equilibrium {kd kp c s : ℝ} {x : Bool → ℝ}
    (hkd : 0 < kd) (hkp : 0 < kp) (hc : 0 ≤ c) (hs : 0 < s)
    (hdb : (dissolutionNetwork 1 1).IsChannelDetailedBalanced (!·) (dissolutionRates kd kp) x)
    (hA : x true = s) (hB : x false = s + c) :
    s = solubilityOneOne (kd / kp) c := by
  apply Eq.symm
  apply (solubilityOneOne_eq_iff (div_pos hkd hkp) hc hs).mpr
  simpa only [hA, hB, pow_one] using (dissolutionNetwork_detailedBalance_iff hkp hdb.1).mp hdb

/-- The material balances give a continuous, strictly increasing ion product. Its unique
positive saturation point lies between zero and the pure-water solubility. -/
theorem existsUnique_commonIon_solubility {Ksp c : ℝ} {a b : ℕ}
    (hK : 0 < Ksp) (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    ∃! s : ℝ, 0 < s ∧ ((a : ℝ) * s) ^ a * ((b : ℝ) * s + c) ^ b = Ksp := by
  let Q (s : ℝ) := ((a : ℝ) * s) ^ a * ((b : ℝ) * s + c) ^ b
  let u := molarSolubility Ksp a b
  have hu : 0 < u := molarSolubility_pos hK ha hb
  have hzero : Q 0 = 0 := by simp [Q, zero_pow ha.ne']
  have hupper : Ksp ≤ Q u := by
    calc
      Ksp = ((a : ℝ) * u) ^ a * ((b : ℝ) * u) ^ b :=
        (ionProduct_eq ha hb (molarSolubility_rpow hK ha hb)).symm
      _ ≤ Q u := by dsimp [Q]; gcongr; linarith
  have hcont : Continuous Q := by dsimp [Q]; fun_prop
  obtain ⟨s, hs, heq⟩ := intermediate_value_Icc hu.le hcont.continuousOn
    (show Ksp ∈ Set.Icc (Q 0) (Q u) from ⟨hzero.le.trans hK.le, hupper⟩)
  have hspos : 0 < s := hs.1.lt_of_ne (by rintro rfl; exact hK.ne' (heq.symm.trans hzero))
  have hmono : StrictMonoOn Q (Set.Ioi 0) := by
    intro v hv w hw hvw
    change 0 < v at hv
    change 0 < w at hw
    dsimp [Q]
    apply mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    · gcongr
    · exact pow_lt_pow_left₀ (add_lt_add_left (mul_lt_mul_of_pos_left hvw (Nat.cast_pos.mpr hb)) c)
        (by positivity) hb.ne'
    · positivity
    · positivity
  exact ⟨s, ⟨hspos, heq⟩, fun t ht => hmono.injOn ht.1 hspos (ht.2.trans heq.symm)⟩

theorem selectivePrecipitation_of_gibbs_driving_forces
    {R T mu0A1 mu0A2 mu0X mu0S1 mu0S2 cRes cB aX : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hres : 0 < cRes) (hcB : 0 < cB) (haX : 0 < aX)
    (h1 : 0 ≤ dissolutionGibbs 1 1 R T mu0A1 mu0X mu0S1 cRes aX)
    (h2 : dissolutionGibbs 1 1 R T mu0A2 mu0X mu0S2 cB aX < 0) :
    let Ksp1 := Real.exp (-((mu0A1 + mu0X - mu0S1) / (R * T)))
    let Ksp2 := Real.exp (-((mu0A2 + mu0X - mu0S2) / (R * T)))
    cB / cRes < Ksp2 / Ksp1 := by
  intro Ksp1 Ksp2
  have signs (m s x : ℝ) (hx : 0 < x) :=
    ksp_of_chemicalPotential_equilibrium (a := 1) (b := 1) (mu0A := m) (mu0B := mu0X)
      (mu0S := s) hR hT hx haX
  simp only [Nat.cast_one, one_mul, pow_one] at signs
  obtain ⟨eq₁, pos₁⟩ := signs mu0A1 mu0S1 cRes hres
  obtain ⟨eq₂, pos₂⟩ := signs mu0A2 mu0S2 cB hcB
  apply separationCriterion_necessary (aX := aX) (Real.exp_pos _) (Real.exp_pos _) hres hcB
  · rw [div_le_iff₀ hres, mul_comm aX cRes]
    rcases h1.eq_or_lt with h | h
    · exact (eq₁.mp h.symm).ge
    · exact (pos₁.mp h).le
  · rw [lt_div_iff₀ hcB, mul_comm aX cB]
    exact lt_of_not_ge (fun h => h2.not_ge (h.eq_or_lt.elim
      (fun e => (eq₂.mpr e.symm).ge) (fun hlt => (pos₂.mpr hlt).le)))

/-- A 1:2 salt with unit solubility releases one cation and two anions per unit volume. -/
theorem firstPrinciples_solubility_witness :
    let x : Bool → ℝ := fun i => if i then 1 else 2
    (dissolutionNetwork 1 2).IsChannelDetailedBalanced (!·) (dissolutionRates 4 1) x ∧
      1 = molarSolubility 4 1 2 := by
  intro x
  have hx : Kinetics.IsPos x := by intro i; cases i <;> norm_num [x]
  have hdb := (dissolutionNetwork_detailedBalance_iff (a := 1) (b := 2) (kd := 4) (kp := 1)
    (by norm_num) hx).mpr (by norm_num [x])
  refine ⟨hdb, ?_⟩
  simpa using molarSolubility_of_dissolution_equilibrium (s := 1) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) hdb (by norm_num [x]) (by norm_num [x])

end
end ChemPaperLib.AnalyticalChemistry.SolubilityProductPrecipitation
