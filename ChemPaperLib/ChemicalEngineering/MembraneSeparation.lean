import Mathlib
import ChemPaperLib.ChemicalEngineering.FickDiffusion
import ChemPaperLib.ChemicalEngineering.HenryLaw

/-!
# Solution-diffusion membrane separation

An isothermal, homogeneous slab has constant component diffusivities. Face concentrations
are expressed in the same normalized units as the ideal dilute sorbed activities. Feed
and permeate partial pressures refer to the membrane surfaces. The mixed-stage calculation
uses the retentate composition at the high-pressure face; cross-flow collection is a
separate balance over membrane area.

Reference: P. C. Wankat, *Separation Process Engineering*, 3rd ed. (2012), Ch. 17.
-/

namespace ChemPaperLib.ChemicalEngineering.MembraneSeparation

open Set Filter Topology MeasureTheory
noncomputable section

def solubility (H : ℝ) : ℝ := 1 / H

def permeability (D S : ℝ) : ℝ := D * S

def permeance (D S L : ℝ) : ℝ := permeability D S / L

/-- The same sorption standard state applies at both faces of the Fickian slab. -/
structure ModelAssumptions (D L R T pRef gas liq pf pp cf cp : ℝ) (c J : ℝ → ℝ) : Prop where
  slab : FickDiffusion.ModelAssumptions D L cf cp c J
  gasConstant_pos : 0 < R
  temperature_pos : 0 < T
  reference_pos : 0 < pRef
  feedPressure_pos : 0 < pf
  permeatePressure_pos : 0 < pp
  feedActivity_pos : 0 < cf
  permeateActivity_pos : 0 < cp
  feedEquilibrium : HenryLaw.Equilibrium R T pRef gas liq pf cf
  permeateEquilibrium : HenryLaw.Equilibrium R T pRef gas liq pp cp

theorem sorption_eq {R T pRef gas liq p c : ℝ} (hR : 0 < R) (hT : 0 < T)
    (href : 0 < pRef) (hp : 0 < p) (hc : 0 < c)
    (he : HenryLaw.Equilibrium R T pRef gas liq p c) :
    c = solubility (HenryLaw.henryConstant R T pRef gas liq) * p := by
  rw [HenryLaw.pressure_eq_henry_mul_activity hR hT href hp hc he, solubility]
  field_simp [(HenryLaw.henryConstant_pos href).ne']

theorem modelAssumptions_bridge {D L R T pRef gas liq pf pp cf cp : ℝ} {c J : ℝ → ℝ}
    (m : ModelAssumptions D L R T pRef gas liq pf pp cf cp c J) {z : ℝ} (hz : z ∈ Icc 0 L) :
    J z = permeance D (solubility (HenryLaw.henryConstant R T pRef gas liq)) L * (pf - pp) := by
  rw [FickDiffusion.filmLaw_of_slab m.slab hz,
    sorption_eq m.gasConstant_pos m.temperature_pos m.reference_pos m.feedPressure_pos
      m.feedActivity_pos m.feedEquilibrium,
    sorption_eq m.gasConstant_pos m.temperature_pos m.reference_pos m.permeatePressure_pos
      m.permeateActivity_pos m.permeateEquilibrium]
  unfold permeance permeability
  ring

theorem idealSelectivity_factorization (DA DB SA SB : ℝ) :
    permeability DA SA / permeability DB SB = (DA / DB) * (SA / SB) := by
  simp only [permeability, div_eq_mul_inv, mul_inv_rev]
  ring

theorem permeance_ratio {L : ℝ} (hL : 0 < L) (DA DB SA SB : ℝ) :
    permeance DA SA L / permeance DB SB L = permeability DA SA / permeability DB SB := by
  simp [permeance, div_div_div_cancel_right₀, hL.ne']

def stageCut (P F : ℝ) : ℝ := P / F

theorem stageCut_balance {F R P xF xR yP : ℝ} (hF : 0 < F) (ht : F = R + P)
    (hc : F * xF = R * xR + P * yP) :
    xF = (1 - stageCut P F) * xR + stageCut P F * yP := by
  unfold stageCut
  field_simp [hF.ne']
  linear_combination hc - xR * ht

theorem stageCut_enrichment {F R P xF xR yP : ℝ} (hF : 0 < F) (ht : F = R + P)
    (hc : F * xF = R * xR + P * yP) (hθ : stageCut P F ∈ Ioo 0 1) (hy : xR < yP) :
    xR < xF ∧ xF < yP := by
  rw [stageCut_balance hF ht hc]
  constructor
  · nlinarith [mul_pos hθ.1 (sub_pos.mpr hy)]
  · nlinarith [mul_pos (sub_pos.mpr hθ.2) (sub_pos.mpr hy)]

/-- Collection over a membrane area coordinate, with no added permeate-side stream. -/
def cumulativeFraction (jA jB : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (∫ z in a..b, jA z) / ((∫ z in a..b, jA z) + ∫ z in a..b, jB z)

def totalFlux (jA jB : ℝ → ℝ) (z : ℝ) : ℝ := jA z + jB z

def localFraction (jA jB : ℝ → ℝ) (z : ℝ) : ℝ := jA z / totalFlux jA jB z

section Collection

variable {jA jB : ℝ → ℝ} {a b : ℝ}

theorem cumulativeFraction_eq (hA : IntervalIntegrable jA volume a b)
    (hB : IntervalIntegrable jB volume a b) :
    cumulativeFraction jA jB a b = (∫ z in a..b, jA z) / ∫ z in a..b, totalFlux jA jB z := by
  unfold cumulativeFraction totalFlux
  rw [intervalIntegral.integral_add hA hB]

theorem cumulativeFraction_weighted (hA : IntervalIntegrable jA volume a b)
    (hB : IntervalIntegrable jB volume a b)
    (hw : ∀ z ∈ uIcc a b, 0 < totalFlux jA jB z) :
    cumulativeFraction jA jB a b =
      (∫ z in a..b, localFraction jA jB z * totalFlux jA jB z) /
        ∫ z in a..b, totalFlux jA jB z := by
  rw [cumulativeFraction_eq hA hB]
  congr 1
  exact intervalIntegral.integral_congr fun z hz => (div_mul_cancel₀ _ (hw z hz).ne').symm

private theorem totalIntegral_pos (hab : a < b) (hw : ContinuousOn (totalFlux jA jB) (Icc a b))
    (hp : ∀ z ∈ Icc a b, 0 < totalFlux jA jB z) : 0 < ∫ z in a..b, totalFlux jA jB z := by
  simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
    (f := fun _ => (0 : ℝ)) continuousOn_const hw (fun z hz => (hp z (Ioc_subset_Icc_self hz)).le)
    ⟨a, left_mem_Icc.mpr hab.le, hp a (left_mem_Icc.mpr hab.le)⟩

theorem cumulativeFraction_bounds (hab : a < b) (hA : ContinuousOn jA (Icc a b))
    (hB : ContinuousOn jB (Icc a b)) (hp : ∀ z ∈ Icc a b, 0 < totalFlux jA jB z) :
    cumulativeFraction jA jB a b ∈ Icc (sInf (localFraction jA jB '' Icc a b))
      (sSup (localFraction jA jB '' Icc a b)) := by
  have hw : ContinuousOn (totalFlux jA jB) (Icc a b) := hA.add hB
  have hy : ContinuousOn (localFraction jA jB) (Icc a b) := hA.div hw fun z hz => (hp z hz).ne'
  have hi := totalIntegral_pos hab hw hp
  rw [cumulativeFraction_eq (hA.intervalIntegrable_of_Icc hab.le)
    (hB.intervalIntegrable_of_Icc hab.le)]
  constructor
  · apply (le_div_iff₀ hi).2
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hab.le
      ((continuousOn_const.mul hw).intervalIntegrable_of_Icc hab.le)
      (hA.intervalIntegrable_of_Icc hab.le)
    exact fun z hz => (le_div_iff₀ (hp z hz)).1
      (csInf_le (isCompact_Icc.bddBelow_image hy) (mem_image_of_mem _ hz))
  · apply (div_le_iff₀ hi).2
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hab.le (hA.intervalIntegrable_of_Icc hab.le)
      ((continuousOn_const.mul hw).intervalIntegrable_of_Icc hab.le)
    exact fun z hz => (div_le_iff₀ (hp z hz)).1
      (le_csSup (isCompact_Icc.bddAbove_image hy) (mem_image_of_mem _ hz))

/-- Two distinct local compositions on a continuous, positive-flow patch give strict bounds. -/
theorem cumulativeFraction_strictBounds (hab : a < b) (hA : ContinuousOn jA (Icc a b))
    (hB : ContinuousOn jB (Icc a b)) (hp : ∀ z ∈ Icc a b, 0 < totalFlux jA jB z)
    {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
    (huv : localFraction jA jB u < localFraction jA jB v) :
    cumulativeFraction jA jB a b ∈ Ioo (sInf (localFraction jA jB '' Icc a b))
      (sSup (localFraction jA jB '' Icc a b)) := by
  have hw : ContinuousOn (totalFlux jA jB) (Icc a b) := hA.add hB
  have hy : ContinuousOn (localFraction jA jB) (Icc a b) := hA.div hw fun z hz => (hp z hz).ne'
  have lo z (hz : z ∈ Icc a b) := csInf_le (isCompact_Icc.bddBelow_image hy) (mem_image_of_mem _ hz)
  have hi z (hz : z ∈ Icc a b) := le_csSup (isCompact_Icc.bddAbove_image hy) (mem_image_of_mem _ hz)
  have hpos := totalIntegral_pos hab hw hp
  rw [cumulativeFraction_eq (hA.intervalIntegrable_of_Icc hab.le)
    (hB.intervalIntegrable_of_Icc hab.le)]
  constructor
  · apply (lt_div_iff₀ hpos).2
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
      (continuousOn_const.mul hw) hA (fun z hz => by
        have hz' := Ioc_subset_Icc_self hz
        exact (le_div_iff₀ (hp z hz')).1 (lo z hz'))
      ⟨v, hv, (lt_div_iff₀ (hp v hv)).1 ((lo u hu).trans_lt huv)⟩
  · apply (div_lt_iff₀ hpos).2
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab hA
      (continuousOn_const.mul hw) (fun z hz => by
        have hz' := Ioc_subset_Icc_self hz
        exact (div_le_iff₀ (hp z hz')).1 (hi z hz'))
      ⟨u, hu, (div_lt_iff₀ (hp u hu)).1 (huv.trans_le (hi v hv))⟩

end Collection

def odds (x : ℝ) : ℝ := x / (1 - x)

def separationFactor (x y : ℝ) : ℝ := odds y / odds x

/-- Flux-ratio form for a perfectly mixed binary stage, with φ = pHigh / pLow. -/
def WellerSteiner (α φ x y : ℝ) : Prop :=
  odds y = α * (φ * x - y) / (φ * (1 - x) - (1 - y))

theorem wellerSteiner_of_fluxes {pHigh pLow QA QB jA jB x y : ℝ}
    (hp : 0 < pLow) (hQ : 0 < QB) (hA : 0 ≤ jA) (hB : 0 < jB)
    (hAflux : jA = QA * (pHigh * x - pLow * y))
    (hBflux : jB = QB * (pHigh * (1 - x) - pLow * (1 - y)))
    (hmix : y = jA / (jA + jB)) :
    WellerSteiner (QA / QB) (pHigh / pLow) x y := by
  have hd : 0 < pHigh * (1 - x) - pLow * (1 - y) :=
    pos_of_mul_pos_right (hBflux ▸ hB) hQ.le
  have hn : pHigh / pLow * (1 - x) - (1 - y) ≠ 0 := by
    intro he
    field_simp [hp.ne'] at he
    linarith
  have hs : 0 < jA + jB := add_pos_of_nonneg_of_pos hA hB
  have hy : y < 1 := hmix ▸ (div_lt_one hs).2 (by linarith)
  have ho : odds y = jA / jB := by
    apply (div_eq_div_iff (sub_pos.mpr hy).ne' hB.ne').2
    linear_combination (eq_div_iff hs.ne').1 hmix
  unfold WellerSteiner
  rw [ho, hAflux, hBflux]
  field_simp [hQ.ne', hp.ne', hd.ne', hn]

/-- The feed fraction at negligible permeate pressure giving permeate fraction y. -/
private def inverseIdeal (α y : ℝ) : ℝ := y / (1 + (α - 1) * (1 - y))

private theorem idealDen_pos {α y : ℝ} (ha : 1 < α) (hy : y ≤ 1) :
    0 < 1 + (α - 1) * (1 - y) := by
  linarith [mul_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr hy)]

private theorem inverseIdeal_lt {α y : ℝ} (ha : 1 < α) (hy : y ∈ Ioo 0 1) :
    inverseIdeal α y < y := by
  apply (div_lt_iff₀ (idealDen_pos ha hy.2.le)).2
  nlinarith [mul_pos hy.1 (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hy.2))]

private theorem inverseIdeal_mono {α : ℝ} (ha : 1 < α) :
    StrictMonoOn (inverseIdeal α) (Icc 0 1) := by
  intro u hu v hv huv
  apply (div_lt_div_iff₀ (idealDen_pos ha hu.2) (idealDen_pos ha hv.2)).2
  nlinarith [mul_pos (by linarith : 0 < α) (sub_pos.mpr huv)]

/-- In this coordinate the high-side balance is strictly increasing in y. -/
private def stageMap (α φ y : ℝ) : ℝ := y + (φ - 1) * inverseIdeal α y

private theorem stageMap_mono {α φ : ℝ} (ha : 1 < α) (hp : 1 < φ) :
    StrictMonoOn (stageMap α φ) (Icc 0 1) := by
  intro u hu v hv huv
  exact add_lt_add huv (mul_lt_mul_of_pos_left (inverseIdeal_mono ha hu hv huv) (sub_pos.mpr hp))

private theorem permeateDrop_pos {φ x y : ℝ} (hp : 1 < φ) (hx : x < 1) (hy : x < y) :
    0 < φ * (1 - x) - (1 - y) := by
  nlinarith [mul_pos (sub_pos.mpr hp) (sub_pos.mpr hx)]

theorem wellerSteiner_iff_quadratic {α φ x y : ℝ} (hp : 1 < φ) (hx : x < 1)
    (hy : y ∈ Ioo x 1) :
    WellerSteiner α φ x y ↔ (α - 1) * y ^ 2 -
      (φ * (1 + (α - 1) * x) + (α - 1)) * y + α * φ * x = 0 := by
  unfold WellerSteiner odds
  rw [div_eq_div_iff (sub_pos.mpr hy.2).ne' (permeateDrop_pos hp hx hy.1).ne']
  constructor <;> intro h <;> linear_combination -h

private theorem stageMap_eq_iff {α φ x y : ℝ} (ha : 1 < α) (hp : 1 < φ)
    (hx : x < 1) (hy : y ∈ Ioo x 1) :
    stageMap α φ y = φ * x ↔ WellerSteiner α φ x y := by
  rw [wellerSteiner_iff_quadratic hp hx hy]
  unfold stageMap inverseIdeal
  field_simp [(idealDen_pos ha hy.2.le).ne']
  constructor <;> intro h <;> linear_combination -h

theorem existsUnique_permeate {α φ x : ℝ} (ha : 1 < α) (hp : 1 < φ) (hx : x ∈ Ioo 0 1) :
    ∃! y, y ∈ Ioo x 1 ∧ WellerSteiner α φ x y := by
  have hl : stageMap α φ x < φ * x := by
    unfold stageMap
    nlinarith [mul_pos (sub_pos.mpr hp) (sub_pos.mpr (inverseIdeal_lt ha hx))]
  have hr : φ * x < stageMap α φ 1 := by
    simp only [stageMap, inverseIdeal, sub_self, mul_zero, add_zero, div_one, mul_one]
    nlinarith [mul_pos (by linarith : 0 < φ) (sub_pos.mpr hx.2)]
  have hd : ContinuousOn (fun y : ℝ => 1 + (α - 1) * (1 - y)) (Icc x 1) := by fun_prop
  have hi : ContinuousOn (inverseIdeal α) (Icc x 1) :=
    continuousOn_id.div hd fun y hy => (idealDen_pos ha hy.2).ne'
  have hc : ContinuousOn (stageMap α φ) (Icc x 1) :=
    continuousOn_id.add (continuousOn_const.mul hi)
  obtain ⟨y, hy, he⟩ := intermediate_value_Icc hx.2.le hc ⟨hl.le, hr.le⟩
  have hyo : y ∈ Ioo x 1 := by
    exact ⟨hy.1.lt_of_ne (fun h => hl.ne (h ▸ he)), hy.2.lt_of_ne (fun h => hr.ne (h ▸ he.symm))⟩
  refine ⟨y, ⟨hyo, (stageMap_eq_iff ha hp hx.2 hyo).1 he⟩, ?_⟩
  intro z hz
  exact (stageMap_mono ha hp).injOn ⟨(hx.1.trans hz.1.1).le, hz.1.2.le⟩
    ⟨(hx.1.trans hyo.1).le, hyo.2.le⟩ (((stageMap_eq_iff ha hp hx.2 hz.1).2 hz.2).trans he.symm)

/-- Physical solution as a function of pressure ratio, on α > 1, 0 < x < 1, φ > 1. -/
def permeateFraction (α x φ : ℝ) : ℝ :=
  Classical.epsilon fun y => y ∈ Ioo x 1 ∧ WellerSteiner α φ x y

theorem permeateFraction_spec {α φ x : ℝ} (ha : 1 < α) (hp : 1 < φ) (hx : x ∈ Ioo 0 1) :
    permeateFraction α x φ ∈ Ioo x 1 ∧ WellerSteiner α φ x (permeateFraction α x φ) :=
  Classical.epsilon_spec (existsUnique_permeate ha hp hx).exists

private theorem inverseIdeal_lt_feed {α φ x y : ℝ} (ha : 1 < α) (hp : 1 < φ)
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo x 1) (he : WellerSteiner α φ x y) :
    inverseIdeal α y < x := by
  have h := (stageMap_eq_iff ha hp hx.2 hy).2 he
  unfold stageMap at h
  by_contra! hn
  nlinarith [mul_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr hn), hy.1]

theorem enrichment_lt_pressureRatio {α φ x y : ℝ} (ha : 1 < α) (hp : 1 < φ)
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo x 1) (he : WellerSteiner α φ x y) : y / x < φ := by
  have h := (stageMap_eq_iff ha hp hx.2 hy).2 he
  have hi : 0 < inverseIdeal α y := div_pos (hx.1.trans hy.1) (idealDen_pos ha hy.2.le)
  apply (div_lt_iff₀ hx.1).2
  unfold stageMap at h
  linarith [mul_pos (sub_pos.mpr hp) hi]

private theorem odds_mono : StrictMonoOn odds (Ioo 0 1) := by
  intro u hu v hv huv
  apply (div_lt_div_iff₀ (sub_pos.mpr hu.2) (sub_pos.mpr hv.2)).2
  nlinarith

theorem separationFactor_bounds {α φ x y : ℝ} (ha : 1 < α) (hp : 1 < φ)
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo x 1) (he : WellerSteiner α φ x y) :
    1 < separationFactor x y ∧ separationFactor x y < α := by
  have hox : 0 < odds x := div_pos hx.1 (sub_pos.mpr hx.2)
  have hden := idealDen_pos ha hy.2.le
  have hiy := (div_lt_iff₀ hden).1 (inverseIdeal_lt_feed ha hp hx hy he)
  constructor
  · apply (lt_div_iff₀ hox).2
    simpa using odds_mono hx ⟨hx.1.trans hy.1, hy.2⟩ hy.1
  · apply (div_lt_iff₀ hox).2
    unfold odds
    rw [← mul_div_assoc, div_lt_div_iff₀ (sub_pos.mpr hy.2) (sub_pos.mpr hx.2)]
    linarith only [hiy]

/-- At finite pressure ratio the odds-ratio separation factor can exceed φ. -/
theorem pressureRatio_counterexample :
    WellerSteiner 9 2 (1/2) (3/4) ∧ separationFactor (1/2) (3/4) = 3 ∧ (2 : ℝ) < 3 := by
  norm_num [WellerSteiner, odds, separationFactor]

theorem permeateFraction_strictMonoOn {α x : ℝ} (ha : 1 < α) (hx : x ∈ Ioo 0 1) :
    StrictMonoOn (permeateFraction α x) (Ioi 1) := by
  intro p hp q hq hpq
  obtain ⟨hy, he⟩ := permeateFraction_spec ha hp hx
  obtain ⟨hz, hf⟩ := permeateFraction_spec ha hq hx
  have h := (stageMap_eq_iff ha hp hx.2 hy).2 he
  have h' := (stageMap_eq_iff ha hq hx.2 hz).2 hf
  have hi := inverseIdeal_lt_feed ha hp hx hy he
  apply ((stageMap_mono ha hq).lt_iff_lt ⟨(hx.1.trans hy.1).le, hy.2.le⟩
    ⟨(hx.1.trans hz.1).le, hz.2.le⟩).mp
  rw [h']
  unfold stageMap at h ⊢
  nlinarith [mul_pos (sub_pos.mpr hpq) (sub_pos.mpr hi)]

theorem separationFactor_strictMonoOn {α x : ℝ} (ha : 1 < α) (hx : x ∈ Ioo 0 1) :
    StrictMonoOn (fun φ => separationFactor x (permeateFraction α x φ)) (Ioi 1) := by
  intro p hp q hq hpq
  have hy := (permeateFraction_spec ha hp hx).1
  have hz := (permeateFraction_spec ha hq hx).1
  exact div_lt_div_of_pos_right (odds_mono ⟨hx.1.trans hy.1, hy.2⟩ ⟨hx.1.trans hz.1, hz.2⟩
    (permeateFraction_strictMonoOn ha hx hp hq hpq)) (div_pos hx.1 (sub_pos.mpr hx.2))

/-- Composition corresponding to ideal selectivity at a fixed retentate composition. -/
def idealFraction (α x : ℝ) : ℝ := α * x / (1 + (α - 1) * x)

private theorem ideal_error_bounds {α φ x y : ℝ} (ha : 1 < α) (hp : 1 < φ)
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo x 1) (he : WellerSteiner α φ x y) :
    idealFraction α x - ((α - 1) / (1 + (α - 1) * x)) / φ ≤ y ∧ y ≤ idealFraction α x := by
  have h := (wellerSteiner_iff_quadratic hp hx.2 hy).1 he
  have hd : 0 < 1 + (α - 1) * x := by linarith [mul_pos (sub_pos.mpr ha) hx.1]
  have hp' : 0 < φ := by linarith
  have hy' := hx.1.trans hy.1
  have herr : φ * (α * x - y * (1 + (α - 1) * x)) = (α - 1) * (y * (1 - y)) := by
    linear_combination h
  have hle : y * (1 - y) ≤ 1 := by nlinarith [sq_nonneg y, hy.2]
  constructor
  · unfold idealFraction
    rw [div_right_comm ((α - 1) : ℝ) _ φ, ← sub_div]
    apply (div_le_iff₀ hd).2
    have hb : α * x - y * (1 + (α - 1) * x) ≤ (α - 1) / φ := by
      apply (le_div_iff₀ hp').2
      rw [mul_comm, herr]
      simpa using mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr ha.le)
    linarith only [hb]
  · apply (le_div_iff₀ hd).2
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := φ) _ hp'
    rw [herr]
    exact mul_nonneg (sub_nonneg.mpr ha.le) (mul_nonneg hy'.le (sub_nonneg.mpr hy.2.le))

theorem permeateFraction_tendsto_atTop {α x : ℝ} (ha : 1 < α) (hx : x ∈ Ioo 0 1) :
    Tendsto (permeateFraction α x) atTop (𝓝 (idealFraction α x)) := by
  have hl := (tendsto_const_nhds (x := idealFraction α x)).sub
    ((tendsto_id : Tendsto id atTop (atTop : Filter ℝ)) |>.const_div_atTop ((α - 1) / (1 + (α - 1) * x)))
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with φ hp
    obtain ⟨hy, he⟩ := permeateFraction_spec ha hp hx
    exact (ideal_error_bounds ha hp hx hy he).1
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with φ hp
    obtain ⟨hy, he⟩ := permeateFraction_spec ha hp hx
    exact (ideal_error_bounds ha hp hx hy he).2

theorem permeateFraction_tendsto_one {α x : ℝ} (ha : 1 < α) (hx : x ∈ Ioo 0 1) :
    Tendsto (permeateFraction α x) (𝓝[>] 1) (𝓝 x) := by
  have hr : Tendsto (fun φ : ℝ => φ * x) (𝓝[>] 1) (𝓝 x) := by
    have ht : Tendsto (fun φ : ℝ => φ) (𝓝[>] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ht.mul_const x
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr
  · filter_upwards [self_mem_nhdsWithin] with φ hp using ((permeateFraction_spec ha hp hx).1.1).le
  · filter_upwards [self_mem_nhdsWithin] with φ hp
    obtain ⟨hy, he⟩ := permeateFraction_spec ha hp hx
    exact ((div_lt_iff₀ hx.1).1 (enrichment_lt_pressureRatio ha hp hx hy he)).le

private theorem factor_tendsto {α x y : ℝ} {l : Filter ℝ} (hx : x ∈ Ioo 0 1)
    (hy : y < 1) (h : Tendsto (permeateFraction α x) l (𝓝 y)) :
    Tendsto (fun φ => separationFactor x (permeateFraction α x φ)) l (𝓝 (separationFactor x y)) :=
  (h.div (tendsto_const_nhds.sub h) (sub_pos.mpr hy).ne').div
    tendsto_const_nhds (div_pos hx.1 (sub_pos.mpr hx.2)).ne'

theorem separationFactor_tendsto_atTop {α x : ℝ} (ha : 1 < α) (hx : x ∈ Ioo 0 1) :
    Tendsto (fun φ => separationFactor x (permeateFraction α x φ)) atTop (𝓝 α) := by
  have hd : 0 < 1 + (α - 1) * x := by linarith [mul_pos (sub_pos.mpr ha) hx.1]
  have hy : idealFraction α x < 1 := (div_lt_iff₀ hd).2 (by linarith [hx.2])
  have he : separationFactor x (idealFraction α x) = α := by
    unfold separationFactor odds
    field_simp [(sub_pos.mpr hy).ne', hx.1.ne', (sub_pos.mpr hx.2).ne']
    have hideal : idealFraction α x * (1 + (α - 1) * x) = α * x :=
      div_mul_cancel₀ _ hd.ne'
    linear_combination hideal
  simpa only [he] using factor_tendsto hx hy (permeateFraction_tendsto_atTop ha hx)

theorem separationFactor_tendsto_one {α x : ℝ} (ha : 1 < α) (hx : x ∈ Ioo 0 1) :
    Tendsto (fun φ => separationFactor x (permeateFraction α x φ)) (𝓝[>] 1) (𝓝 1) := by
  have hox : 0 < odds x := div_pos hx.1 (sub_pos.mpr hx.2)
  simpa only [separationFactor, div_self hox.ne'] using
    factor_tendsto hx hx.2 (permeateFraction_tendsto_one ha hx)

theorem modelAssumptions_nonempty :
    Nonempty (ModelAssumptions 1 1 1 1 1 0 0 (1 / 2) (1 / 4) (1 / 2) (1 / 4)
      (FickDiffusion.affineConcentration 1 (1 / 2) (1 / 4))
      (fun _ => FickDiffusion.slabFlux 1 1 (1 / 2 - 1 / 4))) := by
  refine ⟨⟨FickDiffusion.affineSolution zero_lt_one zero_lt_one,
    zero_lt_one, zero_lt_one, zero_lt_one, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    norm_num [HenryLaw.Equilibrium]

end
end ChemPaperLib.ChemicalEngineering.MembraneSeparation
