import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ChemPaperLib.Kinetics.MassAction
import Mathlib.Topology.Order.IntermediateValue

/-!
# Monoprotic acid titration

Concentrations represent activities in an ideal dilute solution on a fixed standard
concentration scale. The analytical acid concentration is held constant as pH varies
(no titrant dilution). The full charge balance includes free hydrogen and hydroxide
ions at positive water ion product. The acid-pair model isolates proton binding by
the acid and its conjugate base, as used when both free-ion concentrations are small
compared with the analytical concentration.
-/

namespace ChemPaperLib.AnalyticalChemistry.AcidBase

noncomputable section

section
attribute [local instance 2100] PolynormableSpace.continuousSMul

/-- Common parameter domain of the two models. The aqueous model also assumes positive `Kw`. -/
structure ModelAssumptions (Ka Ca : ℝ) : Prop where
  ka_pos : 0 < Ka
  ca_pos : 0 < Ca

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions 1 1) :=
  ⟨⟨zero_lt_one, zero_lt_one⟩⟩

def pH (h : ℝ) : ℝ := -Real.logb 10 h
def pKa (Ka : ℝ) : ℝ := -Real.logb 10 Ka
def hOfPH (p : ℝ) : ℝ := (10 : ℝ) ^ (-p)

def alpha1 (Ka h : ℝ) : ℝ := Ka / (h + Ka)
def alpha0 (Ka h : ℝ) : ℝ := h / (h + Ka)

/-- Analytical strong-base concentration determined by aqueous electroneutrality. -/
def cbExactOfH (Ka Kw Ca h : ℝ) : ℝ := Kw / h - h + Ca * alpha1 Ka h

abbrev cbExact := cbExactOfH

def cbExactOfPH (Ka Kw Ca p : ℝ) : ℝ := cbExactOfH Ka Kw Ca (hOfPH p)

def vanSlykeFull (Ka Kw Ca h : ℝ) : ℝ :=
  Real.log 10 * (h + Kw / h + Ca * Ka * h / (h + Ka) ^ 2)

def cbAcidPairOfPH (Ka Ca p : ℝ) : ℝ := Ca * alpha1 Ka (hOfPH p)

def vanSlykeAcidPair (Ka Ca h : ℝ) : ℝ :=
  Real.log 10 * (Ca * Ka * h / (h + Ka) ^ 2)

private theorem log_ten_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)

theorem hOfPH_pos (p : ℝ) : 0 < hOfPH p := Real.rpow_pos_of_pos (by norm_num) _

theorem pH_hOfPH (p : ℝ) : pH (hOfPH p) = p := by
  simp [pH, hOfPH, Real.logb_rpow (by norm_num : (0 : ℝ) < 10) (by norm_num : (10 : ℝ) ≠ 1)]

theorem hOfPH_pH {h : ℝ} (hh : 0 < h) : hOfPH (pH h) = h := by
  simpa [hOfPH, pH] using Real.rpow_logb (b := 10) (by norm_num) (by norm_num) hh

theorem hasDerivAt_hOfPH (p : ℝ) : HasDerivAt hOfPH (-Real.log 10 * hOfPH p) p := by
  unfold hOfPH
  simpa using (hasDerivAt_id p).neg.const_rpow (by norm_num : (0 : ℝ) < 10)

theorem cbExactOfH_iff_chargeBalance (Ka Kw Ca h Cb : ℝ) :
    Cb = cbExactOfH Ka Kw Ca h ↔ h + Cb = Kw / h + Ca * alpha1 Ka h := by
  unfold cbExactOfH
  constructor <;> intro heq <;> linarith

theorem henderson_hasselbalch {Ka h : ℝ} (hKa : 0 < Ka) (hh : 0 < h) :
    pH h = pKa Ka + Real.logb 10 (alpha1 Ka h / (1 - alpha1 Ka h)) := by
  have hsum := (add_pos hh hKa).ne'
  have hfrac : 1 - alpha1 Ka h = h / (h + Ka) := by
    unfold alpha1
    field_simp
    ring
  rw [hfrac, alpha1, div_div_div_cancel_right₀ hsum, Real.logb_div hKa.ne' hh.ne']
  unfold pH pKa
  ring

theorem hendersonHasselbalch {Ka h : ℝ} (hKa : 0 < Ka) (hh : 0 < h) :
    pH h = pKa Ka + Real.logb 10 (alpha1 Ka h / (1 - alpha1 Ka h)) :=
  henderson_hasselbalch hKa hh

theorem hasDerivAt_cbAcidPairOfPH {Ka : ℝ} (hKa : 0 < Ka) (Ca p : ℝ) :
    HasDerivAt (cbAcidPairOfPH Ka Ca) (vanSlykeAcidPair Ka Ca (hOfPH p)) p := by
  have hsum := (add_pos (hOfPH_pos p) hKa).ne'
  have hd := (hasDerivAt_const p Ka).div ((hasDerivAt_hOfPH p).add_const Ka) hsum
  apply (hd.const_mul Ca).congr_deriv
  unfold vanSlykeAcidPair
  ring

theorem hasDerivAt_cbExactOfPH {Ka : ℝ} (hKa : 0 < Ka) (Kw Ca p : ℝ) :
    HasDerivAt (cbExactOfPH Ka Kw Ca) (vanSlykeFull Ka Kw Ca (hOfPH p)) p := by
  have hd := hasDerivAt_hOfPH p
  have hh := (hOfPH_pos p).ne'
  have hw := (hasDerivAt_const p Kw).div hd hh
  apply ((hw.sub hd).add (hasDerivAt_cbAcidPairOfPH hKa Ca p)).congr_deriv
  unfold vanSlykeFull vanSlykeAcidPair
  field_simp [hh]
  ring

theorem vanSlykeFull_pos {Ka Kw Ca : ℝ} (model : ModelAssumptions Ka Ca)
    (hKw : 0 < Kw) (p : ℝ) : 0 < vanSlykeFull Ka Kw Ca (hOfPH p) := by
  have hh := hOfPH_pos p
  have hKa := model.ka_pos
  have hCa := model.ca_pos
  apply mul_pos log_ten_pos
  positivity

theorem strictMono_cbExactOfPH {Ka Kw Ca : ℝ} (model : ModelAssumptions Ka Ca)
    (hKw : 0 < Kw) : StrictMono (cbExactOfPH Ka Kw Ca) := by
  apply strictMono_of_deriv_pos
  intro p
  rw [(hasDerivAt_cbExactOfPH model.ka_pos Kw Ca p).deriv]
  exact vanSlykeFull_pos model hKw p

/-- At equal acid and conjugate base concentrations, the acid-pair slope vanishes.
The free ions retain the slope shown here, so the full capacity generally has
no stationary point at `h = Ka`. -/
theorem hasDerivAt_vanSlykeFull_at_Ka {Ka : ℝ} (hKa : 0 < Ka) (Kw Ca : ℝ) :
    HasDerivAt (vanSlykeFull Ka Kw Ca) (Real.log 10 * (1 - Kw / Ka ^ 2)) Ka := by
  have hid := hasDerivAt_id Ka
  have hw := (hasDerivAt_const Ka Kw).div hid hKa.ne'
  have hsum := (add_pos hKa hKa).ne'
  have hpair := (hid.const_mul (Ca * Ka)).div ((hid.add_const Ka).pow 2) (pow_ne_zero 2 hsum)
  apply (((hid.add hw).add hpair).const_mul (Real.log 10)).congr_deriv
  dsimp
  field_simp [hKa.ne', hsum]
  ring

/-- Unequal water and squared acid dissociation constants give a nonzero full-capacity slope. -/
theorem deriv_vanSlykeFull_at_Ka_ne_zero {Ka Kw : ℝ} (hKa : 0 < Ka) (Ca : ℝ)
    (hne : Ka ^ 2 ≠ Kw) : deriv (vanSlykeFull Ka Kw Ca) Ka ≠ 0 := by
  rw [(hasDerivAt_vanSlykeFull_at_Ka hKa Kw Ca).deriv]
  apply mul_ne_zero log_ten_pos.ne'
  intro heq
  apply hne
  have hratio := (sub_eq_zero.mp heq).symm
  simpa using ((div_eq_iff (pow_ne_zero 2 hKa.ne')).mp hratio).symm

open Filter
open scoped Topology

/-- Free hydrogen ions make the full capacity unbounded on the concentrated-acid side. -/
theorem tendsto_vanSlykeFull_atTop {Ka Kw Ca : ℝ} (model : ModelAssumptions Ka Ca)
    (hKw : 0 < Kw) : Tendsto (vanSlykeFull Ka Kw Ca) atTop atTop := by
  apply Tendsto.const_mul_atTop log_ten_pos
  refine tendsto_atTop_mono' _ ?_ tendsto_id
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
  have hKa := model.ka_pos
  have hCa := model.ca_pos
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (div_pos hKw hh).le) (by positivity)

/-- Water autoionization makes the full capacity diverge as `h` decreases to zero. -/
theorem tendsto_vanSlykeFull_nhdsGT_zero {Ka Kw Ca : ℝ} (model : ModelAssumptions Ka Ca)
    (hKw : 0 < Kw) : Tendsto (vanSlykeFull Ka Kw Ca) (𝓝[>] 0) atTop := by
  apply Tendsto.const_mul_atTop log_ten_pos
  have hw : Tendsto (fun h : ℝ => Kw / h) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hKw
  refine tendsto_atTop_mono' _ ?_ hw
  filter_upwards [eventually_mem_nhdsWithin] with h hh
  have hh' : 0 < h := hh
  have hKa := model.ka_pos
  have hCa := model.ca_pos
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_left hh'.le) (by positivity)

private theorem capacity_gap {Ka Ca h : ℝ} (hsum : h + Ka ≠ 0) :
    (Real.log 10 / 4) * Ca - vanSlykeAcidPair Ka Ca h =
      (Real.log 10 / 4 * Ca) * (h - Ka) ^ 2 / (h + Ka) ^ 2 := by
  unfold vanSlykeAcidPair
  field_simp
  ring

theorem vanSlykeAcidPair_le_max {Ka Ca h : ℝ} (model : ModelAssumptions Ka Ca)
    (hh : 0 < h) : vanSlykeAcidPair Ka Ca h ≤ (Real.log 10 / 4) * Ca := by
  apply sub_nonneg.mp
  rw [capacity_gap (add_pos hh model.ka_pos).ne']
  exact div_nonneg (mul_nonneg (mul_nonneg (by positivity [log_ten_pos]) model.ca_pos.le)
    (sq_nonneg _)) (sq_nonneg _)

theorem vanSlykeAcidPair_eq_max_iff {Ka Ca h : ℝ} (model : ModelAssumptions Ka Ca)
    (hh : 0 < h) : vanSlykeAcidPair Ka Ca h = (Real.log 10 / 4) * Ca ↔ h = Ka := by
  have hsum := (add_pos hh model.ka_pos).ne'
  have hscale : 0 < Real.log 10 / 4 * Ca := mul_pos (by positivity [log_ten_pos]) model.ca_pos
  rw [eq_comm, ← sub_eq_zero, capacity_gap hsum]
  simp [div_eq_zero_iff, hsum, hscale.ne', sub_eq_zero]

theorem pH_eq_pKa_iff {Ka h : ℝ} (hKa : 0 < Ka) (hh : 0 < h) :
    pH h = pKa Ka ↔ h = Ka := by
  change pH h = pH Ka ↔ _
  constructor
  · intro heq
    simpa only [hOfPH_pH hh, hOfPH_pH hKa] using congrArg hOfPH heq
  · rintro rfl
    rfl

end

/-- Reverse channels for the acid pair (0, 1) and water pair (2, 3). -/
def acidWaterRev : Fin 4 → Fin 4 := ![1, 0, 3, 2]

/-- Species are H⁺, OH⁻, HA, A⁻. The complexes are HA, H⁺ + A⁻, the empty
complex (liquid water at unit activity), and H⁺ + OH⁻. Each complex labels
the channel leaving it. -/
def acidWaterNetwork : Kinetics.ReactionNetwork (Fin 4) (Fin 4) (Fin 4) where
  complexVec := ![![0, 0, 1, 0], ![1, 0, 0, 1], ![0, 0, 0, 0], ![1, 1, 0, 0]]
  source := id
  target := acidWaterRev

def acidWaterRates (kaf kar kwf kwr : ℝ) : Kinetics.Rates (Fin 4) :=
  ![kaf, kar, kwf, kwr]

/-- At a positive state, the four channel flux equalities reduce to the acid
dissociation law and the ionic product of water. -/
theorem acidWaterNetwork_detailedBalance_iff {kaf kar kwf kwr : ℝ} {x : Fin 4 → ℝ}
    (hkar : 0 < kar) (hkwr : 0 < kwr) (hx : Kinetics.IsPos x) :
    acidWaterNetwork.IsChannelDetailedBalanced acidWaterRev (acidWaterRates kaf kar kwf kwr) x ↔
      x 0 * x 3 = (kaf / kar) * x 2 ∧ x 0 * x 1 = kwf / kwr := by
  have flux : ∀ r : Fin 4, Kinetics.monomial (acidWaterNetwork.complexVec r) x =
      ![x 2, x 0 * x 3, 1, x 0 * x 1] r := by
    intro r
    fin_cases r <;> simp [Kinetics.monomial, acidWaterNetwork, Fin.prod_univ_four]
  have rev : Function.Involutive acidWaterRev := by intro r; fin_cases r <;> rfl
  rw [div_mul_eq_mul_div, eq_div_iff hkar.ne', eq_div_iff hkwr.ne']
  constructor
  · intro h
    have ha := (h.2.2 0).2.2
    have hw := (h.2.2 2).2.2
    simp only [flux] at ha hw
    change kaf * x 2 = kar * (x 0 * x 3) at ha
    change kwf * 1 = kwr * (x 0 * x 1) at hw
    constructor <;> linarith
  · rintro ⟨ha, hw⟩
    refine ⟨hx, rev, fun r => ⟨rfl, rev r, ?_⟩⟩
    simp only [flux]
    fin_cases r <;> simp [acidWaterNetwork, acidWaterRev, acidWaterRates] <;> linarith

theorem alpha_of_massAction_balance {Ka Ca h ha a : ℝ}
    (hKa : 0 < Ka) (hh : 0 < h)
    (heq : h * a = Ka * ha) (hmass : ha + a = Ca) :
    ha = Ca * alpha0 Ka h ∧ a = Ca * alpha1 Ka h := by
  subst Ca
  unfold alpha0 alpha1
  constructor <;> field_simp [(add_pos hh hKa).ne'] <;> linarith

theorem cbExactOfH_of_electroneutrality {kaf kar kwf kwr Ca Cb : ℝ} {x : Fin 4 → ℝ}
    (hkaf : 0 < kaf) (hkar : 0 < kar) (hkwr : 0 < kwr)
    (hdb : acidWaterNetwork.IsChannelDetailedBalanced acidWaterRev (acidWaterRates kaf kar kwf kwr) x)
    (hmass : x 2 + x 3 = Ca) (hcharge : x 0 + Cb = x 1 + x 3) :
    Cb = cbExactOfH (kaf / kar) (kwf / kwr) Ca (x 0) := by
  obtain ⟨ha, hw⟩ := (acidWaterNetwork_detailedBalance_iff hkar hkwr hdb.1).mp hdb
  have hh := hdb.1 0
  have hA := (alpha_of_massAction_balance (div_pos hkaf hkar) hh ha hmass).2
  apply (cbExactOfH_iff_chargeBalance ..).2
  rw [hcharge, ← hA, ← hw, mul_div_cancel_left₀ _ hh.ne']

theorem hendersonHasselbalch_of_species_equilibrium {Ka h ha a : ℝ}
    (hKa : 0 < Ka) (hh : 0 < h) (hha : 0 < ha) (ha_pos : 0 < a)
    (heq : h * a = Ka * ha) :
    pH h = pKa Ka + Real.logb 10 (a / ha) := by
  have hlog := congrArg (Real.logb 10) heq
  rw [Real.logb_mul hh.ne' ha_pos.ne', Real.logb_mul hKa.ne' hha.ne'] at hlog
  rw [Real.logb_div ha_pos.ne' hha.ne', pH, pKa]
  linarith

theorem ka_of_chemicalPotential_equilibrium {R T mu0H mu0A mu0HA h a ha : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hh : 0 < h) (ha_pos : 0 < a) (hha : 0 < ha)
    (hchem : (mu0H + R * T * Real.log h) + (mu0A + R * T * Real.log a) =
      mu0HA + R * T * Real.log ha) :
    h * a / ha = Real.exp (-((mu0H + mu0A - mu0HA) / (R * T))) := by
  rw [← Real.exp_log (div_pos (mul_pos hh ha_pos) hha)]
  congr 1
  rw [Real.log_div (mul_pos hh ha_pos).ne' hha.ne', Real.log_mul hh.ne' ha_pos.ne']
  field_simp [(mul_pos hR hT).ne']
  linarith

/-- The stoichiometric class fixes the acid pool and the charge compensated
by spectator ions. This propagates both balances from the prepared solution. -/
private theorem balances_of_compatibility {c x : Fin 4 → ℝ} {Ca Cb : ℝ}
    (hc : x - c ∈ acidWaterNetwork.stoichSubspace)
    (hmass : c 2 + c 3 = Ca) (hcharge : c 0 + Cb = c 1 + c 3) :
    x 2 + x 3 = Ca ∧ x 0 + Cb = x 1 + x 3 := by
  let preserved := fun v : Fin 4 → ℝ => v 2 + v 3 = 0 ∧ v 0 = v 1 + v 3
  have hinv : preserved (x - c) := by
    apply Submodule.span_induction (p := fun v _ => preserved v) _ _ _ _ hc
    · rintro _ ⟨r, rfl⟩
      fin_cases r <;> norm_num [preserved, Kinetics.ReactionNetwork.rxnVec,
        acidWaterNetwork, acidWaterRev]
    · simp [preserved]
    · rintro u v _ _ ⟨hum, huq⟩ ⟨hvm, hvq⟩
      dsimp [preserved] at *
      constructor <;> linarith
    · rintro t u _ ⟨hum, huq⟩
      simp [preserved, ← mul_add, hum, huq]
  obtain ⟨hm, hq⟩ := hinv
  dsimp at hm hq
  constructor <;> linarith

/-- Clearing the two positive denominators introduces no extra positive roots. -/
private theorem cbExactOfH_eq_iff_proton_cubic {Ka Kw Ca h Cb : ℝ}
    (hKa : 0 < Ka) (hh : 0 < h) :
    cbExactOfH Ka Kw Ca h = Cb ↔
      h ^ 3 + (Ka + Cb) * h ^ 2 + (Ka * (Cb - Ca) - Kw) * h - Ka * Kw = 0 := by
  unfold cbExactOfH alpha1
  field_simp [hh.ne', (add_pos hh hKa).ne']
  constructor <;> intro eqn <;> linarith

/-- Along any pH-indexed family of detailed-balanced, electroneutral solutions
with fixed analytical acid concentration, the titrant slope is the full buffer capacity. -/
private theorem bufferCapacity_of_equilibria {kaf kar kwf kwr Ca : ℝ}
    {x : ℝ → Fin 4 → ℝ} {Cb : ℝ → ℝ}
    (hkaf : 0 < kaf) (hkar : 0 < kar) (hkwr : 0 < kwr)
    (hdb : ∀ p, acidWaterNetwork.IsChannelDetailedBalanced acidWaterRev
      (acidWaterRates kaf kar kwf kwr) (x p))
    (hh : ∀ p, x p 0 = hOfPH p) (hmass : ∀ p, x p 2 + x p 3 = Ca)
    (hcharge : ∀ p, x p 0 + Cb p = x p 1 + x p 3) (p : ℝ) :
    HasDerivAt Cb (vanSlykeFull (kaf / kar) (kwf / kwr) Ca (x p 0)) p := by
  have heq : Cb = cbExactOfPH (kaf / kar) (kwf / kwr) Ca := by
    funext q
    simpa only [cbExactOfPH, hh] using
      cbExactOfH_of_electroneutrality hkaf hkar hkwr (hdb q) (hmass q) (hcharge q)
  rw [heq, hh]
  exact hasDerivAt_cbExactOfPH (div_pos hkaf hkar) _ _ _

theorem existsUnique_equilibrium_H_of_cb {Ka Kw Ca : ℝ}
    (model : ModelAssumptions Ka Ca) (hKw : 0 < Kw) (Cb : ℝ) :
    ∃! h : ℝ, 0 < h ∧ cbExactOfH Ka Kw Ca h = Cb := by
  -- At h = u the free proton term dominates; at h = Kw/u hydroxide dominates.
  let u := 1 + Kw + Ca + |Cb|
  have hCa := model.ca_pos
  have hu : 0 < u := by dsimp [u]; positivity
  have hsmall : 0 < Kw / u := div_pos hKw hu
  have hone : Kw / u ≤ 1 := (div_le_one hu).2 (by dsimp [u]; linarith [abs_nonneg Cb])
  have upper : cbExactOfH Ka Kw Ca u ≤ Cb := by
    have hf : alpha1 Ka u ≤ 1 := (div_le_one (add_pos hu model.ka_pos)).2 (by linarith)
    unfold cbExactOfH
    have := mul_le_mul_of_nonneg_left hf hCa.le
    dsimp [u] at *
    linarith [neg_abs_le Cb]
  have lower : Cb ≤ cbExactOfH Ka Kw Ca (Kw / u) := by
    have hf : 0 < alpha1 Ka (Kw / u) := div_pos model.ka_pos (add_pos hsmall model.ka_pos)
    unfold cbExactOfH
    rw [div_div_cancel₀ hKw.ne']
    dsimp [u] at *
    linarith [mul_pos hCa hf, le_abs_self Cb]
  have hc : Continuous (cbExactOfPH Ka Kw Ca) :=
    continuous_iff_continuousAt.mpr fun p =>
      (hasDerivAt_cbExactOfPH model.ka_pos Kw Ca p).continuousAt
  obtain ⟨p, hp⟩ := intermediate_value_univ (pH u) (pH (Kw / u)) hc
    (show Cb ∈ Set.Icc _ _ by
      simpa only [Set.mem_Icc, cbExactOfPH, hOfPH_pH hu, hOfPH_pH hsmall] using And.intro upper lower)
  refine ⟨hOfPH p, ⟨hOfPH_pos p, hp⟩, ?_⟩
  rintro h ⟨hh, heq⟩
  have hpH : pH h = p := (strictMono_cbExactOfPH model hKw).injective (by
    simpa only [cbExactOfPH, hOfPH_pH hh] using heq.trans hp.symm)
  rw [← hpH, hOfPH_pH hh]

/-- Unit rates and unit species activities realize both flux balances, an
analytical acid concentration of two, and a titrant concentration of one. -/
theorem firstPrinciples_acidBase_witness :
    ∃ x : Fin 4 → ℝ, x = ![1, 1, 1, 1] ∧
      acidWaterNetwork.IsChannelDetailedBalanced acidWaterRev (acidWaterRates 1 1 1 1) x ∧
      x 2 + x 3 = 2 ∧ x 0 + 1 = x 1 + x 3 ∧ pH (x 0) = 0 ∧ pKa 1 = 0 := by
  refine ⟨fun _ => 1, ?_, ?_, ?_⟩
  · funext i; fin_cases i <;> rfl
  · apply (acidWaterNetwork_detailedBalance_iff (by norm_num) (by norm_num) (fun _ => zero_lt_one)).2
    norm_num
  · norm_num [pH, pKa]

end
end ChemPaperLib.AnalyticalChemistry.AcidBase
