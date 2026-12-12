import ChemPaperLib.Electrochemistry.TafelIdentifiability.Foundations
import ChemPaperLib.Electrochemistry.TafelIdentifiability.VHModel
import ChemPaperLib.Electrochemistry.TafelIdentifiability.ECModel
import ChemPaperLib.Electrochemistry.TafelIdentifiability.VTModel
import ChemPaperLib.Electrochemistry.TafelIdentifiability.FrumkinModel
import ChemPaperLib.Electrochemistry.TafelIdentifiability.MultistepModel
import ChemPaperLib.Electrochemistry.TafelIdentifiability.AssumptionLedger
import ChemPaperLib.Electrochemistry.TafelIdentifiability.NonUniqueness
import ChemPaperLib.Electrochemistry.TafelIdentifiability.EvidenceBounds

namespace ChemPaperLib.Electrochemistry.TafelIdentifiability

open Foundations VHModel ECModel VTModel FrumkinModel MultistepModel NonUniqueness EvidenceBounds Filter
open scoped Topology

noncomputable section

structure ModelAssumptions where
  f : ℝ
  c : ℝ
  M : ℝ
  g : ℝ
  f_pos : 0 < f
  c_pos : 0 < c
  M_gt_one : 1 < M
  g_pos : 0 < g

-- After division by the common forward exponential, the remaining current
-- factor is a smooth rational function of exp(-fη), positive at zero.
private theorem growth_of_exp_factor {f b : ℝ} (hf : 0 < f) (hb : 0 < b)
    {R j : ℝ → ℝ} (hR : ContDiffAt ℝ 1 R 0) (hp : 0 < R 0)
    (hj : ∀ η, j η = bvForward 1 b f η * R (Real.exp (-f * η))) :
    ElectrochemicalGrowth f j b := by
  let t := fun η : ℝ => Real.exp (-f * η)
  have ht : Tendsto t atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hf))
  have hRt := hR.continuousAt.tendsto.comp ht
  have hDt := (hR.derivWithin (m := 0) (by simp)).continuousAt.tendsto.comp ht
  have hzero := ((hDt.mul (ht.const_mul (-f))).div hRt hp.ne').const_mul (1 / f)
  have hα : Tendsto (apparentAlpha f (fun η => R (t η))) atTop (𝓝 0) := by
    apply Tendsto.congr' _ (by simpa using hzero)
    filter_upwards [ht.eventually (hR.eventually (by simp))] with η h
    have hd := h.differentiableAt (by decide)
    have hdt := ((hasDerivAt_const_mul (x := η) (-f)).exp)
    rw [apparentAlpha_eq_of_hasDerivAt (j := fun z => R (t z)) (hd.hasDerivAt.comp η hdt)]
    dsimp [t]
    ring
  have he : Tendsto (bvForward 1 b f) atTop atTop := by
    change Tendsto (fun x : ℝ => 1 * Real.exp (b * f * x)) atTop atTop
    simpa only [one_mul, Function.comp_def, id_eq] using Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop (mul_pos hb hf))
  refine ⟨?_, (he.atTop_mul_pos hp hRt).congr (fun η => (hj η).symm), hb⟩
  apply Tendsto.congr' _ (by simpa only [add_zero] using hα.const_add b)
  filter_upwards [ht.eventually (hR.eventually (by simp)), hRt.eventually_const_lt hp] with η hd hpos
  rw [apparentAlpha_eq_of_eq_fun hj, apparentAlpha_mul (j := bvForward 1 b f) (k := fun z => R (t z))
    ((hasDerivAt_const_mul (x := η) (b * f)).exp.const_mul 1)
    ((hd.differentiableAt (by decide)).hasDerivAt.comp η (hasDerivAt_const_mul (-f)).exp)
    (bvForward_pos one_pos _ _ _) hpos, apparentAlpha_bvForward one_pos hf]

private def dualityFactor (M c t : ℝ) :=
  2 * M * (c ^ 2 - t ^ 2) / (c * (1 + M) + 2 * Real.sqrt M * t)

private theorem duality_current_factored {f M c : ℝ} (hf : 0 < f) (hM : 1 < M) (hc : 0 < c)
    (η : ℝ) : vhSteadyCurrent (vhDualityVolmer f M hf hM) c η =
      bvForward 1 (1/2) f η * dualityFactor M c (Real.exp (-f * η)) := by
  let E := Real.exp (1/2 * f * η)
  let t := Real.exp (-f * η)
  have hrev : Real.exp (-(1 - 1/2) * f * η) = E * t := by
    dsimp [E, t]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [vhSteadyCurrent_eq_closed_form _ hc]
  simp only [vhDualityVolmer, vhK1p, vhK1m, vhK2p, vhK2m, bvForward, bvReverse, one_mul, hrev]
  change 2 * (c ^ 2 * E * (M * E) - (Real.sqrt M * (E * t)) * (Real.sqrt M * (E * t))) /
    (c * E + Real.sqrt M * (E * t) + c * (M * E) + Real.sqrt M * (E * t)) = E * dualityFactor M c t
  have hE : 0 < E := Real.exp_pos _
  have ht : 0 < t := Real.exp_pos _
  have hm : 0 < M := by linarith
  have hs := Real.sqrt_pos.2 hm
  rw [show Real.sqrt M * (E * t) * (Real.sqrt M * (E * t)) = M * (E * t) ^ 2 by
    calc
      _ = Real.sqrt M ^ 2 * (E * t) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hm.le]]
  unfold dualityFactor
  field_simp
  ring

private theorem duality_volmer_growth {f M c : ℝ} (hf : 0 < f) (hM : 1 < M) (hc : 0 < c) :
    ElectrochemicalGrowth f (vhSteadyCurrent (vhDualityVolmer f M hf hM) c) (1/2) := by
  have hm : 0 < M := by linarith
  have hd : 0 < c * (1 + M) := by positivity
  apply growth_of_exp_factor (R := dualityFactor M c) hf (by norm_num)
  · unfold dualityFactor
    fun_prop (disch := simpa using hd.ne')
  · simpa [dualityFactor] using div_pos (mul_pos (by positivity : 0 < 2 * M) (sq_pos_of_pos hc)) hd
  exact duality_current_factored hf hM hc

private theorem duality_order_limit {f M : ℝ} (hf : 0 < f) (hM : 1 < M) :
    Tendsto (reactionOrder (vhSteadyCurrent (vhDualityVolmer f M hf hM)) 1) atTop (𝓝 1) := by
  let d := fun t => 1 * (1 + M) + 2 * Real.sqrt M * t
  let n := fun t : ℝ => 2 * M * (1 ^ 2 - t ^ 2)
  let dn := 2 * M * (2 * (1 : ℝ) ^ 1)
  let ratio := fun t => ((dn * d t - n t * (1 + M)) / (d t) ^ 2) / dualityFactor M 1 t
  have hm : 0 < M := by linarith
  have hsum : 0 < 1 + M := by linarith
  have hd : d 0 ≠ 0 := by simpa [d] using hsum.ne'
  have hR : dualityFactor M 1 0 ≠ 0 := by simp [dualityFactor, hm.ne', hsum.ne']
  have hcont : ContinuousAt ratio 0 := by
    unfold ratio dualityFactor d n
    fun_prop (disch := first | exact hR | simpa [d] using hd | positivity)
  have hval : ratio 0 = 1 := by
    dsimp [ratio, n, d, dn, dualityFactor]
    field_simp
    ring
  have ht : Tendsto (fun η : ℝ => Real.exp (-f * η)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hf))
  have hlim := hcont.tendsto.comp ht
  rw [hval] at hlim
  apply hlim.congr
  intro η
  let t := Real.exp (-f * η)
  let E := bvForward 1 (1/2) f η
  have hE : E ≠ 0 := (bvForward_pos one_pos _ _ _).ne'
  have hden : d t ≠ 0 := by dsimp [d, t]; positivity
  have hnum := (((hasDerivAt_pow 2 (1 : ℝ)).sub_const (t ^ 2)).const_mul (2 * M))
  have hden' := ((hasDerivAt_id' (1 : ℝ)).mul_const (1 + M)).add_const (2 * Real.sqrt M * t)
  have hder := ((hnum.fun_div hden' hden).const_mul E)
  have he : (fun c => vhSteadyCurrent (vhDualityVolmer f M hf hM) c η) =ᶠ[𝓝 1]
      (fun c => E * dualityFactor M c t) :=
    (lt_mem_nhds one_pos).mono (fun _ hc => duality_current_factored hf hM hc η)
  have hd' : deriv (fun c => E * dualityFactor M c t) 1 =
      E * ((dn * d t - n t * (1 + M)) / d t ^ 2) := by
    simpa [dn, d, n, dualityFactor] using hder.deriv
  rw [reactionOrder, he.deriv_eq, hd', duality_current_factored hf hM one_pos η]
  change ratio t = 1 * (E * _) / (E * dualityFactor M 1 t)
  rw [one_mul, mul_div_mul_left _ _ hE]

/-- The reversible pair has identical polarization observables at every positive
concentration. Coverage separates the pair even at equilibrium, where the
total Lean derivative ratios have no logarithmic-current interpretation. -/
theorem vh_duality_breaks_only_with_coverage (f M : ℝ) (hf : 0 < f) (hM : 1 < M) :
    let v := vhDualityVolmer f M hf hM
    let h := vhDualityHeyrovskySat f M hf hM
    v.ThermodynamicallyConsistent 1 ∧ h.ThermodynamicallyConsistent 1 ∧
    (∀ η > 0, 0 < vhSteadyCurrent v 1 η ∧
      apparentAlpha f (vhSteadyCurrent v 1) η = apparentAlpha f (vhSteadyCurrent h 1) η) ∧
    ∀ c > 0, ElectrochemicalGrowth f (vhSteadyCurrent v c) (1/2) ∧
      ElectrochemicalGrowth f (vhSteadyCurrent h c) (1/2) ∧
      ∀ η, vhSteadyCurrent v c η = vhSteadyCurrent h c η ∧
        apparentAlpha f (vhSteadyCurrent v c) η = apparentAlpha f (vhSteadyCurrent h c) η ∧
        reactionOrder (vhSteadyCurrent v) c η = reactionOrder (vhSteadyCurrent h) c η ∧
        vhSteadyTheta v c η + vhSteadyTheta h c η = 1 ∧
        vhSteadyTheta v c η < 1/2 ∧ 1/2 < vhSteadyTheta h c η := by
  have heq := vhDuality_current_eq f M hf hM
  refine ⟨vhDualityVolmer_consistent .., vhDualityHeyrovskySat_consistent ..,
    fun _ hη => ⟨vhSteadyCurrent_pos_of_eta_pos _ (vhDualityVolmer_consistent ..) hη,
      vhDuality_apparentAlpha_eq f M hf hM 1 one_pos _⟩, ?_⟩
  intro c hc
  have hg := duality_volmer_growth hf hM hc
  refine ⟨hg, (funext (heq c hc)) ▸ hg, ?_⟩
  intro η
  obtain ⟨ha, ho⟩ := equal_2d_currents_indistinguishable_by_alpha_and_order heq f hc η
  have hs := vhDuality_theta_sum_one f M hf hM c hc η
  obtain ⟨hl, hu, _⟩ := coverage_separates_complementary_regimes hs
    (vhDuality_theta_strict_separation f M hf hM c hc η).1
  exact ⟨heq c hc η, ha, ho, hs, hl, hu⟩

/-- At half coverage, the two repulsive models attain α = 1. Ideal EC
approaches this value. Its adsorption scan uses the equilibrium constant of
its reversible E step, while its reaction order uses the operating current. -/
theorem sixty_mV_degeneracy_resolution (e : ECParams) (p : FrumkinParams) {c kT k2p0 : ℝ}
    (hc : 0 < c) (hT : 0 < kT) (hk : 0 < k2p0) (hg : 0 < p.g) (hγ : p.γ = 1/2) :
    let η := (p.g / 2 - Real.log (c * p.K0)) / p.f
    let vt := frumkinVTCurrent p kT
    let vh := frumkinVHCurrent p k2p0 (1/2)
    let ideal : FrumkinParams := ⟨e.k1p0 / e.k1m0, 0, 0, e.f, div_pos e.k1p0_pos e.k1m0_pos,
      by norm_num, by norm_num, e.f_pos⟩
    apparentAlpha p.f (vt c) η = 1 ∧ apparentAlpha p.f (vh c) η = 1 ∧
    (∀ ε > 0, CollisionWithin e.f 1 ε .ecChemicalRDSQELow .temkinVTIntermediate) ∧
    reactionOrder vh c η = 3/2 ∧ reactionOrder vt c η = 1 ∧
    (∀ x, reactionOrder (ecIrrev2Current e) c x < reactionOrder vt c η) ∧
    reactionOrder vt c η < reactionOrder vh c η ∧
    ElectrochemicalGrowth p.f (vh c) (1/2) ∧ ChemicalPlateau e.f (ecIrrev2Current e c) e.kc ∧
    ChemicalPlateau p.f (vt c) (2 * kT * Real.exp (2 * p.γ * p.g)) ∧
    IsGreatest (Set.range (fun x => (1 / ideal.f) * deriv (frumkinTheta ideal c) x)) (1/4) ∧
    IsGreatest (Set.range (fun x => (1 / p.f) * deriv (frumkinTheta p c) x)) (1 / (4 + p.g)) ∧
    1 / (4 + p.g) < 1/4 := by
  dsimp only
  have ht := frumkinTheta_eq_half_at p c
  obtain ⟨_, haT, haH⟩ := frumkin_alpha_half_coverage_symmetric p c _ (1/2) one_pos hT hk hc ht hγ
  obtain ⟨hoH, hoT, hoE⟩ := reactionOrder_separates_temkinVH_from_ec_and_temkinVT p hk hT hc ht hγ
  refine ⟨haT, haH.trans (by norm_num), fun _ hε => approx_60_ec_vs_temkinVT e.f_pos hε, hoH, hoT,
    fun x => (hoE e c hc x).trans_eq hoT.symm, by rw [hoT, hoH]; norm_num, ?_, ?_, ?_,
    equilibrium_peak_separates_langmuir_from_repulsive_frumkin _ p hc rfl hg⟩
  · exact ⟨apparentAlpha_frumkinVHCurrent_tendsto_beta p c _ hk hc,
      frumkinVHCurrent_tendsto_atTop p c hk (by norm_num) hc, by norm_num⟩
  · exact ⟨apparentAlpha_ecIrrev2Current_tendsto_zero e hc, ecIrrev2Current_tendsto_plateau e hc,
      e.kc_pos⟩
  · exact ⟨apparentAlpha_frumkinVTCurrent_tendsto_zero p c hT, frumkinVTCurrent_tendsto_plateau p c kT,
      by positivity⟩

private theorem vtQE_plateau {kT K c f : ℝ} (hT : 0 < kT) (hK : 0 < K) (hc : 0 < c) (hf : 0 < f) :
    ChemicalPlateau f (vtQECurrent kT K c f) (2 * kT) := by
  have he := (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hf)).const_mul_atTop hK
  have ht : Tendsto (vtQETheta K c f) atTop (𝓝 1) := by
    apply ((ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_tendsto_one hc).comp he).congr
    intro x
    simp [vtQETheta, ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.coverage, mul_comm c]
  refine ⟨?_, ?_, by positivity⟩
  · have ha := ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).const_mul 2
    simpa only [sub_self, mul_zero] using ha.congr (fun η => (apparentAlpha_vtQECurrent hc η hT hK hf).symm)
  · change Tendsto (fun x => 2 * kT * vtQETheta K c f x ^ 2) atTop (𝓝 (2 * kT))
    simpa only [one_pow, mul_one] using (ht.pow 2).const_mul (2 * kT)

/-- The finite 40 mV/dec witnesses separate on a high-potential scan.
The same strict ordering applies to general VH and coupled VT kinetic currents. -/
theorem forty_mV_degeneracy_resolution (v : VHParams) (t : VTParams) {c : ℝ} (hc : 0 < c) :
    let w := vhCollisionParams v.f_pos
    let j := vtQECurrent 1 (1/3) 1 v.f
    (AtAlpha v.f (vhIrrev2Current w 1) 0 (3/2) ∧ AtAlpha v.f j 0 (3/2) ∧
      ∀ᶠ η in atTop, apparentAlpha v.f j η < apparentAlpha v.f (vhIrrev2Current w 1) η ∧
        j η < vhIrrev2Current w 1 η) ∧
    ElectrochemicalGrowth v.f (vhIrrev2Current v c) (min v.β1 v.β2) ∧
    ChemicalPlateau t.f (vtSteadyCurrent t c) (2 * t.kT) ∧
    ∀ᶠ η in atTop, apparentAlpha t.f (vtSteadyCurrent t c) η < apparentAlpha v.f (vhIrrev2Current v c) η ∧
      vtSteadyCurrent t c η < vhIrrev2Current v c η := by
  have growth (p : VHParams) {z : ℝ} (hz : 0 < z) :
      ElectrochemicalGrowth p.f (vhIrrev2Current p z) (min p.β1 p.β2) :=
    ⟨apparentAlpha_vhIrrev2Current_tendsto_atTop p hz, vhIrrev2Current_tendsto_atTop p hz,
      lt_min p.β1_pos p.β2_pos⟩
  have plateau : ChemicalPlateau t.f (vtSteadyCurrent t c) (2 * t.kT) :=
    ⟨apparentAlpha_vtSteadyCurrent_tendsto_zero t hc, vtSteadyCurrent_tendsto_plateau t hc,
      mul_pos (by norm_num) t.kT_pos⟩
  obtain ⟨hT, _, hV, _⟩ := exact_40_three_way_collision v.f_pos
  exact ⟨⟨hV, hT, (highEta_eventually_separates_kinetic_currents
    (vtQE_plateau one_pos (by norm_num : (0:ℝ) < 1/3) one_pos v.f_pos)
    (growth (vhCollisionParams v.f_pos) one_pos)).2⟩, growth v hc, plateau,
    (highEta_eventually_separates_kinetic_currents plateau (growth v hc)).2⟩

-- At fixed potential, the reversible VH current is 2(Ac²-B)/(Sc+D).
-- Logarithmic differentiation gives order 2Ac²/(Ac²-B) - Sc/(Sc+D).
private theorem vh_forward_order_gt_one (p : VHParams) {c η : ℝ} (hc : 0 < c)
    (hj : 0 < vhSteadyCurrent p c η) : 1 < reactionOrder (vhSteadyCurrent p) c η := by
  let A := vhK1p p η * vhK2p p η
  let B := vhK1m p η * vhK2m p η
  let S := vhK1p p η + vhK2p p η
  let D := vhK1m p η + vhK2m p η
  let N := fun z : ℝ => A * z ^ 2 - B
  let Q := fun z : ℝ => S * z + D
  have hS := add_pos (vhK1p_pos p η) (vhK2p_pos p η)
  have hD := add_pos (vhK1m_pos p η) (vhK2m_pos p η)
  have hB := mul_pos (vhK1m_pos p η) (vhK2m_pos p η)
  have hQ : 0 < Q c := add_pos (mul_pos hS hc) hD
  have he {z : ℝ} (hz : 0 < z) : vhSteadyCurrent p z η = 2 * N z / Q z := by
    rw [vhSteadyCurrent_eq_closed_form p hz]
    dsimp [N, Q, A, B, S, D]
    ring
  have hN : 0 < N c := by
    rw [he hc] at hj
    exact (mul_pos_iff_of_pos_left (by norm_num : (0:ℝ) < 2)).mp ((div_pos_iff_of_pos_right hQ).mp hj)
  have hlocal : (fun z => vhSteadyCurrent p z η) =ᶠ[𝓝 c] (fun z => 2 * N z / Q z) :=
    (lt_mem_nhds hc).mono (fun _ hz => he hz)
  have hn : HasDerivAt N (2 * A * c) c := by
    convert (((hasDerivAt_pow 2 c).const_mul A).sub_const B) using 1
    ring
  have hq : HasDerivAt Q S c := (hasDerivAt_const_mul S).add_const D
  have hdiff := ((hn.const_mul 2).fun_div hq hQ.ne').deriv
  rw [reactionOrder, hlocal.deriv_eq, hdiff, he hc]
  have hform : c * ((2 * (2 * A * c) * Q c - 2 * N c * S) / Q c ^ 2) / (2 * N c / Q c) =
      2 * (A * c ^ 2 / N c) - S * c / Q c := by field_simp
  rw [hform]
  have hratio : 1 < A * c ^ 2 / N c := (one_lt_div hN).2 (sub_lt_self _ hB)
  have hfrac : S * c / Q c < 1 := (div_lt_one hQ).2 (lt_add_of_pos_right _ hD)
  linarith

/-- Half-covered Temkin EC separates from each member of the reversible VH
pair by reaction order on the forward branch and by high-potential behavior.
Operando coverage distinguishes the two VH members at the same potential. -/
theorem one_twenty_mV_degeneracy_resolution (p : FrumkinParams) {c kc M : ℝ}
    (hc : 0 < c) (hk : 0 < kc) (hM : 1 < M) (hγ : p.γ = 1/2) :
    let η := (p.g / 2 - Real.log (c * p.K0)) / p.f
    let ec := frumkinECCurrent p kc
    let v := vhDualityVolmer p.f M p.f_pos hM
    let h := vhDualityHeyrovskySat p.f M p.f_pos hM
    apparentAlpha p.f (ec c) η = 1/2 ∧ reactionOrder ec c η = 1/2 ∧
    ChemicalPlateau p.f (ec c) (kc * Real.exp (p.γ * p.g)) ∧
    ElectrochemicalGrowth p.f (vhSteadyCurrent v c) (1/2) ∧
    ElectrochemicalGrowth p.f (vhSteadyCurrent h c) (1/2) ∧
    ∀ x, (0 < vhSteadyCurrent v c x →
        1 < reactionOrder (vhSteadyCurrent v) c x ∧ 1 < reactionOrder (vhSteadyCurrent h) c x) ∧
      vhSteadyTheta v c x < 1/2 ∧ 1/2 < vhSteadyTheta h c x := by
  have ht := frumkinTheta_eq_half_at p c
  have ha := (frumkin_alpha_half_coverage_symmetric p c _ (1/2) hk one_pos one_pos hc ht hγ).1
  have ho := (reactionOrder_separates_temkinEC_from_vh_irrev2 p hk hc ht hγ).1
  obtain ⟨_, _, _, hall⟩ := vh_duality_breaks_only_with_coverage p.f M p.f_pos hM
  obtain ⟨hv, hh, hscan⟩ := hall c hc
  refine ⟨ha, ho, ⟨apparentAlpha_frumkinECCurrent_tendsto_zero p c hk,
    frumkinECCurrent_tendsto_plateau p c kc, mul_pos hk (Real.exp_pos _)⟩, hv, hh, ?_⟩
  intro x
  obtain ⟨_, _, horder, _, hl, hu⟩ := hscan x
  refine ⟨?_, hl, hu⟩
  intro hj
  have hv' := vh_forward_order_gt_one _ hc hj
  exact ⟨hv', hv'.trans_eq horder⟩

/-- Finite-precision non-identifiability at all four cardinal slopes coexists
with strict upper bounds for forward BV, irreversible EC/VH, coupled VT,
and a two-state multistep pre-equilibrium. -/
theorem tafel_evidence_summary {f : ℝ} (hf : 0 < f) :
    (∀ ε > 0, ∀ α ∈ ({1/2, 1, 3/2, 2} : Finset ℝ), ∃ u v : MechanismWitness f,
      u.kind ≠ v.kind ∧ |apparentAlpha f u.current u.η - α| < ε ∧
        |apparentAlpha f v.current v.η - α| < ε) ∧
    (∀ (α η : ℝ), 1 ≤ α →
      (∀ k β : ℝ, 0 < k → 0 < β → β < 1 → α ≠ apparentAlpha f (bvForward k β f) η) ∧
      ∀ (e : ECParams) (c : ℝ), 0 < c → α ≠ apparentAlpha e.f (ecIrrev2Current e c) η) ∧
    (∀ (α η c : ℝ), 2 ≤ α → 0 < c →
      (∀ v : VHParams, α ≠ apparentAlpha v.f (vhIrrev2Current v c) η) ∧
      ∀ t : VTParams, α ≠ apparentAlpha t.f (vtSteadyCurrent t c) η) ∧
    ∀ (p : TwoStateMultistepQEParams) (c : ℝ), 0 < c → ∀ η,
      apparentAlpha p.f (twoStateMultistepCurrent p c) η < (p.q * p.np + p.nr : ℝ) := by
  refine ⟨fun _ hε => cardinal_tafel_non_identifiable hf hε, ?_, ?_,
    fun p _ hc η => twoStateMultistep_stoich_lower_bound p hc η⟩
  · intro α η hα
    refine ⟨?_, fun e _ hc => falsify_ecIrrev2_of_alpha_ge_one hα e hc η⟩
    intro k β hk _ hβ
    exact ((singleStepBVForward_alpha_bounds (η := η) hk hf (le_refl β) (le_refl β) hβ).2.2.trans_le hα).ne'
  · exact fun _ η _ hα hc => ⟨fun v => falsify_vhIrrev2_of_alpha_ge_two hα v hc η,
      fun t => falsify_vtSteady_of_alpha_ge_two hα t hc η⟩

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    let pair := vhDualityPair M.f M.M M.f_pos M.M_gt_one
    0 < decadeVoltage M.f ∧ pair.1.ThermodynamicallyConsistent 1 ∧
    pair.2.ThermodynamicallyConsistent 1 ∧
    (∀ η, vhSteadyCurrent pair.1 M.c η = vhSteadyCurrent pair.2 M.c η ∧
      vhSteadyTheta pair.1 M.c η < 1/2 ∧ 1/2 < vhSteadyTheta pair.2 M.c η) ∧
    1 / (4 + M.g) < 1/4 ∧
    ∀ ε > 0, ∀ α ∈ ({1/2, 1, 3/2, 2} : Finset ℝ), ∃ u v : MechanismWitness M.f,
      u.kind ≠ v.kind ∧ |apparentAlpha M.f u.current u.η - α| < ε ∧
        |apparentAlpha M.f v.current v.η - α| < ε := by
  obtain ⟨hv, hh, _, hall⟩ := vh_duality_breaks_only_with_coverage M.f M.M M.f_pos M.M_gt_one
  refine ⟨decadeVoltage_pos M.f_pos, hv, hh, ?_,
    one_div_lt_one_div_of_lt (by norm_num) (lt_add_of_pos_right _ M.g_pos),
    (tafel_evidence_summary M.f_pos).1⟩
  intro η
  obtain ⟨heq, _, _, _, hl, hu⟩ := (hall M.c M.c_pos).2.2 η
  exact ⟨heq, hl, hu⟩

inductive BenchmarkRegime
  | volmerRDSLow | heyrovskySat | vhQELow | ecQELow | vtQELow | temkinEC | temkinVH | temkinVT

section
/-- Equality and finiteness of the benchmark labels are used only inside this
file; both instances are `local` so that importers cannot rely on them. -/
local instance decidableEqBenchmarkRegime : DecidableEq BenchmarkRegime := by
  intro a b
  cases a <;> cases b <;> first
    | exact isTrue rfl
    | exact isFalse (fun h => nomatch h)

local instance fintypeBenchmarkRegime : Fintype BenchmarkRegime where
  elems := {.volmerRDSLow, .heyrovskySat, .vhQELow, .ecQELow, .vtQELow, .temkinEC, .temkinVH, .temkinVT}
  complete r := by cases r <;> decide
end

structure RealObservables where
  nominalAlpha : ℝ
  nominalOrder : ℝ
  highEtaAlphaLimit : ℝ
  nominalCoverage : ℝ
  eqDerivPeak : ℝ

def benchmarkObservables (M : ModelAssumptions) : BenchmarkRegime → RealObservables
  | .volmerRDSLow => ⟨1/2, 1, 1/2, 1/(M.M + 1), 1/4⟩
  | .heyrovskySat => ⟨1/2, 1, 1/2, M.M/(M.M + 1), 1/4⟩
  | .vhQELow      => ⟨3/2, 2, 1/2, 0, 1/4⟩
  | .ecQELow      => ⟨1, 1, 0, 0, 1/4⟩
  | .vtQELow      => ⟨2, 2, 0, 0, 1/4⟩
  | .temkinEC     => ⟨1/2, 1/2, 0, 1/2, 1/(4 + M.g)⟩
  | .temkinVH     => ⟨1, 3/2, 1/2, 1/2, 1/(4 + M.g)⟩
  | .temkinVT     => ⟨1, 1, 0, 1/2, 1/(4 + M.g)⟩

/-- A kinetic scan and the separate equilibrium adsorption isotherm for its first step.
The nominal sample can be a potential limit or a specified finite potential. -/
structure BenchmarkScan where
  current : ℝ → ℝ → ℝ
  coverage : ℝ → ℝ → ℝ
  concentration : ℝ
  nominal : Filter ℝ
  equilibrium : FrumkinParams

private def benchmarkIdeal (M : ModelAssumptions) (K : ℝ) (hK : 0 < K) : FrumkinParams :=
  ⟨K, 0, 1/2, M.f, hK, by norm_num, by constructor <;> norm_num, M.f_pos⟩

private def benchmarkRepulsive (M : ModelAssumptions) : FrumkinParams :=
  ⟨1, M.g, 1/2, M.f, one_pos, by linarith [M.g_pos], by constructor <;> norm_num, M.f_pos⟩

private def benchmarkVH (M : ModelAssumptions) : VHParams :=
  ⟨1, 1, 1, 1, 1/2, 1/2, M.f, one_pos, one_pos, one_pos, one_pos,
    by norm_num, by norm_num, by norm_num, by norm_num, M.f_pos⟩

private def dualityScan (M : ModelAssumptions) (v : VHParams) : BenchmarkScan :=
  ⟨vhSteadyCurrent v, vhSteadyTheta v, 1, atTop,
    benchmarkIdeal M (v.k1p0 / v.k1m0) (div_pos v.k1p0_pos v.k1m0_pos)⟩

private def temkinScan (M : ModelAssumptions) (j : ℝ → ℝ → ℝ) : BenchmarkScan :=
  let p := benchmarkRepulsive M
  ⟨j, frumkinTheta p, M.c, pure ((p.g / 2 - Real.log (M.c * p.K0)) / p.f), p⟩

/-- The dual pair uses unit reference concentration. The three low-coverage scans
approach their dilute adsorbate limit at fixed positive concentration. -/
def benchmarkScan (M : ModelAssumptions) : BenchmarkRegime → BenchmarkScan
  | .volmerRDSLow => dualityScan M (vhDualityVolmer M.f M.M M.f_pos M.M_gt_one)
  | .heyrovskySat => dualityScan M (vhDualityHeyrovskySat M.f M.M M.f_pos M.M_gt_one)
  | .vhQELow => ⟨vhIrrev2Current (benchmarkVH M), vhIrrev2Theta (benchmarkVH M),
      M.c, atBot, benchmarkIdeal M 1 one_pos⟩
  | .ecQELow =>
    let e := ecCollisionParams M.f_pos 1 one_pos
    ⟨ecIrrev2Current e, ecIrrev2Theta e, M.c, atBot, benchmarkIdeal M 1 one_pos⟩
  | .vtQELow => ⟨fun c η => vtQECurrent 1 1 c M.f η, fun c η => vtQETheta 1 c M.f η,
      M.c, atBot, benchmarkIdeal M 1 one_pos⟩
  | .temkinEC => temkinScan M (frumkinECCurrent (benchmarkRepulsive M) 1)
  | .temkinVH => temkinScan M (frumkinVHCurrent (benchmarkRepulsive M) 1 (1/2))
  | .temkinVT => temkinScan M (frumkinVTCurrent (benchmarkRepulsive M) 1)

/-- At negative driving potential the reverse rate dominates both forward rates.
Multiplying each rate fraction by exp(fη/2) gives a regular expression at zero. -/
private theorem low_vh_scan (M : ModelAssumptions) :
    let v := benchmarkVH M
    Tendsto (apparentAlpha M.f (vhIrrev2Current v M.c)) atBot (𝓝 (3/2)) ∧
    Tendsto (reactionOrder (vhIrrev2Current v) M.c) atBot (𝓝 2) ∧
    Tendsto (vhIrrev2Theta v M.c) atBot (𝓝 0) := by
  let v := benchmarkVH M
  let t := fun η : ℝ => Real.exp (1/2 * M.f * η)
  have ht : Tendsto t atBot (𝓝 0) := Real.tendsto_exp_atBot.comp
    ((tendsto_const_mul_atBot_of_pos (by linarith [M.f_pos] : 0 < 1/2 * M.f)).mpr tendsto_id)
  have hc := M.c_pos
  let d := fun x : ℝ => M.c * x ^ 2 + 1 + M.c * x ^ 2
  have rates (η : ℝ) : vhK1p v η = t η ∧ vhK2p v η = t η ∧ vhK1m v η = (t η)⁻¹ := by
    simp [v, benchmarkVH, t, vhK1p, vhK2p, vhK1m, bvForward, bvReverse, ← Real.exp_neg]
    ring
  have hw : Tendsto (fun η => 1 / d (t η)) atBot (𝓝 1) := by
    have hh : ContinuousAt (fun x => 1 / d x) 0 := by unfold d; fun_prop (disch := norm_num)
    simpa [d, Function.comp_def] using hh.tendsto.comp ht
  have hz : Tendsto (fun η => M.c * (t η)^2 / d (t η)) atBot (𝓝 0) := by
    have hh : ContinuousAt (fun x => M.c * x^2 / d x) 0 := by unfold d; fun_prop (disch := norm_num)
    simpa [d, Function.comp_def] using hh.tendsto.comp ht
  refine ⟨?_, ?_, ?_⟩
  · apply ((show (1:ℝ) + 1/2 = 3/2 by norm_num) ▸ hw.add_const (1/2)).congr
    intro η
    rw [show M.f = v.f from rfl, apparentAlpha_vhIrrev2Current v M.c_pos]
    obtain ⟨ha, hb, hr⟩ := rates η
    dsimp only
    rw [ha, hb, hr]
    change _ = (M.c * t η * (1/2) + (t η)⁻¹ * (1 + 1/2) + M.c * t η * (1/2)) / _
    have hp : 0 < t η := Real.exp_pos _
    unfold d
    field_simp
    ring
  · apply (show Tendsto (fun η => 1 + 1 / d (t η)) atBot (𝓝 2) by
      simpa only [one_add_one_eq_two] using hw.const_add 1).congr
    intro η
    rw [reactionOrder_vhIrrev2Current v M.c_pos]
    obtain ⟨ha, hb, hr⟩ := rates η
    dsimp only
    rw [ha, hb, hr]
    have hp : 0 < t η := Real.exp_pos _
    unfold d
    field_simp
  · apply hz.congr
    intro η
    obtain ⟨ha, hb, hr⟩ := rates η
    change _ = M.c * vhK1p v η / (M.c * vhK1p v η + vhK1m v η + M.c * vhK2p v η)
    rw [ha, hb, hr]
    have hp : 0 < t η := Real.exp_pos _
    unfold d
    field_simp

private theorem low_ec_scan (M : ModelAssumptions) :
    let e := ecCollisionParams M.f_pos 1 one_pos
    Tendsto (apparentAlpha M.f (ecIrrev2Current e M.c)) atBot (𝓝 1) ∧
    Tendsto (reactionOrder (ecIrrev2Current e) M.c) atBot (𝓝 1) ∧
    Tendsto (ecIrrev2Theta e M.c) atBot (𝓝 0) := by
  let e := ecCollisionParams M.f_pos 1 one_pos
  let t := fun η : ℝ => Real.exp (1/2 * M.f * η)
  have ht : Tendsto t atBot (𝓝 0) := Real.tendsto_exp_atBot.comp
    ((tendsto_const_mul_atBot_of_pos (by linarith [M.f_pos] : 0 < 1/2 * M.f)).mpr tendsto_id)
  let d := fun x : ℝ => M.c * x ^ 2 + 1 + x
  have rates (η : ℝ) : ecK1p e η = t η ∧ ecK1m e η = (t η)⁻¹ := by
    simp [e, ecCollisionParams, t, ecK1p, ecK1m, bvForward, bvReverse, ← Real.exp_neg]
    ring
  have hc := M.c_pos
  have hz : Tendsto (ecIrrev2Theta e M.c) atBot (𝓝 0) := by
    have hh : ContinuousAt (fun x => M.c * x^2 / d x) 0 := by unfold d; fun_prop (disch := norm_num)
    have hlim := hh.tendsto.comp ht
    norm_num [d] at hlim
    apply hlim.congr
    intro η
    have hp : 0 < t η := Real.exp_pos _
    obtain ⟨ha, hr⟩ := rates η
    rw [ecIrrev2Theta, ha, hr]
    change M.c * (t η)^2 / (M.c * (t η)^2 + 1 + t η) =
      M.c * t η / (M.c * t η + (t η)⁻¹ + 1)
    field_simp
  refine ⟨?_, ?_, hz⟩
  · have hh : ContinuousAt (fun x => (1 + x / 2) / d x) 0 := by unfold d; fun_prop (disch := norm_num)
    have hlim := hh.tendsto.comp ht
    norm_num [d] at hlim
    apply hlim.congr
    intro η
    have hp : 0 < t η := Real.exp_pos _
    obtain ⟨ha, hr⟩ := rates η
    change _ = apparentAlpha e.f (ecIrrev2Current e M.c) η
    rw [apparentAlpha_ecIrrev2Current e M.c_pos, ha, hr]
    change (1 + t η / 2) / (M.c * (t η)^2 + 1 + t η) =
      ((t η)⁻¹ + 1 * (1/2)) / (M.c * t η + (t η)⁻¹ + 1)
    field_simp
  · apply (show Tendsto (fun η => 1 - ecIrrev2Theta e M.c η) atBot (𝓝 1) by
      simpa using tendsto_const_nhds.sub hz).congr
    intro η
    exact (reactionOrder_ecIrrev2Current e hc η).symm

private theorem low_vt_scan (M : ModelAssumptions) :
    let j := fun c η => vtQECurrent 1 1 c M.f η
    Tendsto (apparentAlpha M.f (j M.c)) atBot (𝓝 2) ∧
    Tendsto (reactionOrder j M.c) atBot (𝓝 2) ∧ Tendsto (vtQETheta 1 M.c M.f) atBot (𝓝 0) := by
  have ht := (Real.tendsto_exp_atBot.comp
    ((tendsto_const_mul_atBot_of_pos M.f_pos).mpr tendsto_id)).mul_const M.c
  have hz : Tendsto (vtQETheta 1 M.c M.f) atBot (𝓝 0) := by
    change Tendsto (fun η => 1 * Real.exp (M.f * η) * M.c / (1 + 1 * Real.exp (M.f * η) * M.c))
      atBot (𝓝 0)
    simpa [Function.comp_def, Pi.div_def]
      using ht.div (ht.const_add 1) (by simp)
  have hlim : Tendsto (fun η => 2 * (1 - vtQETheta 1 M.c M.f η)) atBot (𝓝 2) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hz).const_mul 2
  exact ⟨hlim.congr (fun η => (apparentAlpha_vtQECurrent M.c_pos η one_pos one_pos M.f_pos).symm),
    hlim.congr (fun η => (reactionOrder_vtQECurrent M.c_pos η one_pos one_pos).symm), hz⟩

/-- All five entries are observations of the specified scans. At a finite nominal
potential the pure filter evaluates the kinetic observables at that point. The
last coordinate is the attained equilibrium derivative maximum over potential. -/
theorem benchmarkObservables_grounded (M : ModelAssumptions) (r : BenchmarkRegime) :
    let s := benchmarkScan M r
    let o := benchmarkObservables M r
    Tendsto (apparentAlpha M.f (s.current s.concentration)) s.nominal (𝓝 o.nominalAlpha) ∧
    Tendsto (reactionOrder s.current s.concentration) s.nominal (𝓝 o.nominalOrder) ∧
    Tendsto (apparentAlpha M.f (s.current s.concentration)) atTop (𝓝 o.highEtaAlphaLimit) ∧
    Tendsto (s.coverage s.concentration) s.nominal (𝓝 o.nominalCoverage) ∧
    IsGreatest (Set.range (fun η => (1 / M.f) * deriv (frumkinTheta s.equilibrium s.concentration) η))
      o.eqDerivPeak := by
  let p := benchmarkRepulsive M
  have idealPeak (K c : ℝ) (hK : 0 < K) (hc : 0 < c) :=
    (equilibrium_peak_separates_langmuir_from_repulsive_frumkin (benchmarkIdeal M K hK) p hc rfl
      M.g_pos).1
  obtain ⟨hvθ, hhθ, hvα, hhα⟩ := vhDuality_highEta_limits M.f M.M M.f_pos M.M_gt_one
  have ho := duality_order_limit M.f_pos M.M_gt_one
  let η := (p.g / 2 - Real.log (M.c * p.K0)) / p.f
  have hθ : frumkinTheta p M.c η = 1/2 := frumkinTheta_eq_half_at p M.c
  obtain ⟨heα, htα, hh⟩ :=
    frumkin_alpha_half_coverage_symmetric p M.c η (1/2) one_pos one_pos one_pos M.c_pos hθ rfl
  have hhα' : apparentAlpha M.f (frumkinVHCurrent p 1 (1/2) M.c) η = 1 := hh.trans (by norm_num)
  obtain ⟨hho, hto, _⟩ :=
    reactionOrder_separates_temkinVH_from_ec_and_temkinVT p one_pos one_pos M.c_pos hθ rfl
  have heo := (reactionOrder_separates_temkinEC_from_vh_irrev2 p one_pos M.c_pos hθ rfl).1
  have hp := (equilibrium_peak_separates_langmuir_from_repulsive_frumkin
    (benchmarkIdeal M 1 one_pos) p M.c_pos rfl M.g_pos).2.1
  have point {u : ℝ → ℝ} {a : ℝ} (h : u η = a) : Tendsto u (pure η) (𝓝 a) :=
    h ▸ tendsto_pure_nhds u η
  cases r with
  | volmerRDSLow => exact ⟨hvα, ho, hvα, hvθ, idealPeak _ _ _ one_pos⟩
  | heyrovskySat =>
    exact ⟨hhα, ho.congr (vhDuality_reactionOrder_eq M.f M.M M.f_pos M.M_gt_one 1 one_pos),
      hhα, hhθ, idealPeak _ _ _ one_pos⟩
  | vhQELow =>
    obtain ⟨ha, hn, ht⟩ := low_vh_scan M
    have hh := apparentAlpha_vhIrrev2Current_tendsto_atTop (benchmarkVH M) M.c_pos
    rw [show min (benchmarkVH M).β1 (benchmarkVH M).β2 = 1/2 from min_self _] at hh
    exact ⟨ha, hn, hh, ht, idealPeak 1 _ one_pos M.c_pos⟩
  | ecQELow =>
    obtain ⟨ha, hn, ht⟩ := low_ec_scan M
    exact ⟨ha, hn, apparentAlpha_ecIrrev2Current_tendsto_zero _ M.c_pos, ht, idealPeak 1 _ one_pos M.c_pos⟩
  | vtQELow =>
    obtain ⟨ha, hn, ht⟩ := low_vt_scan M
    exact ⟨ha, hn, (vtQE_plateau one_pos one_pos M.c_pos M.f_pos).1, ht, idealPeak 1 _ one_pos M.c_pos⟩
  | temkinEC =>
    exact ⟨point heα, point heo, apparentAlpha_frumkinECCurrent_tendsto_zero p M.c one_pos, point hθ, hp⟩
  | temkinVH =>
    exact ⟨point hhα', point hho, apparentAlpha_frumkinVHCurrent_tendsto_beta p M.c _ one_pos M.c_pos,
      point hθ, hp⟩
  | temkinVT =>
    exact ⟨point htα, point hto, apparentAlpha_frumkinVTCurrent_tendsto_zero p M.c one_pos, point hθ, hp⟩

/-- The two indistinguishable polarization curves have coverage limits on
opposite sides of half coverage for every contrast ratio greater than one. -/
private theorem benchmark_coverage_split (M : ModelAssumptions) :
    1 / (M.M + 1) < 1/2 ∧ 1/2 < M.M / (M.M + 1) := by
  have hd : 0 < M.M + 1 := by linarith [M.M_gt_one]
  exact ⟨(div_lt_iff₀ hd).2 (by linarith [M.M_gt_one]),
    (lt_div_iff₀ hd).2 (by linarith [M.M_gt_one])⟩

theorem benchmark_five_observable_separation (M : ModelAssumptions) :
    ∀ r₁ r₂ : BenchmarkRegime, r₁ ≠ r₂ → benchmarkObservables M r₁ ≠ benchmarkObservables M r₂ := by
  have hcov := (benchmark_coverage_split M).1.trans (benchmark_coverage_split M).2
  intro r₁ r₂ h
  cases r₁ <;> cases r₂ <;> norm_num [benchmarkObservables, RealObservables.mk.injEq] at *
  · exact hcov.ne
  · exact hcov.ne'

/-- Coordinate-level collisions and separating measurements in the two
degenerate slope classes, and the high-potential partition of all eight scans. -/
theorem benchmark_minimal_separating_observable (M : ModelAssumptions) :
    let o := benchmarkObservables M
    let a := fun r => (o r).nominalAlpha
    let an := fun r => (a r, (o r).nominalOrder)
    a .volmerRDSLow = a .heyrovskySat ∧ a .heyrovskySat = a .temkinEC ∧
    a .ecQELow = a .temkinVT ∧ a .temkinVT = a .temkinVH ∧
    an .volmerRDSLow = an .heyrovskySat ∧ an .heyrovskySat ≠ an .temkinEC ∧
    an .ecQELow = an .temkinVT ∧ an .temkinVT ≠ an .temkinVH ∧
    (o .volmerRDSLow).nominalCoverage < 1/2 ∧ 1/2 < (o .heyrovskySat).nominalCoverage ∧
    (o .temkinVT).eqDerivPeak < (o .ecQELow).eqDerivPeak ∧
    (∀ r ∈ ([.ecQELow, .vtQELow, .temkinEC, .temkinVT] : List BenchmarkRegime),
      (o r).highEtaAlphaLimit = 0) ∧
    (∀ r ∈ ([.volmerRDSLow, .heyrovskySat, .vhQELow, .temkinVH] : List BenchmarkRegime),
      (o r).highEtaAlphaLimit = 1/2) ∧ (0 : ℝ) < 1/2 := by
  obtain ⟨hl, hu⟩ := benchmark_coverage_split M
  have hp : 1 / (4 + M.g) < 1/4 :=
    one_div_lt_one_div_of_lt (by norm_num) (lt_add_of_pos_right _ M.g_pos)
  dsimp only
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_, hl, hu, hp, ?_, ?_, by norm_num⟩
  · norm_num [benchmarkObservables]
  · norm_num [benchmarkObservables]
  all_goals simp [benchmarkObservables]

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨1, 1, 2, 1, one_pos, one_pos, by norm_num, one_pos⟩⟩

end
end ChemPaperLib.Electrochemistry.TafelIdentifiability
