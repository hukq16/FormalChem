import ChemPaperLib.Thermodynamics.LegendreStability
import ChemPaperLib.ChemicalEngineering.Reactors

/-!
# Equilibrium conversion of an ideal reversible isomerization

At constant volume the concentrations of A and B are a*(1-X) and b+a*X.
The reaction quotient is their ratio (B over A). The inlet has a > 0;
the usual pure-reactant conversion requires b = 0. All temperature
derivatives are taken at fixed pressure. G and S are standard reaction
Gibbs energy and entropy, so G + T*S is the standard reaction enthalpy.

For isothermal reactor sizing, rates are divided by the inlet concentration
of A, and q is the constant volumetric flow. The elementary forward and
reverse coefficients are kr*K and kr (detailed balance). A continuous rate
with a square-root zero illustrates the need for a kinetic hypothesis in
the plug-flow divergence claim.
-/

namespace ChemPaperLib.ChemicalEngineering.EquilibriumConversion

open Set Filter
open scoped Topology Interval

noncomputable section

/-- The ideal activity balance after a unit-stoichiometry conversion. -/
def AtEquilibrium (a b K X : ℝ) : Prop := b + a * X = K * (a * (1 - X))

private theorem activityRatio_eq_iff {a b K X : ℝ} (ha : 0 < a) (hX : X < 1) :
    (b + a * X) / (a * (1 - X)) = K ↔ AtEquilibrium a b K X :=
  div_eq_iff (mul_pos ha (sub_pos.mpr hX)).ne'

theorem equilibrium_with_product_iff {a b K X : ℝ} (ha : 0 < a) (hK : 0 < K) :
    AtEquilibrium a b K X ↔ X = (K - b / a) / (1 + K) := by
  unfold AtEquilibrium
  rw [eq_div_iff (by positivity : 1 + K ≠ 0)]
  constructor <;> intro h
  · apply (mul_left_cancel₀ ha.ne' : a * _ = a * _ → _)
    field_simp [ha.ne']
    linarith only [h]
  · field_simp [ha.ne'] at h
    linarith only [h]

private theorem pureFeed_iff {K X : ℝ} (hK : 0 < K) :
    AtEquilibrium 1 0 K X ↔ X = K / (1 + K) := by
  simpa using equilibrium_with_product_iff (a := 1) (b := 0) (X := X) one_pos hK

theorem pureFeed_equilibrium_existsUnique {K : ℝ} (hK : 0 < K) :
    ∃! X, AtEquilibrium 1 0 K X := by
  exact ⟨_, (pureFeed_iff hK).2 rfl, fun _ h => (pureFeed_iff hK).1 h⟩

/-- Select the equilibrium of a unit pure-A feed from its activity balance. -/
def equilibriumConversion (K : ℝ) : ℝ := sSup {X | AtEquilibrium 1 0 K X}

theorem equilibriumConversion_eq {K : ℝ} (hK : 0 < K) :
    equilibriumConversion K = K / (1 + K) := by
  unfold equilibriumConversion
  simp_rw [pureFeed_iff hK]
  exact csSup_singleton _

theorem equilibriumConversion_mem_Ioo {K : ℝ} (hK : 0 < K) :
    equilibriumConversion K ∈ Ioo 0 1 := by
  rw [equilibriumConversion_eq hK]
  exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩

theorem equilibriumConversion_strictMonoOn : StrictMonoOn equilibriumConversion (Ioi 0) := by
  intro K hK L hL h
  rw [equilibriumConversion_eq hK, equilibriumConversion_eq hL]
  apply (div_lt_div_iff₀ (by linarith [mem_Ioi.mp hK]) (by linarith [mem_Ioi.mp hL])).2
  linarith only [h]

/-- The standard Gibbs energy fixes the ideal activity ratio at equilibrium. -/
def equilibriumConstant (R : ℝ) (G : ℝ → ℝ) (T : ℝ) : ℝ := Real.exp (-G T / (R * T))

/-- Zero reaction Gibbs energy equates the physical activity ratio with K. -/
theorem reactionGibbs_zero_iff {R T a b X : ℝ} {G : ℝ → ℝ}
    (hR : 0 < R) (hT : 0 < T) (ha : 0 < a) (hX : X < 1) (hB : 0 < b + a * X) :
    G T + R * T * Real.log ((b + a * X) / (a * (1 - X))) = 0 ↔
      AtEquilibrium a b (equilibriumConstant R G T) X := by
  let Q := (b + a * X) / (a * (1 - X))
  have hQ : 0 < Q := div_pos hB (mul_pos ha (sub_pos.mpr hX))
  rw [← activityRatio_eq_iff ha hX]
  change G T + R * T * Real.log Q = 0 ↔ Q = Real.exp (-G T / (R * T))
  have hlog : Real.log Q = -G T / (R * T) ↔ Q = Real.exp (-G T / (R * T)) := by
    simpa only [Real.log_exp] using
      (Real.log_injOn_pos.eq_iff (x := Q) (y := Real.exp (-G T / (R * T))) hQ (Real.exp_pos _))
  rw [← hlog, eq_div_iff (mul_pos hR hT).ne']
  constructor <;> intro h <;> linarith only [h]

theorem equilibriumConstant_hasDerivAt {R T S : ℝ} {G : ℝ → ℝ}
    (hR : 0 < R) (hT : 0 < T) (hG : HasDerivAt G (-S) T) :
    HasDerivAt (equilibriumConstant R G)
      (equilibriumConstant R G T * ((G T + T * S) / (R * T ^ 2))) T := by
  have hd := (hG.neg.div ((hasDerivAt_id T).const_mul R) (mul_pos hR hT).ne').exp
  apply hd.congr_deriv
  dsimp [equilibriumConstant]
  field_simp
  ring

theorem exothermic_conversion_strictAntiOn {R : ℝ} {G S : ℝ → ℝ} {I : Set ℝ}
    (hR : 0 < R) (hI : Convex ℝ I) (hT : ∀ T ∈ I, 0 < T)
    (hG : ∀ T ∈ I, HasDerivAt G (-S T) T) (hH : ∀ T ∈ I, G T + T * S T < 0) :
    StrictAntiOn (fun T => equilibriumConversion (equilibriumConstant R G T)) I := by
  have hd T (ht : T ∈ I) := equilibriumConstant_hasDerivAt hR (hT T ht) (hG T ht)
  have ha : StrictAntiOn (equilibriumConstant R G) I := by
    apply strictAntiOn_of_deriv_neg hI (fun T ht => (hd T ht).continuousAt.continuousWithinAt)
    intro T ht
    have hi := interior_subset ht
    rw [(hd T hi).deriv]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (div_neg_of_neg_of_pos (hH T hi)
      (mul_pos hR (sq_pos_of_pos (hT T hi))))
  intro T ht U hu h
  exact equilibriumConversion_strictMonoOn (Real.exp_pos _) (Real.exp_pos _) (ha ht hu h)

/-- Net rate per unit inlet A concentration for elementary reversible kinetics. -/
def netRate (K kr X : ℝ) : ℝ := (kr * K) * (1 - X) - kr * X

theorem netRate_factorization {K : ℝ} (hK : 0 < K) (kr X : ℝ) :
    netRate K kr X = (kr * (1 + K)) * (equilibriumConversion K - X) := by
  rw [equilibriumConversion_eq hK]
  unfold netRate
  field_simp [show 1 + K ≠ 0 by positivity]
  ring

theorem netRate_pos_iff {K kr X : ℝ} (hK : 0 < K) (hr : 0 < kr) :
    0 < netRate K kr X ↔ X < equilibriumConversion K := by
  rw [netRate_factorization hK, mul_pos_iff_of_pos_left (by positivity), sub_pos]

/-- The well-mixed steady-state balance, written in normalized rates. -/
def cstrVolume (q : ℝ) (r : ℝ → ℝ) (X : ℝ) : ℝ := q * X / r X

theorem cstrVolume_eq {K kr X : ℝ} (hK : 0 < K) (hr : 0 < kr)
    (hX : X < equilibriumConversion K) (q V : ℝ) :
    (V * netRate K kr X = q * X ↔ V = cstrVolume q (netRate K kr) X) ∧
    cstrVolume q (netRate K kr) X =
      (q * X / (kr * (1 + K))) / (equilibriumConversion K - X) := by
  constructor
  · exact (eq_div_iff ((netRate_pos_iff hK hr).2 hX).ne').symm
  · rw [cstrVolume, netRate_factorization hK, div_div]

private theorem gap_tendsto (e : ℝ) : Tendsto (fun X => e - X) (𝓝[<] e) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa using (tendsto_const_nhds (x := e)).sub (continuousWithinAt_id (s := Iio e) (x := e)).tendsto
  · filter_upwards [self_mem_nhdsWithin] with X hX using (show 0 < e - X from sub_pos.mpr (mem_Iio.mp hX))

theorem cstrVolume_tendsto {K kr q : ℝ} (hK : 0 < K) (hr : 0 < kr) (hq : 0 < q) :
    Tendsto (cstrVolume q (netRate K kr)) (𝓝[<] (equilibriumConversion K)) atTop := by
  let e := equilibriumConversion K
  let m := kr * (1 + K)
  have he : 0 < e := (equilibriumConversion_mem_Ioo hK).1
  have hm : 0 < m := mul_pos hr (by positivity)
  have hn : Tendsto (fun X => q * X / m) (𝓝[<] e) (𝓝 (q * e / m)) :=
    ((tendsto_const_nhds (x := q)).mul (continuousWithinAt_id (s := Iio e) (x := e)).tendsto).div_const m
  apply (hn.pos_mul_atTop (by positivity) (tendsto_inv_nhdsGT_zero.comp (gap_tendsto e))).congr'
  filter_upwards [self_mem_nhdsWithin] with X hX
  exact (div_eq_mul_inv _ _).symm.trans ((cstrVolume_eq hK hr hX q 0).2.symm)

/-- Plug-flow design integrates reciprocal normalized rate over conversion. -/
def pfrVolume (q : ℝ) (r : ℝ → ℝ) (X : ℝ) : ℝ :=
  q * ChemPaperLib.ChemicalEngineering.Reactors.tauPFR r 0 X

theorem pfrVolume_eq {K X : ℝ} (hK : 0 < K) (hX : X < equilibriumConversion K) (kr q : ℝ) :
    pfrVolume q (netRate K kr) X = q / (kr * (1 + K)) *
      (Real.log (equilibriumConversion K) - Real.log (equilibriumConversion K - X)) := by
  let e := equilibriumConversion K
  have he : 0 < e := (equilibriumConversion_mem_Ioo hK).1
  have hgap : 0 < e - X := sub_pos.mpr hX
  unfold pfrVolume ChemPaperLib.ChemicalEngineering.Reactors.tauPFR
  simp_rw [netRate_factorization hK, mul_inv]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left (fun z : ℝ => z⁻¹),
    sub_zero, integral_inv_of_pos hgap he, Real.log_div he.ne' hgap.ne']
  dsimp [e]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem pfrVolume_tendsto {K kr q : ℝ} (hK : 0 < K) (hr : 0 < kr) (hq : 0 < q) :
    Tendsto (pfrVolume q (netRate K kr)) (𝓝[<] (equilibriumConversion K)) atTop := by
  let e := equilibriumConversion K
  have hl := Real.tendsto_log_nhdsGT_zero.comp (gap_tendsto e)
  have hd := tendsto_atTop_add_const_left _ (Real.log e) (tendsto_neg_atBot_atTop.comp hl)
  apply (hd.const_mul_atTop (show 0 < q / (kr * (1 + K)) by positivity)).congr'
  filter_upwards [self_mem_nhdsWithin] with X hX
  simpa [sub_eq_add_neg, Function.comp_def] using (pfrVolume_eq hK hX kr q).symm

private def squareRootRate (e X : ℝ) : ℝ := Real.sqrt (e - X) - Real.sqrt (X - e)

private theorem squareRootRate_volume {e X : ℝ} (hX : X ∈ Icc 0 e) :
    pfrVolume 1 (squareRootRate e) X = 2 * (Real.sqrt e - Real.sqrt (e - X)) := by
  unfold pfrVolume ChemPaperLib.ChemicalEngineering.Reactors.tauPFR
  rw [one_mul]
  calc
    _ = ∫ t in (0 : ℝ)..X, (e - t) ^ (-(1 / 2 : ℝ)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hX.1] at ht
      have hte := ht.2.trans hX.2
      change (Real.sqrt (e - t) - Real.sqrt (t - e))⁻¹ = (e - t) ^ (-(1 / 2 : ℝ))
      rw [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hte), sub_zero, Real.sqrt_eq_rpow,
        Real.rpow_neg (sub_nonneg.mpr hte)]
    _ = _ := by
      rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => t ^ (-(1 / 2 : ℝ))),
        sub_zero, integral_rpow (Or.inl (by norm_num)), show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
      simp only [← Real.sqrt_eq_rpow]
      ring

/-- A continuous restoring rate with a square-root zero has finite plug-flow volume. -/
theorem squareRootRate_finiteVolume {e : ℝ} (he : 0 < e) :
    ∃ r : ℝ → ℝ, Continuous r ∧ r e = 0 ∧ (∀ X < e, 0 < r X) ∧
      (∀ X > e, r X < 0) ∧ pfrVolume 1 r e = 2 * Real.sqrt e ∧
      Tendsto (pfrVolume 1 r) (𝓝[<] e) (𝓝 (2 * Real.sqrt e)) := by
  refine ⟨squareRootRate e, by unfold squareRootRate; fun_prop, by simp [squareRootRate],
    ?_, ?_, ?_, ?_⟩
  · intro X hX
    simp [squareRootRate, Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hX.le),
      Real.sqrt_pos.2 (sub_pos.mpr hX)]
  · intro X hX
    simp [squareRootRate, Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hX.le),
      Real.sqrt_pos.2 (sub_pos.mpr hX)]
  · simpa using squareRootRate_volume (right_mem_Icc.mpr he.le)
  · have hgap := (gap_tendsto e).mono_right nhdsWithin_le_nhds
    have hl : Tendsto (fun X => 2 * (Real.sqrt e - Real.sqrt (e - X))) (𝓝[<] e)
        (𝓝 (2 * Real.sqrt e)) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
        ((tendsto_const_nhds (x := Real.sqrt e)).sub hgap.sqrt)
    apply hl.congr'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds he)] with X hX hpos
    exact (squareRootRate_volume ⟨le_of_lt hpos, le_of_lt (mem_Iio.mp hX)⟩).symm

/-- Fixed-pressure thermodynamic data and isothermal reactor operating parameters. -/
structure ModelAssumptions (R kr q : ℝ) (G S : ℝ → ℝ) : Prop where
  gasConstant_pos : 0 < R
  reverseCoefficient_pos : 0 < kr
  feedFlow_pos : 0 < q
  gibbs_derivative : ∀ T > 0, HasDerivAt G (-S T) T
  exothermic : ∀ T > 0, G T + T * S T < 0

private theorem modelAssumptions_example :
    ModelAssumptions 1 1 1 (fun _ => -1) (fun _ => 0) := by
  refine ⟨one_pos, one_pos, one_pos, ?_, ?_⟩
  · intro T _
    simpa using hasDerivAt_const T (-1 : ℝ)
  · intros
    norm_num

theorem modelAssumptions_bridge {R kr q : ℝ} {G S : ℝ → ℝ} (h : ModelAssumptions R kr q G S) :
    StrictAntiOn (fun T => equilibriumConversion (equilibriumConstant R G T)) (Ioi 0) ∧
    ∀ T > 0, let K := equilibriumConstant R G T
             let e := equilibriumConversion K
             e = K / (1 + K) ∧
               Tendsto (cstrVolume q (netRate K kr)) (𝓝[<] e) atTop ∧
               Tendsto (pfrVolume q (netRate K kr)) (𝓝[<] e) atTop := by
  refine ⟨exothermic_conversion_strictAntiOn h.gasConstant_pos (convex_Ioi _)
    (fun _ ht => ht) h.gibbs_derivative h.exothermic, ?_⟩
  intro T _
  have hK : 0 < equilibriumConstant R G T := Real.exp_pos _
  exact ⟨equilibriumConversion_eq hK, cstrVolume_tendsto hK h.reverseCoefficient_pos h.feedFlow_pos,
    pfrVolume_tendsto hK h.reverseCoefficient_pos h.feedFlow_pos⟩

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions 1 1 1 (fun _ => -1) (fun _ => 0)) :=
  ⟨modelAssumptions_example⟩

end ChemPaperLib.ChemicalEngineering.EquilibriumConversion
