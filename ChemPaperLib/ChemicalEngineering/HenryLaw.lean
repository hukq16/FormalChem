import ChemPaperLib.Thermodynamics.GibbsDuhem
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Henry's law for a dilute solute

The two amount coordinates count one nonreacting solute in the gas and liquid.
An ideal gas has activity p/pRef. The liquid activity is gamma*x on the
infinite-dilution standard state, where gamma tends to one. Standard potentials
and the reference pressure are independent of composition. No reaction or
salt-dependent standard state is included.

For H in pressure per mole fraction, the positive sign in the temperature law
uses the heat released on dissolution (gas enthalpy minus liquid enthalpy).
The signed enthalpy change for transfer from gas to liquid has the opposite sign.
Reference: Seader, Henley and Roper, Separation Process Principles, 3rd ed., Ch. 2.
-/

namespace ChemPaperLib.ChemicalEngineering.HenryLaw

open ChemPaperLib.Thermodynamics.GibbsDuhem Filter Topology
noncomputable section

/-- At fixed entropy and volume, move one mole from liquid (false) to gas (true). -/
def transferDirection : State Bool := (0, 0, fun gas => if gas then 1 else -1)

/-- Stationarity for this exchange is equivalent to equality of the two chemical potentials. -/
theorem stationary_iff_equal_potentials (U : State Bool → ℝ) (z : State Bool) :
    fderiv ℝ U z transferDirection = 0 ↔
      (intensiveVariables U z).2.2 true = (intensiveVariables U z).2.2 false := by
  rw [internalEnergy_fderiv_apply, intensiveResidual_apply]
  simp [transferDirection, ← sub_eq_add_neg, sub_eq_zero]

/-- Chemical potential at positive dimensionless activity. -/
def chemicalPotential (mu R T a : ℝ) : ℝ := mu + R * T * Real.log a

/-- Equilibrium between an ideal gas and a liquid of activity a. -/
def Equilibrium (R T pRef gas liq p a : ℝ) : Prop :=
  chemicalPotential gas R T (p / pRef) = chemicalPotential liq R T a

/-- Standard-state pressure scale obtained by exponentiating the reduced potential gap. -/
def henryConstant (R T pRef gas liq : ℝ) : ℝ :=
  pRef * Real.exp ((liq - gas) / (R * T))

variable {R T pRef gas liq p a x : ℝ}

theorem henryConstant_pos (hpRef : 0 < pRef) : 0 < henryConstant R T pRef gas liq :=
  mul_pos hpRef (Real.exp_pos _)

theorem log_henryConstant (hpRef : 0 < pRef) :
    Real.log (henryConstant R T pRef gas liq) = Real.log pRef + (liq - gas) / (R * T) := by
  rw [henryConstant, Real.log_mul hpRef.ne' (Real.exp_pos _).ne', Real.log_exp]

theorem equilibrium_log_activity_gap (hR : 0 < R) (hT : 0 < T)
    (heq : Equilibrium R T pRef gas liq p a) :
    Real.log (p / pRef) - Real.log a = (liq - gas) / (R * T) := by
  apply (eq_div_iff (mul_pos hR hT).ne').2
  unfold Equilibrium chemicalPotential at heq
  linear_combination heq

theorem pressure_eq_henry_mul_activity (hR : 0 < R) (hT : 0 < T)
    (hpRef : 0 < pRef) (hp : 0 < p) (ha : 0 < a) (heq : Equilibrium R T pRef gas liq p a) :
    p = henryConstant R T pRef gas liq * a := by
  have h := congrArg Real.exp (equilibrium_log_activity_gap hR hT heq)
  rw [Real.exp_sub, Real.exp_log (div_pos hp hpRef), Real.exp_log ha] at h
  unfold henryConstant
  rw [← h]
  field_simp

/-- The exact ideal-dilute law uses mole fraction as the liquid activity. -/
theorem dilute_pressure (hR : 0 < R) (hT : 0 < T) (hpRef : 0 < pRef)
    (hp : 0 < p) (hx : 0 < x) (heq : Equilibrium R T pRef gas liq p x) :
    p / x = henryConstant R T pRef gas liq :=
  (div_eq_iff hx.ne').2 (pressure_eq_henry_mul_activity hR hT hpRef hp hx heq)

theorem henry_ratio_independent {q y : ℝ} (hR : 0 < R) (hT : 0 < T) (hpRef : 0 < pRef)
    (hp : 0 < p) (hx : 0 < x) (hq : 0 < q) (hy : 0 < y)
    (h₁ : Equilibrium R T pRef gas liq p x) (h₂ : Equilibrium R T pRef gas liq q y) :
    p / x = q / y :=
  (dilute_pressure hR hT hpRef hp hx h₁).trans (dilute_pressure hR hT hpRef hq hy h₂).symm

theorem dilute_pressure_increasing {q y : ℝ} (hR : 0 < R) (hT : 0 < T) (hpRef : 0 < pRef)
    (hp : 0 < p) (hx : 0 < x) (hq : 0 < q) (hxy : x < y)
    (h₁ : Equilibrium R T pRef gas liq p x) (h₂ : Equilibrium R T pRef gas liq q y) :
    p < q := by
  rw [pressure_eq_henry_mul_activity hR hT hpRef hp hx h₁,
    pressure_eq_henry_mul_activity hR hT hpRef hq (hx.trans hxy) h₂]
  exact mul_lt_mul_of_pos_left hxy (henryConstant_pos hpRef)

/-- Nonideal liquid activities recover the same pressure slope at infinite dilution. -/
theorem infinite_dilution_limit (P gamma : ℝ → ℝ) (hR : 0 < R) (hT : 0 < T)
    (hpRef : 0 < pRef) (hgamma : Tendsto gamma (𝓝[>] 0) (𝓝 1))
    (heq : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < P y ∧ 0 < gamma y ∧
      Equilibrium R T pRef gas liq (P y) (gamma y * y)) :
    Tendsto (fun y => P y / y) (𝓝[>] 0) (𝓝 (henryConstant R T pRef gas liq)) := by
  have hlim := (tendsto_const_nhds (x := henryConstant R T pRef gas liq)).mul hgamma
  rw [mul_one] at hlim
  apply hlim.congr'
  filter_upwards [heq, self_mem_nhdsWithin] with y h hy
  have hy' : 0 < y := hy
  rw [pressure_eq_henry_mul_activity hR hT hpRef h.1 (mul_pos h.2.1 hy') h.2.2, ← mul_assoc,
    mul_div_cancel_right₀ _ hy'.ne']

/-- A standard partial molar enthalpy from potential and its isobaric temperature derivative. -/
def standardEnthalpy (mu slope T : ℝ) : ℝ := mu - T * slope

variable {G L : ℝ → ℝ} {g' l' : ℝ}

/-- Temperature derivative from the two standard potentials at fixed reference pressure. -/
theorem log_henryConstant_hasDerivAt (hR : 0 < R) (hT : 0 < T) (hpRef : 0 < pRef)
    (hg : HasDerivAt G g' T) (hl : HasDerivAt L l' T) :
    HasDerivAt (fun t => Real.log (henryConstant R t pRef (G t) (L t)))
      ((standardEnthalpy (G T) g' T - standardEnthalpy (L T) l' T) / (R * T ^ 2)) T := by
  simp only [log_henryConstant hpRef]
  apply (((hl.sub hg).div ((hasDerivAt_id T).const_mul R) (mul_pos hR hT).ne').const_add
    (Real.log pRef)).congr_deriv
  dsimp [standardEnthalpy]
  field_simp
  ring

/-- The pressure-form constant has negative log slope for endothermic gas-to-liquid transfer. -/
theorem log_henryConstant_deriv_of_solution_enthalpy {deltaH : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hpRef : 0 < pRef) (hg : HasDerivAt G g' T)
    (hl : HasDerivAt L l' T)
    (hsol : deltaH = standardEnthalpy (L T) l' T - standardEnthalpy (G T) g' T) :
    deriv (fun t => Real.log (henryConstant R t pRef (G t) (L t))) T =
      -deltaH / (R * T ^ 2) := by
  rw [(log_henryConstant_hasDerivAt hR hT hpRef hg hl).deriv, hsol, neg_sub]

variable {liqA liqB xA xB : ℝ}

/-- Both phases equilibrate with the same gas. The coefficient is xB/xA. -/
theorem distribution_eq_henry_ratio (hR : 0 < R) (hT : 0 < T) (hpRef : 0 < pRef)
    (hp : 0 < p) (ha : 0 < xA) (hb : 0 < xB)
    (hA : Equilibrium R T pRef gas liqA p xA) (hB : Equilibrium R T pRef gas liqB p xB) :
    xB / xA = henryConstant R T pRef gas liqA / henryConstant R T pRef gas liqB := by
  apply (div_eq_div_iff ha.ne' (henryConstant_pos hpRef).ne').2
  rw [mul_comm xB, ← pressure_eq_henry_mul_activity hR hT hpRef hp hb hB,
    pressure_eq_henry_mul_activity hR hT hpRef hp ha hA]

theorem distribution_independent {q yA yB : ℝ} (hR : 0 < R) (hT : 0 < T)
    (hpRef : 0 < pRef) (hp : 0 < p) (hq : 0 < q)
    (ha : 0 < xA) (hb : 0 < xB) (hc : 0 < yA) (hd : 0 < yB)
    (hA : Equilibrium R T pRef gas liqA p xA) (hB : Equilibrium R T pRef gas liqB p xB)
    (hC : Equilibrium R T pRef gas liqA q yA) (hD : Equilibrium R T pRef gas liqB q yB) :
    xB / xA = yB / yA :=
  (distribution_eq_henry_ratio hR hT hpRef hp ha hb hA hB).trans
    (distribution_eq_henry_ratio hR hT hpRef hq hc hd hC hD).symm

theorem distribution_eq_exp_transfer (hR : 0 < R) (hT : 0 < T) (hpRef : 0 < pRef)
    (hp : 0 < p) (ha : 0 < xA) (hb : 0 < xB)
    (hA : Equilibrium R T pRef gas liqA p xA) (hB : Equilibrium R T pRef gas liqB p xB) :
    xB / xA = Real.exp ((liqA - liqB) / (R * T)) := by
  rw [distribution_eq_henry_ratio hR hT hpRef hp ha hb hA hB]
  simp only [henryConstant, mul_div_mul_left _ _ hpRef.ne', ← Real.exp_sub, ← sub_div]
  ring_nf

/-- The heat released on dissolution gives the positive-sign temperature law. -/
theorem log_henryConstant_deriv_of_heat_released {heat : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hpRef : 0 < pRef) (hg : HasDerivAt G g' T)
    (hl : HasDerivAt L l' T)
    (hheat : heat = standardEnthalpy (G T) g' T - standardEnthalpy (L T) l' T) :
    deriv (fun t => Real.log (henryConstant R t pRef (G t) (L t))) T = heat / (R * T ^ 2) := by
  rw [hheat, (log_henryConstant_hasDerivAt hR hT hpRef hg hl).deriv]

/-- An ideal-dilute pair at a differentiable local energy minimum for solute exchange. -/
structure ModelAssumptions where
  U : State Bool → ℝ
  z : State Bool
  differentiable : DifferentiableAt ℝ U z
  minimum : IsLocalMin (fun e : ℝ => U (z + e • transferDirection)) 0
  R : ℝ
  T : ℝ
  pRef : ℝ
  p : ℝ
  x : ℝ
  gas : ℝ
  liq : ℝ
  R_pos : 0 < R
  T_pos : 0 < T
  pRef_pos : 0 < pRef
  p_pos : 0 < p
  x_pos : 0 < x
  gas_model : (intensiveVariables U z).2.2 true = chemicalPotential gas R T (p / pRef)
  liquid_model : (intensiveVariables U z).2.2 false = chemicalPotential liq R T x

theorem modelAssumptions_bridge (m : ModelAssumptions) :
    m.p = henryConstant m.R m.T m.pRef m.gas m.liq * m.x := by
  have hpath : HasDerivAt (fun e : ℝ => m.z + e • transferDirection) transferDirection 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const transferDirection).const_add m.z)
  have hstationary := m.minimum.hasDerivAt_eq_zero
    (m.differentiable.hasFDerivAt.comp_hasDerivAt_of_eq 0 hpath (by simp))
  apply pressure_eq_henry_mul_activity m.R_pos m.T_pos m.pRef_pos m.p_pos m.x_pos
  exact m.gas_model.symm.trans (((stationary_iff_equal_potentials m.U m.z).mp
    hstationary).trans m.liquid_model)

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions := by
  let z : State Bool := (1, 1, fun _ => 1)
  let rest := ContinuousLinearMap.snd ℝ ℝ (ℝ × (Bool → ℝ))
  let base := ContinuousLinearMap.fst ℝ ℝ (ℝ × (Bool → ℝ)) -
    (ContinuousLinearMap.fst ℝ ℝ (Bool → ℝ)).comp rest
  let gasAmount := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Bool => ℝ) true).comp
    ((ContinuousLinearMap.snd ℝ ℝ (Bool → ℝ)).comp rest)
  let energy := fun q => base q + (gasAmount q - 1) ^ 2
  have hd : HasFDerivAt energy base z := by
    have hg := gasAmount.hasFDerivAt (x := z) |>.sub_const 1
    simpa [energy, pow_two, gasAmount, rest, z] using base.hasFDerivAt.fun_add (hg.fun_mul hg)
  refine ⟨{ U := energy, z := z
            differentiable := hd.differentiableAt
            minimum := ?_
            R := 1, T := 1, pRef := 1, p := 1, x := 1 / 2
            gas := 0, liq := -Real.log (1 / 2)
            R_pos := zero_lt_one, T_pos := zero_lt_one, pRef_pos := zero_lt_one
            p_pos := zero_lt_one, x_pos := by norm_num
            gas_model := ?_, liquid_model := ?_ }⟩
  · apply Filter.Eventually.of_forall
    intro e
    simpa [energy, base, gasAmount, rest, z, transferDirection] using sq_nonneg e
  · simp [intensiveVariables, hd.fderiv, base, rest, chemicalPotential]
  · simp [intensiveVariables, hd.fderiv, base, rest, chemicalPotential]

end
end ChemPaperLib.ChemicalEngineering.HenryLaw
