import ChemPaperLib.Thermodynamics.GibbsPhaseRule
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Clapeyron equation for a pure substance

The coordinates of a molar Gibbs potential are temperature and pressure. Its two
partials give minus the molar entropy and the molar volume. A transition is
oriented from the first phase to the second. For vaporization these are liquid
and vapour, respectively. Neglecting the liquid volume means setting that volume
to zero in the reduced model. The finite-volume correction is also given below.
-/

namespace ChemPaperLib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron

open Filter Set
open scoped Topology
open ChemPaperLib.Thermodynamics

noncomputable section

abbrev Potential := ℝ × ℝ → ℝ

structure Phases where
  first : Potential
  second : Potential

def molarEntropy (g : Potential) (z : ℝ × ℝ) : ℝ := -(fderiv ℝ g z (1, 0))

def molarVolume (g : Potential) (z : ℝ × ℝ) : ℝ := fderiv ℝ g z (0, 1)

def molarEnthalpy (g : Potential) (z : ℝ × ℝ) : ℝ := g z + z.1 * molarEntropy g z

def jump (q : Potential → ℝ × ℝ → ℝ) (ph : Phases) (z : ℝ × ℝ) : ℝ :=
  q ph.second z - q ph.first z

/-- The two chemical potentials agree along a differentiable local pressure graph. -/
structure CoexistenceAt (ph : Phases) (P : ℝ → ℝ) (T : ℝ) : Prop where
  first_diff : DifferentiableAt ℝ ph.first (T, P T)
  second_diff : DifferentiableAt ℝ ph.second (T, P T)
  pressure_diff : DifferentiableAt ℝ P T
  equilibrium : (fun t => ph.first (t, P t)) =ᶠ[𝓝 T] (fun t => ph.second (t, P t))

structure ModelAssumptions (ph : Phases) (P : ℝ → ℝ) (T : ℝ) : Prop
    extends CoexistenceAt ph P T where
  temperature_pos : 0 < T
  volume_jump_ne : jump molarVolume ph (T, P T) ≠ 0

/-- The regular single-component, two-phase, nonreacting system is univariant. -/
theorem twoPhase_degreesOfFreedom
    (D : GibbsDuhem.State Unit →L[ℝ] (Bool → ℝ)) (S : Matrix Unit Empty ℝ)
    (h : Function.Surjective (GibbsPhaseRule.jointDeriv D S)) :
    GibbsPhaseRule.degreesOfFreedom D S = 1 := by
  have hS := S.rank_le_card_width
  have hzero : S.rank = 0 := by simpa using hS
  have hd := GibbsPhaseRule.gibbs_phase_rule_nonreactive D S h hzero
  simp at hd
  omega

variable {ph : Phases} {P : ℝ → ℝ} {T R : ℝ}

/-- Chain rule for the molar chemical potential along a pressure graph. -/
theorem chemicalPotential_hasDerivAt {g : Potential} {p' : ℝ}
    (hg : DifferentiableAt ℝ g (T, P T)) (hp : HasDerivAt P p' T) :
    HasDerivAt (fun t => g (t, P t))
      (-molarEntropy g (T, P T) + molarVolume g (T, P T) * p') T := by
  have hpath := HasDerivAt.prodMk (hasDerivAt_id' T) hp
  have hc := hg.hasFDerivAt.comp_hasDerivAt_of_eq T hpath rfl
  apply hc.congr_deriv
  have hv : ((1, p') : ℝ × ℝ) = (1, 0) + p' • (0, 1) := by simp
  change fderiv ℝ g (T, P T) (1, p') = _
  rw [hv, map_add, map_smul]
  simp [molarEntropy, molarVolume, mul_comm]

/-- Differentiated equality of chemical potentials, valid even at zero volume jump. -/
theorem coexistence_tangent (h : CoexistenceAt ph P T) :
    deriv P T * jump molarVolume ph (T, P T) = jump molarEntropy ph (T, P T) := by
  have ha := chemicalPotential_hasDerivAt h.first_diff h.pressure_diff.hasDerivAt
  have hb := chemicalPotential_hasDerivAt h.second_diff h.pressure_diff.hasDerivAt
  have he := ha.unique (hb.congr_of_eventuallyEq h.equilibrium)
  unfold jump
  linear_combination -he

theorem coexistence_enthalpy_jump
    (heq : ph.first (T, P T) = ph.second (T, P T)) :
    jump molarEnthalpy ph (T, P T) = T * jump molarEntropy ph (T, P T) := by
  simp only [jump, molarEnthalpy, heq]
  ring

theorem zero_volume_jump_forces_zero_entropy_jump (h : CoexistenceAt ph P T)
    (hv : jump molarVolume ph (T, P T) = 0) : jump molarEntropy ph (T, P T) = 0 := by
  simpa [hv] using (coexistence_tangent h).symm

theorem clapeyron_entropy_slope (h : CoexistenceAt ph P T)
    (hv : jump molarVolume ph (T, P T) ≠ 0) :
    deriv P T = jump molarEntropy ph (T, P T) / jump molarVolume ph (T, P T) :=
  (eq_div_iff hv).mpr (coexistence_tangent h)

theorem clapeyron_enthalpy_slope (h : CoexistenceAt ph P T) (hT : T ≠ 0)
    (hv : jump molarVolume ph (T, P T) ≠ 0) :
    deriv P T = jump molarEnthalpy ph (T, P T) / (T * jump molarVolume ph (T, P T)) := by
  apply (eq_div_iff (mul_ne_zero hT hv)).mpr
  rw [coexistence_enthalpy_jump h.equilibrium.eq_of_nhds, ← coexistence_tangent h]
  ring

theorem pressure_slope_pos_iff (h : ModelAssumptions ph P T) :
    0 < deriv P T ↔ 0 < jump molarEnthalpy ph (T, P T) * jump molarVolume ph (T, P T) := by
  rw [clapeyron_enthalpy_slope h.toCoexistenceAt h.temperature_pos.ne' h.volume_jump_ne,
    div_pos_iff, mul_pos_iff_of_pos_left h.temperature_pos,
    mul_neg_iff, mul_pos_iff]
  simp [h.temperature_pos, not_lt_of_gt h.temperature_pos]

/-- Endpoint continuity suffices; sign and coexistence are only needed in the interior. -/
theorem coexistence_pressure_strictMonoOn {I : Set ℝ} (hI : Convex ℝ I) (hc : ContinuousOn P I)
    (h : ∀ t ∈ interior I, ModelAssumptions ph P t)
    (hs : ∀ t ∈ interior I, 0 < jump molarEnthalpy ph (t, P t) * jump molarVolume ph (t, P t)) :
    StrictMonoOn P I :=
  strictMonoOn_of_deriv_pos hI hc fun t ht => (pressure_slope_pos_iff (h t ht)).2 (hs t ht)

/-- The ideal gas equation with a finite liquid volume determines the pressure-volume jump. -/
theorem idealVapour_volume_jump (hgas : P T * molarVolume ph.second (T, P T) = R * T) :
    P T * jump molarVolume ph (T, P T) = R * T - P T * molarVolume ph.first (T, P T) := by
  rw [jump, mul_sub, hgas]

/-- Exact logarithmic slope retaining the finite liquid molar volume. -/
theorem idealVapour_log_slope_finiteLiquid (h : ModelAssumptions ph P T) (hp : 0 < P T)
    (hgas : P T * molarVolume ph.second (T, P T) = R * T) :
    HasDerivAt (fun t => Real.log (P t))
      (jump molarEnthalpy ph (T, P T) / (T * (R * T - P T * molarVolume ph.first (T, P T)))) T := by
  apply (h.pressure_diff.hasDerivAt.log hp.ne').congr_deriv
  rw [clapeyron_enthalpy_slope h.toCoexistenceAt h.temperature_pos.ne' h.volume_jump_ne,
    ← idealVapour_volume_jump hgas, div_div]
  ring

/-- Neglecting the liquid volume turns the volume jump into the ideal gas molar volume. -/
theorem clausiusClapeyron_pressure_hasDerivAt (h : CoexistenceAt ph P T)
    (hT : 0 < T) (hp : 0 < P T) (hR : 0 < R)
    (hgas : P T * molarVolume ph.second (T, P T) = R * T)
    (hliquid : molarVolume ph.first (T, P T) = 0) :
    HasDerivAt P (P T * jump molarEnthalpy ph (T, P T) / (R * T ^ 2)) T := by
  have hv := idealVapour_volume_jump hgas
  rw [hliquid, mul_zero, sub_zero] at hv
  have hpos : 0 < jump molarVolume ph (T, P T) :=
    (mul_pos_iff_of_pos_left hp).mp (hv.symm ▸ mul_pos hR hT)
  apply h.pressure_diff.hasDerivAt.congr_deriv
  rw [clapeyron_enthalpy_slope h hT.ne' hpos.ne']
  field_simp
  linear_combination -jump molarEnthalpy ph (T, P T) * hv

theorem clausiusClapeyron_log_hasDerivAt (h : CoexistenceAt ph P T)
    (hT : 0 < T) (hp : 0 < P T) (hR : 0 < R)
    (hgas : P T * molarVolume ph.second (T, P T) = R * T)
    (hliquid : molarVolume ph.first (T, P T) = 0) :
    HasDerivAt (fun t => Real.log (P t)) (jump molarEnthalpy ph (T, P T) / (R * T ^ 2)) T := by
  apply ((clausiusClapeyron_pressure_hasDerivAt h hT hp hR hgas hliquid).log hp.ne').congr_deriv
  field_simp

/-- The two-temperature formula requires a constant enthalpy jump on the interval. -/
theorem clausiusClapeyron_two_temperatures {I : Set ℝ} {a b L : ℝ}
    (hI : Convex ℝ I) (ha : a ∈ I) (hb : b ∈ I) (hR : 0 < R)
    (h : ∀ t ∈ I, CoexistenceAt ph P t) (hT : ∀ t ∈ I, 0 < t) (hp : ∀ t ∈ I, 0 < P t)
    (hgas : ∀ t ∈ I, P t * molarVolume ph.second (t, P t) = R * t)
    (hliquid : ∀ t ∈ I, molarVolume ph.first (t, P t) = 0)
    (hL : ∀ t ∈ I, jump molarEnthalpy ph (t, P t) = L) :
    Real.log (P b / P a) = L / R * (1 / a - 1 / b) := by
  let F := fun t => Real.log (P t) + L / R / t
  have hd (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt F 0 I t := by
    have hl := clausiusClapeyron_log_hasDerivAt (h t ht) (hT t ht) (hp t ht) hR
      (hgas t ht) (hliquid t ht)
    rw [hL t ht] at hl
    apply (hl.fun_add ((hasDerivAt_const t (L / R)).fun_div (hasDerivAt_id' t)
      (hT t ht).ne')).hasDerivWithinAt.congr_deriv
    field_simp [(hT t ht).ne']
    ring
  have hbnd := hI.norm_image_sub_le_of_norm_hasDerivWithin_le hd (C := 0) (by simp) ha hb
  have heq : F b = F a := sub_eq_zero.mp (by simpa using hbnd)
  rw [Real.log_div (hp b hb).ne' (hp a ha).ne']
  dsimp [F] at heq
  linear_combination heq

/-- Explicit positive-volume phases with coexistence pressure P(T) = T. -/
theorem modelAssumptions_realizable :
    ∃ (ph : Phases) (P : ℝ → ℝ), ∀ T : ℝ, 0 < T →
      ModelAssumptions ph P T ∧ jump molarVolume ph (T, P T) = 1 ∧
        jump molarEnthalpy ph (T, P T) = T := by
  let A := ContinuousLinearMap.snd ℝ ℝ ℝ
  let B := A + A - ContinuousLinearMap.fst ℝ ℝ ℝ
  let pair : Phases := ⟨A, B⟩
  refine ⟨pair, id, ?_⟩
  intro t ht
  have hc : CoexistenceAt pair id t := by
    refine ⟨A.differentiableAt, B.differentiableAt, differentiableAt_id, ?_⟩
    exact Filter.Eventually.of_forall fun x => by simp [pair, B, A]
  have hv : jump molarVolume pair (t, id t) = 1 := by
    change fderiv ℝ (⇑B) (t, t) (0, 1) - fderiv ℝ (⇑A) (t, t) (0, 1) = 1
    rw [A.fderiv, B.fderiv]
    simp [A, B]
  refine ⟨⟨hc, ht, hv ▸ one_ne_zero⟩, hv, ?_⟩
  rw [coexistence_enthalpy_jump hc.equilibrium.eq_of_nhds, ← coexistence_tangent hc, hv]
  simp

/-- Recover both the physical pressure derivative and its sign from the local model. -/
theorem modelAssumptions_bridge (h : ModelAssumptions ph P T) :
    HasDerivAt P (jump molarEnthalpy ph (T, P T) / (T * jump molarVolume ph (T, P T))) T ∧
      (0 < deriv P T ↔ 0 < jump molarEnthalpy ph (T, P T) * jump molarVolume ph (T, P T)) :=
  ⟨h.pressure_diff.hasDerivAt.congr_deriv
    (clapeyron_enthalpy_slope h.toCoexistenceAt h.temperature_pos.ne' h.volume_jump_ne),
    pressure_slope_pos_iff h⟩

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions
    ⟨Prod.snd, fun z => z.2 + z.2 - z.1⟩ id 1) := by
  let A := ContinuousLinearMap.snd ℝ ℝ ℝ
  let B := A + A - ContinuousLinearMap.fst ℝ ℝ ℝ
  refine ⟨⟨⟨A.differentiableAt, B.differentiableAt, differentiableAt_id,
    Filter.Eventually.of_forall fun t => by simp⟩, zero_lt_one, ?_⟩⟩
  change fderiv ℝ (⇑B) (1, 1) (0, 1) - fderiv ℝ (⇑A) (1, 1) (0, 1) ≠ 0
  rw [A.fderiv, B.fderiv]
  norm_num [A, B]

end ChemPaperLib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron
