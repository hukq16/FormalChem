import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import ChemPaperLib.Thermodynamics.LeverRule

/-!
# Eutectic microconstituents in binary alloys

## Model

A binary alloy of overall solute mass fraction `c0` solidifies in equilibrium in the
two-phase fields adjacent to a eutectic isotherm. Just above the eutectic temperature
the alloy is a mixture of primary `alpha` solid of composition `cAlpha` and liquid of the
eutectic composition `cEutectic`. Just below the eutectic temperature the two phases are
`alpha` of composition `cAlpha` and `beta` of composition `cBeta`, with
`cAlpha < cEutectic < cBeta`. The three phase-boundary compositions are constant, and a
hypoeutectic alloy satisfies `cAlpha < c0 < cEutectic`.

## Mass balances

Each terminal composition is fixed by the phase boundary, so the solute balance, the
solvent balance and the normalisation of the phase fractions leave exactly one solution
for the fractions. Those solutions are the lever fractions of
`ChemPaperLib.Thermodynamics.LeverRule` evaluated at the eutectic tie lines, so this file
specialises that derivation rather than repeating it, and adds the microconstituent
bookkeeping that connects the two tie lines.

Just above the isotherm the fraction of primary `alpha` is the lever fraction of `alpha`
across the tie line `cAlpha`--`cEutectic`, and the remaining liquid, the fraction across
the same tie line belonging to `cEutectic`, solidifies into the eutectic
microconstituent. Just below the isotherm the total `alpha` fraction is the lever
fraction of `alpha` across the tie line `cAlpha`--`cBeta`. The `alpha` inside the
eutectic microconstituent has the same weight fraction as the total `alpha` minus the
primary `alpha`, which gives the decomposition of the total `alpha` fraction.

Interfacial energy, non-equilibrium coring, finite phase-composition ranges with
temperature and the kinetics of the eutectic reaction are excluded.
-/

namespace ChemPaperLib.MaterialsAndSolidState.LeverRule

noncomputable section

/-- Mass fraction of proeutectic (primary) `alpha` in an alloy of composition `c0` that
solidifies just above the eutectic isotherm, from the tie line with endpoints `cAlpha`
and `cEutectic`. -/
def proeutecticFraction (c0 cAlpha cEutectic : ℝ) : ℝ :=
  ChemPaperLib.Thermodynamics.LeverRule.leverFractionL c0 cAlpha cEutectic

/-- Mass fraction of the eutectic microconstituent, the liquid present just above the
isotherm and fully consumed by the eutectic reaction. -/
def eutecticMicroconstituentFraction (c0 cAlpha cEutectic : ℝ) : ℝ :=
  ChemPaperLib.Thermodynamics.LeverRule.leverFractionV c0 cAlpha cEutectic

/-- Total mass fraction of the `alpha` phase below the eutectic temperature, from the
tie line with endpoints `cAlpha` and `cBeta`. -/
def totalAlphaFraction (c0 cAlpha cBeta : ℝ) : ℝ :=
  ChemPaperLib.Thermodynamics.LeverRule.leverFractionL c0 cAlpha cBeta

/-- Mass fraction of `alpha` carried by the eutectic microconstituent: the internal
lever fraction of `alpha` inside a lamellar mixture of overall composition `cEutectic`,
multiplied by the mass fraction of that mixture. -/
def eutecticAlphaFraction (c0 cAlpha cEutectic cBeta : ℝ) : ℝ :=
  (cBeta - cEutectic) / (cBeta - cAlpha) *
    eutecticMicroconstituentFraction c0 cAlpha cEutectic

/-- Hypothesis bundle for a hypoeutectic binary alloy with constant terminal phase
compositions. -/
structure ModelAssumptions where
  /-- Composition of the `alpha` solid at the eutectic temperature, the maximum
  solubility of solute in `alpha`. -/
  cAlpha : ℝ
  /-- Eutectic composition. -/
  cEutectic : ℝ
  /-- Composition of the `beta` solid at the eutectic temperature. -/
  cBeta : ℝ
  /-- Overall alloy composition. -/
  c0 : ℝ
  /-- The tie line of the eutectic isotherm is nondegenerate on the `alpha` side. -/
  hAlphaEutectic : cAlpha < cEutectic
  /-- The tie line of the eutectic isotherm is nondegenerate on the `beta` side. -/
  hEutecticBeta : cEutectic < cBeta
  /-- The alloy lies to the right of the maximum `alpha` solubility. -/
  hAlphaAlloy : cAlpha < c0
  /-- The alloy is hypoeutectic. -/
  hAlloyEutectic : c0 < cEutectic

/-- The two microconstituent fractions determined just above the eutectic isotherm sum
to one. -/
theorem microconstituentFractions_sum {c0 cAlpha cEutectic : ℝ}
    (hsep : cAlpha ≠ cEutectic) :
    proeutecticFraction c0 cAlpha cEutectic +
        eutecticMicroconstituentFraction c0 cAlpha cEutectic = 1 :=
  ChemPaperLib.Thermodynamics.LeverRule.leverFractions_sum (x := c0) hsep.symm

/-- The proeutectic and eutectic microconstituent fractions are uniquely fixed by the
mass balance just above the eutectic isotherm. -/
theorem microconstituentFractions_unique {c0 cAlpha cEutectic fAlpha fLiquid : ℝ}
    (hsep : cAlpha < cEutectic) (hsum : fAlpha + fLiquid = 1)
    (hmass : fAlpha * cAlpha + fLiquid * cEutectic = c0) :
    fAlpha = proeutecticFraction c0 cAlpha cEutectic ∧
      fLiquid = eutecticMicroconstituentFraction c0 cAlpha cEutectic :=
  ChemPaperLib.Thermodynamics.LeverRule.phaseFractions_unique hsep.ne' hsum hmass

/-- The proeutectic fraction is nonnegative for an alloy at or to the right of the
maximum `alpha` solubility. -/
theorem proeutecticFraction_nonneg {c0 cAlpha cEutectic : ℝ} (h0E : c0 ≤ cEutectic)
    (hAE : cAlpha < cEutectic) :
    0 ≤ proeutecticFraction c0 cAlpha cEutectic := by
  unfold proeutecticFraction ChemPaperLib.Thermodynamics.LeverRule.leverFractionL
  exact div_nonneg (sub_nonneg.mpr h0E) (sub_nonneg.mpr hAE.le)

/-- The proeutectic fraction is at most one for an alloy at or to the right of the
maximum `alpha` solubility. -/
theorem proeutecticFraction_le_one {c0 cAlpha cEutectic : ℝ} (hA0 : cAlpha ≤ c0)
    (hAE : cAlpha < cEutectic) :
    proeutecticFraction c0 cAlpha cEutectic ≤ 1 := by
  unfold proeutecticFraction ChemPaperLib.Thermodynamics.LeverRule.leverFractionL
  exact (div_le_one (sub_pos.mpr hAE)).mpr (by linarith)

/-- The eutectic microconstituent fraction is nonnegative for an alloy at or to the
right of the maximum `alpha` solubility. -/
theorem eutecticMicroconstituent_nonneg {c0 cAlpha cEutectic : ℝ} (hA0 : cAlpha ≤ c0)
    (hAE : cAlpha < cEutectic) :
    0 ≤ eutecticMicroconstituentFraction c0 cAlpha cEutectic := by
  unfold eutecticMicroconstituentFraction ChemPaperLib.Thermodynamics.LeverRule.leverFractionV
  exact div_nonneg (sub_nonneg.mpr hA0) (sub_nonneg.mpr hAE.le)

/-- The eutectic microconstituent fraction is at most one for an alloy at or to the
left of the eutectic composition. -/
theorem eutecticMicroconstituent_le_one {c0 cAlpha cEutectic : ℝ} (h0E : c0 ≤ cEutectic)
    (hAE : cAlpha < cEutectic) :
    eutecticMicroconstituentFraction c0 cAlpha cEutectic ≤ 1 := by
  unfold eutecticMicroconstituentFraction ChemPaperLib.Thermodynamics.LeverRule.leverFractionV
  exact (div_le_one (sub_pos.mpr hAE)).mpr (by linarith)

/-- At the maximum `alpha` solubility the eutectic microconstituent fraction vanishes:
the alloy is single-phase `alpha` above the isotherm. -/
theorem eutecticMicroconstituent_endpoint_solubility (cAlpha cEutectic : ℝ) :
    eutecticMicroconstituentFraction cAlpha cAlpha cEutectic = 0 := by
  unfold eutecticMicroconstituentFraction ChemPaperLib.Thermodynamics.LeverRule.leverFractionV
  simp

/-- At the eutectic composition the eutectic microconstituent fraction is one and no
primary `alpha` forms above the isotherm. -/
theorem eutecticMicroconstituent_endpoint_eutectic {cAlpha cEutectic : ℝ}
    (hsep : cAlpha ≠ cEutectic) :
    eutecticMicroconstituentFraction cEutectic cAlpha cEutectic = 1 := by
  unfold eutecticMicroconstituentFraction ChemPaperLib.Thermodynamics.LeverRule.leverFractionV
  exact div_self (sub_ne_zero.mpr hsep.symm)

/-- The eutectic microconstituent fraction is affine in the alloy composition, with
slope the reciprocal of the eutectic tie-line segment. -/
theorem eutecticMicroconstituent_slope (c0 step cAlpha cEutectic : ℝ)
    (hAE : cAlpha < cEutectic) :
    eutecticMicroconstituentFraction (c0 + step) cAlpha cEutectic -
        eutecticMicroconstituentFraction c0 cAlpha cEutectic =
      step / (cEutectic - cAlpha) := by
  unfold eutecticMicroconstituentFraction ChemPaperLib.Thermodynamics.LeverRule.leverFractionV
  field_simp
  ring

/-- The eutectic microconstituent fraction is strictly increasing in the alloy
composition for a nondegenerate eutectic tie line. -/
theorem eutecticMicroconstituent_strictMono {c0 c1 cAlpha cEutectic : ℝ}
    (hAE : cAlpha < cEutectic) (h01 : c0 < c1) :
    eutecticMicroconstituentFraction c0 cAlpha cEutectic <
      eutecticMicroconstituentFraction c1 cAlpha cEutectic := by
  unfold eutecticMicroconstituentFraction ChemPaperLib.Thermodynamics.LeverRule.leverFractionV
  exact div_lt_div_of_pos_right (by linarith) (sub_pos.mpr hAE)

/-- The proeutectic fraction is strictly decreasing in the alloy composition for a
nondegenerate eutectic tie line. -/
theorem proeutecticFraction_strictAnti {c0 c1 cAlpha cEutectic : ℝ}
    (hAE : cAlpha < cEutectic) (h01 : c0 < c1) :
    proeutecticFraction c1 cAlpha cEutectic <
      proeutecticFraction c0 cAlpha cEutectic := by
  unfold proeutecticFraction ChemPaperLib.Thermodynamics.LeverRule.leverFractionL
  exact div_lt_div_of_pos_right (by linarith) (sub_pos.mpr hAE)

/-- The total `alpha` fraction below the eutectic temperature lies in the unit
interval. -/
theorem totalAlphaFraction_bounds {c0 cAlpha cBeta : ℝ} (hA0 : cAlpha ≤ c0)
    (h0B : c0 ≤ cBeta) (hAB : cAlpha < cBeta) :
    0 ≤ totalAlphaFraction c0 cAlpha cBeta ∧ totalAlphaFraction c0 cAlpha cBeta ≤ 1 := by
  unfold totalAlphaFraction ChemPaperLib.Thermodynamics.LeverRule.leverFractionL
  have hd : 0 < cBeta - cAlpha := sub_pos.mpr hAB
  exact ⟨div_nonneg (sub_nonneg.mpr h0B) hd.le,
    (div_le_one hd).mpr (by linarith)⟩

/-- The total `alpha` fraction equals one at the `alpha` endpoint and zero at the
`beta` endpoint of the solid tie line. -/
theorem totalAlphaFraction_endpoints {cAlpha cBeta : ℝ} (hsep : cAlpha ≠ cBeta) :
    totalAlphaFraction cAlpha cAlpha cBeta = 1 ∧ totalAlphaFraction cBeta cAlpha cBeta = 0 := by
  unfold totalAlphaFraction ChemPaperLib.Thermodynamics.LeverRule.leverFractionL
  exact ⟨div_self (sub_ne_zero.mpr hsep.symm), by simp⟩

/-- The `alpha` inside the eutectic microconstituent has strictly positive mass
fraction for a hypoeutectic alloy strictly above the maximum `alpha` solubility. -/
private theorem eutecticAlphaFraction_pos {c0 cAlpha cEutectic cBeta : ℝ}
    (hA0 : cAlpha < c0) (hAE : cAlpha < cEutectic) (hEB : cEutectic < cBeta) :
    0 < eutecticAlphaFraction c0 cAlpha cEutectic cBeta := by
  unfold eutecticAlphaFraction
  have hd : 0 < cBeta - cAlpha := by linarith
  have hinner : 0 <
      eutecticMicroconstituentFraction c0 cAlpha cEutectic := by
    unfold eutecticMicroconstituentFraction ChemPaperLib.Thermodynamics.LeverRule.leverFractionV
    exact div_pos (by linarith) (sub_pos.mpr hAE)
  exact mul_pos (div_pos (by linarith) hd) hinner

/-- The total `alpha` fraction below the eutectic temperature decomposes into the
proeutectic `alpha` formed above the isotherm and the `alpha` of the eutectic
microconstituent. -/
theorem totalAlphaFraction_decomposition {c0 cAlpha cEutectic cBeta : ℝ}
    (hAE : cAlpha ≠ cEutectic) (hAB : cAlpha ≠ cBeta) :
    totalAlphaFraction c0 cAlpha cBeta =
      proeutecticFraction c0 cAlpha cEutectic +
        eutecticAlphaFraction c0 cAlpha cEutectic cBeta := by
  unfold totalAlphaFraction proeutecticFraction eutecticAlphaFraction
    eutecticMicroconstituentFraction
    ChemPaperLib.Thermodynamics.LeverRule.leverFractionL
    ChemPaperLib.Thermodynamics.LeverRule.leverFractionV
  field_simp
  ring

/-- Below the eutectic temperature the alloy carries strictly more `alpha` than the
proeutectic fraction, because the eutectic microconstituent contributes additional
`alpha`. -/
theorem proeutecticFraction_lt_totalAlphaFraction {c0 cAlpha cEutectic cBeta : ℝ}
    (hA0 : cAlpha < c0) (hAE : cAlpha < cEutectic) (hEB : cEutectic < cBeta) :
    proeutecticFraction c0 cAlpha cEutectic < totalAlphaFraction c0 cAlpha cBeta := by
  have hdec := totalAlphaFraction_decomposition (c0 := c0) (cAlpha := cAlpha)
    (cEutectic := cEutectic) (cBeta := cBeta) hAE.ne (hAE.trans hEB).ne
  have hpos := eutecticAlphaFraction_pos hA0 hAE hEB
  linarith

/-- All hypotheses of the model are consumed: the microconstituent fractions are
normalised, lie strictly inside the unit interval, and the total `alpha` fraction below
the isotherm exceeds the proeutectic fraction. -/
theorem modelAssumptions_bridge (M : ModelAssumptions) :
    proeutecticFraction M.c0 M.cAlpha M.cEutectic +
        eutecticMicroconstituentFraction M.c0 M.cAlpha M.cEutectic = 1 ∧
      0 < proeutecticFraction M.c0 M.cAlpha M.cEutectic ∧
      proeutecticFraction M.c0 M.cAlpha M.cEutectic < 1 ∧
      0 < eutecticMicroconstituentFraction M.c0 M.cAlpha M.cEutectic ∧
      eutecticMicroconstituentFraction M.c0 M.cAlpha M.cEutectic < 1 ∧
      totalAlphaFraction M.c0 M.cAlpha M.cBeta =
        proeutecticFraction M.c0 M.cAlpha M.cEutectic +
          eutecticAlphaFraction M.c0 M.cAlpha M.cEutectic M.cBeta ∧
      proeutecticFraction M.c0 M.cAlpha M.cEutectic <
        totalAlphaFraction M.c0 M.cAlpha M.cBeta := by
  have hsum := microconstituentFractions_sum (c0 := M.c0) M.hAlphaEutectic.ne
  have hproLe := proeutecticFraction_le_one M.hAlphaAlloy.le M.hAlphaEutectic
  have heuLe := eutecticMicroconstituent_le_one M.hAlloyEutectic.le M.hAlphaEutectic
  have heuPos : 0 < eutecticMicroconstituentFraction M.c0 M.cAlpha M.cEutectic := by
    unfold eutecticMicroconstituentFraction ChemPaperLib.Thermodynamics.LeverRule.leverFractionV
    exact div_pos (sub_pos.mpr M.hAlphaAlloy) (sub_pos.mpr M.hAlphaEutectic)
  have hproPos : 0 < proeutecticFraction M.c0 M.cAlpha M.cEutectic := by
    unfold proeutecticFraction ChemPaperLib.Thermodynamics.LeverRule.leverFractionL
    exact div_pos (sub_pos.mpr M.hAlloyEutectic) (sub_pos.mpr M.hAlphaEutectic)
  exact ⟨hsum, hproPos, by linarith, heuPos, by linarith,
    totalAlphaFraction_decomposition (c0 := M.c0) (cAlpha := M.cAlpha)
      (cEutectic := M.cEutectic) (cBeta := M.cBeta) M.hAlphaEutectic.ne
      (M.hAlphaEutectic.trans M.hEutecticBeta).ne,
    proeutecticFraction_lt_totalAlphaFraction M.hAlphaAlloy M.hAlphaEutectic
      M.hEutecticBeta⟩

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨{
    cAlpha := 0
    cEutectic := 1 / 2
    cBeta := 1
    c0 := 1 / 4
    hAlphaEutectic := by norm_num
    hEutecticBeta := by norm_num
    hAlphaAlloy := by norm_num
    hAlloyEutectic := by norm_num }⟩

end ChemPaperLib.MaterialsAndSolidState.LeverRule
