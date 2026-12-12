import ChemPaperLib.AnalyticalChemistry.SolubilityProductPrecipitation
import ChemPaperLib.Kinetics.MassAction
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Equilibrium of a sparingly soluble salt

One mole of pure solid releases m moles of A and n moles of B. Activities
are free concentrations in standard concentration units in an ideal dilute
solution. A single added salt supplies an initial concentration c of B.
There is no hydrolysis, complexation, ion pairing or solid solution.
The solid has unit activity. Energies below are in units of RT at fixed
positive temperature. A negative precipitation Gibbs energy concerns the
thermodynamic direction, independently of nucleation kinetics.

Reference: Stumm and Morgan, Aquatic Chemistry, 3rd ed. (1996), Ch. 6.
-/

namespace ChemPaperLib.EnvironmentalAndGeochemistry.SolubilityProduct

noncomputable section

open scoped NNReal
open ChemPaperLib.AnalyticalChemistry.SolubilityProductPrecipitation (molarSolubility)

structure ModelAssumptions (m n : ℕ) (Ksp : ℝ) : Prop where
  m_pos : 0 < m
  n_pos : 0 < n
  ksp_pos : 0 < Ksp

/-- The aqueous product complex of the mass-action reaction. -/
def ionProduct (m n : ℕ) (a b : ℝ) : ℝ :=
  Kinetics.monomial (fun i : Bool => if i then m else n)
    (fun i : Bool => if i then a else b)

theorem ionProduct_eq (m n : ℕ) (a b : ℝ) :
    ionProduct m n a b = a ^ m * b ^ n := by
  simp [ionProduct, Kinetics.monomial]

/-- The pure solid contributes a factor of one to the dissolution flux. -/
theorem detailedBalance_iff {m n : ℕ} {a b kD kP : ℝ} (hp : 0 < kP) :
    kD = kP * ionProduct m n a b ↔ a ^ m * b ^ n = kD / kP := by
  rw [ionProduct_eq, eq_div_iff hp.ne', mul_comm kP, eq_comm]

/-- Ion product after dissolving s moles per unit volume into background c. -/
def dissolutionProduct (m n : ℕ) (c s : ℝ) : ℝ :=
  ionProduct m n (m * s) (n * s + c)

theorem pureWater_product (m n : ℕ) (s : ℝ) :
    dissolutionProduct m n 0 s = ((m : ℝ) ^ m * (n : ℝ) ^ n) * s ^ (m + n) := by
  simp only [dissolutionProduct, ionProduct_eq, add_zero, mul_pow, pow_add]
  ring

variable {m n : ℕ} {Ksp : ℝ}

theorem dissolutionProduct_strictMonoOn (hm : 0 < m) (hn : 0 < n) {c : ℝ} (hc : 0 ≤ c) :
    StrictMonoOn (dissolutionProduct m n c) (Set.Ici 0) := by
  intro s hs t _ hst
  change 0 ≤ s at hs
  have ht := hs.trans_lt hst
  simp only [dissolutionProduct, ionProduct_eq]
  apply mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
  · exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hst.le (Nat.cast_nonneg m)) _
  · apply pow_lt_pow_left₀ _ (by positivity) hn.ne'
    exact add_lt_add_left (mul_lt_mul_of_pos_left hst (Nat.cast_pos.mpr hn)) _
  · positivity
  · positivity

theorem existsUnique_solubility (M : ModelAssumptions m n Ksp) {c : ℝ} (hc : 0 ≤ c) :
    ∃! s : ℝ, 0 < s ∧ dissolutionProduct m n c s = Ksp := by
  let u := molarSolubility Ksp m n
  have hu : 0 < u := AnalyticalChemistry.SolubilityProductPrecipitation.molarSolubility_pos
    M.ksp_pos M.m_pos M.n_pos
  have hwater := AnalyticalChemistry.SolubilityProductPrecipitation.ionProduct_eq M.m_pos M.n_pos
    (AnalyticalChemistry.SolubilityProductPrecipitation.molarSolubility_rpow M.ksp_pos M.m_pos M.n_pos)
  have upper : Ksp ≤ dissolutionProduct m n c u := by
    rw [← hwater, dissolutionProduct, ionProduct_eq]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (mul_nonneg (Nat.cast_nonneg m) hu.le) _)
    exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg n) hu.le) (le_add_of_nonneg_right hc) n
  have atZero : dissolutionProduct m n c 0 = 0 := by
    simp [dissolutionProduct, ionProduct_eq, zero_pow M.m_pos.ne']
  have hcont : Continuous (dissolutionProduct m n c) := by
    unfold dissolutionProduct
    simp_rw [ionProduct_eq]
    fun_prop
  obtain ⟨s, hs, heq⟩ := intermediate_value_Icc hu.le hcont.continuousOn
    (show Ksp ∈ Set.Icc (dissolutionProduct m n c 0) _ from ⟨atZero.le.trans M.ksp_pos.le, upper⟩)
  have hspos : 0 < s := hs.1.lt_of_ne (by
    rintro rfl
    exact M.ksp_pos.ne' (heq.symm.trans atZero))
  refine ⟨s, ⟨hspos, heq⟩, ?_⟩
  rintro t ⟨ht, hteq⟩
  exact (dissolutionProduct_strictMonoOn M.m_pos M.n_pos hc).injOn ht.le hspos.le (hteq.trans heq.symm)

/-- Equilibrium extent chosen from the unique positive root. -/
def solubility (M : ModelAssumptions m n Ksp) (c : ℝ≥0) : ℝ :=
  (existsUnique_solubility M c.property).exists.choose

theorem solubility_spec (M : ModelAssumptions m n Ksp) (c : ℝ≥0) :
    0 < solubility M c ∧ dissolutionProduct m n c (solubility M c) = Ksp :=
  (existsUnique_solubility M c.property).exists.choose_spec

theorem pureWater_solubility (M : ModelAssumptions m n Ksp) :
    solubility M 0 = (Ksp / ((m : ℝ) ^ m * (n : ℝ) ^ n)) ^ (1 / ((m : ℝ) + n)) := by
  obtain ⟨hpos, heq⟩ := solubility_spec M 0
  change dissolutionProduct m n 0 _ = Ksp at heq
  rw [pureWater_product, mul_comm] at heq
  apply AnalyticalChemistry.SolubilityProductPrecipitation.molarSolubility_unique
    M.ksp_pos M.m_pos M.n_pos hpos
  exact (eq_div_iff (mul_pos (pow_pos (Nat.cast_pos.mpr M.m_pos) m)
    (pow_pos (Nat.cast_pos.mpr M.n_pos) n)).ne').2 heq

theorem solubility_strictAnti (M : ModelAssumptions m n Ksp) : StrictAnti (solubility M) := by
  intro c d hcd
  obtain ⟨hs, heq⟩ := solubility_spec M c
  obtain ⟨ht, hteq⟩ := solubility_spec M d
  exact AnalyticalChemistry.SolubilityProductPrecipitation.commonIon_strictAnti_general
    (Ksp := Ksp) (c₀₁ := (c : ℝ)) (c₀₂ := (d : ℝ)) M.m_pos M.n_pos c.property hcd hs ht
    (by simpa only [dissolutionProduct, ionProduct_eq] using heq)
    (by simpa only [dissolutionProduct, ionProduct_eq] using hteq)

theorem commonIon_lt_pureWater (M : ModelAssumptions m n Ksp) {c : ℝ≥0} (hc : 0 < c) :
    solubility M c < solubility M 0 := solubility_strictAnti M hc

/-- Standard Gibbs energy g refers to dissolution. For precipitation the
solid is formed and the two ideal ion chemical potentials are subtracted. -/
def precipitationGibbs (m n : ℕ) (g a b : ℝ) : ℝ :=
  -g - m * Real.log a - n * Real.log b

/-- Equilibrium constant from the standard dissolution Gibbs energy in units of RT. -/
def equilibriumConstant (g : ℝ) : ℝ := Real.exp (-g)

theorem precipitationGibbs_eq_neg_log_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (g : ℝ) :
    precipitationGibbs m n g a b = -Real.log (ionProduct m n a b / equilibriumConstant g) := by
  rw [ionProduct_eq, equilibriumConstant, Real.log_div (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (pow_pos ha m).ne' (pow_pos hb n).ne', Real.log_pow, Real.log_pow, Real.log_exp]
  unfold precipitationGibbs
  ring

theorem precipitation_favorable_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (g : ℝ) :
    precipitationGibbs m n g a b < 0 ↔ equilibriumConstant g < ionProduct m n a b := by
  rw [precipitationGibbs_eq_neg_log_ratio ha hb, neg_lt_zero, equilibriumConstant, Real.log_pos_iff,
    one_lt_div (Real.exp_pos _)]
  rw [ionProduct_eq]
  positivity

theorem chemicalEquilibrium_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (g : ℝ) :
    precipitationGibbs m n g a b = 0 ↔ equilibriumConstant g = a ^ m * b ^ n := by
  rw [precipitationGibbs_eq_neg_log_ratio ha hb, ionProduct_eq, neg_eq_zero,
    ← Real.log_one, Real.log_injOn_pos.eq_iff, equilibriumConstant, div_eq_one_iff_eq (Real.exp_pos _).ne', eq_comm]
  · change 0 < _ / equilibriumConstant g
    exact div_pos (mul_pos (pow_pos ha _) (pow_pos hb _)) (Real.exp_pos _)
  · exact (zero_lt_one : (0 : ℝ) < 1)

/-- The conventional base-ten saturation index, on positive activities. -/
def saturationIndex (Q Ksp : ℝ) : ℝ := Real.logb 10 (Q / Ksp)

theorem saturationIndex_pos_iff {Q : ℝ} (hQ : 0 < Q) (hK : 0 < Ksp) :
    0 < saturationIndex Q Ksp ↔ Ksp < Q := by
  rw [saturationIndex, Real.logb_pos_iff (by norm_num) (div_pos hQ hK), one_lt_div hK]

theorem saturationIndex_neg_iff {Q : ℝ} (hQ : 0 < Q) (hK : 0 < Ksp) :
    saturationIndex Q Ksp < 0 ↔ Q < Ksp := by
  rw [saturationIndex, Real.logb_neg_iff (by norm_num) (div_pos hQ hK), div_lt_one hK]

theorem saturationIndex_zero_iff {Q : ℝ} (hQ : 0 < Q) (hK : 0 < Ksp) :
    saturationIndex Q Ksp = 0 ↔ Q = Ksp := by
  rw [le_antisymm_iff, ← not_lt, ← not_lt, saturationIndex_pos_iff hQ hK,
    saturationIndex_neg_iff hQ hK]
  exact ⟨fun h => le_antisymm (le_of_not_gt h.1) (le_of_not_gt h.2),
    fun h => ⟨h ▸ lt_irrefl _, h ▸ lt_irrefl _⟩⟩

/-- At the solubility selected by the material balance, the solid and ions
also have equal chemical potentials per formula unit. -/
theorem modelAssumptions_bridge (M : ModelAssumptions m n Ksp) (c : ℝ≥0) :
    precipitationGibbs m n (-Real.log Ksp) (m * solubility M c) (n * solubility M c + c) = 0 := by
  obtain ⟨hs, hsat⟩ := solubility_spec M c
  have ha := mul_pos (Nat.cast_pos.mpr M.m_pos) hs
  have hb := add_pos_of_pos_of_nonneg (mul_pos (Nat.cast_pos.mpr M.n_pos) hs) c.coe_nonneg
  apply (chemicalEquilibrium_iff ha hb _).2
  rw [equilibriumConstant, neg_neg, Real.exp_log M.ksp_pos]
  simpa only [dissolutionProduct, ionProduct_eq] using hsat.symm

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions 1 1 1) :=
  ⟨⟨by decide, by decide, zero_lt_one⟩⟩

end ChemPaperLib.EnvironmentalAndGeochemistry.SolubilityProduct
