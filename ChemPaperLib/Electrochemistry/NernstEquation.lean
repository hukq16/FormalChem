import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic
import ChemPaperLib.Electrochemistry.ElectrochemicalPotential
import ChemPaperLib.Thermodynamics.OpenThermodynamics
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The Nernst equation and reversible cell thermodynamics

For an ideal solution with a unit activity reference, the reaction quotient determines
the correction to the standard cell potential. At zero current, the equilibrium condition
relates the standard potential to the equilibrium constant. The Gibbs energy derivatives
give the temperature and pressure coefficients. The model excludes kinetic overpotentials,
junction potentials, and non-ideal activity coefficients.
-/

namespace ChemPaperLib.Electrochemistry.NernstEquation

noncomputable section

/-- Standard potential and positive parameters of a reversible cell. -/
structure ModelAssumptions where
  E0 : ℝ
  R : ℝ
  R_pos : 0 < R
  T : ℝ
  T_pos : 0 < T
  n : ℝ
  n_pos : 0 < n
  F : ℝ
  F_pos : 0 < F
  Q : ℝ
  Q_pos : 0 < Q

/-- The Nernst potential of a cell reaction with reaction quotient `Q`. -/
noncomputable def nernst (E0 R T n F Q : ℝ) : ℝ := E0 - (R * T / (n * F)) * Real.log Q

/-- The Nernst slope `R T / (n F)`. -/
noncomputable def nernstSlope (R T n F : ℝ) : ℝ := R * T / (n * F)

/-- The equilibrium constant implied by the standard potential. -/
noncomputable def equilibriumConstantFromE0 (E0 R T n F : ℝ) : ℝ :=
  Real.exp (n * F * E0 / (R * T))

/-- The cell potential obtained from the Gibbs energy of reaction, `E = -dG / (n F)`. -/
noncomputable def cellPotentialOfGibbs (dG n F : ℝ) : ℝ := -dG / (n * F)

theorem nernst_eq_standard_add_log_inv {E0 R T n F Q : ℝ} (hQ : 0 < Q) :
    nernst E0 R T n F Q = E0 + (R * T / (n * F)) * Real.log (1 / Q) := by
  rw [nernst, Real.log_div one_ne_zero hQ.ne', Real.log_one]
  ring

theorem nernst_at_unit_quotient {E0 R T n F : ℝ} : nernst E0 R T n F 1 = E0 := by
  simp [nernst]

theorem nernst_strictAntiOn {E0 R T n F : ℝ} (hRT : 0 < R * T) (hnF : 0 < n * F) :
    StrictAntiOn (nernst E0 R T n F) (Set.Ioi 0) := by
  intro x hx y _ hxy
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left (Real.log_lt_log hx hxy) (div_pos hRT hnF)) E0

theorem nernst_hasDerivAt_log {E0 R T n F Q : ℝ} (hQ : 0 < Q) :
    HasDerivAt (nernst E0 R T n F) (-(R * T / (n * F)) / Q) Q := by
  unfold nernst
  simpa [div_eq_mul_inv] using
    (((Real.hasDerivAt_log hQ.ne').const_mul (R * T / (n * F))).const_sub E0)

theorem nernst_slope_pos {R T n F : ℝ} (hR : 0 < R) (hT : 0 < T) (hn : 0 < n) (hF : 0 < F) :
    0 < nernstSlope R T n F := by
  exact div_pos (mul_pos hR hT) (mul_pos hn hF)

theorem equilibrium_constant_from_E0 {E0 R T n F : ℝ} :
    Real.log (equilibriumConstantFromE0 E0 R T n F) = n * F * E0 / (R * T) := by
  exact Real.log_exp _

theorem nernst_eq_zero_iff {E0 R T n F Q : ℝ} (hQ : 0 < Q) (hRT : R * T ≠ 0)
    (hnF : n * F ≠ 0) : nernst E0 R T n F Q = 0 ↔ Real.log Q = n * F * E0 / (R * T) := by
  rw [nernst_eq_standard_add_log_inv hQ, one_div, Real.log_inv, mul_neg, ← sub_eq_add_neg,
    sub_eq_zero, div_mul_eq_mul_div, eq_div_iff hnF, eq_div_iff hRT]
  constructor <;> intro h <;> linarith only [h]

theorem nernst_conc_cell {R T n F Q : ℝ} (hQ : 0 < Q) :
    nernst 0 R T n F Q = -(R * T / (n * F)) * Real.log Q := by
  rw [nernst_eq_standard_add_log_inv hQ, one_div, Real.log_inv]
  ring

theorem nernst_temperature_slope {E0 R n F Q : ℝ} (hQ : 0 < Q) (T : ℝ) :
    HasDerivAt (fun T => nernst E0 R T n F Q) (-(R / (n * F)) * Real.log Q) T := by
  simp_rw [nernst_eq_standard_add_log_inv hQ]
  simpa [one_div, neg_mul] using
    (((((hasDerivAt_id T).const_mul R).div_const (n * F)).mul_const (Real.log (1 / Q))).const_add E0)

theorem nernst_eq_gibbs {dG0 R T n F Q : ℝ} :
    nernst (-(dG0 / (n * F))) R T n F Q = cellPotentialOfGibbs (dG0 + R * T * Real.log Q) n F := by
  unfold nernst cellPotentialOfGibbs
  simp only [div_eq_mul_inv]
  ring

theorem nernst_temperatureCoefficient_of_gibbs {E dG : ℝ → ℝ → ℝ} {n F dS : ℝ} (hnF : n * F ≠ 0)
    (hE : ∀ T p : ℝ, E T p = -dG T p / (n * F)) {T p : ℝ}
    (hgibbs : HasDerivAt (fun T => dG T p) (-dS) T) :
    HasDerivAt (fun T => E T p) (dS / (n * F)) T := by
  simp_rw [hE]
  apply (hgibbs.neg.div (hasDerivAt_const T (n * F)) hnF).congr_deriv
  simp [sq, mul_div_mul_right _ _ hnF]

theorem nernst_pressureCoefficient_of_gibbs {E dG : ℝ → ℝ → ℝ} {n F dV : ℝ} (hnF : n * F ≠ 0)
    (hE : ∀ T p : ℝ, E T p = -dG T p / (n * F)) {T p : ℝ}
    (hgibbs : HasDerivAt (fun p => dG T p) dV p) :
    HasDerivAt (fun p => E T p) (-(dV / (n * F))) p := by
  simp_rw [hE]
  apply (hgibbs.neg.div (hasDerivAt_const p (n * F)) hnF).congr_deriv
  simp [sq, mul_div_mul_right _ _ hnF, neg_div]

theorem nernst_strictMono_in_E0 {R T n F : ℝ} (hRT : 0 < R * T) (hnF : 0 < n * F) {Q : ℝ}
    (hQ : 0 < Q) {E₁ E₂ : ℝ} (h : E₁ < E₂) : nernst E₁ R T n F Q < nernst E₂ R T n F Q := by
  -- Express both potentials in units of the positive Nernst slope.
  have hs := div_pos hRT hnF
  rw [nernst_eq_standard_add_log_inv hQ, nernst_eq_standard_add_log_inv hQ]
  apply (div_lt_div_iff_of_pos_right hs).mp
  simpa only [add_div, add_lt_add_iff_right] using (div_lt_div_iff_of_pos_right hs).mpr h

theorem nernst_additive_in_log {E0 R T n F Q₁ Q₂ : ℝ} (h₁ : 0 < Q₁) (h₂ : 0 < Q₂) :
    nernst E0 R T n F (Q₁ * Q₂) = nernst E0 R T n F Q₁ + nernst E0 R T n F Q₂ - E0 := by
  rw [nernst, Real.log_mul h₁.ne' h₂.ne']
  unfold nernst
  ring

theorem nernst_le_standard_of_quotient_ge_one {E0 R T n F Q : ℝ} (hRT : 0 < R * T)
    (hnF : 0 < n * F) (hQ : 0 < Q) (hQ1 : 1 ≤ Q) : nernst E0 R T n F Q ≤ E0 := by
  exact sub_le_self _ (mul_nonneg (div_pos hRT hnF).le ((Real.log_nonneg_iff hQ).2 hQ1))

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    0 < nernstSlope M.R M.T M.n M.F ∧
      nernst M.E0 M.R M.T M.n M.F M.Q - M.E0 =
        -(M.R * M.T / (M.n * M.F)) * Real.log M.Q ∧
      0 < equilibriumConstantFromE0 M.E0 M.R M.T M.n M.F := by
  refine ⟨nernst_slope_pos M.R_pos M.T_pos M.n_pos M.F_pos, ?_, Real.exp_pos _⟩
  rw [nernst_eq_standard_add_log_inv M.Q_pos, one_div, Real.log_inv]
  ring


open scoped BigOperators

/-- Ideal-solution chemical potential `μ_i = μ_i^0 + R T log a_i`. -/
noncomputable def idealChemicalPotential (mu0 R T a : ℝ) : ℝ :=
  mu0 + R * T * Real.log a

/-- Reaction quotient `Q = ∏_i a_i ^ ν_i` for integer stoichiometry `ν`. -/
noncomputable def reactionQuotient {ι : Type*} [Fintype ι] (ν : ι → ℤ) (a : ι → ℝ) : ℝ :=
  ∏ i, a i ^ ν i

/-- Standard reaction Gibbs energy `Δ_r G^0 = ∑_i ν_i μ_i^0`. -/
noncomputable def standardReactionGibbs {ι : Type*} [Fintype ι] (ν : ι → ℤ) (mu0 : ι → ℝ) : ℝ :=
  Thermodynamics.stoichPotential (fun i (_ : Unit) => ν i) mu0 ()

/-- Reaction Gibbs energy `Δ_r G = ∑_i ν_i μ_i`. -/
noncomputable def reactionGibbs {ι : Type*} [Fintype ι] (ν : ι → ℤ) (mu : ι → ℝ) : ℝ :=
  Thermodynamics.stoichPotential (fun i (_ : Unit) => ν i) mu ()

private theorem idealCellPotential {ι : Type*} [Fintype ι] {ν : ι → ℤ} {mu0 a : ι → ℝ}
    {R T n F : ℝ} (ha : ∀ i, 0 < a i) :
    cellPotentialOfGibbs (reactionGibbs ν (fun i => idealChemicalPotential (mu0 i) R T (a i))) n F =
      nernst (cellPotentialOfGibbs (standardReactionGibbs ν mu0) n F) R T n F (reactionQuotient ν a) := by
  have hG : reactionGibbs ν (fun i => idealChemicalPotential (mu0 i) R T (a i)) =
      standardReactionGibbs ν mu0 + R * T * Real.log (reactionQuotient ν a) := by
    unfold reactionGibbs standardReactionGibbs Thermodynamics.stoichPotential reactionQuotient
    rw [Real.log_prod (fun i _ => (zpow_pos (ha i) (ν i)).ne')]
    simp only [idealChemicalPotential, Real.log_zpow, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hG, ← nernst_eq_gibbs]
  simp only [cellPotentialOfGibbs, neg_div]

/-- Electron electrochemical balance fixes the cathode potential relative to the anode. -/
theorem cellEMF_of_electrochem_balance {dG n F muE phiAlpha phiBeta : ℝ}
    (hnF : n * F ≠ 0)
    (hbal : dG + n * (ElectrochemicalPotential.electrochem muE (-1) F phiAlpha -
      ElectrochemicalPotential.electrochem muE (-1) F phiBeta) = 0) :
    phiBeta - phiAlpha = cellPotentialOfGibbs dG n F := by
  unfold ElectrochemicalPotential.electrochem at hbal
  apply (eq_div_iff hnF).2
  linear_combination hbal

/-- Ideal chemical potentials and reversible electron balance give the Nernst equation. -/
theorem nernst_of_ideal_electrochem_balance {ι : Type*} [Fintype ι]
    {ν : ι → ℤ} {mu0 a : ι → ℝ} {R T n F muE phiAlpha phiBeta : ℝ}
    (ha : ∀ i, 0 < a i) (hnF : n * F ≠ 0)
    (hbal : reactionGibbs ν (fun i => idealChemicalPotential (mu0 i) R T (a i)) +
      n * (ElectrochemicalPotential.electrochem muE (-1) F phiAlpha -
        ElectrochemicalPotential.electrochem muE (-1) F phiBeta) = 0) :
    phiBeta - phiAlpha =
      nernst (cellPotentialOfGibbs (standardReactionGibbs ν mu0) n F) R T n F
        (reactionQuotient ν a) := by
  exact (cellEMF_of_electrochem_balance hnF hbal).trans (idealCellPotential ha)

/-- A common shift of both electrode potentials preserves the equilibrium EMF. -/
theorem nernst_gauge_invariant {ι : Type*} [Fintype ι]
    {ν : ι → ℤ} {mu0 a : ι → ℝ} {R T n F muE phiAlpha phiBeta c : ℝ}
    (ha : ∀ i, 0 < a i) (hnF : n * F ≠ 0)
    (hbal : reactionGibbs ν (fun i => idealChemicalPotential (mu0 i) R T (a i)) +
      n * (ElectrochemicalPotential.electrochem muE (-1) F (phiAlpha + c) -
        ElectrochemicalPotential.electrochem muE (-1) F (phiBeta + c)) = 0) :
    phiBeta - phiAlpha =
      nernst (cellPotentialOfGibbs (standardReactionGibbs ν mu0) n F) R T n F
        (reactionQuotient ν a) := by
  rw [ElectrochemicalPotential.electrochem_difference_shift_invariant] at hbal
  exact nernst_of_ideal_electrochem_balance ha hnF hbal

/-- For positive electron stoichiometry, the Nernst potential characterizes zero entropy
production and separates forward from reverse net flux. -/
theorem nernst_of_openThermodynamics_zeroCurrent {X : Type*} [Fintype X]
    {N : Thermodynamics.OpenStoichiometry X Empty Unit}
    {K : Thermodynamics.PositiveKinetics X Unit}
    (L : Thermodynamics.LocalDetailedBalance N K)
    {x : X → ℝ} (hx : x ∈ K.domain)
    {mu0 a : X → ℝ} {R T F E : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hF : 0 < F) (hne : 0 < N.nuElectron ())
    (ha : ∀ i, 0 < a i)
    (hmuX : ∀ i, L.muX x i = idealChemicalPotential (mu0 i) R T (a i) / (R * T))
    (hmuE : L.muElectron = F * E / (R * T)) :
    let Eeq := nernst
      (cellPotentialOfGibbs (standardReactionGibbs (fun i => N.nuX i ()) mu0)
        (N.nuElectron () : ℝ) F)
      R T (N.nuElectron () : ℝ) F (reactionQuotient (fun i => N.nuX i ()) a)
    (K.entropyProduction x = 0 ↔ E = Eeq) ∧
    (K.reverse () x < K.forward () x ↔ E < Eeq) := by
  intro Eeq
  have hn : 0 < (N.nuElectron () : ℝ) := by exact_mod_cast hne
  have hscale := div_pos (mul_pos hn hF) (mul_pos hR hT)
  have hlog : Real.log (K.forward () x / K.reverse () x) =
      ((N.nuElectron () : ℝ) * F / (R * T)) * (Eeq - E) := by
    rw [L.balance x hx (), Thermodynamics.OpenStoichiometry.externalAffinity]
    dsimp only [Eeq]
    rw [← idealCellPotential ha, cellPotentialOfGibbs, hmuE]
    simp [Thermodynamics.stoichPotential, reactionGibbs, hmuX, mul_div_assoc',
      ← Finset.sum_div]
    field_simp
    ring
  have hf := K.forward_pos x hx ()
  have hr := K.reverse_pos x hx ()
  rw [Real.log_div hf.ne' hr.ne'] at hlog
  constructor
  · rw [Thermodynamics.entropyProduction_eq_zero_iff K hx]
    refine Iff.trans ⟨(· ()), (fun h () => h)⟩ ?_
    calc
      K.forward () x = K.reverse () x ↔ Real.log (K.forward () x) = Real.log (K.reverse () x) :=
        (Real.log_injOn_pos.eq_iff hf hr).symm
      _ ↔ E = Eeq := by
        rw [← sub_eq_zero, hlog, mul_eq_zero, or_iff_right hscale.ne', sub_eq_zero, eq_comm]
  · calc
      K.reverse () x < K.forward () x ↔ Real.log (K.reverse () x) < Real.log (K.forward () x) :=
        (Real.log_lt_log_iff hr hf).symm
      _ ↔ E < Eeq := by rw [← sub_pos, hlog, mul_pos_iff_of_pos_left hscale, sub_pos]

/-- At zero cell potential, the positive reaction quotient equals the equilibrium constant. -/
theorem equilibriumConstant_of_zeroPotential {ι : Type*} [Fintype ι]
    {ν : ι → ℤ} {mu0 a : ι → ℝ} {R T n F muE phi : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hn : 0 < n) (hF : 0 < F) (ha : ∀ i, 0 < a i)
    (hbal : reactionGibbs ν (fun i => idealChemicalPotential (mu0 i) R T (a i)) +
      n * (ElectrochemicalPotential.electrochem muE (-1) F phi -
        ElectrochemicalPotential.electrochem muE (-1) F phi) = 0) :
    reactionQuotient ν a =
      equilibriumConstantFromE0 (cellPotentialOfGibbs (standardReactionGibbs ν mu0) n F) R T n F := by
  have hnF := (mul_pos hn hF).ne'
  have hQ : 0 < reactionQuotient ν a := Finset.prod_pos (fun i _ => zpow_pos (ha i) _)
  have hE := nernst_of_ideal_electrochem_balance ha hnF hbal
  rw [sub_self] at hE
  have hlog := (nernst_eq_zero_iff hQ (mul_pos hR hT).ne' hnF).mp hE.symm
  exact (Real.exp_log hQ).symm.trans (congrArg Real.exp hlog)

/-- The Gibbs energy temperature derivative gives the reversible cell enthalpy formula. -/
theorem gibbsHelmholtz_enthalpy_of_cellPotential {E dG : ℝ → ℝ} {n F T dS dE : ℝ}
    (hnF : n * F ≠ 0)
    (hE : ∀ t, E t = cellPotentialOfGibbs (dG t) n F)
    (hdG : HasDerivAt dG (-dS) T)
    (hdE : HasDerivAt E dE T) :
    dG T + T * dS = -n * F * (E T - T * dE) := by
  have hder : HasDerivAt E (dS / (n * F)) T := by
    rw [show E = (fun t => -dG t / (n * F)) from funext hE]
    simpa using hdG.neg.div_const (n * F)
  rw [hdE.unique hder, hE, cellPotentialOfGibbs]
  obtain ⟨hn, hF⟩ := mul_ne_zero_iff.mp hnF
  field_simp
  ring

/-- A two-species, two-electron reversible cell with unit rates, nonunit quotient
and equilibrium potential 1/2 realizes both balance laws at a state in the kinetic domain. -/
theorem firstPrinciples_nernst_witness :
    let ν : Bool → ℤ := fun i => if i then 1 else -1
    let mu0 : Bool → ℝ := fun i => if i then 0 else 2
    let a : Bool → ℝ := fun i => if i then Real.exp 1 else 1
    let mu := fun i => idealChemicalPotential (mu0 i) 1 1 (a i)
    (∀ i, 0 < a i) ∧ standardReactionGibbs ν mu0 = -2 ∧ reactionQuotient ν a = Real.exp 1 ∧
      reactionGibbs ν mu = -1 ∧
      reactionGibbs ν mu + 2 * (ElectrochemicalPotential.electrochem 0 (-1) 1 0 -
        ElectrochemicalPotential.electrochem 0 (-1) 1 (1 / 2)) = 0 ∧
      (1 / 2 : ℝ) - 0 = cellPotentialOfGibbs (reactionGibbs ν mu) 2 1 ∧
      nernst 1 1 1 2 1 (reactionQuotient ν a) = 1 / 2 ∧
      ∃ (N : Thermodynamics.OpenStoichiometry Bool Empty Unit)
        (K : Thermodynamics.PositiveKinetics Bool Unit) (L : Thermodynamics.LocalDetailedBalance N K),
        (∀ i, N.nuX i () = ν i) ∧ N.nuElectron () = 2 ∧ a ∈ K.domain ∧
        L.muX a = mu ∧ L.muElectron = 1 / 2 ∧ K.forward () a = 1 ∧ K.reverse () a = 1 ∧
        K.entropyProduction a = 0 := by
  intro ν mu0 a mu
  have ha : ∀ i, 0 < a i := by
    intro i
    cases i
    · exact zero_lt_one
    · exact Real.exp_pos _
  have hG : reactionGibbs ν mu = -1 := by
    norm_num [reactionGibbs, Thermodynamics.stoichPotential, Fintype.sum_bool,
      ν, mu, idealChemicalPotential, mu0, a]
  have hbal : reactionGibbs ν mu + 2 * (ElectrochemicalPotential.electrochem 0 (-1) 1 0 -
      ElectrochemicalPotential.electrochem 0 (-1) 1 (1 / 2)) = 0 := by
    norm_num [hG, ElectrochemicalPotential.electrochem]
  have hQ : reactionQuotient ν a = Real.exp 1 := by
    simp [reactionQuotient, ν, a]
  refine ⟨ha, ?_, hQ, hG, hbal, cellEMF_of_electrochem_balance (by norm_num) hbal, ?_, ?_⟩
  · norm_num [standardReactionGibbs, Thermodynamics.stoichPotential, Fintype.sum_bool, ν, mu0]
  · norm_num [hQ, nernst]
  · let N : Thermodynamics.OpenStoichiometry Bool Empty Unit :=
      ⟨fun i _ => ν i, Empty.elim, fun _ => 2⟩
    let K : Thermodynamics.PositiveKinetics Bool Unit :=
      ⟨Set.univ, fun _ _ => 1, fun _ _ => 1, fun _ _ _ => zero_lt_one, fun _ _ _ => zero_lt_one⟩
    let L : Thermodynamics.LocalDetailedBalance N K := {
      muX := fun _ => mu
      muY := Empty.elim
      muElectron := 1 / 2
      balance := by
        intro x hx r
        change Real.log (1 / 1) = -reactionGibbs ν mu + N.externalAffinity _ (1 / 2) r
        norm_num [hG, Thermodynamics.OpenStoichiometry.externalAffinity, Thermodynamics.stoichPotential, N] }
    exact ⟨N, K, L, fun _ => rfl, rfl, Set.mem_univ _, rfl, rfl, rfl, rfl,
      (Thermodynamics.entropyProduction_eq_zero_iff K (Set.mem_univ _)).2 (fun _ => rfl)⟩

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions := by
  exact ⟨{
    E0 := 1
    R := 1
    T := 1
    n := 1
    F := 1
    Q := 2
    R_pos := one_pos
    T_pos := one_pos
    n_pos := one_pos
    F_pos := one_pos
    Q_pos := by norm_num }⟩

end
end ChemPaperLib.Electrochemistry.NernstEquation
