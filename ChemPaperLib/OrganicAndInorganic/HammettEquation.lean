import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Hammett substituent constants and the linear free-energy relation

For one reaction series at fixed solvent and temperature, the base-ten logarithm of the
rate ratio `k_X / k_H` relative to the unsubstituted reference is linear in the substituent
constant `σ`, with slope `ρ`, the sensitivity of the series. The substituent constant is
defined against the ionisation equilibrium of benzoic acids in water at 25 °C:
`σ_X = log₁₀(K_X / K_H)`, where `K_X` and `K_H` are the acid dissociation constants of the
substituted and unsubstituted benzoic acid. Because the activation free-energy difference is
`ΔG‡_X - ΔG‡_H = -R T log(k_X / k_H)`, the same linearity is a linear free-energy relation.
Only positive rate ratios of rates measured in the same units enter the statements, so no
logarithm is ever taken of a dimensionful quantity. With `ρ' := -(log 10) R T ρ`, the
catalogue form `ΔG‡_X - ΔG‡_H = ρ' σ` is the same statement; a positive product `ρ σ` lowers
the barrier (`ΔG‡_X < ΔG‡_H`) and a negative product raises it. The model covers one series
in one solvent: meta/para additivity holds only to first order, and steric and through-space
effects are excluded.
-/

namespace ChemPaperLib.OrganicAndInorganic.HammettEquation

noncomputable section

/-- Base-ten logarithm as a real-valued function. -/
noncomputable def log10 (x : ℝ) : ℝ := Real.log x / Real.log 10

/-- Sensitivity parameters of one reaction series at fixed temperature. -/
structure ModelAssumptions where
  rho : ℝ
  sigma : ℝ
  R : ℝ
  R_pos : 0 < R
  T : ℝ
  T_pos : 0 < T
  Kref : ℝ
  Kref_pos : 0 < Kref

/-- Rate ratio relative to the reference substituent, `k / k₀ = 10 ^ (ρ σ)`. -/
noncomputable def rateRatio (rho sigma : ℝ) : ℝ := Real.exp (Real.log 10 * rho * sigma)

/-- Substituent constant read off an equilibrium ratio `K_X / K_H`. -/
noncomputable def sigmaFromRatio (ratio : ℝ) : ℝ := log10 ratio

/-- Activation free-energy difference relative to the reference, `-R T log(k_X / k_H)`. -/
noncomputable def freeEnergyDifference (R T kx kh : ℝ) : ℝ := -R * T * Real.log (kx / kh)

/-- The Hammett prediction for the activation free-energy difference, `-(log 10) R T ρ σ`. -/
noncomputable def deltaG (R T rho sigma : ℝ) : ℝ := -(Real.log 10) * R * T * rho * sigma

theorem log10_exp (x : ℝ) : log10 (Real.exp (Real.log 10 * x)) = x := by
  have h : Real.log 10 ≠ 0 := by
    have hpos : 0 < Real.log 10 := Real.log_pos (by norm_num)
    exact hpos.ne'
  unfold log10
  rw [Real.log_exp]
  field_simp

theorem rateRatio_pos (rho sigma : ℝ) : 0 < rateRatio rho sigma :=
  Real.exp_pos _

theorem rateRatio_zero (rho : ℝ) : rateRatio rho 0 = 1 := by
  simp [rateRatio]

theorem hammett_relation (rho sigma : ℝ) : log10 (rateRatio rho sigma) = rho * sigma := by
  unfold rateRatio
  rw [show Real.log 10 * rho * sigma = Real.log 10 * (rho * sigma) from by ring]
  exact log10_exp _

/-- The Hammett law for two positive rates measured in the same units. -/
theorem hammett_relation_of_rates (rho sigma kx kh : ℝ) (hkx : 0 < kx) (hh : 0 < kh)
    (hxr : kx = kh * rateRatio rho sigma) :
    log10 (kx / kh) = rho * sigma ∧ 0 < kx / kh :=
  ⟨by rw [hxr, mul_div_cancel_left₀ _ hh.ne', hammett_relation], div_pos hkx hh⟩

/-- The Hammett rate law and the activation free-energy relation are equivalent for
positive rates: `log₁₀(k_X/k_H) = ρ σ` if and only if
`-R T log(k_X/k_H) = -(log 10) R T ρ σ`. -/
theorem hammett_iff_freeEnergy {R T rho sigma kx kh : ℝ} (hR : 0 < R) (hT : 0 < T)
    (hx : 0 < kx) (hh : 0 < kh) :
    log10 (kx / kh) = rho * sigma ↔
      freeEnergyDifference R T kx kh = deltaG R T rho sigma := by
  have hlog : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hpos : kx / kh ≠ 0 := (div_pos hx hh).ne'
  constructor
  · intro h
    have h' : Real.log (kx / kh) = Real.log 10 * (rho * sigma) := by
      unfold log10 at h
      field_simp [hpos] at h
      linarith [h]
    unfold freeEnergyDifference deltaG
    rw [h']
    ring
  · intro h
    unfold freeEnergyDifference deltaG at h
    have h' : Real.log (kx / kh) = Real.log 10 * (rho * sigma) := by
      field_simp [hpos] at h
      linarith [h]
    unfold log10
    rw [h']
    field_simp

/-- A positive product `ρ σ` lowers the activation barrier relative to the reference. -/
theorem barrier_lowered_iff {R T rho sigma : ℝ} (hR : 0 < R) (hT : 0 < T) :
    deltaG R T rho sigma < 0 ↔ 0 < rho * sigma := by
  have hlog : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hc : 0 < Real.log 10 * (R * T) := mul_pos hlog (mul_pos hR hT)
  unfold deltaG
  constructor
  · intro h
    have h' : 0 < (Real.log 10 * (R * T)) * (rho * sigma) := by
      nlinarith [h]
    exact (mul_pos_iff_of_pos_left hc).mp h'
  · intro h
    have h' : 0 < (Real.log 10 * (R * T)) * (rho * sigma) := mul_pos hc h
    nlinarith [h']

theorem sigmaFromRatio_mul (Kx Kh : ℝ) (hx : 0 < Kx) (hh : 0 < Kh) :
    sigmaFromRatio (Kx / Kh) = sigmaFromRatio Kx - sigmaFromRatio Kh := by
  unfold sigmaFromRatio log10
  rw [Real.log_div hx.ne' hh.ne']
  ring

theorem sigmaFromRatio_one : sigmaFromRatio 1 = 0 := by
  simp [sigmaFromRatio, log10]

theorem sigmaFromRatio_pos_iff {Kx Kh : ℝ} (hx : 0 < Kx) (hh : 0 < Kh) :
    0 < sigmaFromRatio (Kx / Kh) ↔ Kh < Kx := by
  have hlog : 0 < Real.log 10 := Real.log_pos (by norm_num)
  unfold sigmaFromRatio log10
  rw [div_pos_iff]
  constructor
  · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
    · have h2 := (lt_div_iff₀ hh).mp ((Real.log_pos_iff (by positivity)).mp h1)
      simpa using h2
    · exact absurd h2 (not_lt.mpr hlog.le)
  · intro h
    refine Or.inl ⟨(Real.log_pos_iff (by positivity)).mpr ?_, hlog⟩
    exact (lt_div_iff₀ hh).mpr (by simpa using h)

theorem sigmaFromRatio_swap {Kx Kh : ℝ} (hx : 0 < Kx) (hh : 0 < Kh) :
    sigmaFromRatio (Kh / Kx) = - sigmaFromRatio (Kx / Kh) := by
  unfold sigmaFromRatio log10
  rw [Real.log_div hh.ne' hx.ne', Real.log_div hx.ne' hh.ne']
  ring

theorem sigmaFromRatio_neg_iff {Kx Kh : ℝ} (hx : 0 < Kx) (hh : 0 < Kh) :
    sigmaFromRatio (Kx / Kh) < 0 ↔ Kx < Kh := by
  have hswap := sigmaFromRatio_swap (Kx := Kx) (Kh := Kh) hx hh
  have hneg : sigmaFromRatio (Kx / Kh) = - sigmaFromRatio (Kh / Kx) := by
    rw [hswap, neg_neg]
  rw [hneg, neg_lt_zero]
  exact sigmaFromRatio_pos_iff (Kx := Kh) (Kh := Kx) hh hx

theorem rateRatio_strictMono (rho : ℝ) (hrho : 0 < rho) : StrictMono (rateRatio rho) := by
  intro a b hab
  have hlog : 0 < Real.log 10 := Real.log_pos (by norm_num)
  unfold rateRatio
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hab (mul_pos hlog hrho))

theorem rateRatio_strictAnti (rho : ℝ) (hrho : rho < 0) : StrictAnti (rateRatio rho) := by
  intro a b hab
  have hlog : 0 < Real.log 10 := Real.log_pos (by norm_num)
  unfold rateRatio
  have hpos : Real.log 10 * rho < 0 := mul_neg_of_pos_of_neg hlog hrho
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hab hpos)

theorem rateRatio_add (rho sigma₁ sigma₂ : ℝ) :
    rateRatio rho (sigma₁ + sigma₂) = rateRatio rho sigma₁ * rateRatio rho sigma₂ := by
  unfold rateRatio
  rw [← Real.exp_add]
  ring_nf

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    0 < rateRatio M.rho M.sigma ∧
      log10 (rateRatio M.rho M.sigma) = M.rho * M.sigma ∧
      (log10 (M.Kref * rateRatio M.rho M.sigma / M.Kref) = M.rho * M.sigma ↔
        freeEnergyDifference M.R M.T (M.Kref * rateRatio M.rho M.sigma) M.Kref =
          deltaG M.R M.T M.rho M.sigma) ∧
      (deltaG M.R M.T M.rho M.sigma < 0 ↔ 0 < M.rho * M.sigma) := by
  refine ⟨rateRatio_pos _ _, hammett_relation _ _, ?_, barrier_lowered_iff M.R_pos M.T_pos⟩
  exact hammett_iff_freeEnergy M.R_pos M.T_pos
    (mul_pos M.Kref_pos (rateRatio_pos _ _)) M.Kref_pos

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨{
    rho := 1
    sigma := 0
    R := 1
    R_pos := zero_lt_one
    T := 1
    T_pos := zero_lt_one
    Kref := 1
    Kref_pos := zero_lt_one }⟩

end ChemPaperLib.OrganicAndInorganic.HammettEquation
