import ChemPaperLib.Kinetics.ArrheniusLaw
import ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm

/-!
# Temperature sensitivity of a unimolecular surface step

At fixed pressure the rate is the elementary rate constant times the occupied
site fraction. Differentiating the Langmuir isotherm gives a vacancy factor in
its logarithmic sensitivity. The adsorption constant follows the integrated
van 't Hoff law with signed adsorption enthalpy and constant prefactor.
-/

namespace ChemPaperLib.SurfaceAndCatalysis.ArrheniusLaw

noncomputable section
open Filter Topology
open ChemPaperLib.Kinetics.ArrheniusLaw (arrhenius arrhenius_pos arrhenius_hasDerivAt)
open LangmuirIsotherm (coverage coverage_pos)

structure ModelAssumptions where
  A : ℝ
  A_pos : 0 < A
  Ea : ℝ
  Ea_pos : 0 < Ea
  B : ℝ
  B_pos : 0 < B
  Hads : ℝ
  R : ℝ
  R_pos : 0 < R
  T : ℝ
  T_pos : 0 < T
  p : ℝ
  p_pos : 0 < p

/-- The adsorption equilibrium constant with temperature-independent enthalpy. -/
def adsorptionConstant (B Hads R : ℝ) : ℝ → ℝ := arrhenius B Hads R

/-- Turnover rate per site, at fixed pressure p. -/
def surfaceRate (A Ea B Hads R p T : ℝ) : ℝ :=
  arrhenius A Ea R T * coverage (adsorptionConstant B Hads R T) p

/-- Apparent energy measured from the logarithmic temperature derivative. -/
def apparentEnergy (r : ℝ → ℝ) (R T : ℝ) : ℝ :=
  R * T ^ 2 * deriv (fun t => Real.log (r t)) T

theorem logRate_affine_inverseTemperature {A Ea R x : ℝ} (hA : 0 < A) :
    Real.log (arrhenius A Ea R (1 / x)) = Real.log A - (Ea / R) * x := by
  rw [Kinetics.ArrheniusLaw.log_arrhenius hA]
  simp [div_eq_mul_inv, mul_comm, mul_left_comm]

theorem logRate_strictAnti_inverseTemperature {A Ea R : ℝ}
    (hA : 0 < A) (hEa : 0 < Ea) (hR : 0 < R) :
    StrictAntiOn (fun x => Real.log (arrhenius A Ea R (1 / x))) (Set.Ioi 0) := by
  intro x _ y _ hxy
  simp only [logRate_affine_inverseTemperature hA]
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left hxy (div_pos hEa hR)) _

theorem energy_from_two_measurements {A Ea R T₁ T₂ k₁ k₂ : ℝ}
    (hA : 0 < A) (hR : 0 < R) (h₁ : 0 < T₁) (h₁₂ : T₁ < T₂)
    (hk₁ : arrhenius A Ea R T₁ = k₁) (hk₂ : arrhenius A Ea R T₂ = k₂) :
    Ea = R * Real.log (k₂ / k₁) / (1 / T₁ - 1 / T₂) := by
  rw [← hk₁, ← hk₂]
  exact Kinetics.ArrheniusLaw.activationEnergy_recovered hA hR (h₁.trans h₁₂) h₁ h₁₂.ne'

theorem energy_unique_of_two_measurements {A Ea R T₁ T₂ k₁ k₂ : ℝ}
    (hA : 0 < A) (hR : 0 < R) (h₁ : 0 < T₁) (h₁₂ : T₁ < T₂)
    (hk₁ : arrhenius A Ea R T₁ = k₁) (hk₂ : arrhenius A Ea R T₂ = k₂) :
    ∃! E : ℝ, ∃ a > 0, arrhenius a E R T₁ = k₁ ∧ arrhenius a E R T₂ = k₂ := by
  refine ⟨Ea, ⟨A, hA, hk₁, hk₂⟩, ?_⟩
  rintro E ⟨a, ha, he₁, he₂⟩
  exact (energy_from_two_measurements ha hR h₁ h₁₂ he₁ he₂).trans
    (energy_from_two_measurements hA hR h₁ h₁₂ hk₁ hk₂).symm

theorem recoveredEnergy_pos {R T₁ T₂ k₁ k₂ : ℝ}
    (hR : 0 < R) (h₁ : 0 < T₁) (h₁₂ : T₁ < T₂) (hk₁ : 0 < k₁) (hk₁₂ : k₁ < k₂) :
    0 < R * Real.log (k₂ / k₁) / (1 / T₁ - 1 / T₂) :=
  div_pos (mul_pos hR (Real.log_pos ((one_lt_div hk₁).2 hk₁₂)))
    (sub_pos.2 (one_div_lt_one_div_of_lt h₁ h₁₂))

theorem tenDegreeRatio_eq {A Ea R T : ℝ} (hA : 0 < A) (hR : 0 < R) (hT : 0 < T) :
    arrhenius A Ea R (T + 10) / arrhenius A Ea R T =
      Real.exp ((10 * Ea / R) / (T * (T + 10))) := by
  have hplus : 0 < T + 10 := by linarith
  rw [← Real.exp_log (div_pos (arrhenius_pos hA) (arrhenius_pos hA)),
    Kinetics.ArrheniusLaw.arrhenius_two_temperatures hA hR hT hplus]
  congr 1
  field_simp
  ring

theorem tenDegreeRatio_strictAntiOn {A Ea R : ℝ} (hA : 0 < A) (hEa : 0 < Ea) (hR : 0 < R) :
    StrictAntiOn (fun t => arrhenius A Ea R (t + 10) / arrhenius A Ea R t) (Set.Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  dsimp only
  rw [tenDegreeRatio_eq hA hR hx, tenDegreeRatio_eq hA hR hy, Real.exp_lt_exp]
  apply div_lt_div_of_pos_left (by positivity) (by positivity)
  exact mul_lt_mul_of_pos_left (by linarith : x + 10 < y + 10) hx |>.trans
    (mul_lt_mul_of_pos_right hxy (by positivity))

theorem logElementaryRate_hasDerivAt {A Ea R T : ℝ} (hA : 0 < A) (hR : 0 < R) (hT : 0 < T) :
    HasDerivAt (fun t => Real.log (arrhenius A Ea R t)) (Ea / (R * T ^ 2)) T := by
  simpa [mul_div_cancel_left₀, (arrhenius_pos hA).ne'] using
    (arrhenius_hasDerivAt (Ea := Ea) hA hR hT).log (arrhenius_pos hA).ne'

/-- Temperature response of the occupied fraction at fixed pressure. -/
theorem coverage_hasDerivAt {K : ℝ → ℝ} {v p T : ℝ} (hK : 0 < K T) (hp : 0 < p)
    (hd : HasDerivAt K v T) :
    HasDerivAt (fun t => coverage (K t) p)
      (coverage (K T) p * (1 - coverage (K T) p) * (v / K T)) T := by
  have h := hd.mul_const p
  apply (h.div (h.const_add 1) (by dsimp; positivity)).congr_deriv
  dsimp [coverage]
  field_simp

theorem logCoverage_hasDerivAt {B Hads R p T : ℝ}
    (hB : 0 < B) (hR : 0 < R) (hp : 0 < p) (hT : 0 < T) :
    HasDerivAt (fun t => Real.log (coverage (adsorptionConstant B Hads R t) p))
      ((1 - coverage (adsorptionConstant B Hads R T) p) * (Hads / (R * T ^ 2))) T := by
  have hK : 0 < adsorptionConstant B Hads R T := arrhenius_pos hB
  have hd := coverage_hasDerivAt hK hp (arrhenius_hasDerivAt hB hR hT)
  apply (hd.log (coverage_pos hK hp).ne').congr_deriv
  change coverage (adsorptionConstant B Hads R T) p * _ *
    (adsorptionConstant B Hads R T * _ / adsorptionConstant B Hads R T) /
    coverage (adsorptionConstant B Hads R T) p = _
  rw [mul_div_cancel_left₀ _ hK.ne', mul_assoc, mul_div_cancel_left₀ _ (coverage_pos hK hp).ne']

/-- Logarithmic sensitivities add for a product of positive rate factors. -/
theorem logProduct_hasDerivAt {f g : ℝ → ℝ} {u v T : ℝ} (hf : 0 < f T) (hg : 0 < g T)
    (hfc : ContinuousAt f T) (hgc : ContinuousAt g T)
    (hdF : HasDerivAt (fun t => Real.log (f t)) u T)
    (hdG : HasDerivAt (fun t => Real.log (g t)) v T) :
    HasDerivAt (fun t => Real.log (f t * g t)) (u + v) T := by
  apply (hdF.add hdG).congr_of_eventuallyEq
  filter_upwards [hfc.eventually (lt_mem_nhds hf), hgc.eventually (lt_mem_nhds hg)] with t ht hs
  exact Real.log_mul ht.ne' hs.ne'

theorem logSurfaceRate_hasDerivAt {A Ea B Hads R p T : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hR : 0 < R) (hp : 0 < p) (hT : 0 < T) :
    HasDerivAt (fun t => Real.log (surfaceRate A Ea B Hads R p t))
      ((Ea + (1 - coverage (adsorptionConstant B Hads R T) p) * Hads) / (R * T ^ 2)) T := by
  have hK : 0 < adsorptionConstant B Hads R T := arrhenius_pos hB
  apply (logProduct_hasDerivAt (f := arrhenius A Ea R)
    (g := fun t => coverage (adsorptionConstant B Hads R t) p)
    (arrhenius_pos hA) (coverage_pos hK hp)
    (arrhenius_hasDerivAt hA hR hT).continuousAt
    (coverage_hasDerivAt hK hp (arrhenius_hasDerivAt hB hR hT)).continuousAt
    (logElementaryRate_hasDerivAt hA hR hT) (logCoverage_hasDerivAt hB hR hp hT)).congr_deriv
  ring

theorem apparentEnergy_eq {A Ea B Hads R p T : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hR : 0 < R) (hp : 0 < p) (hT : 0 < T) :
    apparentEnergy (surfaceRate A Ea B Hads R p) R T =
      Ea + (1 - coverage (adsorptionConstant B Hads R T) p) * Hads := by
  rw [apparentEnergy, (logSurfaceRate_hasDerivAt hA hB hR hp hT).deriv]
  field_simp

theorem apparentEnergy_lowCoverage {A Ea B Hads R T : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hR : 0 < R) (hT : 0 < T) :
    Tendsto (fun p => apparentEnergy (surfaceRate A Ea B Hads R p) R T)
      (𝓝[>] 0) (𝓝 (Ea + Hads)) := by
  have hK : 0 < adsorptionConstant B Hads R T := arrhenius_pos hB
  have h := (((LangmuirIsotherm.coverage_tendsto_zero hK).const_sub 1).mul_const Hads).const_add Ea
  simp only [sub_zero, one_mul] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact (apparentEnergy_eq hA hB hR hp hT).symm

theorem apparentEnergy_saturation {A Ea B Hads R T : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hR : 0 < R) (hT : 0 < T) :
    Tendsto (fun p => apparentEnergy (surfaceRate A Ea B Hads R p) R T) atTop (𝓝 Ea) := by
  have hK : 0 < adsorptionConstant B Hads R T := arrhenius_pos hB
  have h := (((LangmuirIsotherm.coverage_tendsto_one hK).const_sub 1).mul_const Hads).const_add Ea
  simp only [sub_self, zero_mul, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
  exact (apparentEnergy_eq hA hB hR hp hT).symm

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    StrictAntiOn (fun t => arrhenius M.A M.Ea M.R (t + 10) / arrhenius M.A M.Ea M.R t)
      (Set.Ioi 0) ∧
    apparentEnergy (surfaceRate M.A M.Ea M.B M.Hads M.R M.p) M.R M.T =
      M.Ea + (1 - coverage (adsorptionConstant M.B M.Hads M.R M.T) M.p) * M.Hads :=
  ⟨tenDegreeRatio_strictAntiOn M.A_pos M.Ea_pos M.R_pos,
    apparentEnergy_eq M.A_pos M.B_pos M.R_pos M.p_pos M.T_pos⟩

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions := by
  exact ⟨{
    A := 1
    Ea := 2
    B := 1
    Hads := -1
    R := 1
    T := 1
    p := 1
    A_pos := one_pos
    Ea_pos := by norm_num
    B_pos := one_pos
    R_pos := one_pos
    T_pos := one_pos
    p_pos := one_pos }⟩

end
end ChemPaperLib.SurfaceAndCatalysis.ArrheniusLaw
