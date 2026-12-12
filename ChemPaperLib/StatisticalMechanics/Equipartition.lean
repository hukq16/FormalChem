import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# Classical equipartition for quadratic degrees of freedom

At positive temperature, each independent quadratic term with a positive coefficient
contributes half the thermal energy scale to the canonical mean. Summing these
contributions gives the heat capacities of a monatomic ideal gas, a harmonic
oscillator, and a classical harmonic crystal. Quantum freeze-out is outside this model.
-/

namespace ChemPaperLib.StatisticalMechanics.Equipartition

noncomputable section
open MeasureTheory Filter

/-- Boltzmann weight for a quadratic term with scaled coefficient `b`. -/
def boltzWeight (b x : ℝ) : ℝ := Real.exp (-(b * x ^ 2))

/-- Configurational partition function of one quadratic degree of freedom. -/
def gaussZ (b : ℝ) : ℝ := ∫ x : ℝ, boltzWeight b x

/-- Normalized second moment under the quadratic Boltzmann weight. -/
def gaussMoment2 (b : ℝ) : ℝ := (∫ x : ℝ, x ^ 2 * boltzWeight b x) / gaussZ b

/-- Thermal mean energy of a quadratic term with coefficient `c`. -/
def dofEnergy (k T c : ℝ) : ℝ := c * gaussMoment2 (c / (k * T))

/-- Total mean energy of independent quadratic terms with coefficients `c i`. -/
def dofSumEnergy (k T : ℝ) (n : ℕ) (c : Fin n → ℝ) : ℝ := ∑ i, dofEnergy k T (c i)

/-- Mean energy of the three translational degrees of freedom per gas particle. -/
def idealGasMeanEnergy (N : ℕ) (k T : ℝ) : ℝ :=
  dofSumEnergy k T (3 * N) (fun _ => 1)

/-- Mean kinetic and potential energy of a one-dimensional harmonic oscillator. -/
def harmonicMeanEnergy (k T m kappa : ℝ) : ℝ := dofEnergy k T m + dofEnergy k T kappa

/-- Mean energy of three kinetic and three potential quadratic terms per crystal atom. -/
def crystalMeanEnergy (N : ℕ) (k T : ℝ) : ℝ :=
  dofSumEnergy k T (6 * N) (fun _ => 1)

/-- Positive Boltzmann constant, absolute temperature, and quadratic coefficient. -/
structure ModelAssumptions where
  k : ℝ
  k_pos : 0 < k
  T : ℝ
  T_pos : 0 < T
  c : ℝ
  c_pos : 0 < c

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨1, one_pos, 1, one_pos, 1, one_pos⟩⟩

/-- Reflection doubles the positive half-line integral, where the Gamma formula applies. -/
private theorem gaussianMomentIntegral {b q : ℝ} (hb : 0 < b) (hq : -1 < q) :
    (∫ x : ℝ, |x| ^ q * boltzWeight b x) =
      2 * (b ^ (-(q + 1) / 2) * (1 / 2) * Real.Gamma ((q + 1) / 2)) := by
  calc
    _ = 2 * ∫ x in Set.Ioi (0 : ℝ), x ^ q * boltzWeight b x := by
      simpa only [boltzWeight, sq_abs] using
        integral_comp_abs (f := fun x : ℝ => x ^ q * boltzWeight b x)
    _ = _ := by
      congr 1
      simpa only [boltzWeight, Real.rpow_two, neg_mul] using
        integral_rpow_mul_exp_neg_mul_rpow (p := 2) two_pos hq hb

theorem gaussZ_eq {b : ℝ} (hb : 0 < b) : gaussZ b = Real.sqrt (Real.pi / b) := by
  have h := gaussianMomentIntegral (q := 0) hb neg_one_lt_zero
  simp only [Real.rpow_zero, one_mul, zero_add, neg_div, Real.rpow_neg hb.le,
    ← Real.sqrt_eq_rpow, Real.Gamma_one_half_eq] at h
  rw [gaussZ, h, Real.sqrt_div Real.pi_pos.le]
  ring

theorem gaussMoment2_eq {b : ℝ} (hb : 0 < b) : gaussMoment2 b = 1 / (2 * b) := by
  have h := gaussianMomentIntegral (q := 2) hb (by norm_num)
  have harg : ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 := by norm_num
  have hexp : (-((2 : ℝ) + 1)) / 2 = -(1 / 2 + 1) := by norm_num
  simp only [Real.rpow_two, sq_abs, harg, hexp, Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Real.Gamma_one_half_eq, Real.rpow_neg hb.le, Real.rpow_add_one hb.ne', ← Real.sqrt_eq_rpow] at h
  rw [gaussMoment2, h, gaussZ_eq hb, Real.sqrt_div Real.pi_pos.le]
  field_simp [hb.ne', (Real.sqrt_pos.2 hb).ne', (Real.sqrt_pos.2 Real.pi_pos).ne']

theorem gaussZ_pos {b : ℝ} (hb : 0 < b) : 0 < gaussZ b := by
  rw [gaussZ_eq hb]
  exact Real.sqrt_pos.2 (div_pos Real.pi_pos hb)

theorem gaussMoment2_pos {b : ℝ} (hb : 0 < b) : 0 < gaussMoment2 b := by
  rw [gaussMoment2_eq hb]
  positivity

theorem equipartition_per_degree {k T c : ℝ} (hk : 0 < k) (hT : 0 < T) (hc : 0 < c) :
    dofEnergy k T c = k * T / 2 := by
  rw [dofEnergy, gaussMoment2_eq (div_pos hc (mul_pos hk hT))]
  field_simp

theorem equipartition_dofSum {k T : ℝ} {n : ℕ} (c : Fin n → ℝ) (hk : 0 < k) (hT : 0 < T)
    (hc : ∀ i, 0 < c i) : dofSumEnergy k T n c = n * (k * T / 2) := by
  simp [dofSumEnergy, fun i => equipartition_per_degree hk hT (hc i), nsmul_eq_mul]

theorem equipartition_ratio_independent_of_T {k T c₁ c₂ : ℝ} (hk : 0 < k) (hT : 0 < T)
    (h₁ : 0 < c₁) (h₂ : 0 < c₂) :
    gaussMoment2 (c₁ / (k * T)) / gaussMoment2 (c₂ / (k * T)) = c₂ / c₁ := by
  rw [gaussMoment2_eq (div_pos h₁ (mul_pos hk hT)), gaussMoment2_eq (div_pos h₂ (mul_pos hk hT))]
  field_simp

theorem equipartition_strictMono_in_T {k c T₁ T₂ : ℝ} (hk : 0 < k) (hc : 0 < c) (hT₁ : 0 < T₁)
    (hT₁₂ : T₁ < T₂) : dofEnergy k T₁ c < dofEnergy k T₂ c := by
  rw [equipartition_per_degree hk hT₁ hc, equipartition_per_degree hk (hT₁.trans hT₁₂) hc]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hT₁₂ hk) two_pos

theorem idealGasMeanEnergy_eq {N : ℕ} {k T : ℝ} (hk : 0 < k) (hT : 0 < T) :
    idealGasMeanEnergy N k T = 3 * N * k * T / 2 := by
  rw [idealGasMeanEnergy, equipartition_dofSum _ hk hT (fun _ => zero_lt_one)]
  push_cast
  ring

private theorem hasDerivAt_linear (a t : ℝ) : HasDerivAt (fun s : ℝ => a * s) a t := by
  simpa using (hasDerivAt_id t).const_mul a

theorem idealGasHeatCapacity {N : ℕ} {k T : ℝ} (hk : 0 < k) (hT : 0 < T) :
    HasDerivAt (fun T => idealGasMeanEnergy N k T) (3 * N * k / 2) T := by
  apply (hasDerivAt_linear _ T).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hT] with t ht
  rw [idealGasMeanEnergy_eq hk ht]
  ring

theorem harmonic_kinetic_eq_potential {k T m kappa : ℝ} (hk : 0 < k) (hT : 0 < T) (hm : 0 < m)
    (hkappa : 0 < kappa) : dofEnergy k T m = dofEnergy k T kappa := by
  rw [equipartition_per_degree hk hT hm, equipartition_per_degree hk hT hkappa]

theorem harmonicMeanEnergy_eq {k T m kappa : ℝ} (hk : 0 < k) (hT : 0 < T) (hm : 0 < m)
    (hkappa : 0 < kappa) : harmonicMeanEnergy k T m kappa = k * T := by
  rw [harmonicMeanEnergy, equipartition_per_degree hk hT hm, equipartition_per_degree hk hT hkappa]
  ring

theorem harmonicHeatCapacity {k m kappa T : ℝ} (hk : 0 < k) (hm : 0 < m) (hkappa : 0 < kappa)
    (hT : 0 < T) : HasDerivAt (fun T => harmonicMeanEnergy k T m kappa) k T := by
  apply (hasDerivAt_linear k T).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hT] with t ht
  exact harmonicMeanEnergy_eq hk ht hm hkappa

theorem dulongPetit {N : ℕ} {k T : ℝ} (hk : 0 < k) (hT : 0 < T) :
    HasDerivAt (fun T => crystalMeanEnergy N k T) (3 * N * k) T := by
  apply (hasDerivAt_linear _ T).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hT] with t ht
  rw [crystalMeanEnergy, equipartition_dofSum _ hk ht (fun _ => zero_lt_one)]
  push_cast
  ring

theorem dofSumEnergy_nonneg {k T : ℝ} {n : ℕ} (c : Fin n → ℝ) (hk : 0 < k) (hT : 0 < T)
    (hc : ∀ i, 0 < c i) : 0 ≤ dofSumEnergy k T n c := by
  rw [equipartition_dofSum c hk hT hc]
  positivity

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    dofEnergy M.k M.T M.c = M.k * M.T / 2 ∧ 0 < gaussMoment2 (M.c / (M.k * M.T)) :=
  ⟨equipartition_per_degree M.k_pos M.T_pos M.c_pos,
    gaussMoment2_pos (div_pos M.c_pos (mul_pos M.k_pos M.T_pos))⟩

end
end ChemPaperLib.StatisticalMechanics.Equipartition
