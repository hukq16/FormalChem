import ChemPaperLib.Electrochemistry.Marcus

/-!
# Bell-Evans-Polanyi relation

The derivative of the Marcus crossing barrier gives the slope of its local
affine approximation. The signed error is exactly quadratic. For an empirical
affine series, energy differences from a shared transition state give the
reverse law in the reverse free-energy coordinate. At fixed T * Delta-S,
changing to reaction enthalpy shifts only the intercept.

## ModelAssumptions

The two diabatic parabolas have the same positive force constant and distinct
minima. The reference reaction free energy lies strictly between minus and
plus the reorganization energy. The empirical affine law is a separate
hypothesis on a reaction series in the reverse-reaction theorem.

Reference: M. G. Evans and M. Polanyi, Trans. Faraday Soc. 34 (1938), 11.
-/

namespace ChemPaperLib.OrganicAndInorganic.BellEvansPolanyiRelation

open ChemPaperLib.Electrochemistry.Marcus
open scoped Topology Asymptotics

noncomputable section

/-- Parameters of a normal-regime reference crossing. -/
structure ModelAssumptions where
  k : ℝ
  qR : ℝ
  qP : ℝ
  gRef : ℝ
  force_pos : 0 < k
  distinct_minima : qR ≠ qP
  normal_ref : -reorgEnergy k qR qP < gRef ∧ gRef < reorgEnergy k qR qP

private theorem model_inhabited : Nonempty ModelAssumptions :=
  ⟨⟨2, 0, 1, 0, by norm_num, by norm_num, by norm_num [reorgEnergy]⟩⟩

variable {lam : ℝ}

/-- The coefficient measured by differentiation of the barrier. -/
theorem barrier_deriv (hlam : 0 < lam) (g : ℝ) :
    deriv (marcusBarrier lam) g = (lam + g) / (2 * lam) := by
  rw [(hasDerivAt_marcusBarrier hlam g).deriv, transferCoeff]
  field_simp

/-- Both strict bounds on the local slope characterize the normal reference interval. -/
theorem normal_slope_iff (hlam : 0 < lam) (g : ℝ) :
    (0 < transferCoeff lam g ∧ transferCoeff lam g < 1) ↔ -lam < g ∧ g < lam := by
  rw [← transferCoeff_mem_Ioo_iff hlam, abs_lt]

/-- The two excluded endpoints give slopes zero and one, respectively. -/
theorem endpoint_slopes (hlam : 0 < lam) :
    transferCoeff lam (-lam) = 0 ∧ transferCoeff lam lam = 1 := by
  refine ⟨transferCoeff_activationless hlam, ?_⟩
  norm_num [transferCoeff, hlam.ne']

/-- The affine approximation has error of smaller order than the displacement. -/
theorem local_affine_approximation (hlam : 0 < lam) (g₀ : ℝ) :
    (fun g => marcusBarrier lam g -
      (marcusBarrier lam g₀ + transferCoeff lam g₀ * (g - g₀))) =o[𝓝 g₀]
        (fun g => g - g₀) := by
  simpa only [smul_eq_mul, mul_comm (transferCoeff lam g₀), sub_add_eq_sub_sub]
    using (hasDerivAt_marcusBarrier hlam g₀).isLittleO

/-- Exact signed error of the first-order expansion at any reference energy. -/
theorem tangent_remainder (hlam : 0 < lam) (g₀ g : ℝ) :
    marcusBarrier lam g - (marcusBarrier lam g₀ + transferCoeff lam g₀ * (g - g₀)) =
      (g - g₀) ^ 2 / (4 * lam) := by
  unfold marcusBarrier transferCoeff
  field_simp
  ring

/-- Each tangent is a lower bound on the barrier for every reaction free energy. -/
theorem tangent_le_barrier (hlam : 0 < lam) (g₀ g : ℝ) :
    marcusBarrier lam g₀ + transferCoeff lam g₀ * (g - g₀) ≤ marcusBarrier lam g := by
  apply sub_nonneg.mp
  rw [tangent_remainder hlam]
  positivity

/-- The tangent touches the barrier only at the reference energy. -/
theorem tangent_exact_iff (hlam : 0 < lam) (g₀ g : ℝ) :
    marcusBarrier lam g = marcusBarrier lam g₀ + transferCoeff lam g₀ * (g - g₀) ↔ g = g₀ := by
  rw [← sub_eq_zero, tangent_remainder hlam]
  simp [hlam.ne', sub_eq_zero]

/-- A radius in free energy gives a uniform quadratic error bound. -/
theorem tangent_error_bound (hlam : 0 < lam) {g₀ g radius : ℝ} (h : |g - g₀| ≤ radius) :
    marcusBarrier lam g - (marcusBarrier lam g₀ + transferCoeff lam g₀ * (g - g₀)) ≤
      radius ^ 2 / (4 * lam) := by
  rw [tangent_remainder hlam]
  exact div_le_div_of_nonneg_right (sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2) (by positivity)

/-- No global affine law fits a positive-reorganization-energy Marcus barrier. -/
theorem no_global_affine_barrier (hlam : 0 < lam) :
    ¬ ∃ a b : ℝ, ∀ g : ℝ, marcusBarrier lam g = a * g + b := by
  rintro ⟨a, b, h⟩
  have hm := h (-1)
  have hz := h 0
  have hp := h 1
  unfold marcusBarrier at hm hz hp
  field_simp at hm hz hp
  linarith only [hm, hz, hp]

/-- A secant through two distinct energies measures the slope at their midpoint. -/
theorem secant_slope_at_midpoint (hlam : 0 < lam) {x y : ℝ} (hxy : x ≠ y) :
    (marcusBarrier lam y - marcusBarrier lam x) / (y - x) = transferCoeff lam ((x + y) / 2) := by
  unfold marcusBarrier transferCoeff
  field_simp [sub_ne_zero.mpr hxy.symm]
  ring

/-- Reversing the Marcus reaction changes the reference minimum by its free energy. -/
theorem marcus_reverse_barrier (hlam : 0 < lam) (g : ℝ) :
    marcusBarrier lam (-g) = marcusBarrier lam g - g := by
  unfold marcusBarrier
  field_simp
  ring

/-- Tangents to the forward and reverse Marcus barriers have complementary slopes. -/
theorem marcus_reverse_slope (lam g : ℝ) :
    transferCoeff lam (-g) = 1 - transferCoeff lam g := by
  unfold transferCoeff
  ring

/-- Using the same transition state in both directions fixes the barrier difference. -/
theorem barrier_difference (reactant product saddle : ℝ) :
    (saddle - reactant) - (saddle - product) = product - reactant := by ring

/-- An affine forward series gives a complementary reverse series with the same intercept. -/
theorem reverse_affine_series {ι : Type*} (reactant product saddle : ι → ℝ) {a b : ℝ}
    (ha : 0 < a ∧ a < 1)
    (forward : ∀ i, saddle i - reactant i = a * (product i - reactant i) + b) :
    (0 < 1 - a ∧ 1 - a < 1) ∧
      ∀ i, saddle i - product i = (1 - a) * (reactant i - product i) + b := by
  refine ⟨⟨sub_pos.mpr ha.2, sub_lt_self _ ha.1⟩, fun i => ?_⟩
  linarith only [forward i, barrier_difference (reactant i) (product i) (saddle i)]

/-- At fixed entropy contribution, the enthalpy slope is unchanged and the intercept shifts. -/
theorem affine_enthalpy_iff {ι : Type*} (enthalpy activation : ι → ℝ) (tDeltaS a b : ℝ) :
    (∀ i, activation i = a * (enthalpy i - tDeltaS) + b) ↔
      ∀ i, activation i = a * enthalpy i + (b - a * tDeltaS) := by
  simp only [mul_sub]
  constructor <;> intro h i <;> linarith only [h i]

/-- At any actual crossing, the normal reference slope and quadratic error agree
with the barrier obtained directly from the two diabatic surfaces. -/
theorem modelAssumptions_bridge (m : ModelAssumptions) (g q : ℝ)
    (crossing : G_R m.k m.qR q = G_P m.k m.qP g q) :
    let lam := reorgEnergy m.k m.qR m.qP
    let a := transferCoeff lam m.gRef
    (0 < a ∧ a < 1) ∧ HasDerivAt (marcusBarrier lam) a m.gRef ∧
      (G_R m.k m.qR q - G_R m.k m.qR m.qR) -
        (marcusBarrier lam m.gRef + a * (g - m.gRef)) = (g - m.gRef) ^ 2 / (4 * lam) := by
  have hlam := reorgEnergy_pos m.force_pos m.distinct_minima
  refine ⟨(normal_slope_iff hlam _).2 m.normal_ref, hasDerivAt_marcusBarrier hlam _, ?_⟩
  rw [(crossing_iff_eq_qTS m.force_pos m.distinct_minima g q).mp crossing,
    marcusBarrier_from_parabolas m.force_pos m.distinct_minima]
  exact tangent_remainder hlam _ _

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  model_inhabited

end ChemPaperLib.OrganicAndInorganic.BellEvansPolanyiRelation
