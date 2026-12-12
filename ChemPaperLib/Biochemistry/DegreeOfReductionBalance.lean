import ChemPaperLib.Foundations.Stoichiometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Electron equivalents and growth yields

The five rows are C, H, O, N, and signed charge. Complete oxidation to CO2 and NH3
with water, protons, and electrons fixes the electron equivalent of a composition.
Growth uses neutral organic species on a one-carbon basis. Oxygen uptake and CO2
release are nonnegative in the yield problem. Water and ammonia may flow either way.
The optimum is stoichiometric, with no kinetic or thermodynamic restrictions.

Reference: Palsson, Systems Biology: Constraint-Based Reconstruction and Analysis
(2015), Chapter 3.
-/

namespace ChemPaperLib.Biochemistry.DegreeOfReductionBalance

open ChemPaperLib.Foundations.Stoichiometry
open scoped BigOperators

noncomputable section

abbrev Composition := Fin 5 → ℝ

/-- Entries of an elemental and charge column in row order. -/
def formula (c h o n q : ℝ) : Composition := ![c, h, o, n, q]

/-- Balances for A + w H2O -> b CO2 + a NH3 + p H(+) + e electrons. -/
def OxidationBalance (x : Composition) (b a w p e : ℝ) : Prop :=
  x 0 = b ∧ x 1 + 2 * w = 3 * a + p ∧ x 2 + w = 2 * b ∧
    x 3 = a ∧ x 4 = p - e

theorem oxidation_electrons_eq {x : Composition} {b a w p e : ℝ}
    (h : OxidationBalance x b a w p e) :
    e = 4 * x 0 + x 1 - 2 * x 2 - 3 * x 3 - x 4 := by
  obtain ⟨hc, hh, ho, hn, hq⟩ := h
  linear_combination -4 * hc - hh + 2 * ho + 3 * hn + hq

theorem oxidation_electrons_existsUnique (x : Composition) :
    ∃! e, ∃ b a w p, OxidationBalance x b a w p e := by
  let w := 2 * x 0 - x 2
  let p := x 1 + 2 * w - 3 * x 3
  have h : OxidationBalance x (x 0) (x 3) w p (p - x 4) := by
    refine ⟨rfl, ?_, ?_, rfl, ?_⟩ <;> dsimp [p, w] <;> ring
  refine ⟨p - x 4, ⟨_, _, _, _, h⟩, ?_⟩
  rintro e ⟨b, a, water, protons, he⟩
  exact (oxidation_electrons_eq he).trans (oxidation_electrons_eq h).symm

/-- Number of electrons released by the balanced oxidation half-reaction. -/
def degree (x : Composition) : ℝ := (oxidation_electrons_existsUnique x).exists.choose

theorem degree_formula (x : Composition) :
    degree x = 4 * x 0 + x 1 - 2 * x 2 - 3 * x 3 - x 4 := by
  obtain ⟨_, _, _, _, h⟩ := (oxidation_electrons_existsUnique x).exists.choose_spec
  exact oxidation_electrons_eq h

/-- The electron equivalent acts linearly even on signed changes of composition. -/
def degreeLinear : Composition →ₗ[ℝ] ℝ where
  toFun := degree
  map_add' x y := by simp only [degree_formula, Pi.add_apply]; ring
  map_smul' k x := by simp only [degree_formula, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- H, O, and N amounts per carbon mole of a neutral organic species. -/
abbrev Organic := Fin 3 → ℝ

def organicColumn (x : Organic) : Composition := formula 1 (x 0) (x 1) (x 2) 0

def gamma (x : Organic) : ℝ := degree (organicColumn x)

theorem neutral_degree_per_carbon (x : Organic) :
    gamma x = 4 + x 0 - 2 * x 1 - 3 * x 2 := by
  rw [gamma, degree_formula]
  change 4 * 1 + x 0 - 2 * x 1 - 3 * x 2 - 0 = _
  ring

/-- Any stoichiometrically reachable change preserves the electron inventory when
all five rows balance, including the charge row. -/
theorem balanced_reaction_conserves_degree {I R : Type*} [Fintype I] [Fintype R]
    {E : ElementMatrix (Fin 5) I} {S : StoichMatrix I R} {x y : I → ℝ}
    (hb : ElementBalanced E S) (hv : y - x ∈ stoichSubspace (castReal S)) :
    (∑ i, y i * degree ((castReal E).col i)) = ∑ i, x i * degree ((castReal E).col i) := by
  have h := congrArg degreeLinear (element_conservation_on_compatClass hb hv)
  simp only [Matrix.mulVec_eq_sum, op_smul_eq_smul, map_sum, map_smul, smul_eq_mul] at h
  exact h

/-- Column of inorganic outputs minus inputs: CO2 and H2O out, O2 and NH3 in. -/
def inorganicNet (co2 water oxygen ammonia : ℝ) : Composition :=
  formula co2 (2 * water - 3 * ammonia) (2 * co2 + water - 2 * oxygen) (-ammonia) 0

theorem inorganic_electron_balance (co2 water oxygen ammonia : ℝ) :
    degree (inorganicNet co2 water oxygen ammonia) = 4 * oxygen := by
  rw [degree_formula]
  change 4 * co2 + (2 * water - 3 * ammonia) - 2 * (2 * co2 + water - 2 * oxygen) -
    3 * (-ammonia) - 0 = _
  ring

variable {I : Type*} [Fintype I]

/-- Organic substrate input less all organic product outputs, in elemental units. -/
def organicNet (s : Organic) (p : I → Organic) (u : ℝ) (v : I → ℝ) : Composition :=
  u • organicColumn s - ∑ i, v i • organicColumn (p i)

/-- Five component balances, before eliminating water, ammonia, or gas exchange. -/
def GrowthBalance (s : Organic) (p : I → Organic) (u : ℝ) (v : I → ℝ)
    (co2 water oxygen ammonia : ℝ) : Prop :=
  organicNet s p u v = inorganicNet co2 water oxygen ammonia

private theorem net_carbon (s : Organic) (p : I → Organic) (u : ℝ) (v : I → ℝ) :
    organicNet s p u v 0 = u - ∑ i, v i := by
  simp [organicNet, Finset.sum_apply, organicColumn, formula]

private theorem net_charge (s : Organic) (p : I → Organic) (u : ℝ) (v : I → ℝ) :
    organicNet s p u v 4 = 0 := by
  simp [organicNet, Finset.sum_apply, organicColumn, formula]

private theorem net_degree (s : Organic) (p : I → Organic) (u : ℝ) (v : I → ℝ) :
    degree (organicNet s p u v) = u * gamma s - ∑ i, v i * gamma (p i) := by
  change degreeLinear (u • organicColumn s - ∑ i, v i • organicColumn (p i)) = _
  simp only [map_sub, map_smul, map_sum, smul_eq_mul]
  rfl

variable {s : Organic} {p : I → Organic} {u co2 water oxygen ammonia : ℝ} {v : I → ℝ}

theorem growth_carbon_balance (h : GrowthBalance s p u v co2 water oxygen ammonia) :
    co2 = u - ∑ i, v i := (congrFun h 0).symm.trans (net_carbon ..)

theorem available_electron_balance (h : GrowthBalance s p u v co2 water oxygen ammonia) :
    u * gamma s = (∑ i, v i * gamma (p i)) + 4 * oxygen := by
  have he := congrArg degree h
  change degree (organicNet s p u v) = degree (inorganicNet co2 water oxygen ammonia) at he
  rw [net_degree, inorganic_electron_balance] at he
  linarith

theorem product_rates_without_acceptor (h : GrowthBalance s p u v co2 water 0 ammonia) :
    ∑ i, v i * gamma (p i) = u * gamma s := by
  simpa using (available_electron_balance h).symm

/-- CO2 evolution divided by positive oxygen uptake, allowing organic coproducts. -/
theorem respiratory_quotient (h : GrowthBalance s p u v co2 water oxygen ammonia)
    (ho : 0 < oxygen) :
    co2 / oxygen = 4 * (u - ∑ i, v i) / (u * gamma s - ∑ i, v i * gamma (p i)) := by
  rw [growth_carbon_balance h, available_electron_balance h, add_sub_cancel_left]
  field_simp

theorem complete_oxidation_quotient (h : GrowthBalance s p u 0 co2 water oxygen ammonia)
    (ho : 0 < oxygen) : co2 / oxygen = 4 / gamma s := by
  have he : u * gamma s = 4 * oxygen := by simpa using available_electron_balance h
  have hpos : 0 < u * gamma s := by rw [he]; positivity
  have hg : gamma s ≠ 0 := right_ne_zero_of_mul (ne_of_gt hpos)
  have hc : co2 = u := by simpa using growth_carbon_balance h
  apply (div_eq_div_iff ho.ne' hg).2
  rwa [hc]

/-- Physically admissible product yields at unit substrate uptake, with gas exchange. -/
def Feasible (s : Organic) (p : I → Organic) (v : I → ℝ) : Prop :=
  (∀ i, 0 ≤ v i) ∧ ∃ c w o a, 0 ≤ c ∧ 0 ≤ o ∧ GrowthBalance s p 1 v c w o a

/-- Eliminating inorganic flows leaves precisely the carbon and electron budgets. -/
theorem feasible_yields_iff : Feasible s p v ↔ (∀ i, 0 ≤ v i) ∧
    (∑ i, v i) ≤ 1 ∧ (∑ i, v i * gamma (p i)) ≤ gamma s := by
  constructor
  · rintro ⟨hv, c, w, o, a, hc, ho, h⟩
    have he := available_electron_balance h
    exact ⟨hv, by linarith [growth_carbon_balance h], by linarith⟩
  · rintro ⟨hv, hc, he⟩
    let x := organicNet s p 1 v
    let a := -(x 3)
    let w := (x 1 + 3 * a) / 2
    refine ⟨hv, x 0, w, degree x / 4, a, ?_, ?_, ?_⟩
    · change 0 ≤ organicNet s p 1 v 0
      rw [net_carbon]
      linarith
    · apply div_nonneg _ (by norm_num)
      change 0 ≤ degree (organicNet s p 1 v)
      rw [net_degree, one_mul]
      linarith
    · have hq : x 4 = 0 := net_charge ..
      change x = inorganicNet (x 0) w (degree x / 4) a
      funext j
      fin_cases j
      · rfl
      · change x 1 = 2 * w - 3 * a
        dsimp [w]
        ring
      · change x 2 = 2 * x 0 + w - 2 * (degree x / 4)
        rw [degree_formula, hq]
        dsimp [w, a]
        ring
      · change x 3 = -a
        exact (neg_neg _).symm
      · exact hq

theorem biomass_yield_le (h : Feasible s p v) (j : I)
    (hg : ∀ i, 0 ≤ gamma (p i)) (hx : 0 < gamma (p j)) :
    v j ≤ gamma s / gamma (p j) := by
  obtain ⟨hv, _, he⟩ := feasible_yields_iff.mp h
  apply (le_div_iff₀ hx).2
  exact (Finset.single_le_sum (fun i _ => mul_nonneg (hv i) (hg i))
    (Finset.mem_univ j)).trans he

/-- The electron bound is attained exactly when oxygen and all other organic
products together consume zero electron equivalents. -/
theorem biomass_yield_eq_iff [DecidableEq I] (h : GrowthBalance s p 1 v co2 water oxygen ammonia)
    (j : I) (hx : 0 < gamma (p j)) :
    v j = gamma s / gamma (p j) ↔
      (∑ i ∈ Finset.univ.erase j, v i * gamma (p i)) + 4 * oxygen = 0 := by
  have he := available_electron_balance h
  rw [one_mul, ← Finset.sum_erase_add _ _ (Finset.mem_univ j)] at he
  rw [eq_div_iff hx.ne']
  constructor <;> intro hz <;> linarith

/-- Maximizing one product yield subject to the full balances attains the smaller
of the carbon and electron bounds, with all other organic yields set to zero. -/
theorem maximum_product_yield (j : I) (hs : 0 ≤ gamma s)
    (hg : ∀ i, 0 ≤ gamma (p i)) (hx : 0 < gamma (p j)) :
    IsGreatest {z : ℝ | ∃ v, Feasible s p v ∧ v j = z}
      (min 1 (gamma s / gamma (p j))) := by
  classical
  let m := min 1 (gamma s / gamma (p j))
  have hm : 0 ≤ m := le_min zero_le_one (div_nonneg hs hx.le)
  constructor
  · refine ⟨fun i => if i = j then m else 0, feasible_yields_iff.mpr ⟨?_, ?_, ?_⟩, by simp [m]⟩
    · intro i
      split
      · exact hm
      · exact le_rfl
    · simp [m]
    · simpa [ite_mul, m] using (le_div_iff₀ hx).mp (min_le_right 1 (gamma s / gamma (p j)))
  · rintro z ⟨v, hv, rfl⟩
    obtain ⟨hn, hc, _⟩ := feasible_yields_iff.mp hv
    exact le_min ((Finset.single_le_sum (fun i _ => hn i) (Finset.mem_univ j)).trans hc)
      (biomass_yield_le hv j hg hx)

/-- Measured flows at unit substrate uptake and the sign conditions for growth. -/
structure ModelAssumptions (I : Type*) [Fintype I] where
  substrate : Organic
  products : I → Organic
  biomass : I
  yields : I → ℝ
  co2 : ℝ
  water : ℝ
  oxygen : ℝ
  ammonia : ℝ
  balance : GrowthBalance substrate products 1 yields co2 water oxygen ammonia
  yields_nonneg : ∀ i, 0 ≤ yields i
  co2_nonneg : 0 ≤ co2
  oxygen_pos : 0 < oxygen
  degrees_nonneg : ∀ i, 0 ≤ gamma (products i)
  biomass_degree_pos : 0 < gamma (products biomass)

theorem modelAssumptions_bridge (M : ModelAssumptions I) :
    M.co2 / M.oxygen =
        4 * (1 - ∑ i, M.yields i) / (gamma M.substrate - ∑ i, M.yields i * gamma (M.products i)) ∧
      M.yields M.biomass ≤ min 1 (gamma M.substrate / gamma (M.products M.biomass)) := by
  have hf : Feasible M.substrate M.products M.yields :=
    ⟨M.yields_nonneg, M.co2, M.water, M.oxygen, M.ammonia, M.co2_nonneg, M.oxygen_pos.le, M.balance⟩
  have hc := (feasible_yields_iff.mp hf).2.1
  exact ⟨by simpa using respiratory_quotient M.balance M.oxygen_pos,
    le_min ((Finset.single_le_sum (fun i _ => M.yields_nonneg i) (Finset.mem_univ M.biomass)).trans hc)
      (biomass_yield_le hf M.biomass M.degrees_nonneg M.biomass_degree_pos)⟩

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions Unit) := by
  let carbohydrate : Organic := ![2, 1, 0]
  have degree_pos : 0 < gamma carbohydrate := by
    norm_num [neutral_degree_per_carbon, carbohydrate]
  refine ⟨⟨carbohydrate, fun _ => carbohydrate, (), fun _ => 1 / 2,
    1 / 2, 1 / 2, 1 / 2, 0, ?_, fun _ => by norm_num, by norm_num, by norm_num,
    fun _ => degree_pos.le, degree_pos⟩⟩
  funext j
  fin_cases j <;>
    norm_num [GrowthBalance, organicNet, inorganicNet, organicColumn, formula, carbohydrate]

end ChemPaperLib.Biochemistry.DegreeOfReductionBalance
