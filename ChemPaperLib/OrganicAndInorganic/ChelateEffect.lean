import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entropy of chelation and macrocyclic preorganization

At fixed temperature and ionic strength, count equally weighted states relative
to a common metal complex. Each free particle has q translational cells at the
chosen standard state. The free ligand also has c equiprobable conformers.
Each coordinated water occupies one fixed site. Upon substitution, each of the
n site-labelled waters independently accesses the free cells and the bound
ligand has sigma equivalent closure modes. This is an ideal counting model;
interactions, specific solvation and ring strain are outside its scope.
Macrocycle comparisons use the same bound states and the same binding enthalpy.
-/

noncomputable section

namespace ChemPaperLib.OrganicAndInorganic.ChelateEffect

/-- Molar Gibbs entropy of the uniform distribution on a finite state space. -/
def uniformEntropy (R : ℝ) (A : Type*) [Fintype A] : ℝ :=
  let p := (Fintype.card A : ℝ)⁻¹
  (-R) * ∑ _ : A, p * Real.log p

/-- States before exchange: a translating ligand with a free conformation. -/
abbrev FreeStates (q c : ℕ) := Fin q × Fin c

/-- States after exchange: independent water translations and a closure mode. -/
abbrev BoundStates (n q σ : ℕ) := (Fin n → Fin q) × Fin σ

/-- Entropy change of exchange, evaluated on the two state spaces. -/
def exchangeEntropy (R : ℝ) (n q σ c : ℕ) : ℝ :=
  uniformEntropy R (BoundStates n q σ) - uniformEntropy R (FreeStates q c)

/-- Change in translational entropy alone, including loss of the free ligand. -/
def translationEntropy (R : ℝ) (n q : ℕ) : ℝ :=
  uniformEntropy R (Fin n → Fin q) - uniformEntropy R (Fin q)

/-- State Gibbs energy at fixed temperature. -/
def gibbs (T H S : ℝ) : ℝ := H - T * S

/-- Gibbs energy of products minus that of reactants. -/
def exchangeGibbs (R T Hfree Hbound : ℝ) (n q σ c : ℕ) : ℝ :=
  gibbs T Hbound (uniformEntropy R (BoundStates n q σ)) -
    gibbs T Hfree (uniformEntropy R (FreeStates q c))

/-- Summing the uniform Gibbs distribution gives the logarithm of the count. -/
theorem uniform_entropy_eq_log_card (R : ℝ) (A : Type*) [Fintype A]
    (h : 0 < Fintype.card A) : uniformEntropy R A = R * Real.log (Fintype.card A) := by
  have hcard : (Fintype.card A : ℝ) ≠ 0 := by positivity
  simp [uniformEntropy, Real.log_inv, nsmul_eq_mul, hcard]

/-- Each of the independently released waters contributes one cell entropy. -/
theorem released_water_entropy (R : ℝ) (n q : ℕ) (hq : 0 < q) :
    uniformEntropy R (Fin n → Fin q) = R * n * Real.log q := by
  rw [uniform_entropy_eq_log_card]
  · simp [Real.log_pow, mul_assoc]
  · simpa [Fintype.card_fun] using pow_pos hq n

private theorem one_particle_entropy (R : ℝ) (q : ℕ) (hq : 0 < q) :
    uniformEntropy R (Fin q) = R * Real.log q := by
  rw [uniform_entropy_eq_log_card, Fintype.card_fin]
  simpa using hq

/-- The exchange creates n minus one freely translating particles. -/
theorem net_translation_entropy (R : ℝ) (n q : ℕ) (hq : 0 < q) :
    translationEntropy R n q = R * ((n : ℝ) - 1) * Real.log q := by
  rw [translationEntropy, released_water_entropy R n q hq, one_particle_entropy R q hq]
  ring

theorem net_translation_pos_iff {R : ℝ} (hR : 0 < R) {n q : ℕ} (hn : 0 < n) (hq : 0 < q) :
    0 < translationEntropy R n q ↔ 1 < n ∧ 1 < q := by
  rw [net_translation_entropy R n q hq, mul_assoc, mul_pos_iff_of_pos_left hR]
  have hn' : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hn)
  rw [mul_pos_iff]
  simp only [not_lt_of_ge hn', false_and, or_false, sub_pos]
  rw [Real.log_pos_iff (Nat.cast_nonneg q)]
  norm_cast

private theorem product_entropy (R : ℝ) (A B : Type*) [Fintype A] [Fintype B]
    (ha : 0 < Fintype.card A) (hb : 0 < Fintype.card B) :
    uniformEntropy R (A × B) = uniformEntropy R A + uniformEntropy R B := by
  rw [uniform_entropy_eq_log_card R A ha, uniform_entropy_eq_log_card R B hb,
    uniform_entropy_eq_log_card, Fintype.card_prod, Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity), mul_add]
  simpa using Nat.mul_pos ha hb

/-- Water translation, donor degeneracy and loss of free conformers are additive. -/
theorem exchange_entropy_balance (R : ℝ) (n q σ c : ℕ)
    (hq : 0 < q) (hσ : 0 < σ) (hc : 0 < c) :
    exchangeEntropy R n q σ c =
      translationEntropy R n q + R * Real.log σ - R * Real.log c := by
  have hw : 0 < Fintype.card (Fin n → Fin q) := by simpa [Fintype.card_fun] using pow_pos hq n
  unfold exchangeEntropy BoundStates FreeStates translationEntropy
  rw [product_entropy R _ _ hw (by simpa using hσ),
    product_entropy R _ _ (by simpa using hq) (by simpa using hc),
    one_particle_entropy R σ hσ, one_particle_entropy R c hc]
  ring

/-- Adding equivalent ring-closure modes relative to one mode. -/
theorem ring_closure_entropy_gain (R : ℝ) (n q σ c : ℕ)
    (hq : 0 < q) (hσ : 0 < σ) (hc : 0 < c) :
    exchangeEntropy R n q σ c - exchangeEntropy R n q 1 c = R * Real.log σ := by
  rw [exchange_entropy_balance R n q σ c hq hσ hc,
    exchange_entropy_balance R n q 1 c hq (by decide) hc]
  simp

theorem ring_closure_entropy_favored {R : ℝ} (hR : 0 < R) (n q σ c : ℕ)
    (hq : 0 < q) (hσ : 0 < σ) (hc : 0 < c) :
    exchangeEntropy R n q 1 c ≤ exchangeEntropy R n q σ c ∧
      (exchangeEntropy R n q 1 c < exchangeEntropy R n q σ c ↔ 1 < σ) := by
  rw [← sub_nonneg, ← sub_pos, ring_closure_entropy_gain R n q σ c hq hσ hc,
    mul_pos_iff_of_pos_left hR, Real.log_pos_iff (by positivity)]
  exact ⟨mul_nonneg hR.le (Real.log_natCast_nonneg σ), by norm_cast⟩

/-- Subtraction of the two Gibbs energies yields the reaction identity. -/
theorem exchange_gibbs_balance (R T Hfree Hbound : ℝ) (n q σ c : ℕ) :
    exchangeGibbs R T Hfree Hbound n q σ c =
      (Hbound - Hfree) - T * exchangeEntropy R n q σ c := by
  unfold exchangeGibbs gibbs exchangeEntropy
  ring

/-- Exact threshold for water translation to overcome the other contributions. -/
theorem translation_dominates_iff (R T Hfree Hbound : ℝ) (n q σ c : ℕ)
    (hq : 0 < q) (hσ : 0 < σ) (hc : 0 < c) :
    exchangeGibbs R T Hfree Hbound n q σ c < 0 ↔
      Hbound - Hfree + T * (R * Real.log c - R * Real.log σ) <
        T * (R * ((n : ℝ) - 1) * Real.log q) := by
  rw [exchange_gibbs_balance, exchange_entropy_balance R n q σ c hq hσ hc,
    net_translation_entropy R n q hq]
  constructor <;> intro h <;> linarith only [h]

/-- For thermoneutral or exothermic binding with at least as many bound modes
as free conformers, strictly positive net translation suffices. -/
theorem favorable_of_translation {R T Hfree Hbound : ℝ} (hR : 0 < R) (hT : 0 < T)
    {n q σ c : ℕ} (hn : 1 < n) (hq : 1 < q) (hc : 0 < c) (hmodes : c ≤ σ)
    (hH : Hbound ≤ Hfree) : exchangeGibbs R T Hfree Hbound n q σ c < 0 := by
  have hg := (net_translation_pos_iff hR (by omega : 0 < n) (by omega : 0 < q)).2 ⟨hn, hq⟩
  have hl : Real.log c ≤ Real.log σ :=
    Real.log_le_log (by positivity) (by exact_mod_cast hmodes)
  rw [exchange_gibbs_balance, exchange_entropy_balance R n q σ c (by omega) (by omega) hc]
  have hs : 0 < translationEntropy R n q + R * Real.log σ - R * Real.log c := by
    linarith only [hg, mul_le_mul_of_nonneg_left hl hR.le]
  linarith only [mul_pos hT hs, hH]

/-- Even positive entropy can be outweighed by an unfavorable binding enthalpy. -/
theorem unfavorable_enthalpy_exists (R T Hfree : ℝ) (n q σ c : ℕ) :
    ∃ Hbound, 0 < exchangeGibbs R T Hfree Hbound n q σ c := by
  refine ⟨Hfree + T * exchangeEntropy R n q σ c + 1, ?_⟩
  rw [exchange_gibbs_balance]
  linarith

/-- The common bound states cancel in the comparison with an open ligand. -/
theorem macrocycle_entropy_gain (R : ℝ) (n q σ linear cyclic : ℕ)
    (hq : 0 < q) (hσ : 0 < σ) (hl : 0 < linear) (hc : 0 < cyclic) :
    exchangeEntropy R n q σ cyclic - exchangeEntropy R n q σ linear =
      R * Real.log ((linear : ℝ) / cyclic) := by
  rw [exchange_entropy_balance R n q σ cyclic hq hσ hc,
    exchange_entropy_balance R n q σ linear hq hσ hl, Real.log_div (by positivity) (by positivity)]
  ring

theorem macrocycle_entropy_gt_iff {R : ℝ} (hR : 0 < R) (n q σ linear cyclic : ℕ)
    (hq : 0 < q) (hσ : 0 < σ) (hl : 0 < linear) (hc : 0 < cyclic) :
    exchangeEntropy R n q σ linear < exchangeEntropy R n q σ cyclic ↔ cyclic < linear := by
  rw [← sub_pos, macrocycle_entropy_gain R n q σ linear cyclic hq hσ hl hc,
    mul_pos_iff_of_pos_left hR, Real.log_pos_iff (by positivity), lt_div_iff₀ (by positivity),
    one_mul]
  norm_cast

/-- At common binding enthalpy the additional entropy lowers the Gibbs energy. -/
theorem macrocycle_gibbs_gain (R T Hfree Hbound : ℝ) (n q σ linear cyclic : ℕ)
    (hq : 0 < q) (hσ : 0 < σ) (hl : 0 < linear) (hc : 0 < cyclic) :
    exchangeGibbs R T Hfree Hbound n q σ linear - exchangeGibbs R T Hfree Hbound n q σ cyclic =
      T * (R * Real.log ((linear : ℝ) / cyclic)) := by
  rw [exchange_gibbs_balance, exchange_gibbs_balance,
    ← macrocycle_entropy_gain R n q σ linear cyclic hq hσ hl hc]
  ring

theorem macrocycle_gibbs_lt_iff {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (Hfree Hbound : ℝ) (n q σ linear cyclic : ℕ)
    (hq : 0 < q) (hσ : 0 < σ) (hl : 0 < linear) (hc : 0 < cyclic) :
    exchangeGibbs R T Hfree Hbound n q σ cyclic < exchangeGibbs R T Hfree Hbound n q σ linear ↔
      cyclic < linear := by
  rw [exchange_gibbs_balance, exchange_gibbs_balance, sub_lt_sub_iff_left,
    mul_lt_mul_iff_right₀ hT]
  exact macrocycle_entropy_gt_iff hR n q σ linear cyclic hq hσ hl hc

/-- Conditions for both a strict translational gain and a strict macrocyclic gain. -/
structure ModelAssumptions (R T : ℝ) (n q σ linear cyclic : ℕ) : Prop where
  gas_pos : 0 < R
  temperature_pos : 0 < T
  polydentate : 1 < n
  translation_cells : 1 < q
  has_mode : 0 < σ
  has_conformer : 0 < cyclic
  preorganized : cyclic < linear

private theorem assumptions_realizable : ModelAssumptions 1 1 2 2 1 2 1 := by
  constructor <;> norm_num

theorem modelAssumptions_bridge {R T : ℝ} {n q σ linear cyclic : ℕ}
    (h : ModelAssumptions R T n q σ linear cyclic) (Hfree Hbound : ℝ) :
    0 < translationEntropy R n q ∧
      exchangeEntropy R n q 1 linear ≤ exchangeEntropy R n q σ linear ∧
      exchangeGibbs R T Hfree Hbound n q σ cyclic < exchangeGibbs R T Hfree Hbound n q σ linear := by
  have hq : 0 < q := Nat.zero_lt_one.trans h.translation_cells
  have hn : 0 < n := Nat.zero_lt_one.trans h.polydentate
  have hl := h.has_conformer.trans h.preorganized
  exact ⟨(net_translation_pos_iff h.gas_pos hn hq).2 ⟨h.polydentate, h.translation_cells⟩,
    (ring_closure_entropy_favored h.gas_pos n q σ linear hq h.has_mode hl).1,
    (macrocycle_gibbs_lt_iff h.gas_pos h.temperature_pos Hfree Hbound n q σ linear cyclic
      hq h.has_mode hl h.has_conformer).2 h.preorganized⟩

end ChemPaperLib.OrganicAndInorganic.ChelateEffect

end

namespace ChemPaperLib.OrganicAndInorganic.ChelateEffect

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions 1 1 2 2 1 2 1) :=
  ⟨assumptions_realizable⟩

end ChemPaperLib.OrganicAndInorganic.ChelateEffect
