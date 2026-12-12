import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# The Curtin-Hammett principle

Two conformers in rapid equilibrium feed irreversible product-forming steps. The populations are the
Boltzmann populations of the two ground states, and each product-forming rate is a transition-state
rate constant times its conformer population. Because the transition-state rate constant carries the
exponential of the activation free energy and the population carries the exponential of the ground
state free energy, the product-forming rate of each branch is proportional to the exponential of the
absolute transition-state free energy alone, so the ground-state free energies cancel in the product
ratio. The product ratio is therefore a function of the difference of transition-state free energies
only and is unchanged by any ground-state conformational bias. At finite interconversion rates the
two-conformer populations obey a coupled linear system whose integrated balance determines the
terminal product amounts exactly, and the terminal product ratio then carries the interconversion
rates; only in the limit of infinite interconversion at fixed rate quotient does the ratio collapse
to the transition-state-only value, and at finite rates the two differ. In the rapid-exchange regime detailed
balance ties the interconversion quotient to the Boltzmann population ratio of the ground states and
to the two transition-state rate constants, so the limit of the finite-rate terminal ratio is exactly
the transition-state-only product ratio. The model has two conformers, two irreversible products and
a shared frequency prefactor; product interconversion and diffusion-limited association are
excluded.
-/

namespace ChemPaperLib.OrganicAndInorganic.CurtinHammettPrinciple

noncomputable section

open Filter Topology

/-- Transition-state rate constant from the activation free energy `Gts - Gstate`. -/
def rateConstant (A Gts Gstate RT : ℝ) : ℝ := A * Real.exp (-((Gts - Gstate) / RT))

/-- Boltzmann partition sum of two conformer ground states. -/
def partition (GA GB RT : ℝ) : ℝ := Real.exp (-(GA / RT)) + Real.exp (-(GB / RT))

/-- Boltzmann population of a ground state against the partition sum `Z`. -/
def population (Gstate RT Z : ℝ) : ℝ := Real.exp (-(Gstate / RT)) / Z

/-- Product-forming rate of a branch: transition-state rate constant times conformer population. -/
def productRate (A Gts Gstate RT Z : ℝ) : ℝ := rateConstant A Gts Gstate RT * population Gstate RT Z

/-- Product ratio predicted from the transition-state free energies alone. -/
def productRatioFromTS (GtsA GtsB RT : ℝ) : ℝ := Real.exp (-((GtsA - GtsB) / RT))

/-- Rate of change of the population of conformer `A` in the coupled two-conformer system with
interconversion rates `k12`, `k21` and product-formation rates `kA`, `kB`. -/
def fluxA (k12 k21 kA A B : ℝ) : ℝ := -(k12 + kA) * A + k21 * B

/-- Rate of change of the population of conformer `B` in the coupled two-conformer system. -/
def fluxB (k12 k21 kB A B : ℝ) : ℝ := k12 * A - (k21 + kB) * B

/-- Terminal product ratio at finite interconversion rates, obtained from the integrated balance of
the coupled two-conformer system. -/
def terminalRatio (k12 k21 kA kB A0 B0 : ℝ) : ℝ :=
  kA / kB * ((k21 + kB) * A0 + k21 * B0) / (k12 * A0 + (k12 + kA) * B0)

/-- Data for two rapidly equilibrating conformers forming two products. -/
structure ModelAssumptions where
  A : ℝ
  A_pos : 0 < A
  GtsA : ℝ
  GtsB : ℝ
  GA : ℝ
  GB : ℝ
  RT : ℝ
  RT_pos : 0 < RT

theorem rateConstant_pos {A Gts Gstate RT : ℝ} (hA : 0 < A) : 0 < rateConstant A Gts Gstate RT := by
  exact mul_pos hA (Real.exp_pos _)

theorem population_pos {Gstate RT Z : ℝ} (hZ : 0 < Z) : 0 < population Gstate RT Z := by
  exact div_pos (Real.exp_pos _) hZ

theorem partition_pos (GA GB RT : ℝ) : 0 < partition GA GB RT := by
  exact add_pos (Real.exp_pos _) (Real.exp_pos _)

/-- Pre-equilibrium population ratio is the Boltzmann factor of the ground-state free-energy
difference. -/
theorem population_ratio {GA GB RT Z : ℝ} (hZ : Z ≠ 0) :
    population GA RT Z / population GB RT Z = Real.exp (-((GA - GB) / RT)) := by
  unfold population
  rw [div_div_div_cancel_right₀ hZ, ← Real.exp_sub]
  congr 1
  ring

theorem population_normalized {GA GB RT : ℝ} :
    population GA RT (partition GA GB RT) + population GB RT (partition GA GB RT) = 1 := by
  unfold population
  rw [← add_div]
  exact div_self (partition_pos GA GB RT).ne'

/-- The product-forming rate of a branch is proportional to the exponential of the absolute
transition-state free energy: the ground-state free energy cancels. -/
theorem productRate_eq (A Gts Gstate RT Z : ℝ) :
    productRate A Gts Gstate RT Z = A * Real.exp (-(Gts / RT)) / Z := by
  unfold productRate rateConstant population
  rw [← mul_div_assoc, mul_assoc, ← Real.exp_add]
  congr 3
  ring

/-- Curtin-Hammett decomposition: the product ratio is the rate-constant ratio times the Boltzmann
population ratio of the ground states. -/
theorem curtinHammett_formula {A GtsA GtsB GA GB RT Z : ℝ} (hA : A ≠ 0) (hZ : Z ≠ 0) :
    productRate A GtsA GA RT Z / productRate A GtsB GB RT Z =
      rateConstant A GtsA GA RT / rateConstant A GtsB GB RT * Real.exp (-((GA - GB) / RT)) := by
  rw [← population_ratio hZ]
  unfold productRate
  have hrate : rateConstant A GtsB GB RT ≠ 0 := mul_ne_zero hA (Real.exp_ne_zero _)
  have hpop : population GB RT Z ≠ 0 := div_ne_zero (Real.exp_ne_zero _) hZ
  apply (div_eq_iff (mul_ne_zero hrate hpop)).2
  rw [div_mul_div_comm, div_mul_cancel₀ _ (mul_ne_zero hrate hpop)]

/-- The product ratio equals the transition-state-only ratio and does not involve the ground-state
free energies. -/
theorem productRatio_eq_ts_only {A GtsA GtsB GA GB RT Z : ℝ} (hA : A ≠ 0) (hZ : Z ≠ 0) :
    productRate A GtsA GA RT Z / productRate A GtsB GB RT Z = productRatioFromTS GtsA GtsB RT := by
  rw [productRate_eq, productRate_eq, div_div_div_cancel_right₀ hZ,
    mul_div_mul_left _ _ hA, ← Real.exp_sub]
  unfold productRatioFromTS
  congr 1
  ring

/-- Detailed balance in the fast-exchange limit: when the forward and reverse interconversion
quotients equal the Boltzmann population ratio of the ground states and each product-forming rate is
the transition-state rate constant of its conformer, the ratio of the two rate constants over the
interconversion quotient is exactly the transition-state-only product ratio. -/
theorem detailedBalance_fastExchangeRatio {A GtsA GtsB GA GB RT Z : ℝ} (hA : A ≠ 0)
    (hZ : Z ≠ 0) :
    rateConstant A GtsA GA RT / rateConstant A GtsB GB RT /
        (population GB RT Z / population GA RT Z) = productRatioFromTS GtsA GtsB RT := by
  rw [← productRatio_eq_ts_only hA hZ (GA := GA) (GB := GB), curtinHammett_formula hA hZ,
    ← population_ratio hZ]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]

theorem productRatioFromTS_strictAnti {GtsB RT : ℝ} (hRT : 0 < RT) :
    StrictAnti (fun GtsA => productRatioFromTS GtsA GtsB RT) := by
  intro x y hxy
  exact Real.exp_lt_exp.mpr (neg_lt_neg (div_lt_div_of_pos_right (sub_lt_sub_right hxy _) hRT))

theorem lowerTS_dominates {GtsA GtsB RT : ℝ} (hRT : 0 < RT) (h : GtsA < GtsB) :
    1 < productRatioFromTS GtsA GtsB RT := by
  simpa [productRatioFromTS] using
    (productRatioFromTS_strictAnti (GtsB := GtsB) hRT h)

/-- In the coupled two-conformer system the total conformer population decays at the total
product-formation rate. -/
theorem twoStateFlux_conserved {k12 k21 kA kB : ℝ} {A B : ℝ → ℝ} {t : ℝ}
    (hA : HasDerivAt A (fluxA k12 k21 kA (A t) (B t)) t)
    (hB : HasDerivAt B (fluxB k12 k21 kB (A t) (B t)) t) :
    HasDerivAt (fun s => A s + B s) (-(kA * A t + kB * B t)) t := by
  convert hA.add hB using 1
  unfold fluxA fluxB
  ring

/-- Integrated balance of the coupled two-conformer system: if the total exposures satisfy the
integrated population balances for the given initial populations, the terminal product amounts are
in the exact ratio carried by the finite interconversion rates. -/
theorem fluxBalance_terminalRatio {k12 k21 kA kB A0 B0 IA IB : ℝ} (hkB : kB ≠ 0)
    (hdet : k12 * kB + k21 * kA + kA * kB ≠ 0)
    (hA : A0 = (k12 + kA) * IA - k21 * IB) (hB : B0 = -k12 * IA + (k21 + kB) * IB) :
    kA * IA / (kB * IB) = terminalRatio k12 k21 kA kB A0 B0 := by
  unfold terminalRatio
  rw [hA, hB]
  let d := k12 * kB + k21 * kA + kA * kB
  have hnum : (k21 + kB) * ((k12 + kA) * IA - k21 * IB) +
      k21 * (-k12 * IA + (k21 + kB) * IB) = IA * d := by dsimp [d]; ring
  have hden : k12 * ((k12 + kA) * IA - k21 * IB) +
      (k12 + kA) * (-k12 * IA + (k21 + kB) * IB) = IB * d := by dsimp [d]; ring
  rw [hnum, hden, ← mul_assoc, mul_div_mul_right _ _ hdet]
  rw [← div_div]
  congr 1
  apply (div_eq_iff hkB).2
  rw [mul_right_comm, div_mul_cancel₀ _ hkB]

/-- Fast-exchange limit with detailed balance: when the interconversion quotient equals the
ground-state population ratio and each product-forming rate is the transition-state rate constant of
its conformer, the finite-rate terminal product ratio of the integrated balance tends to the
transition-state-only product ratio. -/
theorem fastExchange_tendsto {A GtsA GtsB GA GB RT Z A0 B0 : ℝ} (hA : A ≠ 0) (hZ : Z ≠ 0)
    (hAB : A0 + B0 ≠ 0) :
    Tendsto (fun k21 : ℝ =>
        terminalRatio ((population GB RT Z / population GA RT Z) * k21) k21
          (rateConstant A GtsA GA RT) (rateConstant A GtsB GB RT) A0 B0) atTop
      (nhds (productRatioFromTS GtsA GtsB RT)) := by
  let K := population GB RT Z / population GA RT Z
  let kA := rateConstant A GtsA GA RT
  let kB := rateConstant A GtsB GB RT
  have hK : K ≠ 0 := by
    dsimp [K, population]
    exact div_ne_zero (div_ne_zero (Real.exp_ne_zero _) hZ) (div_ne_zero (Real.exp_ne_zero _) hZ)
  have hsmall (c : ℝ) : Tendsto (fun k : ℝ => c / k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hnum : Tendsto (fun k : ℝ => A0 + B0 + kB * A0 / k) atTop (𝓝 (A0 + B0)) := by
    simpa using (hsmall (kB * A0)).const_add (A0 + B0)
  have hden : Tendsto (fun k : ℝ => K * (A0 + B0) + kA * B0 / k) atTop
      (𝓝 (K * (A0 + B0))) := by
    simpa using (hsmall (kA * B0)).const_add (K * (A0 + B0))
  have hlim := (hnum.const_mul (kA / kB)).div hden (mul_ne_zero hK hAB)
  rw [mul_div_mul_right _ _ hAB] at hlim
  rw [← detailedBalance_fastExchangeRatio hA hZ (GA := GA) (GB := GB)]
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
  change kA / kB * (A0 + B0 + kB * A0 / k) / (K * (A0 + B0) + kA * B0 / k) =
    terminalRatio (K * k) k kA kB A0 B0
  rw [← mul_div_mul_right _ _ hk.ne']
  unfold terminalRatio
  congr 1 <;> field_simp <;> ring

/-- At finite interconversion rates the terminal product ratio differs from the fast-exchange value:
with unit interconversion rates, product-forming rate constants `4` and `2` and strictly positive
initial populations `9` and `1`, the terminal product ratio is exactly `4`, while the fast-exchange
value is `2`. The rapid-exchange reading is a genuine limit and not an identity. -/
theorem finiteExchange_ne_fastExchange :
    terminalRatio 1 1 4 2 9 1 = 4 ∧
      terminalRatio 1 1 4 2 9 1 ≠ 4 / 2 / (1 / 1) := by
  norm_num [terminalRatio]

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    0 < rateConstant M.A M.GtsA M.GA M.RT ∧
      population M.GA M.RT (partition M.GA M.GB M.RT) +
          population M.GB M.RT (partition M.GA M.GB M.RT) = 1 ∧
      productRate M.A M.GtsA M.GA M.RT (partition M.GA M.GB M.RT) /
          productRate M.A M.GtsB M.GB M.RT (partition M.GA M.GB M.RT) =
        productRatioFromTS M.GtsA M.GtsB M.RT ∧
      StrictAnti (fun GtsA => productRatioFromTS GtsA M.GtsB M.RT) := by
  exact ⟨rateConstant_pos M.A_pos, population_normalized,
    productRatio_eq_ts_only M.A_pos.ne' (partition_pos M.GA M.GB M.RT).ne',
    productRatioFromTS_strictAnti M.RT_pos⟩

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨{
    A := 1
    A_pos := zero_lt_one
    GtsA := 1
    GtsB := 1
    GA := 0
    GB := 0
    RT := 1
    RT_pos := zero_lt_one }⟩

end ChemPaperLib.OrganicAndInorganic.CurtinHammettPrinciple
