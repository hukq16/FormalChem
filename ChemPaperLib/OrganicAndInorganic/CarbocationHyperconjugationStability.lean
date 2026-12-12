import ChemPaperLib.QuantumChemistry.VariationalPrinciple
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Hyperconjugation in simple alkyl carbocations

Reference: Lowry and Richardson, Mechanism and Theory in Organic Chemistry,
3rd ed. (1987), Ch. 4.

## ModelAssumptions

An occupied sigma orbital lies below an empty p orbital. Each equivalent
donor has the same nonzero real effective coupling. We use the signed
second-order shift per donor and a nonnegative additive inductive gain per
alkyl group. The four reference ions have only methyl substituents. In the
isodesmic scheme, the alkane and ion share a skeleton-dependent enthalpy
background; the neutral offset is common across the series.

For an accessible rearrangement on one skeleton, use actual local donor
counts, a common reference energy and cancelling entropy contributions.
The separate Hammond hypothesis relates energy proximity to structural
proximity at a common transition state. These gas-phase or non-nucleophilic
medium comparisons exclude dominant heteroatom donation and strain relief.
-/

namespace ChemPaperLib.OrganicAndInorganic.CarbocationHyperconjugationStability

open ChemPaperLib.QuantumChemistry.VariationalPrinciple

noncomputable section

/-- Exact lower-orbital shift measured from the unmixed sigma orbital. -/
def exactShift (sigma p beta : ℝ) : ℝ := secRootMinus sigma p beta - sigma

/-- The secular determinant and the pure sigma trial state constrain the shift. -/
theorem exactShift_balance (sigma p beta : ℝ) :
    exactShift sigma p beta ≤ 0 ∧
      (p - sigma) * exactShift sigma p beta = exactShift sigma p beta ^ 2 - beta ^ 2 := by
  obtain ⟨hD, _, _, _, _, hmin⟩ := secular_two sigma p (beta : ℂ)
  have htrial := hmin 1 0 (by simp)
  have hlow : secRootMinus sigma p beta ≤ sigma := by simpa [linVar2] using htrial
  refine ⟨sub_nonpos.mpr hlow, ?_⟩
  have hs := Real.sq_sqrt hD
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at hs
  unfold exactShift secRootMinus
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  nlinarith only [hs]

/-- Contraction of the coupling with the first-order acceptor amplitude. -/
def secondOrderShift (gap beta : ℝ) : ℝ := beta * (-beta / gap)

theorem secondOrderShift_formula (gap beta : ℝ) :
    secondOrderShift gap beta = -(beta ^ 2) / gap := by
  unfold secondOrderShift
  ring

/-- At fixed positive gap the error of the signed approximation is fourth order. -/
theorem secondOrderShift_error_bound {sigma p : ℝ} (h : sigma < p) (beta : ℝ) :
    let gap := p - sigma
    let err := exactShift sigma p beta - secondOrderShift gap beta
    0 ≤ err ∧ err ≤ beta ^ 4 / gap ^ 3 := by
  dsimp only
  set g := p - sigma
  set d := exactShift sigma p beta
  have hg : 0 < g := sub_pos.mpr h
  obtain ⟨hd, hbal⟩ := exactShift_balance sigma p beta
  change d ≤ 0 at hd
  change g * d = d ^ 2 - beta ^ 2 at hbal
  rw [secondOrderShift_formula]
  have hid : d - -(beta ^ 2) / g = d ^ 2 / g := by
    field_simp [hg.ne']
    linarith only [hbal, mul_comm g d]
  rw [hid]
  have hbound : -d ≤ beta ^ 2 / g := (le_div_iff₀ hg).2 (by nlinarith only [hbal, sq_nonneg d])
  have hsq := mul_self_le_mul_self (neg_nonneg.mpr hd) hbound
  refine ⟨div_nonneg (sq_nonneg _) hg.le, ?_⟩
  calc
    d ^ 2 / g ≤ (beta ^ 2 / g) ^ 2 / g := by
      apply div_le_div_of_nonneg_right _ hg.le
      nlinarith only [hsq]
    _ = beta ^ 4 / g ^ 3 := by
      field_simp

theorem secondOrderShift_neg {gap beta : ℝ} (hg : 0 < gap) (hb : beta ≠ 0) :
    secondOrderShift gap beta < 0 := by
  rw [secondOrderShift_formula]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_ne_zero hb)) hg

/-- A donor bond is a methyl substituent paired with one of its three hydrogens. -/
def betaCH (k : Fin 4) : ℕ := Fintype.card (Fin k.val × Fin 3)

theorem betaCH_counts : betaCH 0 = 0 ∧ betaCH 1 = 3 ∧ betaCH 2 = 6 ∧ betaCH 3 = 9 := by
  norm_num [betaCH, Fintype.card_prod]

theorem betaCH_strictMono : StrictMono betaCH := by
  intro i j hij
  simpa [betaCH, Fintype.card_prod] using Nat.mul_lt_mul_of_pos_right hij (by decide : 0 < 3)

/-- Positive stabilization convention for the independent equivalent donors. -/
def donorStabilization (gap beta : ℝ) (n : ℕ) : ℝ :=
  ∑ _i : Fin n, -secondOrderShift gap beta

theorem donorStabilization_eq (gap beta : ℝ) (n : ℕ) :
    donorStabilization gap beta n = n * (beta ^ 2 / gap) := by
  simp [donorStabilization, secondOrderShift_formula, neg_div]

theorem donorStabilization_strictMono {gap beta : ℝ} (hg : 0 < gap) (hb : beta ≠ 0) :
    StrictMono (donorStabilization gap beta) := by
  intro i j hij
  rw [donorStabilization_eq, donorStabilization_eq]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) (div_pos (sq_pos_of_ne_zero hb) hg)

/-- Local stabilization with separate counts for donor bonds and alkyl groups. -/
def stabilization (gap beta induction : ℝ) (n : ℕ) (k : Fin 4) : ℝ :=
  donorStabilization gap beta n + k.val * induction

theorem stabilization_difference (gap beta induction : ℝ) (n m : ℕ) (i j : Fin 4) :
    stabilization gap beta induction m j - stabilization gap beta induction n i =
      ((m : ℝ) - n) * (beta ^ 2 / gap) + ((j.val : ℝ) - i.val) * induction := by
  simp only [stabilization, donorStabilization_eq]
  ring

/-- Stabilization along the methyl, ethyl, isopropyl and tert-butyl series. -/
def seriesStability (gap beta induction : ℝ) (k : Fin 4) : ℝ :=
  stabilization gap beta induction (betaCH k) k

theorem seriesStability_strictMono {gap beta induction : ℝ} (hg : 0 < gap)
    (hb : beta ≠ 0) (hi : 0 ≤ induction) : StrictMono (seriesStability gap beta induction) := by
  intro i j hij
  exact add_lt_add_of_lt_of_le (donorStabilization_strictMono hg hb (betaCH_strictMono hij))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Fin.le_def.mp hij.le)) hi)

theorem methyl_primary_secondary_tertiary {gap beta induction : ℝ} (hg : 0 < gap)
    (hb : beta ≠ 0) (hi : 0 ≤ induction) :
    let s := seriesStability gap beta induction
    s 0 < s 1 ∧ s 1 < s 2 ∧ s 2 < s 3 := by
  have hs := seriesStability_strictMono hg hb hi
  exact ⟨hs (by decide : (0 : Fin 4) < 1), hs (by decide : (1 : Fin 4) < 2),
    hs (by decide : (2 : Fin 4) < 3)⟩

/-- Hydride-ion affinity is the enthalpy released on hydride capture. -/
def hydrideAffinity (ion hydride alkane : ℝ) : ℝ := ion + hydride - alkane

/-- Isodesmic cancellation removes the common skeleton contribution. -/
theorem hydrideAffinity_balance {ion alkane background gain offset : ℝ} (hydride : ℝ)
    (hc : ion = background - gain) (hn : alkane = background + offset) :
    hydrideAffinity ion hydride alkane = hydride - offset - gain := by
  rw [hydrideAffinity, hc, hn]
  ring

theorem hydrideAffinity_series {gap beta induction offset : ℝ} (hydride : ℝ)
    (background ion alkane : Fin 4 → ℝ) (hg : 0 < gap) (hb : beta ≠ 0) (hi : 0 ≤ induction)
    (hc : ∀ k, ion k = background k - seriesStability gap beta induction k)
    (hn : ∀ k, alkane k = background k + offset) :
    let a := fun k => hydrideAffinity (ion k) hydride (alkane k)
    StrictAnti a ∧ a 3 < a 2 ∧ a 2 < a 1 := by
  have ha : StrictAnti (fun k => hydrideAffinity (ion k) hydride (alkane k)) := by
    intro i j hij
    dsimp only
    rw [hydrideAffinity_balance hydride (hc i) (hn i), hydrideAffinity_balance hydride (hc j) (hn j)]
    exact sub_lt_sub_left (seriesStability_strictMono hg hb hi hij) _
  exact ⟨ha, ha (by decide : (2 : Fin 4) < 3), ha (by decide : (1 : Fin 4) < 2)⟩

/-- Free energy at a site relative to a common scaffold and entropy reference. -/
def siteEnergy (ref gap beta induction : ℝ) (n : ℕ) (k : Fin 4) : ℝ :=
  ref - stabilization gap beta induction n k

/-- For an accessible shift, the sign follows from actual differences in local counts. -/
theorem rearrangement_downhill_iff (ref gap beta induction : ℝ) (n m : ℕ) (i j : Fin 4) :
    siteEnergy ref gap beta induction m j - siteEnergy ref gap beta induction n i < 0 ↔
      0 < ((m : ℝ) - n) * (beta ^ 2 / gap) + ((j.val : ℝ) - i.val) * induction := by
  rw [← stabilization_difference]
  unfold siteEnergy
  constructor <;> intro h <;> linarith

/-- A larger local gain makes the shift downhill. With the Hammond proximity
hypothesis, the shared saddle is structurally closer to the initial site. -/
theorem hammond_downhill_rearrangement {ref gap beta induction ts distInit distFinal : ℝ}
    {n m : ℕ} {i j : Fin 4}
    (gain : 0 < ((m : ℝ) - n) * (beta ^ 2 / gap) + ((j.val : ℝ) - i.val) * induction)
    (aboveInit : siteEnergy ref gap beta induction n i ≤ ts)
    (hammond : |ts - siteEnergy ref gap beta induction n i| <
      |ts - siteEnergy ref gap beta induction m j| → distInit < distFinal) :
    siteEnergy ref gap beta induction m j < siteEnergy ref gap beta induction n i ∧
      distInit < distFinal := by
  have h := sub_neg.mp ((rearrangement_downhill_iff ref gap beta induction n m i j).2 gain)
  refine ⟨h, hammond ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr aboveInit), abs_of_nonneg (sub_nonneg.mpr (h.le.trans aboveInit))]
  exact sub_lt_sub_left h ts

structure ModelAssumptions where
  sigma : ℝ
  p : ℝ
  beta : ℝ
  induction : ℝ
  levels_ordered : sigma < p
  coupled : beta ≠ 0
  induction_nonneg : 0 ≤ induction
  hydride : ℝ
  neutralOffset : ℝ
  background : Fin 4 → ℝ
  ion : Fin 4 → ℝ
  alkane : Fin 4 → ℝ
  ion_balance : ∀ k, ion k = background k - seriesStability (p - sigma) beta induction k
  alkane_balance : ∀ k, alkane k = background k + neutralOffset

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    let gap := M.p - M.sigma
    secondOrderShift gap M.beta < 0 ∧ StrictMono (seriesStability gap M.beta M.induction) ∧
      StrictAnti (fun k => hydrideAffinity (M.ion k) M.hydride (M.alkane k)) :=
  ⟨secondOrderShift_neg (sub_pos.mpr M.levels_ordered) M.coupled,
    seriesStability_strictMono (sub_pos.mpr M.levels_ordered) M.coupled M.induction_nonneg,
    (hydrideAffinity_series M.hydride M.background M.ion M.alkane (sub_pos.mpr M.levels_ordered)
      M.coupled M.induction_nonneg M.ion_balance M.alkane_balance).1⟩

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨{
    sigma := 0
    p := 1
    beta := 1
    induction := 0
    levels_ordered := zero_lt_one
    coupled := one_ne_zero
    induction_nonneg := le_rfl
    hydride := 0
    neutralOffset := 0
    background := fun _ => 0
    ion := fun k => -seriesStability 1 1 0 k
    alkane := fun _ => 0
    ion_balance := fun _ => by simp
    alkane_balance := fun _ => by simp }⟩

end ChemPaperLib.OrganicAndInorganic.CarbocationHyperconjugationStability
