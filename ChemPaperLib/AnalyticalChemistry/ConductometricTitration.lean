import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conductometric titration of a monoprotic acid

A monovalent strong base neutralizes one equivalent of acid per mole.
The reaction extent is limited by the smaller reagent inventory. Conductivity
is the sum of independent ionic contributions in the actual solution volume.
The two extrapolated lines refer to conductivity corrected to the initial volume.

The strong-acid limit counts all residual acid as dissociated. The weak-acid
straight-line approximation neglects dissociation of residual neutral acid,
salt hydrolysis and water autoionization. It describes the extrapolated
segments rather than the rounded equilibrium curve. After equivalence the
additional cation and hydroxide both increase the corrected conductivity.
-/

namespace ChemPaperLib.AnalyticalChemistry.ConductometricTitration

noncomputable section

structure ModelAssumptions where
  acidMoles : ℝ
  initialVolume : ℝ
  baseConcentration : ℝ
  acid_pos : 0 < acidMoles
  volume_pos : 0 < initialVolume
  base_pos : 0 < baseConcentration

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one⟩⟩

inductive AcidForm where
  | strong
  | weak

/-- Ion pairs contributed by a mole of residual acid in each limiting model. -/
def AcidForm.dissociated : AcidForm → ℝ
  | .strong => 1
  | .weak => 0

structure MolarConductivities where
  hydrogen : ℝ
  anion : ℝ
  cation : ℝ
  hydroxide : ℝ

/-- Ion order: hydrogen, conjugate anion, titrant cation, hydroxide. -/
def MolarConductivities.coefficients (m : MolarConductivities) : Fin 4 → ℝ :=
  ![m.hydrogen, m.anion, m.cation, m.hydroxide]

def conductivity {ι : Type*} [Fintype ι] (coeff amount : ι → ℝ) (volume : ℝ) : ℝ :=
  ∑ i, coeff i * (amount i / volume)

/-- Dilution correction converts concentrations to the initial-volume basis. -/
theorem dilution_correction {ι : Type*} [Fintype ι] (coeff amount : ι → ℝ)
    {initial total : ℝ} (ht : 0 < total) :
    conductivity coeff amount total * (total / initial) =
      (∑ i, coeff i * amount i) / initial := by
  simp only [conductivity, ← mul_div_assoc, ← Finset.sum_div]
  field_simp [ht.ne']

/-- The completed reaction has at least one reagent exhausted. -/
theorem extent_eq_min_iff (acid base extent : ℝ) :
    extent = min acid base ↔ extent ≤ acid ∧ extent ≤ base ∧
      (acid - extent) * (base - extent) = 0 := by
  constructor
  · rintro rfl
    refine ⟨min_le_left _ _, min_le_right _ _, ?_⟩
    rcases le_total acid base with h | h
    · simp [min_eq_left h]
    · simp [min_eq_right h]
  · rintro ⟨ha, hb, h⟩
    rcases mul_eq_zero.mp h with h | h
    · rw [sub_eq_zero.mp h, min_eq_left hb]
    · rw [sub_eq_zero.mp h, min_eq_right ha]

variable (s : ModelAssumptions) (m : MolarConductivities) (k : AcidForm)

def equivalenceVolume : ℝ := s.acidMoles / s.baseConcentration

theorem stoichiometry_iff (v : ℝ) :
    s.baseConcentration * v = s.acidMoles ↔ v = equivalenceVolume s := by
  rw [equivalenceVolume, eq_div_iff s.base_pos.ne', mul_comm]

def ionAmounts (v : ℝ) : Fin 4 → ℝ :=
  let base := s.baseConcentration * v
  let extent := min s.acidMoles base
  let hydrogen := k.dissociated * (s.acidMoles - extent)
  ![hydrogen, extent + hydrogen, base, base - extent]

def corrected (v : ℝ) : ℝ :=
  conductivity m.coefficients (ionAmounts s k v) (s.initialVolume + v) *
    ((s.initialVolume + v) / s.initialVolume)

def endpointSignal : ℝ := (m.anion + m.cation) * s.acidMoles / s.initialVolume

def beforeSlope : ℝ :=
  (m.anion + m.cation - k.dissociated * (m.hydrogen + m.anion)) *
    s.baseConcentration / s.initialVolume

def afterSlope : ℝ := (m.cation + m.hydroxide) * s.baseConcentration / s.initialVolume

/-- Extrapolation through the endpoint with a specified volume slope. -/
def line (slope v : ℝ) : ℝ := endpointSignal s m + slope * (v - equivalenceVolume s)

private theorem corrected_inventory {v : ℝ} (hv : 0 ≤ v) :
    corrected s m k v =
      (∑ i, m.coefficients i * ionAmounts s k v i) / s.initialVolume :=
  dilution_correction _ _ (add_pos_of_pos_of_nonneg s.volume_pos hv)

theorem corrected_before {v : ℝ} (hv : 0 ≤ v) (he : v ≤ equivalenceVolume s) :
    corrected s m k v = line s m (beforeSlope s m k) v := by
  have h := (le_div_iff₀ s.base_pos).mp he
  rw [mul_comm] at h
  rw [corrected_inventory s m k hv]
  simp [ionAmounts, min_eq_right h, MolarConductivities.coefficients, Fin.sum_univ_four,
    line, beforeSlope, endpointSignal, equivalenceVolume]
  field_simp [s.base_pos.ne', s.volume_pos.ne']
  ring

theorem corrected_after {v : ℝ} (he : equivalenceVolume s ≤ v) :
    corrected s m k v = line s m (afterSlope s m) v := by
  have hv := (div_pos s.acid_pos s.base_pos).le.trans he
  have h := (div_le_iff₀ s.base_pos).mp he
  rw [mul_comm] at h
  rw [corrected_inventory s m k hv]
  simp [ionAmounts, min_eq_left h, MolarConductivities.coefficients, Fin.sum_univ_four,
    line, afterSlope, endpointSignal, equivalenceVolume]
  field_simp [s.base_pos.ne', s.volume_pos.ne']
  ring

theorem slope_jump :
    afterSlope s m - beforeSlope s m k =
      (m.hydroxide - m.anion + k.dissociated * (m.hydrogen + m.anion)) *
        s.baseConcentration / s.initialVolume := by
  unfold afterSlope beforeSlope
  ring

theorem intersection_iff {v : ℝ} (h : beforeSlope s m k ≠ afterSlope s m) :
    line s m (beforeSlope s m k) v = line s m (afterSlope s m) v ↔
      v = equivalenceVolume s := by
  simp only [line, add_right_inj, mul_eq_mul_right_iff, sub_eq_zero, h, false_or]

theorem unique_intersection (h : beforeSlope s m k ≠ afterSlope s m) :
    ∃! v : ℝ, line s m (beforeSlope s m k) v = line s m (afterSlope s m) v :=
  ⟨equivalenceVolume s, (intersection_iff s m k h).2 rfl,
    fun _ he => (intersection_iff s m k h).1 he⟩

theorem strong_beforeSlope_neg (h : m.cation < m.hydrogen) :
    beforeSlope s m .strong < 0 := by
  apply div_neg_of_neg_of_pos _ s.volume_pos
  apply mul_neg_of_neg_of_pos _ s.base_pos
  simp only [AcidForm.dissociated, one_mul]
  linarith

theorem strong_decreases_before (h : m.cation < m.hydrogen) :
    StrictAntiOn (corrected s m .strong) (Set.Icc 0 (equivalenceVolume s)) := by
  intro x hx y hy hxy
  rw [corrected_before s m .strong hy.1 hy.2, corrected_before s m .strong hx.1 hx.2]
  exact add_lt_add_right (mul_lt_mul_of_neg_left (sub_lt_sub_right hxy _)
    (strong_beforeSlope_neg s m h)) _

theorem increases_after (h : 0 < m.cation + m.hydroxide) :
    StrictMonoOn (corrected s m k) (Set.Ici (equivalenceVolume s)) := by
  intro x hx y hy hxy
  rw [corrected_after s m k hx, corrected_after s m k hy]
  exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy _)
    (div_pos (mul_pos h s.base_pos) s.volume_pos)) _

theorem strong_unique_minimum (hH : m.cation < m.hydrogen) (hB : 0 < m.cation + m.hydroxide)
    {v : ℝ} (hv : 0 ≤ v) (hne : v ≠ equivalenceVolume s) :
    corrected s m .strong (equivalenceVolume s) < corrected s m .strong v := by
  have he : 0 ≤ equivalenceVolume s := (div_pos s.acid_pos s.base_pos).le
  rcases lt_or_gt_of_ne hne with h | h
  · exact strong_decreases_before s m hH ⟨hv, h.le⟩ ⟨he, le_rfl⟩ h
  · exact increases_after s m .strong hB (Set.mem_Ici.mpr (le_refl _)) (Set.mem_Ici.mpr h.le) h

theorem weak_increases_before (h : 0 < m.anion + m.cation) :
    StrictMonoOn (corrected s m .weak) (Set.Icc 0 (equivalenceVolume s)) := by
  have hs : 0 < beforeSlope s m .weak := by
    simpa [beforeSlope, AcidForm.dissociated] using
      div_pos (mul_pos h s.base_pos) s.volume_pos
  intro x hx y hy hxy
  rw [corrected_before s m .weak hx.1 hx.2, corrected_before s m .weak hy.1 hy.2]
  exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy _) hs) _

theorem weak_steepens_iff :
    beforeSlope s m .weak < afterSlope s m ↔ m.anion < m.hydroxide := by
  rw [← sub_pos, slope_jump]
  simp [AcidForm.dissociated, div_pos_iff_of_pos_right s.volume_pos,
    mul_pos_iff_of_pos_right s.base_pos]

/-- If anion and hydroxide have equal molar conductivities, the weak-acid kink vanishes. -/
theorem weak_unique_intersection_iff :
    (∃! v : ℝ, line s m (beforeSlope s m .weak) v = line s m (afterSlope s m) v) ↔
      m.anion ≠ m.hydroxide := by
  have hs : afterSlope s m - beforeSlope s m .weak = 0 ↔ m.hydroxide = m.anion := by
    rw [slope_jump]
    simp [AcidForm.dissociated, s.base_pos.ne', s.volume_pos.ne', sub_eq_zero]
  constructor
  · rintro ⟨v, _, hu⟩ he
    have h := sub_eq_zero.mp (hs.2 he.symm)
    have hu' := hu (v + 1) (by rw [h])
    linarith
  · intro he
    exact unique_intersection s m .weak (fun h => he (hs.1 (sub_eq_zero.mpr h.symm)).symm)

/-- The physical endpoint is positive and admits an actual dilution correction. -/
theorem modelAssumptions_bridge :
    0 < equivalenceVolume s ∧
      1 < (s.initialVolume + equivalenceVolume s) / s.initialVolume ∧
      s.baseConcentration * equivalenceVolume s = s.acidMoles := by
  have he : 0 < equivalenceVolume s := div_pos s.acid_pos s.base_pos
  exact ⟨he, (lt_div_iff₀ s.volume_pos).2 (by linarith), (stoichiometry_iff s _).2 rfl⟩

end

end ChemPaperLib.AnalyticalChemistry.ConductometricTitration
