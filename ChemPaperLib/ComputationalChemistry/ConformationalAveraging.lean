import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Conformational ensembles and Boltzmann averaging

A conformer ensemble with fixed geometries and fixed energies assigns each conformer a
Boltzmann weight, the exponential of minus its energy in units of the thermal energy, and
normalises by the partition function. The Boltzmann average of an observable is then a
convex combination of its conformer values, so it lies between the extreme conformer
values, and the ensemble free energy is minus the thermal energy times the logarithm of the
partition function, which lies below the energy of the lowest conformer. Energy shifts that
are common to all conformers cancel from the average, and the weight of a conformer decays
exponentially in its energy gap above the minimum.
Conformational entropy inside a single basin, and any coupling between conformers, are
outside the model.
-/

namespace ChemPaperLib.ComputationalChemistry.ConformationalAveraging

noncomputable section

open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- Energy data of a finite conformer ensemble at fixed temperature. -/
structure ModelAssumptions (ι : Type*) [Fintype ι] where
  E : ι → ℝ
  kT : ℝ
  kT_pos : 0 < kT
  nonempty : Nonempty ι

/-- Boltzmann weight of one conformer. -/
noncomputable def weight (E : ι → ℝ) (kT : ℝ) (i : ι) : ℝ := Real.exp (-(E i) / kT)

/-- Partition function of the ensemble. -/
noncomputable def partition (E : ι → ℝ) (kT : ℝ) : ℝ := ∑ i, weight E kT i

/-- Boltzmann average of an observable over the ensemble. -/
noncomputable def average (O E : ι → ℝ) (kT : ℝ) : ℝ :=
  (∑ i, O i * weight E kT i) / partition E kT

/-- Ensemble free energy. -/
noncomputable def freeEnergy (E : ι → ℝ) (kT : ℝ) : ℝ := -kT * Real.log (partition E kT)

omit [Fintype ι] in
theorem weight_pos (E : ι → ℝ) (kT : ℝ) (i : ι) : 0 < weight E kT i :=
  Real.exp_pos _

omit [Fintype ι] in
theorem weight_ratio {E : ι → ℝ} {kT : ℝ} (i j : ι) :
    weight E kT i / weight E kT j = Real.exp (-(E i - E j) / kT) := by
  unfold weight
  rw [← Real.exp_sub]
  congr 1
  ring

omit [Fintype ι] in
theorem weight_le_of_energy_le {E : ι → ℝ} {kT : ℝ} (hkT : 0 < kT) {i j : ι}
    (h : E i ≤ E j) : weight E kT j ≤ weight E kT i := by
  unfold weight
  refine Real.exp_le_exp.mpr ?_
  rw [div_le_div_iff_of_pos_right hkT, neg_le_neg_iff]
  exact h

omit [Fintype ι] in
theorem weight_lt_one_of_pos {E : ι → ℝ} {kT : ℝ} (hkT : 0 < kT) {i : ι} (h : 0 < E i) :
    weight E kT i < 1 := by
  unfold weight
  rw [Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (by linarith) hkT

theorem partition_antitone {E E' : ι → ℝ} {kT : ℝ} (hkT : 0 < kT) (h : ∀ i, E i ≤ E' i) :
    partition E' kT ≤ partition E kT := by
  unfold partition
  refine Finset.sum_le_sum fun i _ => ?_
  unfold weight
  exact Real.exp_le_exp.mpr (by
    rw [div_le_div_iff_of_pos_right hkT, neg_le_neg_iff]
    exact h i)

theorem partition_pos {E : ι → ℝ} {kT : ℝ} (hne : Nonempty ι) :
    0 < partition E kT := by
  unfold partition
  exact Finset.sum_pos (fun i _ => weight_pos E kT i) ⟨hne.some, Finset.mem_univ _⟩

theorem partition_ge_lowest {E : ι → ℝ} {kT : ℝ} (i₀ : ι) :
    weight E kT i₀ ≤ partition E kT := by
  unfold partition
  exact Finset.single_le_sum (f := fun i => weight E kT i)
    (fun i _ => (weight_pos E kT i).le) (Finset.mem_univ i₀)

theorem freeEnergy_le_energy {E : ι → ℝ} {kT : ℝ} (hkT : 0 < kT) (hne : Nonempty ι)
    (i₀ : ι) : freeEnergy E kT ≤ E i₀ := by
  have _hZ : 0 < partition E kT := partition_pos hne
  have hle : weight E kT i₀ ≤ partition E kT := partition_ge_lowest i₀
  have hlog : Real.log (weight E kT i₀) ≤ Real.log (partition E kT) :=
    Real.log_le_log (weight_pos E kT i₀) hle
  have hw : Real.log (weight E kT i₀) = -(E i₀) / kT := by
    unfold weight
    rw [Real.log_exp]
  unfold freeEnergy
  rw [hw] at hlog
  have : -kT * Real.log (partition E kT) ≤ -kT * (-(E i₀) / kT) :=
    mul_le_mul_of_nonpos_left hlog (by linarith)
  have heq : -kT * (-(E i₀) / kT) = E i₀ := by
    field_simp
  linarith [this, heq.le, heq.ge]

theorem partition_le_card_mul {E : ι → ℝ} {kT : ℝ} (hkT : 0 < kT)
    {i₀ : ι} (hmin : ∀ i, E i₀ ≤ E i) :
    partition E kT ≤ (Fintype.card ι : ℝ) * Real.exp (-(E i₀) / kT) := by
  unfold partition
  calc ∑ i, weight E kT i ≤ ∑ _i : ι, Real.exp (-(E i₀) / kT) := by
        refine Finset.sum_le_sum fun i _ => ?_
        unfold weight
        exact Real.exp_le_exp.mpr (by
          rw [div_le_div_iff_of_pos_right hkT, neg_le_neg_iff]
          exact hmin i)
    _ = (Fintype.card ι : ℝ) * Real.exp (-(E i₀) / kT) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Lower free-energy bound from the partition-function estimate `Z ≤ N exp(-E_min/kT)`. -/
theorem freeEnergy_ge_min {E : ι → ℝ} {kT : ℝ} (hkT : 0 < kT) (hne : Nonempty ι)
    {i₀ : ι} (hmin : ∀ i, E i₀ ≤ E i) :
    E i₀ - kT * Real.log (Fintype.card ι) ≤ freeEnergy E kT := by
  have hZ : 0 < partition E kT := partition_pos hne
  have hcard : 0 < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr hne
  have hle := partition_le_card_mul hkT hmin
  have hlog := Real.log_le_log hZ hle
  have hlogcard : Real.log ((Fintype.card ι : ℝ) * Real.exp (-(E i₀) / kT)) =
      Real.log (Fintype.card ι) + (-(E i₀) / kT) := by
    rw [Real.log_mul hcard.ne' (Real.exp_pos _).ne', Real.log_exp]
  rw [hlogcard] at hlog
  have hmul : -kT * (Real.log (Fintype.card ι) + (-(E i₀) / kT)) ≤
      -kT * Real.log (partition E kT) :=
    mul_le_mul_of_nonpos_left hlog (by linarith)
  have heq : -kT * (Real.log (Fintype.card ι) + (-(E i₀) / kT)) =
      E i₀ - kT * Real.log (Fintype.card ι) := by
    field_simp [hkT.ne']
    ring
  unfold freeEnergy
  linarith [hmul, heq]

theorem weights_sum_one {E : ι → ℝ} {kT : ℝ} (hne : Nonempty ι) :
    (∑ i, weight E kT i / partition E kT) = 1 := by
  have hZ : partition E kT ≠ 0 := (partition_pos hne).ne'
  rw [← Finset.sum_div]
  exact div_self hZ

theorem partition_shift (E : ι → ℝ) (kT c : ℝ) :
    partition (fun i => E i + c) kT = Real.exp (-c / kT) * partition E kT := by
  unfold partition weight
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem average_shift (O E : ι → ℝ) (kT c : ℝ) (hne : Nonempty ι) :
    average O (fun i => E i + c) kT = average O E kT := by
  have hZ : partition E kT ≠ 0 := (partition_pos hne).ne'
  have hnum : (∑ i, O i * weight (fun i => E i + c) kT i) =
      Real.exp (-c / kT) * ∑ i, O i * weight E kT i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hexp : Real.exp (-(E i + c) / kT) =
        Real.exp (-c / kT) * Real.exp (-E i / kT) := by
      rw [← Real.exp_add]
      congr 1
      ring
    unfold weight
    dsimp only
    rw [hexp]
    ring
  unfold average
  rw [hnum, partition_shift]
  field_simp

theorem freeEnergy_shift (E : ι → ℝ) (kT c : ℝ) (hkT : 0 < kT) (hne : Nonempty ι) :
    freeEnergy (fun i => E i + c) kT = freeEnergy E kT + c := by
  have hZ : 0 < partition E kT := partition_pos hne
  have he : 0 < Real.exp (-c / kT) := Real.exp_pos _
  unfold freeEnergy
  rw [partition_shift, Real.log_mul he.ne' hZ.ne', Real.log_exp]
  field_simp
  ring

theorem average_const (E : ι → ℝ) (kT c : ℝ) (hne : Nonempty ι) :
    average (fun _ => c) E kT = c := by
  have hZ : 0 < partition E kT := partition_pos hne
  unfold average
  rw [← Finset.mul_sum, ← partition]
  field_simp

theorem average_bounds {E O : ι → ℝ} {kT m M : ℝ} (hne : Nonempty ι)
    (hm : ∀ i, m ≤ O i) (hM : ∀ i, O i ≤ M) :
    m ≤ average O E kT ∧ average O E kT ≤ M := by
  have hZ : 0 < partition E kT := partition_pos hne
  have hw : ∀ i, 0 ≤ weight E kT i := fun i => (weight_pos E kT i).le
  have hsum : ∑ i, weight E kT i = partition E kT := rfl
  constructor
  · rw [average, le_div_iff₀ hZ]
    calc m * partition E kT = ∑ i, m * weight E kT i := by rw [← Finset.mul_sum, hsum]
      _ ≤ ∑ i, O i * weight E kT i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hm i) (hw i)
  · rw [average, div_le_iff₀ hZ]
    calc ∑ i, O i * weight E kT i ≤ ∑ i, M * weight E kT i :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hM i) (hw i)
      _ = M * partition E kT := by rw [← Finset.mul_sum, hsum]

omit [Fintype ι] in
theorem gap_decay {E : ι → ℝ} {kT : ℝ} (hkT : 0 < kT) (i₀ i : ι) (Δ : ℝ)
    (h : E i - E i₀ ≥ Δ) : weight E kT i ≤ weight E kT i₀ * Real.exp (-Δ / kT) := by
  have hpos : 0 < weight E kT i₀ := weight_pos E kT i₀
  have hratio : weight E kT i / weight E kT i₀ = Real.exp (-(E i - E i₀) / kT) :=
    weight_ratio i i₀
  have hle : Real.exp (-(E i - E i₀) / kT) ≤ Real.exp (-Δ / kT) := by
    refine Real.exp_le_exp.mpr ?_
    rw [div_le_div_iff_of_pos_right hkT, neg_le_neg_iff]
    exact h
  rw [← hratio, div_le_iff₀ hpos] at hle
  simpa [mul_comm] using hle

/-- Explicit bound on the contribution of high-energy conformers to an ensemble average:
each conformer above the gap `Δ` contributes at most `M exp(-Δ/kT)`, so a subset `S` of
`S.card` conformers contributes at most `S.card * M * exp(-Δ/kT)` after normalisation. -/
theorem average_highEnergy_contribution {E O : ι → ℝ} {kT M Δ : ℝ} (hkT : 0 < kT)
    (hne : Nonempty ι) {i₀ : ι} (hO : ∀ i, |O i| ≤ M)
    (S : Finset ι) (hS : ∀ i ∈ S, E i₀ + Δ ≤ E i) :
    |(S.sum (fun i => O i * weight E kT i)) / partition E kT| ≤
      (S.card : ℝ) * M * Real.exp (-Δ / kT) := by
  have hZ : 0 < partition E kT := partition_pos hne
  have hbound : ∀ i ∈ S, |O i * weight E kT i| ≤
      M * (partition E kT * Real.exp (-Δ / kT)) := by
    intro i hi
    have hgap : weight E kT i ≤ weight E kT i₀ * Real.exp (-Δ / kT) :=
      gap_decay hkT i₀ i Δ (by linarith [hS i hi])
    have hwi₀ : weight E kT i₀ ≤ partition E kT := partition_ge_lowest i₀
    have hexp : 0 < Real.exp (-Δ / kT) := Real.exp_pos _
    have hw : weight E kT i ≤ partition E kT * Real.exp (-Δ / kT) :=
      hgap.trans (mul_le_mul_of_nonneg_right hwi₀ hexp.le)
    rw [abs_mul, abs_of_pos (weight_pos E kT i)]
    exact mul_le_mul (hO i) hw (weight_pos E kT i).le (by
      have := le_abs_self M
      nlinarith [hO i, abs_nonneg (O i)])
  have hnum : |S.sum (fun i => O i * weight E kT i)| ≤
      (S.card : ℝ) * (M * (partition E kT * Real.exp (-Δ / kT))) := by
    calc |S.sum (fun i => O i * weight E kT i)| ≤ S.sum (fun i => |O i * weight E kT i|) :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ S.sum (fun _ => M * (partition E kT * Real.exp (-Δ / kT))) :=
          Finset.sum_le_sum hbound
      _ = (S.card : ℝ) * (M * (partition E kT * Real.exp (-Δ / kT))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  calc |S.sum (fun i => O i * weight E kT i)| ≤
        (S.card : ℝ) * (M * (partition E kT * Real.exp (-Δ / kT))) := hnum
    _ = (S.card : ℝ) * M * Real.exp (-Δ / kT) * partition E kT := by ring

theorem modelAssumptions_bridge (M : ModelAssumptions ι) :
    0 < partition M.E M.kT ∧ 0 < weight M.E M.kT M.nonempty.some ∧
      (∑ i, weight M.E M.kT i / partition M.E M.kT) = 1 ∧
      freeEnergy M.E M.kT ≤ M.E M.nonempty.some := by
  exact ⟨partition_pos M.nonempty, weight_pos M.E M.kT M.nonempty.some,
    weights_sum_one M.nonempty, freeEnergy_le_energy M.kT_pos M.nonempty _⟩

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions Unit) :=
  ⟨⟨fun _ => 0, 1, zero_lt_one, ⟨()⟩⟩⟩

end ChemPaperLib.ComputationalChemistry.ConformationalAveraging
