import Mathlib.Tactic

/-!
# Reaction Q values, thresholds and centre-of-mass energy

Rest energy is mass times the square of the speed of light, and a non-relativistic projectile carries
kinetic energy one half its mass times the square of its speed. Energy conservation across the two
channels defines the released energy of a reaction as the initial rest energy less the final rest
energy, and the textbook mass-difference form then follows as a theorem. For a projectile striking a
stationary target the total momentum fixes the kinetic energy locked in the motion of the centre of
mass, and the kinetic energy available for the reaction is the laboratory kinetic energy less that
translation energy; carrying out the Galilean decomposition shows the available energy equals the
laboratory kinetic energy times the target-to-total mass ratio. A reaction can proceed exactly when
the available centre-of-mass energy plus the released energy is nonnegative, which is a genuine
inequality on the laboratory kinetic energy only once combined with the physical requirement of a
nonnegative laboratory kinetic energy: the physical threshold is the larger of zero and the
algebraic root of the centre-of-mass condition. For an endothermic reaction the root is positive and
the physical threshold equals it, exceeding minus the released energy by the projectile-to-target
mass ratio, while for an exothermic reaction the root is negative and the physical threshold is
zero. Ground-state masses and a stationary target are assumed; excitation of the residual nucleus,
relativistic corrections and momentum carried by emitted photons are not modelled.
-/

namespace ChemPaperLib.NuclearAndRadiochemistry.ReactionQValueThreshold

noncomputable section

open Set

/-- Relativistic rest energy of a mass `m`. -/
def restEnergy (m c : ℝ) : ℝ := m * c ^ 2

/-- Non-relativistic kinetic energy of a mass `m` moving at speed `v`. -/
def kineticEnergy (m v : ℝ) : ℝ := m * v ^ 2 / 2

/-- Total momentum of a projectile of mass `ma` moving at speed `v`. -/
def totalMomentum (ma v : ℝ) : ℝ := ma * v

/-- Kinetic energy of the centre-of-mass motion of a projectile of mass `ma` moving at speed `v`
and a stationary target of mass `mA`. -/
def translationEnergy (ma mA v : ℝ) : ℝ := totalMomentum ma v ^ 2 / (2 * (ma + mA))

/-- Kinetic energy available for the reaction in the centre-of-mass frame: the laboratory kinetic
energy less the kinetic energy locked in the motion of the centre of mass. -/
def availableEnergy (ma mA v : ℝ) : ℝ := kineticEnergy ma v - translationEnergy ma mA v

/-- Kinetic energy available in the centre-of-mass frame expressed through the laboratory kinetic
energy and the mass ratio. -/
def comKineticEnergy (Tlab ma mA : ℝ) : ℝ := Tlab * mA / (ma + mA)

/-- Energy released by a reaction: the initial rest energy less the final rest energy, fixed by
conservation of the total rest plus kinetic energy across the two channels. -/
def releasedEnergy (mInit mFinal c : ℝ) : ℝ := restEnergy mInit c - restEnergy mFinal c

/-- Algebraic root of the centre-of-mass condition: the laboratory kinetic energy at which the
available centre-of-mass energy equals minus the released energy. The root is negative for an
exothermic reaction and carries no physical meaning there. -/
def centreOfMassRoot (Q ma mA : ℝ) : ℝ := -Q * (ma + mA) / mA

/-- Physical laboratory threshold: the smallest nonnegative laboratory kinetic energy at which a
reaction of released energy `Q` on a projectile-target pair can proceed. -/
def physicalThreshold (Q ma mA : ℝ) : ℝ := max 0 (-Q * (1 + ma / mA))

/-- Data for a non-relativistic two-body reaction on a stationary target. -/
structure ModelAssumptions where
  mInit : ℝ
  mFinal : ℝ
  c : ℝ
  c_pos : 0 < c
  ma : ℝ
  ma_pos : 0 < ma
  mA : ℝ
  mA_pos : 0 < mA
  v : ℝ
  v_pos : 0 < v

/-- The released energy in mass-difference form, obtained from the rest energies of the two
channels. -/
theorem releasedEnergy_eq_massDifference (mInit mFinal c : ℝ) :
    releasedEnergy mInit mFinal c = (mInit - mFinal) * c ^ 2 := by
  unfold releasedEnergy restEnergy
  ring

theorem releasedEnergy_pos_iff_exothermic {mInit mFinal c : ℝ} (hc : c ≠ 0) :
    0 < releasedEnergy mInit mFinal c ↔ mFinal < mInit := by
  rw [releasedEnergy_eq_massDifference, mul_pos_iff_of_pos_right (sq_pos_of_ne_zero hc), sub_pos]

theorem releasedEnergy_neg_iff_endothermic {mInit mFinal c : ℝ} (hc : c ≠ 0) :
    releasedEnergy mInit mFinal c < 0 ↔ mInit < mFinal := by
  rw [releasedEnergy_eq_massDifference]
  simpa only [zero_mul, sub_neg] using
    (mul_lt_mul_iff_left₀ (a := c ^ 2) (b := mInit - mFinal) (c := 0) (sq_pos_of_ne_zero hc))

theorem releasedEnergy_strictAnti_finalMass {mInit c : ℝ} (hc : c ≠ 0) :
    StrictAnti (fun mFinal => releasedEnergy mInit mFinal c) := by
  intro a b hab
  change releasedEnergy mInit b c < releasedEnergy mInit a c
  rw [releasedEnergy_eq_massDifference, releasedEnergy_eq_massDifference]
  exact mul_lt_mul_of_pos_right (sub_lt_sub_left hab mInit) (sq_pos_of_ne_zero hc)

/-- Galilean decomposition: the kinetic energy available in the centre-of-mass frame equals the
laboratory kinetic energy times the target-to-total mass ratio. -/
theorem availableEnergy_eq_comKineticEnergy {ma mA v : ℝ} (hma : 0 < ma) (hmA : 0 < mA) :
    availableEnergy ma mA v = comKineticEnergy (kineticEnergy ma v) ma mA := by
  unfold availableEnergy comKineticEnergy kineticEnergy translationEnergy totalMomentum
  field_simp [ne_of_gt (add_pos hma hmA)]
  ring

private theorem thresholdTerm_eq_root {Q ma mA : ℝ} (hmA : 0 < mA) :
    -Q * (1 + ma / mA) = centreOfMassRoot Q ma mA := by
  unfold centreOfMassRoot
  field_simp [hmA.ne']
  ring

/-- Feasibility: a reaction proceeds exactly when the available centre-of-mass energy plus the
released energy is nonnegative, that is, exactly when the laboratory kinetic energy reaches the
physical threshold. The negative algebraic root of the centre-of-mass condition plays no role. -/
theorem feasible_iff_physicalThreshold_le {Q Tlab ma mA : ℝ} (hma : 0 < ma) (hmA : 0 < mA)
    (hT : 0 ≤ Tlab) :
    (0 ≤ comKineticEnergy Tlab ma mA + Q) ↔ physicalThreshold Q ma mA ≤ Tlab := by
  rw [physicalThreshold, thresholdTerm_eq_root hmA, max_le_iff, and_iff_right hT]
  unfold centreOfMassRoot comKineticEnergy
  rw [div_le_iff₀ hmA, ← le_div_iff₀ (add_pos hma hmA)]
  exact neg_le_iff_add_nonneg.symm

/-- For an endothermic reaction the physical threshold is the positive algebraic root, exceeding
minus the released energy by the projectile-to-target mass ratio. -/
theorem physicalThreshold_eq_of_endothermic {Q ma mA : ℝ} (hQ : Q < 0) (hma : 0 < ma) (hmA : 0 < mA) :
    physicalThreshold Q ma mA = -Q * (1 + ma / mA) := by
  apply max_eq_right
  exact mul_nonneg (neg_nonneg.mpr hQ.le) (by positivity)

/-- For an exothermic reaction the physical threshold is zero: no laboratory kinetic energy is
required, and the negative algebraic root is not a physical threshold. -/
theorem physicalThreshold_eq_zero_of_exothermic {Q ma mA : ℝ} (hQ : 0 ≤ Q) (hma : 0 < ma) (hmA : 0 < mA) :
    physicalThreshold Q ma mA = 0 := by
  apply max_eq_left
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hQ) (by positivity)

/-- The physical threshold is the larger of zero and the algebraic root of the centre-of-mass
condition. -/
theorem physicalThreshold_eq_max {Q ma mA : ℝ} (hma : 0 < ma) (hmA : 0 < mA) :
    physicalThreshold Q ma mA = max 0 (centreOfMassRoot Q ma mA) := by
  rcases le_or_gt 0 Q with hQ | hQ
  · rw [physicalThreshold_eq_zero_of_exothermic hQ hma hmA, max_eq_left]
    unfold centreOfMassRoot
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hQ) (add_pos hma hmA).le) hmA.le
  · rw [physicalThreshold_eq_of_endothermic hQ hma hmA, thresholdTerm_eq_root hmA, max_eq_right]
    unfold centreOfMassRoot
    exact (div_pos (mul_pos (neg_pos.mpr hQ) (add_pos hma hmA)) hmA).le

theorem physicalThreshold_nonneg (Q ma mA : ℝ) : 0 ≤ physicalThreshold Q ma mA := by
  exact le_max_left _ _

/-- At the physical threshold the reaction is feasible: the available centre-of-mass energy plus the
released energy is nonnegative. -/
theorem comKineticEnergy_at_physicalThreshold {Q ma mA : ℝ} (hma : 0 < ma) (hmA : 0 < mA) :
    0 ≤ comKineticEnergy (physicalThreshold Q ma mA) ma mA + Q := by
  exact (feasible_iff_physicalThreshold_le hma hmA (physicalThreshold_nonneg Q ma mA)).2 le_rfl

theorem comKineticEnergy_le_lab {Tlab ma mA : ℝ} (hTlab : 0 ≤ Tlab) (hma : 0 ≤ ma) (hmA : 0 < mA) :
    comKineticEnergy Tlab ma mA ≤ Tlab := by
  unfold comKineticEnergy
  rw [div_le_iff₀ (add_pos_of_nonneg_of_pos hma hmA)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hma) hTlab

theorem comKineticEnergy_ratio {Tlab ma mA : ℝ} (hTlab : Tlab ≠ 0) (hma : 0 < ma) (hmA : 0 < mA) :
    comKineticEnergy Tlab ma mA / Tlab = mA / (ma + mA) := by
  unfold comKineticEnergy
  field_simp [hTlab, ne_of_gt (add_pos hma hmA)]

theorem comKineticEnergy_strictMono_lab {ma mA : ℝ} (hma : 0 < ma) (hmA : 0 < mA) :
    StrictMono (fun Tlab => comKineticEnergy Tlab ma mA) := by
  intro a b hab
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hab hmA) (add_pos hma hmA)

theorem comKineticEnergy_pos {Tlab ma mA : ℝ} (hTlab : 0 < Tlab) (hma : 0 < ma) (hmA : 0 < mA) :
    0 < comKineticEnergy Tlab ma mA := by
  exact div_pos (mul_pos hTlab hmA) (add_pos hma hmA)

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    0 < comKineticEnergy (kineticEnergy M.ma M.v) M.ma M.mA ∧
      comKineticEnergy (kineticEnergy M.ma M.v) M.ma M.mA ≤ kineticEnergy M.ma M.v ∧
      (0 < releasedEnergy M.mInit M.mFinal M.c ↔ M.mFinal < M.mInit) ∧
      releasedEnergy M.mInit M.mFinal M.c = (M.mInit - M.mFinal) * M.c ^ 2 := by
  have hT : 0 < kineticEnergy M.ma M.v :=
    div_pos (mul_pos M.ma_pos (pow_pos M.v_pos 2)) (by norm_num)
  exact ⟨comKineticEnergy_pos hT M.ma_pos M.mA_pos,
    comKineticEnergy_le_lab hT.le M.ma_pos.le M.mA_pos,
    releasedEnergy_pos_iff_exothermic M.c_pos.ne', releasedEnergy_eq_massDifference ..⟩

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨{
    mInit := 1
    mFinal := 1
    c := 1
    c_pos := zero_lt_one
    ma := 1
    ma_pos := zero_lt_one
    mA := 1
    mA_pos := zero_lt_one
    v := 1
    v_pos := zero_lt_one }⟩

end ChemPaperLib.NuclearAndRadiochemistry.ReactionQValueThreshold
