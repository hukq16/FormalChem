import ChemPaperLib.Electrochemistry.NernstEquation
import Mathlib.Topology.Order.IntermediateValue

/-!
# Redox indicator transition and titration end points

For Ox + n e = Red the reaction quotient is the reciprocal of the Ox/Red
activity ratio. The two colour thresholds are empirical inputs. The Nernst
equation maps the intervening ratios to potentials at fixed temperature and
medium. The steep volume segment near equivalence is supplied by the titration
model. Overlap includes contact at either colour threshold. Kinetic delay,
indicator consumption, and perceptual variation are outside this model.

Reference: Skoog, West, Holler and Crouch, Fundamentals of Analytical
Chemistry, 9th ed. (2014), Ch. 20.
-/

namespace ChemPaperLib.AnalyticalChemistry.RedoxIndicatorTransition

open Set ChemPaperLib.Electrochemistry.NernstEquation

noncomputable section

/-- Formal reduction potential and positive thermodynamic parameters. -/
structure ModelAssumptions where
  formalPotential : ℝ
  R : ℝ
  T : ℝ
  F : ℝ
  R_pos : 0 < R
  T_pos : 0 < T
  F_pos : 0 < F

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨1, 1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one⟩⟩

variable (M : ModelAssumptions) (n : ℕ+)

/-- Reversible half-cell potential, with the ratio measured as Ox over Red. -/
def potential (ratio : ℝ) : ℝ :=
  nernst M.formalPotential M.R M.T (n : ℕ) M.F ratio⁻¹

/-- Potential separation of one tenfold step in the activity ratio. -/
def decadeShift : ℝ := M.R * M.T * Real.log 10 / ((n : ℕ) * M.F)

/-- Potential values attained between the two ideal colour thresholds. -/
def transitionRange : Set ℝ := potential M n '' Icc (1 / 10) 10

/-- Potential difference measured between the two colour thresholds. -/
def transitionWidth : ℝ := potential M n 10 - potential M n (1 / 10)

private theorem electron_pos : 0 < ((n : ℕ) : ℝ) := by exact_mod_cast n.property

/-- The reduction quotient gives a positive logarithmic correction in Ox/Red. -/
theorem potential_eq_log_ratio {r : ℝ} (hr : 0 < r) :
    potential M n r = M.formalPotential + (M.R * M.T / ((n : ℕ) * M.F)) * Real.log r := by
  simpa [potential, one_div] using
    (nernst_eq_standard_add_log_inv (E0 := M.formalPotential) (R := M.R) (T := M.T)
      (n := ((n : ℕ) : ℝ)) (F := M.F) (inv_pos.mpr hr))

/-- Higher oxidised-to-reduced ratios give strictly higher potentials. -/
theorem potential_strictMonoOn : StrictMonoOn (potential M n) (Ioi 0) := by
  intro x hx y hy hxy
  rw [potential_eq_log_ratio M n hx, potential_eq_log_ratio M n hy]
  exact add_lt_add_right (mul_lt_mul_of_pos_left (Real.log_lt_log hx hxy)
    (nernst_slope_pos M.R_pos M.T_pos (electron_pos n) M.F_pos)) _

theorem potential_at_equal_activities : potential M n 1 = M.formalPotential := by
  simp [potential, nernst_at_unit_quotient]

theorem lower_threshold_potential :
    potential M n (1 / 10) = M.formalPotential - decadeShift M n := by
  rw [potential_eq_log_ratio M n (by norm_num), one_div, Real.log_inv]
  unfold decadeShift
  ring

theorem upper_threshold_potential :
    potential M n 10 = M.formalPotential + decadeShift M n := by
  rw [potential_eq_log_ratio M n (by norm_num)]
  unfold decadeShift
  ring

/-- A positive ratio is visible in transition exactly between the limiting potentials. -/
theorem potential_in_band_iff {r : ℝ} (hr : 0 < r) :
    potential M n r ∈ Icc (M.formalPotential - decadeShift M n)
      (M.formalPotential + decadeShift M n) ↔ r ∈ Icc (1 / 10) 10 := by
  rw [← lower_threshold_potential, ← upper_threshold_potential]
  exact and_congr ((potential_strictMonoOn M n).le_iff_le (by norm_num : (1 / 10 : ℝ) ∈ Ioi 0) hr)
    ((potential_strictMonoOn M n).le_iff_le hr (by norm_num : (10 : ℝ) ∈ Ioi 0))

/-- Every potential between the limiting values is realised by a visible ratio. -/
theorem transitionRange_eq_interval :
    transitionRange M n = Icc (M.formalPotential - decadeShift M n)
      (M.formalPotential + decadeShift M n) := by
  have hpos : Icc (1 / 10 : ℝ) 10 ⊆ Ioi 0 :=
    fun _ hr => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 10) hr.1
  have hc : ContinuousOn (potential M n) (Icc (1 / 10) 10) := by
    apply (continuousOn_const.add (continuousOn_const.mul
      (Real.continuousOn_log.mono (fun r hr => (hpos hr).ne')))).congr
    exact fun r hr => potential_eq_log_ratio M n (hpos hr)
  rw [← lower_threshold_potential, ← upper_threshold_potential]
  exact hc.image_Icc_of_monotoneOn (by norm_num) ((potential_strictMonoOn M n).monotoneOn.mono hpos)

theorem one_electron_transitionRange :
    transitionRange M 1 = Icc (M.formalPotential - M.R * M.T * Real.log 10 / M.F)
      (M.formalPotential + M.R * M.T * Real.log 10 / M.F) := by
  simpa [decadeShift] using transitionRange_eq_interval M 1

theorem threshold_midpoint :
    (potential M n (1 / 10) + potential M n 10) / 2 = M.formalPotential := by
  rw [lower_threshold_potential, upper_threshold_potential]
  ring

theorem transitionWidth_eq :
    transitionWidth M n = 2 * M.R * M.T * Real.log 10 / ((n : ℕ) * M.F) := by
  rw [transitionWidth, upper_threshold_potential, lower_threshold_potential]
  unfold decadeShift
  ring

theorem transitionWidth_pos : 0 < transitionWidth M n := by
  exact sub_pos.mpr (potential_strictMonoOn M n
    (by norm_num : (1 / 10 : ℝ) ∈ Ioi 0) (by norm_num : (10 : ℝ) ∈ Ioi 0) (by norm_num))

theorem transitionWidth_inverse_electron_count :
    transitionWidth M n = transitionWidth M 1 / (n : ℕ) := by
  simp [transitionWidth_eq, div_eq_mul_inv]
  ring

theorem two_electron_half_width : transitionWidth M 2 = transitionWidth M 1 / 2 := by
  simpa using transitionWidth_inverse_electron_count M 2

/-- The potential interval supplied for the steep segment admits a visible end point
exactly when its upper and lower bounds reach the indicator band. -/
theorem endpoint_overlap_iff {lo hi : ℝ} (hseg : lo ≤ hi) :
    (transitionRange M n ∩ Icc lo hi).Nonempty ↔
      M.formalPotential - decadeShift M n ≤ hi ∧ lo ≤ M.formalPotential + decadeShift M n := by
  have hband : M.formalPotential - decadeShift M n ≤ M.formalPotential + decadeShift M n := by
    rw [← lower_threshold_potential, ← upper_threshold_potential]
    exact (sub_pos.mp (transitionWidth_pos M n)).le
  rw [transitionRange_eq_interval, Icc_inter_Icc, nonempty_Icc, sup_le_iff, le_inf_iff, le_inf_iff]
  simp [hband, hseg]

/-- On a continuous increasing titration segment near equivalence, the overlap
criterion is equivalent to the existence of an actual volume exhibiting transition. -/
theorem endpoint_on_monotone_segment_iff {curve : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn curve (Icc a b)) (hm : MonotoneOn curve (Icc a b)) :
    (∃ v ∈ Icc a b, curve v ∈ transitionRange M n) ↔
      M.formalPotential - decadeShift M n ≤ curve b ∧
        curve a ≤ M.formalPotential + decadeShift M n := by
  rw [← endpoint_overlap_iff M n (hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab),
    ← hc.image_Icc_of_monotoneOn hab hm]
  constructor
  · rintro ⟨v, hv, hE⟩
    exact ⟨curve v, hE, v, hv, rfl⟩
  · rintro ⟨_, hE, v, hv, rfl⟩
    exact ⟨v, hv, hE⟩

theorem modelAssumptions_bridge :
    StrictMonoOn (potential M n) (Ioi 0) ∧ potential M n 1 = M.formalPotential ∧
      transitionRange M n = Icc (M.formalPotential - decadeShift M n)
        (M.formalPotential + decadeShift M n) :=
  ⟨potential_strictMonoOn M n, potential_at_equal_activities M n, transitionRange_eq_interval M n⟩

end
end ChemPaperLib.AnalyticalChemistry.RedoxIndicatorTransition
