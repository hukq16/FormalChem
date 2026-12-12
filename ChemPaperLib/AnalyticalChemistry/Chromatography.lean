import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Plate height and resolution in chromatography

The van Deemter equation gives the plate height at a positive mobile-phase velocity.
The Purnell equation uses the resulting plate number, selectivity and retention factor.
-/

namespace ChemPaperLib.AnalyticalChemistry.Chromatography

noncomputable section

open Set

def vanDeemter (A B C u : ℝ) : ℝ := A + B / u + C * u

def uOpt (B C : ℝ) : ℝ := Real.sqrt (B / C)

def hMin (A B C : ℝ) : ℝ := A + 2 * Real.sqrt (B * C)

def plateNumber (L H : ℝ) : ℝ := L / H

def purnellResolution (N α k : ℝ) : ℝ :=
  (Real.sqrt N / 4) * ((α - 1) / α) * (k / (1 + k))

def resolutionOfVelocity (L A B C α k u : ℝ) : ℝ :=
  purnellResolution (plateNumber L (vanDeemter A B C u)) α k

/-- Fixed column and solute parameters. The velocity varies over the positive reals. -/
structure ModelAssumptions (L A B C α k : ℝ) : Prop where
  length_pos : 0 < L
  eddy_nonneg : 0 ≤ A
  diffusion_pos : 0 < B
  massTransfer_pos : 0 < C
  selectivity_gt_one : 1 < α
  retention_pos : 0 < k

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions 1 1 1 1 2 1) := by
  exact ⟨by constructor <;> norm_num⟩

variable {L A B C α k u : ℝ}

private theorem uOpt_pos (hB : 0 < B) (hC : 0 < C) : 0 < uOpt B C :=
  Real.sqrt_pos.2 (div_pos hB hC)

private theorem uOpt_sq_mul (hB : 0 < B) (hC : 0 < C) : (uOpt B C) ^ 2 * C = B := by
  rw [uOpt, Real.sq_sqrt (div_pos hB hC).le, div_mul_cancel₀ _ hC.ne']

theorem vanDeemter_sub_hMin (hB : 0 < B) (hC : 0 < C) (hu : 0 < u) :
    vanDeemter A B C u - hMin A B C =
      (Real.sqrt (B / u) - Real.sqrt (C * u)) ^ 2 := by
  have hcross : Real.sqrt (B / u) * Real.sqrt (C * u) = Real.sqrt (B * C) := by
    rw [← Real.sqrt_mul (div_pos hB hu).le]
    congr 1
    field_simp
  unfold vanDeemter hMin
  nlinarith only [Real.sq_sqrt (div_pos hB hu).le, Real.sq_sqrt (mul_pos hC hu).le, hcross]

theorem hMin_le_vanDeemter (hB : 0 < B) (hC : 0 < C) (hu : 0 < u) :
    hMin A B C ≤ vanDeemter A B C u := by
  apply sub_nonneg.mp
  rw [vanDeemter_sub_hMin hB hC hu]
  exact sq_nonneg _

alias vanDeemter_ge_hMin := hMin_le_vanDeemter

theorem vanDeemter_eq_hMin_iff (hB : 0 < B) (hC : 0 < C) (hu : 0 < u) :
    vanDeemter A B C u = hMin A B C ↔ u = uOpt B C := by
  rw [← sub_eq_zero, vanDeemter_sub_hMin hB hC hu, sq_eq_zero_iff, sub_eq_zero,
    Real.sqrt_inj (div_pos hB hu).le (mul_pos hC hu).le, div_eq_iff hu.ne']
  unfold uOpt
  rw [eq_comm (b := Real.sqrt _), Real.sqrt_eq_iff_eq_sq (div_pos hB hC).le hu.le,
    div_eq_iff hC.ne']
  ring_nf

theorem hMin_pos (hA : 0 ≤ A) (hB : 0 < B) (hC : 0 < C) : 0 < hMin A B C :=
  add_pos_of_nonneg_of_pos hA (mul_pos (by norm_num) (Real.sqrt_pos.2 (mul_pos hB hC)))

theorem vanDeemter_pos (hA : 0 ≤ A) (hB : 0 < B) (hC : 0 < C) (hu : 0 < u) :
    0 < vanDeemter A B C u :=
  (hMin_pos hA hB hC).trans_le (hMin_le_vanDeemter hB hC hu)

theorem hasDerivAt_vanDeemter (A B C : ℝ) (hu : 0 < u) :
    HasDerivAt (vanDeemter A B C) (-B / u ^ 2 + C) u := by
  have hquot := (hasDerivAt_const u B).div (hasDerivAt_id u) hu.ne'
  change HasDerivAt (fun x => A + B / x + C * x) _ u
  simpa [Pi.add_def, id] using (hquot.const_add A).add ((hasDerivAt_id u).const_mul C)

theorem deriv_vanDeemter_uOpt (A : ℝ) (hB : 0 < B) (hC : 0 < C) :
    deriv (vanDeemter A B C) (uOpt B C) = 0 := by
  rw [(hasDerivAt_vanDeemter A B C (uOpt_pos hB hC)).deriv, neg_div, add_comm, ← sub_eq_add_neg,
    sub_eq_zero, eq_comm (a := C), div_eq_iff (pow_ne_zero 2 (uOpt_pos hB hC).ne')]
  simpa [mul_comm] using (uOpt_sq_mul hB hC).symm

theorem hasDerivAt_vanDeemter_deriv (A B C : ℝ) (hu : 0 < u) :
    HasDerivAt (deriv (vanDeemter A B C)) (2 * B / u ^ 3) u := by
  have hpow := (hasDerivAt_id u).pow 2
  have hquot := ((hasDerivAt_const u (-B)).div hpow (pow_ne_zero 2 hu.ne')).add_const C
  have h : HasDerivAt (fun x : ℝ => -B / x ^ 2 + C) (2 * B / u ^ 3) u := by
    convert hquot using 1 <;> simp [id]
    field_simp
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hu] with x hx
  exact (hasDerivAt_vanDeemter A B C hx).deriv

theorem deriv2_vanDeemter_pos (A C : ℝ) (hB : 0 < B) (hu : 0 < u) :
    0 < deriv (deriv (vanDeemter A B C)) u := by
  rw [(hasDerivAt_vanDeemter_deriv A B C hu).deriv]
  positivity

theorem strictConvexOn_vanDeemter (A C : ℝ) (hB : 0 < B) :
    StrictConvexOn ℝ (Ioi 0) (vanDeemter A B C) := by
  apply strictConvexOn_of_deriv2_pos (convex_Ioi _)
  · exact fun x hx => (hasDerivAt_vanDeemter A B C hx).continuousAt.continuousWithinAt
  · exact fun x hx => deriv2_vanDeemter_pos A C hB (interior_subset hx)

theorem strictAntiOn_vanDeemter_left (A : ℝ) (hB : 0 < B) (hC : 0 < C) :
    StrictAntiOn (vanDeemter A B C) (Ioc 0 (uOpt B C)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
  · exact fun x hx => (hasDerivAt_vanDeemter A B C hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(hasDerivAt_vanDeemter A B C hx.1).deriv, neg_div, add_comm, ← sub_eq_add_neg, sub_neg,
      lt_div_iff₀ (sq_pos_of_pos hx.1), ← uOpt_sq_mul hB hC, mul_comm C]
    exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hx.2 hx.1.le (by decide)) hC

theorem strictMonoOn_vanDeemter_right (A : ℝ) (hB : 0 < B) (hC : 0 < C) :
    StrictMonoOn (vanDeemter A B C) (Ici (uOpt B C)) := by
  have hopt := uOpt_pos hB hC
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun x hx => (hasDerivAt_vanDeemter A B C (hopt.trans_le hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(hasDerivAt_vanDeemter A B C (hopt.trans hx)).deriv, neg_div, add_comm, ← sub_eq_add_neg, sub_pos,
      div_lt_iff₀ (sq_pos_of_pos (hopt.trans hx)), ← uOpt_sq_mul hB hC, mul_comm C]
    exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hx hopt.le (by decide)) hC

theorem purnellResolution_strictMono_N (hα : 1 < α) (hk : 0 < k) :
    StrictMonoOn (fun N => purnellResolution N α k) (Ici 0) := by
  intro x hx y _ hxy
  have ha := div_pos (sub_pos.mpr hα) (zero_lt_one.trans hα)
  have hr := div_pos hk (by linarith : 0 < 1 + k)
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
    (div_lt_div_of_pos_right (Real.sqrt_lt_sqrt hx hxy) (by norm_num)) ha) hr

theorem purnellResolution_strictMono_alpha {N : ℝ} (hN : 0 < N) (hk : 0 < k) :
    StrictMonoOn (fun α => purnellResolution N α k) (Ioi 1) := by
  intro x hx y hy hxy
  apply mul_lt_mul_of_pos_right _ (div_pos hk (by linarith : 0 < 1 + k))
  apply mul_lt_mul_of_pos_left _ (div_pos (Real.sqrt_pos.2 hN) (by norm_num))
  apply (div_lt_div_iff₀ (zero_lt_one.trans hx) (zero_lt_one.trans hy)).2
  linarith

theorem purnellResolution_strictMono_k {N : ℝ} (hN : 0 < N) (hα : 1 < α) :
    StrictMonoOn (fun k => purnellResolution N α k) (Ioi 0) := by
  intro x hx y hy hxy
  apply mul_lt_mul_of_pos_left _ (mul_pos (div_pos (Real.sqrt_pos.2 hN) (by norm_num))
    (div_pos (sub_pos.mpr hα) (zero_lt_one.trans hα)))
  apply (div_lt_div_iff₀ (add_pos zero_lt_one hx) (add_pos zero_lt_one hy)).2
  linarith

private theorem resolutionOfVelocity_strict_of_ne (h : ModelAssumptions L A B C α k)
    (hu : 0 < u) (hne : u ≠ uOpt B C) :
    resolutionOfVelocity L A B C α k u < resolutionOfVelocity L A B C α k (uOpt B C) := by
  have hopt := uOpt_pos h.diffusion_pos h.massTransfer_pos
  have hheight {v : ℝ} (hv : 0 < v) := vanDeemter_pos h.eddy_nonneg h.diffusion_pos h.massTransfer_pos hv
  have heq {v : ℝ} (hv : 0 < v) := vanDeemter_eq_hMin_iff (A := A) h.diffusion_pos h.massTransfer_pos hv
  have hlt : vanDeemter A B C (uOpt B C) < vanDeemter A B C u := by
    rw [(heq hopt).2 rfl]
    exact lt_of_le_of_ne (hMin_le_vanDeemter h.diffusion_pos h.massTransfer_pos hu)
      (fun e => hne ((heq hu).1 e.symm))
  apply purnellResolution_strictMono_N h.selectivity_gt_one h.retention_pos
    (div_pos h.length_pos (hheight hu)).le (div_pos h.length_pos (hheight hopt)).le
  exact (div_lt_div_iff_of_pos_left h.length_pos (hheight hu) (hheight hopt)).2 hlt

theorem resolutionOfVelocity_le_opt (h : ModelAssumptions L A B C α k) (hu : 0 < u) :
    resolutionOfVelocity L A B C α k u ≤ resolutionOfVelocity L A B C α k (uOpt B C) := by
  rcases eq_or_ne u (uOpt B C) with rfl | hne
  · exact le_rfl
  · exact (resolutionOfVelocity_strict_of_ne h hu hne).le

theorem resolutionOfVelocity_eq_opt_iff (h : ModelAssumptions L A B C α k) (hu : 0 < u) :
    resolutionOfVelocity L A B C α k u = resolutionOfVelocity L A B C α k (uOpt B C) ↔
      u = uOpt B C := by
  constructor
  · intro heq
    by_contra hne
    exact (resolutionOfVelocity_strict_of_ne h hu hne).ne heq
  · rintro rfl
    rfl

end
end ChemPaperLib.AnalyticalChemistry.Chromatography
