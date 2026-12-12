import ChemPaperLib.Dynamics.Flow
import ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Adsorption and desorption at constant pressure

On a well-mixed surface the vacant and occupied fractions are 1 - theta and
theta. Adsorption and desorption are first order with coverage-independent
rate constants. Diffusion limitation, precursor states and coverage-dependent
sticking are outside the model. An integrating factor recovers the trajectory
from the site balance.

Reference: I. Chorkendorff and J. W. Niemantsverdriet, Concepts of Modern
Catalysis and Kinetics (2003), Wiley-VCH, Ch. 2.
-/

namespace ChemPaperLib.SurfaceAndCatalysis.AdsorptionRelaxation

open Filter Set
open scoped Topology
noncomputable section

def netFlux (ka kd p theta : ℝ) : ℝ := ka * p * (1 - theta) - kd * theta

def SolvesBalance (ka kd p : ℝ) (theta : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt theta (netFlux ka kd p (theta t)) t

def rate (ka kd p : ℝ) : ℝ := ka * p + kd

def equilibrium (ka kd p : ℝ) : ℝ := ka * p / rate ka kd p

structure ModelAssumptions where
  ka : ℝ
  kd : ℝ
  p : ℝ
  theta : ℝ → ℝ
  ka_pos : 0 < ka
  kd_pos : 0 < kd
  p_nonneg : 0 ≤ p
  balance : SolvesBalance ka kd p theta
  initial_mem : theta 0 ∈ Icc 0 1

variable {ka kd p : ℝ} {theta : ℝ → ℝ}

theorem desorption_le_rate (ha : 0 ≤ ka) (hp : 0 ≤ p) : kd ≤ rate ka kd p :=
  le_add_of_nonneg_left (mul_nonneg ha hp)

theorem rate_strictMono_pressure (ha : 0 < ka) : StrictMono (rate ka kd) :=
  fun _ _ h => add_lt_add_left (mul_lt_mul_of_pos_left h ha) kd

private theorem rate_pos (ha : 0 ≤ ka) (hd : 0 < kd) (hp : 0 ≤ p) :
    0 < rate ka kd p := hd.trans_le (desorption_le_rate ha hp)

theorem equilibrium_iff_zero_flux (hr : rate ka kd p ≠ 0) (x : ℝ) :
    netFlux ka kd p x = 0 ↔ x = equilibrium ka kd p := by
  rw [equilibrium, eq_div_iff hr]
  unfold netFlux rate
  constructor <;> intro h <;> linarith only [h]

theorem equilibrium_eq_langmuir (hr : rate ka kd p ≠ 0) (hd : kd ≠ 0) :
    equilibrium ka kd p = LangmuirIsotherm.coverage (LangmuirIsotherm.langmuirK ka kd) p := by
  have h := (equilibrium_iff_zero_flux hr _).2 rfl
  exact LangmuirIsotherm.coverage_eq_of_site_balance hd (thetaV := 1 - equilibrium ka kd p) (by ring)
    (sub_eq_zero.mp h)

theorem equilibrium_mem_unitInterval (ha : 0 ≤ ka) (hd : 0 < kd) (hp : 0 ≤ p) :
    equilibrium ka kd p ∈ Icc 0 1 := by
  have hr := rate_pos ha hd hp
  exact ⟨div_nonneg (mul_nonneg ha hp) hr.le, (div_le_one hr).2 (le_add_of_nonneg_right hd.le)⟩

theorem netFlux_eq_centered (hr : rate ka kd p ≠ 0) (x : ℝ) :
    netFlux ka kd p x = -rate ka kd p * (x - equilibrium ka kd p) := by
  have h := (equilibrium_iff_zero_flux hr _).2 rfl
  unfold netFlux at h ⊢
  unfold rate
  linarith only [h]

private theorem exp_linear_deriv (r t : ℝ) :
    HasDerivAt (fun s => Real.exp (r * s)) (Real.exp (r * t) * r) t := by
  simpa using ((hasDerivAt_id t).const_mul r).exp

/-- Multiplying the displacement by exp(rate * t) gives a constant of motion. -/
theorem solution_formula (hr : rate ka kd p ≠ 0) (h : SolvesBalance ka kd p theta) (t : ℝ) :
    theta t = equilibrium ka kd p +
      (theta 0 - equilibrium ka kd p) * Real.exp (-rate ka kd p * t) := by
  let r := rate ka kd p
  let e := equilibrium ka kd p
  let f := fun s => (theta s - e) * Real.exp (r * s)
  have hf (s : ℝ) : HasDerivAt f 0 s := by
    have d := ((h s).sub_const e).mul (exp_linear_deriv r s)
    apply d.congr_deriv
    rw [netFlux_eq_centered hr]
    change -r * (theta s - e) * Real.exp (r * s) +
      (theta s - e) * (Real.exp (r * s) * r) = 0
    ring
  have hc := is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt)
    (fun s => (hf s).deriv) t 0
  change (theta t - e) * Real.exp (r * t) = (theta 0 - e) * Real.exp (r * 0) at hc
  simp only [mul_zero, Real.exp_zero, mul_one] at hc
  change theta t = e + (theta 0 - e) * Real.exp (-r * t)
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, ← (eq_div_iff (Real.exp_pos _).ne').2 hc]
  ring

theorem existsUnique_solution (hr : rate ka kd p ≠ 0) (x : ℝ) :
    ∃! theta : ℝ → ℝ, theta 0 = x ∧ SolvesBalance ka kd p theta := by
  let r := rate ka kd p
  let e := equilibrium ka kd p
  let f := fun t => e + (x - e) * Real.exp (-r * t)
  refine ⟨f, ⟨by simp [f], ?_⟩, ?_⟩
  · intro t
    apply (((exp_linear_deriv (-r) t).const_mul (x - e)).const_add e).congr_deriv
    rw [netFlux_eq_centered hr]
    change (x - e) * (Real.exp (-r * t) * -r) = -r * (f t - e)
    dsimp [f]
    ring
  · rintro y ⟨hy, h⟩
    funext t
    simpa only [hy] using solution_formula hr h t

/-- A scalar trajectory embeds as a single site species in the forward flow API. -/
theorem solution_isGlobalForwardSolution (h : SolvesBalance ka kd p theta) :
    ChemPaperLib.Dynamics.IsGlobalForwardSolution
      (fun x (_ : Unit) => netFlux ka kd p (x ())) (fun _ => theta 0) (fun t _ => theta t) := by
  apply (ChemPaperLib.Dynamics.isGlobalForwardSolution_iff_ici _ _ _).mpr
  refine ⟨rfl, fun t _ => ?_⟩
  exact hasDerivWithinAt_pi.mpr fun _ => (h t).hasDerivWithinAt

private theorem exp_factor_antitone (hr : 0 < rate ka kd p) :
    Antitone (fun t : ℝ => Real.exp (-rate ka kd p * t)) :=
  fun _ _ h => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hr.le))

theorem solution_monotone_from_below (hr : 0 < rate ka kd p) (h : SolvesBalance ka kd p theta)
    (hx : theta 0 ≤ equilibrium ka kd p) : Monotone theta := by
  intro s t hst
  rw [solution_formula hr.ne' h s, solution_formula hr.ne' h t]
  exact add_le_add_right (mul_le_mul_of_nonpos_left (exp_factor_antitone hr hst) (sub_nonpos.mpr hx)) _

theorem solution_antitone_from_above (hr : 0 < rate ka kd p) (h : SolvesBalance ka kd p theta)
    (hx : equilibrium ka kd p ≤ theta 0) : Antitone theta := by
  intro s t hst
  rw [solution_formula hr.ne' h s, solution_formula hr.ne' h t]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (exp_factor_antitone hr hst) (sub_nonneg.mpr hx)) _

theorem solution_tendsto_equilibrium (hr : 0 < rate ka kd p) (h : SolvesBalance ka kd p theta) :
    Tendsto theta atTop (𝓝 (equilibrium ka kd p)) := by
  have he := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr))
  have hl := (he.const_mul (theta 0 - equilibrium ka kd p)).const_add (equilibrium ka kd p)
  simp only [mul_zero, add_zero] at hl
  exact hl.congr fun t => (solution_formula hr.ne' h t).symm

theorem solution_mem_unitInterval (ha : 0 ≤ ka) (hd : 0 < kd) (hp : 0 ≤ p)
    (h : SolvesBalance ka kd p theta) (hx : theta 0 ∈ Icc 0 1) {t : ℝ} (ht : 0 ≤ t) :
    theta t ∈ Icc 0 1 := by
  have hr := rate_pos ha hd hp
  have he := equilibrium_mem_unitInterval ha hd hp
  let w := Real.exp (-rate ka kd p * t)
  have hw : 0 ≤ w := (Real.exp_pos _).le
  have hw' : 0 ≤ 1 - w :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht))
  rw [solution_formula hr.ne' h t]
  change 0 ≤ equilibrium ka kd p + (theta 0 - equilibrium ka kd p) * w ∧
    equilibrium ka kd p + (theta 0 - equilibrium ka kd p) * w ≤ 1
  constructor
  · nlinarith only [mul_nonneg he.1 hw', mul_nonneg hx.1 hw]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr he.2) hw', mul_nonneg (sub_nonneg.mpr hx.2) hw]

/-- A nonzero displacement falls to exp(-1) times its initial value exactly at one time constant. -/
theorem relaxationTime_iff (hr : 0 < rate ka kd p) (h : SolvesBalance ka kd p theta)
    (hx : theta 0 ≠ equilibrium ka kd p) (t : ℝ) :
    theta t - equilibrium ka kd p = (theta 0 - equilibrium ka kd p) * Real.exp (-1) ↔
      t = 1 / rate ka kd p := by
  rw [solution_formula hr.ne' h t, add_sub_cancel_left,
    mul_right_inj' (sub_ne_zero.mpr hx), Real.exp_injective.eq_iff, eq_div_iff hr.ne']
  constructor <;> intro ht <;> linarith only [ht]

theorem relaxationTime_strictAntiOn_pressure (ha : 0 < ka) (hd : 0 < kd) :
    StrictAntiOn (fun p => 1 / rate ka kd p) (Ici 0) := by
  intro p hp q _ hpq
  exact one_div_lt_one_div_of_lt (rate_pos ha.le hd hp) (rate_strictMono_pressure ha hpq)

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    (∀ t ≥ 0, M.theta t ∈ Icc 0 1) ∧ Tendsto M.theta atTop (𝓝 (equilibrium M.ka M.kd M.p)) :=
  ⟨fun _ ht => solution_mem_unitInterval M.ka_pos.le M.kd_pos M.p_nonneg M.balance M.initial_mem ht,
   solution_tendsto_equilibrium (rate_pos M.ka_pos.le M.kd_pos M.p_nonneg) M.balance⟩

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions := by
  obtain ⟨theta, ⟨hinit, hbalance⟩, _⟩ :=
    existsUnique_solution (ka := 1) (kd := 1) (p := 1) (by norm_num [rate]) (1 / 4)
  exact ⟨⟨1, 1, 1, theta, one_pos, one_pos, zero_le_one, hbalance,
    by rw [hinit]; norm_num [Set.mem_Icc]⟩⟩

end
end ChemPaperLib.SurfaceAndCatalysis.AdsorptionRelaxation
