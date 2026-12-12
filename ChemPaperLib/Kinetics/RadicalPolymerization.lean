import ChemPaperLib.Kinetics.ArrheniusLaw

/-!
# Steady-state free-radical addition polymerization

Initiator decomposition is first order. A fraction f of the two primary
radicals per decomposition starts chains instantaneously. Propagation leaves
the number of live radicals unchanged. Each bimolecular termination event
removes two radicals, so the radical-loss coefficient is twice the event
rate constant kt. All concentrations and rate constants are held fixed over
the life of a tagged chain. Chain transfer and reverse propagation are absent.
-/

namespace ChemPaperLib.Kinetics.RadicalPolymerization

noncomputable section

/-- Flux of successfully initiated radicals per unit volume. -/
def initiationRate (f kd i : ℝ) : ℝ := 2 * f * (kd * i)

/-- Monomer addition flux from elementary propagation events. -/
def propagationRate (kp m r : ℝ) : ℝ := kp * m * r

/-- The net radical production rate vanishes. The physical branch has r >= 0. -/
def IsSteadyState (ri kt r : ℝ) : Prop := ri - 2 * (kt * r ^ 2) = 0

/-- First-event equation for the mean number n of further additions to a live
chain. The propagation hazard is kp*m and the termination hazard is 2*kt*r.
After propagation the chain has gained one unit and faces the same hazards.
Termination contributes zero further units. The equation is weighted by the
total hazard to avoid dividing by it. -/
def IsMeanChainLength (kp m kt r n : ℝ) : Prop :=
  (kp * m + 2 * kt * r) * n = kp * m * (1 + n)

/-- Positive initiation, active propagation and bimolecular termination.
Monomer concentration may vanish. -/
structure ModelAssumptions where
  f : ℝ
  kd : ℝ
  kp : ℝ
  kt : ℝ
  i : ℝ
  m : ℝ
  f_pos : 0 < f
  f_le_one : f ≤ 1
  kd_pos : 0 < kd
  kp_pos : 0 < kp
  kt_pos : 0 < kt
  i_pos : 0 < i
  m_nonneg : 0 ≤ m

private theorem model_inhabited : Nonempty ModelAssumptions :=
  ⟨⟨1, 1, 1, 1, 1, 1, by norm_num, le_rfl, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩⟩

theorem steadyState_iff_flux_balance {ri kt r : ℝ} :
    IsSteadyState ri kt r ↔ ri = (2 * kt) * r ^ 2 := by
  simp [IsSteadyState, sub_eq_zero, mul_assoc]

theorem steadyState_radical_eq_sqrt {ri kt r : ℝ} (ht : 0 < kt) (hr : 0 ≤ r)
    (hs : IsSteadyState ri kt r) : r = Real.sqrt (ri / (2 * kt)) := by
  rw [steadyState_iff_flux_balance.mp hs, mul_comm (2 * kt), mul_div_cancel_right₀ _ (by positivity),
    Real.sqrt_sq hr]

/-- With the event constant in the denominator, the proposed root already
fails at unit event constant, unit radical concentration and source two. -/
private theorem event_constant_counterexample :
    IsSteadyState 2 1 1 ∧ (1 : ℝ) ≠ Real.sqrt (2 / 1) := by
  refine ⟨by norm_num [IsSteadyState], ?_⟩
  intro h
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 1)
  rw [← h] at hs
  norm_num at hs

theorem existsUnique_steadyState {ri kt : ℝ} (hi : 0 ≤ ri) (ht : 0 < kt) :
    ∃! r, 0 ≤ r ∧ IsSteadyState ri kt r := by
  refine ⟨Real.sqrt (ri / (2 * kt)), ⟨Real.sqrt_nonneg _, ?_⟩,
    fun _ h => steadyState_radical_eq_sqrt ht h.1 h.2⟩
  rw [steadyState_iff_flux_balance, Real.sq_sqrt (by positivity)]
  field_simp

theorem steadyState_zero_iff_zero_initiation {ri kt r : ℝ} (ht : 0 < kt)
    (hs : IsSteadyState ri kt r) : r = 0 ↔ ri = 0 := by
  rw [steadyState_iff_flux_balance.mp hs]
  simp [ht.ne']

theorem zero_termination_steadyState_iff {ri r : ℝ} :
    IsSteadyState ri 0 r ↔ ri = 0 := by simp [IsSteadyState]

theorem steadyState_radical_massAction {f kd kt i r : ℝ} (hf : 0 ≤ f) (hd : 0 ≤ kd)
    (ht : 0 < kt) (hr : 0 ≤ r) (hs : IsSteadyState (initiationRate f kd i) kt r) :
    r = Real.sqrt (f * kd / kt) * Real.sqrt i := by
  rw [steadyState_radical_eq_sqrt ht hr hs, ← Real.sqrt_mul (by positivity)]
  congr 1
  unfold initiationRate
  ring

theorem propagation_rate_law {f kd kp kt i m r : ℝ} (hf : 0 ≤ f) (hd : 0 ≤ kd)
    (ht : 0 < kt) (hr : 0 ≤ r) (hs : IsSteadyState (initiationRate f kd i) kt r) :
    propagationRate kp m r = (kp * Real.sqrt (f * kd / kt)) * m * Real.sqrt i := by
  unfold propagationRate
  rw [steadyState_radical_massAction hf hd ht hr hs]
  ring

theorem propagation_scales_with_initiator {f kd kp kt i m r s a : ℝ} (hf : 0 ≤ f)
    (hd : 0 ≤ kd) (ht : 0 < kt) (ha : 0 ≤ a) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h₁ : IsSteadyState (initiationRate f kd i) kt r)
    (h₂ : IsSteadyState (initiationRate f kd (a * i)) kt s) :
    propagationRate kp m s = Real.sqrt a * propagationRate kp m r := by
  rw [propagation_rate_law hf hd ht hs h₂, propagation_rate_law hf hd ht hr h₁,
    Real.sqrt_mul ha]
  ring

theorem chainLength_iff_hazard_balance {kp m kt r n : ℝ} :
    IsMeanChainLength kp m kt r n ↔ (2 * kt * r) * n = kp * m := by
  unfold IsMeanChainLength
  constructor <;> intro h <;> linarith only [h]

theorem existsUnique_chainLength {kp m kt r : ℝ} (ht : 0 < kt) (hr : 0 < r) :
    ∃! n, IsMeanChainLength kp m kt r n := by
  have h : 2 * kt * r ≠ 0 := by positivity
  simp only [chainLength_iff_hazard_balance, mul_comm (2 * kt * r), ← eq_div_iff h]
  exact existsUnique_eq

theorem chainLength_eq_rate_ratio {ri kp m kt r n : ℝ} (hi : 0 < ri)
    (hs : IsSteadyState ri kt r) (hn : IsMeanChainLength kp m kt r n) :
    n = propagationRate kp m r / ri := by
  apply (eq_div_iff hi.ne').mpr
  rw [steadyState_iff_flux_balance.mp hs]
  calc
    n * (2 * kt * r ^ 2) = (2 * kt * r * n) * r := by ring
    _ = propagationRate kp m r := by rw [chainLength_iff_hazard_balance.mp hn, propagationRate]

private theorem radical_pos {ri kt r : ℝ} (hi : 0 < ri) (ht : 0 < kt) (hr : 0 ≤ r)
    (hs : IsSteadyState ri kt r) : 0 < r :=
  lt_of_le_of_ne hr (fun h => hi.ne' ((steadyState_zero_iff_zero_initiation ht hs).mp h.symm))

theorem chainLength_inverse_sqrt_law {f kd kp kt i m r n : ℝ} (hf : 0 < f) (hd : 0 < kd)
    (ht : 0 < kt) (hi : 0 < i) (hr : 0 ≤ r)
    (hs : IsSteadyState (initiationRate f kd i) kt r) (hn : IsMeanChainLength kp m kt r n) :
    n = (kp / (2 * Real.sqrt (f * kd * kt))) * m / Real.sqrt i := by
  have h := chainLength_iff_hazard_balance.mp hn
  rw [steadyState_radical_massAction hf.le hd.le ht hr hs,
    Real.sqrt_div (by positivity)] at h
  rw [Real.sqrt_mul (by positivity : 0 ≤ f * kd)]
  have ht' := Real.sq_sqrt ht.le
  have hroot : Real.sqrt kt ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  field_simp at h ⊢
  apply mul_left_cancel₀ hroot
  nth_rw 1 [← ht'] at h
  linear_combination h

theorem chainLength_scales_with_initiator {f kd kp kt i m r s n v a : ℝ} (hf : 0 < f)
    (hd : 0 < kd) (ht : 0 < kt) (hi : 0 < i) (ha : 0 < a) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h₁ : IsSteadyState (initiationRate f kd i) kt r)
    (h₂ : IsSteadyState (initiationRate f kd (a * i)) kt s)
    (hn : IsMeanChainLength kp m kt r n) (hv : IsMeanChainLength kp m kt s v) :
    v = n / Real.sqrt a := by
  rw [chainLength_inverse_sqrt_law hf hd ht (mul_pos ha hi) hs h₂ hv,
    chainLength_inverse_sqrt_law hf hd ht hi hr h₁ hn, Real.sqrt_mul ha.le]
  ring

theorem no_finite_chainLength_at_zero_initiation {kp m kt r : ℝ} (hp : 0 < kp * m)
    (ht : 0 < kt) (hs : IsSteadyState 0 kt r) :
    ¬ ∃ n, IsMeanChainLength kp m kt r n := by
  obtain rfl := (steadyState_zero_iff_zero_initiation ht hs).mpr rfl
  simpa [chainLength_iff_hazard_balance] using hp.ne

/-- The effective activation energy of the propagation coefficient follows
from three elementary Arrhenius laws at the same temperature. -/
theorem propagation_arrhenius_coefficient {f Ad Ap At Ed Ep Et R T : ℝ}
    (hf : 0 ≤ f) (hd : 0 ≤ Ad) (ht : 0 < At) :
    ArrheniusLaw.arrhenius Ap Ep R T *
        Real.sqrt (f * ArrheniusLaw.arrhenius Ad Ed R T / ArrheniusLaw.arrhenius At Et R T) =
      ArrheniusLaw.arrhenius (Ap * Real.sqrt (f * Ad / At)) (Ep + (Ed - Et) / 2) R T := by
  unfold ArrheniusLaw.arrhenius
  rw [show f * (Ad * Real.exp (-(Ed / (R * T)))) / (At * Real.exp (-(Et / (R * T)))) =
    (f * Ad / At) * Real.exp (-(Ed / (R * T)) - -(Et / (R * T))) by
      rw [Real.exp_sub]; ring, Real.sqrt_mul (by positivity), ← Real.exp_half]
  rw [mul_mul_mul_comm, ← Real.exp_add]
  congr 2
  ring

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    initiationRate M.f M.kd M.i ≤ 2 * (M.kd * M.i) ∧
      ∃ r n, IsSteadyState (initiationRate M.f M.kd M.i) M.kt r ∧
        IsMeanChainLength M.kp M.m M.kt r n ∧ 0 < r ∧ 0 ≤ n ∧
        propagationRate M.kp M.m r =
          (M.kp * Real.sqrt (M.f * M.kd / M.kt)) * M.m * Real.sqrt M.i ∧
        n = (M.kp / (2 * Real.sqrt (M.f * M.kd * M.kt))) * M.m / Real.sqrt M.i := by
  have hi : 0 < initiationRate M.f M.kd M.i :=
    mul_pos (mul_pos (by norm_num) M.f_pos) (mul_pos M.kd_pos M.i_pos)
  obtain ⟨r, ⟨hr, hs⟩, _⟩ := existsUnique_steadyState hi.le M.kt_pos
  have hr' := radical_pos hi M.kt_pos hr hs
  obtain ⟨n, hn, _⟩ := existsUnique_chainLength (kp := M.kp) (m := M.m) M.kt_pos hr'
  refine ⟨?_, r, n, hs, hn, hr', ?_, propagation_rate_law M.f_pos.le M.kd_pos.le M.kt_pos hr hs,
    chainLength_inverse_sqrt_law M.f_pos M.kd_pos M.kt_pos M.i_pos hr hs hn⟩
  · unfold initiationRate
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg M.kd_pos.le M.i_pos.le)
    simpa using (mul_le_mul_of_nonneg_left M.f_le_one (by norm_num : (0 : ℝ) ≤ 2))
  · rw [chainLength_eq_rate_ratio hi hs hn]
    exact div_nonneg (mul_nonneg (mul_nonneg M.kp_pos.le M.m_nonneg) hr) hi.le

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  model_inhabited

end ChemPaperLib.Kinetics.RadicalPolymerization
