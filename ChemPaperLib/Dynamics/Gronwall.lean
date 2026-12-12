import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# Gronwall and Bihari comparison bounds for chemical rate equations

A nonnegative continuous concentration bounded by an affine functional of its own accumulated
change is bounded above by the Gronwall exponential, so a chemical trajectory whose rate is
controlled by a linear functional of its concentration cannot grow faster than exponentially, and
two trajectories of the same Lipschitz rate field separate at most exponentially, which forces
uniqueness of the initial value problem. The comparison solution itself is the unique trajectory of
the affine first-order rate law with a given initial concentration, and a continuous concentration
whose rate is a time-dependent coefficient times itself equals the initial concentration times the
exponential of the integrated coefficient. A strictly damped affine rate law pulls every trajectory
onto its steady state at an exponential rate, and a perturbed initial concentration together with a
perturbed source term produces a trajectory error bounded by the affine Gronwall expression, so two
trajectories with the same initial concentration and different nonnegative coefficients are ordered
by the pointwise order of their coefficients. The
integral form of the inequality applies to continuous functions that are not required to be
differentiable: a continuous concentration bounded by a constant plus the integral of a nonnegative
multiple of itself obeys the same exponential bound, and with a constant source term the bound
carries the source offset. For a superlinear quadratic rate law the Bihari comparison solution gives
an explicit upper bound valid up to a finite blow-up time, both for the differential inequality and
for its integrated form. A strict subsolution of a one-sided Lipschitz rate field, whose own
derivative merely stays below the rate field evaluated along it, stays below the maximal comparison
solution. Everything is stated for continuous real-valued or Banach-valued trajectories on a compact
time interval and builds directly on the Mathlib Gronwall development; discrete stochastic analogues
and blow-up classification beyond the stated comparison bound are not treated.
-/

namespace ChemPaperLib.Dynamics.Gronwall

noncomputable section

open Set MeasureTheory

open scoped Interval

/-- Bihari comparison solution for the superlinear quadratic rate law, valid below the blow-up
time. -/
def biharyQuadratic (c0 Cq t : ℝ) : ℝ := c0 / (1 - Cq * c0 * t)

/-- Finite-time singularity of the quadratic comparison solution. -/
def blowUpTime (c0 Cq : ℝ) : ℝ := 1 / (Cq * c0)

/-- Data for Gronwall and Bihari comparison bounds on chemical rate equations. -/
structure ModelAssumptions where
  δ : ℝ
  δ_nonneg : 0 ≤ δ
  K : ℝ
  K_nonneg : 0 ≤ K
  ε : ℝ
  ε_nonneg : 0 ≤ ε
  c0 : ℝ
  c0_pos : 0 < c0
  Cq : ℝ
  Cq_pos : 0 < Cq

private theorem primitive_on_interval {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) :
    ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, f s) (Icc 0 T) ∧
    ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun x => ∫ s in (0 : ℝ)..x, f s) (f t) (Ici t) t := by
  have hint {t : ℝ} (ht : t ∈ Icc 0 T) : IntervalIntegrable f volume 0 t :=
    (hf.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  constructor
  · simpa [uIcc_of_le hT] using
      intervalIntegral.continuousOn_primitive_interval' (hint (right_mem_Icc.mpr hT)) left_mem_uIcc
  · intro t ht
    have hmem : Icc (0 : ℝ) T ∈ nhdsWithin t (Ioi t) :=
      Filter.mem_of_superset (Ioc_mem_nhdsGT ht.2) fun x hx => ⟨ht.1.trans hx.1.le, hx.2⟩
    apply intervalIntegral.integral_hasDerivWithinAt_right (hint (Ico_subset_Icc_self ht))
    · exact ⟨Icc 0 T, hmem, hf.aestronglyMeasurable measurableSet_Icc⟩
    · exact (hf t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin hmem

private theorem gronwallBound_le_affine_exp {δ K ε t : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K) :
    gronwallBound δ K ε t ≤ (δ + ε * t) * Real.exp (K * t) := by
  rcases hK.eq_or_lt with h | h
  · subst K
    simp [gronwallBound_K0]
  · have hexp (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
      have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
      linarith
    rw [gronwallBound_of_K_ne_0 h.ne', add_mul]
    apply add_le_add_right
    calc ε / K * (Real.exp (K * t) - 1) ≤ ε / K * (K * t * Real.exp (K * t)) :=
          mul_le_mul_of_nonneg_left (hexp _) (div_nonneg hε h.le)
      _ = ε * t * Real.exp (K * t) := by field_simp

/-- Comparison-solution uniqueness: a continuously differentiable trajectory of the affine
first-order rate law with initial concentration `delta` agrees with the Gronwall comparison
solution at
every time. -/
theorem comparisonSolution_unique {y : ℝ → ℝ} {δ K ε T : ℝ} (hT : 0 ≤ T)
    (hy : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt y (K * y t + ε) t) (h0 : y 0 = δ) :
    ∀ t ∈ Icc (0 : ℝ) T, y t = gronwallBound δ K ε t := by
  -- Uniqueness also holds vacuously on an empty interval.
  have _ := hT
  have hlip : LipschitzWith ‖K‖₊ (fun x : ℝ => K * x + ε) := by
    apply LipschitzWith.of_dist_le_mul
    intro x z
    simp [Real.dist_eq, ← mul_sub, Real.norm_eq_abs, abs_mul]
  intro t ht
  apply ODE_solution_unique_of_mem_Icc_right (v := fun _ x => K * x + ε) (s := fun _ => univ)
    (fun _ _ => hlip.lipschitzOnWith) (fun x hx => (hy x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hy x (Ico_subset_Icc_self hx)).hasDerivWithinAt) (fun _ _ => mem_univ _)
    (fun x _ => (hasDerivAt_gronwallBound δ K ε x).continuousAt.continuousWithinAt)
    (fun x _ => (hasDerivAt_gronwallBound δ K ε x).hasDerivWithinAt) (fun _ _ => mem_univ _)
    (h0.trans (gronwallBound_x0 δ K ε).symm) ht

/-- Nonautonomous first-order kinetics: a continuous concentration whose rate equals a
time-dependent coefficient times itself is the initial concentration multiplied by the exponential of
the integrated coefficient. The concentration is required to be continuous on the whole interval, so
step-function candidates with a right-derivative law at every interior time are excluded. -/
theorem nonautonomous_rate_solution {u κ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hκ : ContinuousOn κ (Icc 0 T)) (huc : ContinuousOn u (Icc 0 T))
    (hu : ∀ t ∈ Ico 0 T, HasDerivWithinAt u (κ t * u t) (Ici t) t) :
    ∀ t ∈ Icc 0 T, u t = u 0 * Real.exp (∫ s in (0 : ℝ)..t, κ s) := by
  let G := fun t => ∫ s in (0 : ℝ)..t, κ s
  obtain ⟨hGc, hG'⟩ := primitive_on_interval hT hκ
  have hcont : ContinuousOn (fun s => u s * Real.exp (-G s)) (Icc 0 T) :=
    huc.mul (Real.continuous_exp.comp_continuousOn hGc.neg)
  have hzero : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt (fun s => u s * Real.exp (-G s)) 0 (Ici t) t := by
    intro t ht
    convert ((hu t ht).mul (hG' t ht).neg.exp) using 1
    dsimp [G]
    ring
  intro t ht
  have heq := constant_of_has_deriv_right_zero hcont hzero t ht
  simp [G, Real.exp_neg, ← div_eq_mul_inv] at heq
  exact (div_eq_iff (Real.exp_pos _).ne').mp heq

/-- Strictly damped approach to the steady state: a trajectory whose rate is a constant source minus
a positive multiple of itself stays within an exponentially shrinking distance of the ratio of the
source to the damping constant. -/
theorem damped_trajectory_steadyState_bound {y : ℝ → ℝ} {K ε y0 T : ℝ} (hK : 0 < K)
    (hy : ContinuousOn y (Icc 0 T))
    (hy' : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (ε - K * y t) (Ici t) t) (h0 : y 0 = y0) :
    ∀ t ∈ Icc 0 T, |y t - ε / K| ≤ |y0 - ε / K| * Real.exp (-(K * t)) := by
  intro t ht
  have hw' : ∀ x ∈ Ico 0 T, HasDerivWithinAt (fun s => y s - ε / K)
      (-K * (y x - ε / K)) (Ici x) x := by
    intro x hx
    convert (hy' x hx).sub_const (ε / K) using 1
    field_simp
    ring
  have hw := nonautonomous_rate_solution (ht.1.trans ht.2) (κ := fun _ => -K)
    continuousOn_const (hy.sub continuousOn_const) hw' t ht
  simp [h0, mul_comm t K] at hw
  rw [hw, abs_mul, abs_of_pos (Real.exp_pos _)]

/-- Perturbation stability: two trajectories of the same affine first-order rate law whose initial
concentrations differ by at most `delta` and whose constant source terms `epsilon` and `epsilon +
eta` differ by at most `eta` stay within the affine Gronwall bound of each other. The nonnegativity
of `delta` is not an assumption: it is forced by the initial bound `|z 0 - y 0| <= delta`. -/
theorem perturbed_trajectory_error_bound {y z : ℝ → ℝ} {K ε η δ T : ℝ}
    (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hy : ContinuousOn y (Icc 0 T)) (hz : ContinuousOn z (Icc 0 T))
    (hy' : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (K * y t + ε) (Ici t) t)
    (hz' : ∀ t ∈ Ico 0 T, HasDerivWithinAt z (K * z t + ε + η) (Ici t) t)
    (h0 : |z 0 - y 0| ≤ δ) :
    ∀ t ∈ Icc 0 T, |z t - y t| ≤ (δ + η * t) * Real.exp (K * t) := by
  have hw : ContinuousOn (fun t => z t - y t) (Icc 0 T) := hz.sub hy
  have hw' : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt (fun s => z s - y s) ((K * z t + ε + η) - (K * y t + ε)) (Ici t) t :=
    fun t ht => (hz' t ht).sub (hy' t ht)
  have hbound : ∀ t ∈ Ico 0 T,
      ‖(K * z t + ε + η) - (K * y t + ε)‖ ≤ K * ‖z t - y t‖ + η := by
    intro t _
    have e : (K * z t + ε + η) - (K * y t + ε) = K * (z t - y t) + η := by ring
    rw [e, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |K * (z t - y t) + η| ≤ |K * (z t - y t)| + |η| := abs_add_le _ _
      _ = K * |z t - y t| + η := by rw [abs_mul, abs_of_nonneg hK, abs_of_nonneg hη]
  have hmain : ∀ t ∈ Icc 0 T, |z t - y t| ≤ gronwallBound δ K η t := by
    intro t ht
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun s => z s - y s)
      (f' := fun s => (K * z s + ε + η) - (K * y s + ε)) (a := 0) (b := T) hw hw'
      (by simpa [Real.norm_eq_abs] using h0) hbound t ht
    simpa [Real.norm_eq_abs, sub_zero] using h
  intro t ht
  exact (hmain t ht).trans (gronwallBound_le_affine_exp hη hK)

/-- Monotone comparison for nonautonomous linear kinetics: if two continuous concentrations obey
first-order rate laws whose coefficients are ordered pointwise and start from ordered initial values
with a nonnegative upper value, the initial order is preserved at every later time. -/
theorem nonautonomous_comparison {u v a b : ℝ → ℝ} {T u0 v0 : ℝ} (hT : 0 ≤ T)
    (ha : ContinuousOn a (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T))
    (hua : ContinuousOn u (Icc 0 T)) (hvb : ContinuousOn v (Icc 0 T))
    (hu0 : 0 ≤ u0) (hv0u : v0 ≤ u0) (hu_init : u 0 = u0) (hv_init : v 0 = v0)
    (hle : ∀ t ∈ Icc 0 T, b t ≤ a t)
    (hu : ∀ t ∈ Ico 0 T, HasDerivWithinAt u (a t * u t) (Ici t) t)
    (hv : ∀ t ∈ Ico 0 T, HasDerivWithinAt v (b t * v t) (Ici t) t) :
    ∀ t ∈ Icc 0 T, v t ≤ u t := by
  intro t ht
  rw [nonautonomous_rate_solution hT ha hua hu t ht, hu_init,
    nonautonomous_rate_solution hT hb hvb hv t ht, hv_init]
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hint : ∫ s in (0 : ℝ)..t, b s ≤ ∫ s in (0 : ℝ)..t, a s :=
    intervalIntegral.integral_mono_on ht.1
      ((hb.mono hsub).intervalIntegrable_of_Icc ht.1)
      ((ha.mono hsub).intervalIntegrable_of_Icc ht.1) (fun x hx => hle x (hsub hx))
  calc v0 * Real.exp (∫ s in (0 : ℝ)..t, b s)
      ≤ u0 * Real.exp (∫ s in (0 : ℝ)..t, b s) := mul_le_mul_of_nonneg_right hv0u (Real.exp_pos _).le
    _ ≤ u0 * Real.exp (∫ s in (0 : ℝ)..t, a s) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint) hu0

private theorem integral_envelope_bound {f : ℝ → ℝ} {δ K ε T : ℝ}
    (hf : ContinuousOn f (Icc 0 T))
    (h : ∀ t ∈ Icc 0 T, f t ≤ K * (δ + ∫ s in (0 : ℝ)..t, f s) + ε) :
    ∀ t ∈ Icc 0 T, δ + ∫ s in (0 : ℝ)..t, f s ≤ gronwallBound δ K ε t := by
  intro t ht
  obtain ⟨hcont, hderiv⟩ := primitive_on_interval (ht.1.trans ht.2) hf
  have hbound := le_gronwallBound_of_liminf_deriv_right_le
    (f := fun x => δ + ∫ s in (0 : ℝ)..x, f s) (f' := f) (δ := δ)
    (continuousOn_const.add hcont)
    (fun x hx r hr => ((hderiv x hx).const_add δ).liminf_right_slope_le hr)
    (by simp) (fun x hx => h x (Ico_subset_Icc_self hx)) t ht
  simpa using hbound

/-- Integral Gronwall inequality: a continuous concentration bounded by a constant plus the
integral of a nonnegative multiple of itself is bounded by the exponential of the growth rate times
the constant. Only continuity and interval integrability are required, so nowhere differentiable
concentrations such as square-root initial transients are covered. -/
theorem integral_gronwall_bound {u : ℝ → ℝ} {C K T : ℝ} (hK : 0 ≤ K)
    (hu : ContinuousOn u (Icc 0 T)) (hC : 0 ≤ C)
    (h : ∀ t ∈ Icc 0 T, u t ≤ C + K * ∫ s in (0 : ℝ)..t, u s) :
    ∀ t ∈ Icc 0 T, u t ≤ C * Real.exp (K * t) := by
  -- The scalar envelope estimate also applies to signed initial bounds.
  have _ := hC
  have henv (x : ℝ) (hx : x ∈ Icc 0 T) : u x ≤ C + ∫ s in (0 : ℝ)..x, K * u s := by
    simpa [intervalIntegral.integral_const_mul] using h x hx
  intro t ht
  refine (henv t ht).trans ?_
  rw [← gronwallBound_ε0]
  apply integral_envelope_bound (continuousOn_const.mul hu) _ t ht
  intro x hx
  simpa using mul_le_mul_of_nonneg_left (henv x hx) hK

/-- Integral Gronwall inequality with a constant source term: a continuous concentration bounded by
its initial value plus the integral of its linear growth plus a nonnegative source is bounded by the
shifted exponential. -/
theorem concentration_integral_affine_bound {u : ℝ → ℝ} {u0 K ε T : ℝ} (hK : 0 < K) (hε : 0 ≤ ε)
    (hu : ContinuousOn u (Icc 0 T)) (h0 : u 0 ≤ u0)
    (h : ∀ t ∈ Icc 0 T, u t ≤ u0 + ∫ s in (0 : ℝ)..t, (K * u s + ε)) :
    ∀ t ∈ Icc 0 T, u t ≤ (u0 + ε / K) * Real.exp (K * t) - ε / K := by
  intro t ht
  -- The integral hypothesis includes the initial bound, and the envelope accepts signed forcing.
  have _ := h0
  have _ := hε
  have henv := integral_envelope_bound (K := K) (ε := ε)
    ((continuousOn_const.mul hu).add continuousOn_const)
    (fun x hx => add_le_add_left (mul_le_mul_of_nonneg_left (h x hx) hK.le) ε) t ht
  refine ((h t ht).trans henv).trans_eq ?_
  rw [gronwallBound_of_K_ne_0 hK.ne']
  ring

/-- Uniqueness of the initial value problem for a Lipschitz rate field. -/
theorem solution_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → E → E} {K : NNReal} {f g : ℝ → E} {a b : ℝ} (hv : ∀ t, LipschitzWith K (v t))
    (hf : ContinuousOn f (Icc a b)) (hf' : ∀ t ∈ Ico a b, HasDerivWithinAt f (v t (f t)) (Ici t) t)
    (hg : ContinuousOn g (Icc a b)) (hg' : ∀ t ∈ Ico a b, HasDerivWithinAt g (v t (g t)) (Ici t) t)
    (ha : f a = g a) :
    EqOn f g (Icc a b) := by
  exact ODE_solution_unique_of_mem_Icc_right (s := fun _ => univ)
    (fun t _ => (hv t).lipschitzOnWith) hf hf' (fun _ _ => mem_univ _)
    hg hg' (fun _ _ => mem_univ _) ha

private theorem nonpos_of_deriv_le_mul {w dw : ℝ → ℝ} {a b L : ℝ}
    (hw : ContinuousOn w (Icc a b))
    (hw' : ∀ x ∈ Ico a b, HasDerivWithinAt w (dw x) (Ici x) x) (h0 : w a ≤ 0)
    (hle : ∀ x ∈ Ico a b, 0 ≤ w x → dw x ≤ L * w x) :
    ∀ t ∈ Icc a b, w t ≤ 0 := by
  intro t ht
  refine le_of_forall_pos_le_add fun r hr => ?_
  -- At the observation time the strict upper barrier has value r.
  let B := fun x : ℝ => r * Real.exp ((L + 1) * (x - t))
  have hBpos (x : ℝ) : 0 < B x := mul_pos hr (Real.exp_pos _)
  have hB' (x : ℝ) : HasDerivAt B ((L + 1) * B x) x := by
    convert ((((hasDerivAt_id x).sub_const t).const_mul (L + 1)).exp.const_mul r) using 1 <;>
      dsimp [B]; ring
  have hbound := image_le_of_deriv_right_lt_deriv_boundary hw hw' (h0.trans (hBpos a).le) hB'
    (fun x hx heq => by
      have hd := hle x hx (heq ▸ (hBpos x).le)
      rw [heq] at hd
      linarith [hBpos x]) ht
  simpa [B] using hbound

/-- Scalar comparison principle: a subsolution of a one-sided Lipschitz rate field whose own
derivative stays below the rate field evaluated along it, and which starts below the maximal
comparison solution, stays below it at every later time. -/
theorem subsolution_le_comparison {u v du : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {L a b : ℝ}
    (hlip : ∀ t y z, z ≤ y → g t y - g t z ≤ L * (y - z)) (ha : a ≤ b)
    (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hu' : ∀ t ∈ Ico a b, HasDerivAt u (du t) t)
    (hdu : ∀ t ∈ Ico a b, du t ≤ g t (u t))
    (hv' : ∀ t ∈ Ico a b, HasDerivAt v (g t (v t)) t)
    (h0 : u a ≤ v a) :
    ∀ t ∈ Icc a b, u t ≤ v t := by
  intro t ht
  have _ := ha
  apply sub_nonpos.mp
  exact nonpos_of_deriv_le_mul (hu.sub hv)
    (fun x hx => ((hu' x hx).sub (hv' x hx)).hasDerivWithinAt) (sub_nonpos.mpr h0)
    (fun x hx hpos => (sub_le_sub_right (hdu x hx) _).trans (hlip x _ _ (sub_nonneg.mp hpos))) t ht

theorem biharyQuadratic_init (c0 Cq : ℝ) : biharyQuadratic c0 Cq 0 = c0 := by
  simp [biharyQuadratic]

private theorem denominator_pos {c0 Cq t : ℝ} (hc0 : 0 < c0) (hCq : 0 < Cq)
    (ht : t < blowUpTime c0 Cq) : 0 < 1 - Cq * c0 * t := by
  have h := (lt_div_iff₀ (mul_pos hCq hc0)).mp ht
  linarith [mul_comm t (Cq * c0)]

/-- The Bihari comparison solution solves the superlinear quadratic rate equation below the blow-up
time. -/
theorem biharyQuadratic_hasDerivAt {c0 Cq t : ℝ} (hc0 : 0 < c0) (hCq : 0 < Cq)
    (ht : t < blowUpTime c0 Cq) :
    HasDerivAt (biharyQuadratic c0 Cq) (Cq * biharyQuadratic c0 Cq t ^ 2) t := by
  have hden := (denominator_pos hc0 hCq ht).ne'
  unfold biharyQuadratic
  convert (hasDerivAt_const t c0).div
    ((hasDerivAt_const t 1).sub ((hasDerivAt_id t).const_mul (Cq * c0))) hden using 1
  · rfl
  · simp only [Pi.sub_apply, id_eq, zero_sub, mul_one, zero_mul, div_pow]
    ring

theorem biharyQuadratic_pos {c0 Cq t : ℝ} (hc0 : 0 < c0) (hCq : 0 < Cq) (ht0 : 0 ≤ t)
    (htT : t < blowUpTime c0 Cq) :
    0 < biharyQuadratic c0 Cq t := by
  -- The denominator is positive at every time below the singularity.
  have _ := ht0
  exact div_pos hc0 (denominator_pos hc0 hCq htT)

theorem blowUpTime_pos {c0 Cq : ℝ} (hc0 : 0 < c0) (hCq : 0 < Cq) : 0 < blowUpTime c0 Cq := by
  exact one_div_pos.mpr (mul_pos hCq hc0)

/-- Bihari differential comparison: a nonnegative concentration whose rate is bounded by a quadratic
of itself is bounded by the explicit comparison solution up to the blow-up time. -/
theorem biharyQuadratic_comparison_bound {u u' : ℝ → ℝ} {c0 Cq T : ℝ} (hc0 : 0 < c0) (hCq : 0 < Cq)
    (hT : T < blowUpTime c0 Cq) (hu : ContinuousOn u (Icc 0 T))
    (hu' : ∀ t ∈ Ico 0 T, HasDerivWithinAt u (u' t) (Ici t) t) (hnonneg : ∀ t ∈ Icc 0 T, 0 ≤ u t)
    (ha : u 0 ≤ c0) (bound : ∀ t ∈ Ico 0 T, u' t ≤ Cq * u t ^ 2) :
    ∀ t ∈ Icc 0 T, u t ≤ biharyQuadratic c0 Cq t := by
  -- Factoring the difference of squares works for signed subsolutions as well.
  have _ := hnonneg
  let v := biharyQuadratic c0 Cq
  have hv' (x : ℝ) (hx : x ∈ Icc 0 T) : HasDerivAt v (Cq * v x ^ 2) x :=
    biharyQuadratic_hasDerivAt hc0 hCq (hx.2.trans_lt hT)
  have hv : ContinuousOn v (Icc 0 T) := fun x hx => (hv' x hx).continuousAt.continuousWithinAt
  intro t ht
  obtain ⟨m, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t, ht⟩ (hu.add hv)
  apply sub_nonpos.mp
  apply nonpos_of_deriv_le_mul (L := Cq * (u m + v m)) (hu.sub hv)
    (fun x hx => (hu' x hx).sub (hv' x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
    (by simpa [v, biharyQuadratic_init] using ha) _ t ht
  intro x hx hdiff
  calc u' x - Cq * v x ^ 2 ≤ Cq * u x ^ 2 - Cq * v x ^ 2 := sub_le_sub_right (bound x hx) _
    _ = Cq * (u x + v x) * (u x - v x) := by ring
    _ ≤ Cq * (u m + v m) * (u x - v x) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (isMaxOn_iff.mp hmax x (Ico_subset_Icc_self hx)) hCq.le) hdiff

/-- Bihari integral comparison: a nonnegative continuous concentration bounded by its initial value
plus the integral of a quadratic of itself is bounded by the explicit comparison solution up to the
blow-up time. -/
theorem biharyQuadratic_integral_bound {u : ℝ → ℝ} {c0 Cq T : ℝ} (hc0 : 0 < c0) (hCq : 0 < Cq)
    (hT : T < blowUpTime c0 Cq) (hu : ContinuousOn u (Icc 0 T))
    (hnonneg : ∀ t ∈ Icc 0 T, 0 ≤ u t)
    (h : ∀ t ∈ Icc 0 T, u t ≤ c0 + Cq * ∫ s in (0 : ℝ)..t, u s ^ 2) :
    ∀ t ∈ Icc 0 T, u t ≤ biharyQuadratic c0 Cq t := by
  let F := fun x => c0 + Cq * ∫ s in (0 : ℝ)..x, u s ^ 2
  intro t ht
  obtain ⟨hcont, hderiv⟩ := primitive_on_interval (ht.1.trans ht.2) (hu.pow 2)
  have hF : ContinuousOn F (Icc 0 T) := continuousOn_const.add (continuousOn_const.mul hcont)
  exact (h t ht).trans (biharyQuadratic_comparison_bound hc0 hCq hT hF
    (fun x hx => ((hderiv x hx).const_mul Cq).const_add c0)
    (fun x hx => (hnonneg x hx).trans (h x hx)) (by simp [F])
    (fun x hx => mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (hnonneg x (Ico_subset_Icc_self hx)) (h x (Ico_subset_Icc_self hx)) 2) hCq.le) t ht)

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    gronwallBound M.δ M.K M.ε 0 = M.δ ∧
      (∀ t : ℝ, 0 ≤ t →
        |gronwallBound M.δ M.K M.ε t| ≤ (M.δ + M.ε * t) * Real.exp (M.K * t)) ∧
      biharyQuadratic M.c0 M.Cq 0 = M.c0 ∧
      0 < blowUpTime M.c0 M.Cq := by
  refine ⟨gronwallBound_x0 _ _ _, ?_, biharyQuadratic_init _ _, blowUpTime_pos M.c0_pos M.Cq_pos⟩
  intro t ht
  have hmono := gronwallBound_mono M.δ_nonneg M.ε_nonneg M.K_nonneg ht
  rw [gronwallBound_x0] at hmono
  rw [abs_of_nonneg (M.δ_nonneg.trans hmono)]
  exact gronwallBound_le_affine_exp M.ε_nonneg M.K_nonneg

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨1, zero_le_one, 1, zero_le_one, 1, zero_le_one, 1, zero_lt_one, 1, zero_lt_one⟩⟩

end ChemPaperLib.Dynamics.Gronwall
