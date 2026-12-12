import ChemPaperLib.Dynamics.StableManifold
import ChemPaperLib.Dynamics.LaSalle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Center manifolds and finite-order stability

The graph transform acts on the backward time-one map of the cutoff flow.
Its normal block expands in backward time. Bounded backward normal orbits
characterize the selected global graph. For a stable and an unstable block,
the two time orientations give center–unstable and center–stable graphs.
Their transverse intersection defines the local center graph. Agreement of
the vector fields in a ball transfers invariance to original solution segments.
Local invariant graphs can differ.

In energy-neutral center and dissipative normal coordinates, the normal
error decays exponentially. Matching endpoints of increasingly long orbits
and taking a convergent subsequence gives a reduced orbit that tracks the
full one. Carr's estimate follows by maximizing a weighted squared graph
error on a small closed ball where the trial graph has small derivative.
For a scalar center, the first nonzero term determines attraction or escape
on each half-axis. Smooth flat fields of opposite signs have identical jets.

Reference: S. Wiggins, *Introduction to Applied Nonlinear Dynamical Systems
and Chaos* (2nd ed., Springer, 2003), Ch. 18, *Center Manifolds*, pp. 245–269,
DOI 10.1007/0-387-21749-5_19.
-/

noncomputable section

open Function Filter Set BoundedContinuousFunction Asymptotics
open scoped Topology NNReal BoundedContinuousFunction RealInnerProductSpace ContDiff

namespace ChemPaperLib.Dynamics.CenterManifold

open StableManifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Linear blocks and bounded cutoff nonlinearities of a complete split ODE.
The backward time-one remainder and its gap are in adapted coordinates. -/
structure DominatedModel (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  flow : Flow ℝ (E × F)
  fixed : ∀ t, flow t 0 = 0
  center : E →L[ℝ] E
  stable : F →L[ℝ] F
  forcing : (E × F) →ᵇ (E × F)
  forcing_zero : forcing 0 = 0
  forcing_flat : HasFDerivAt forcing (0 : (E × F) →L[ℝ] (E × F)) 0
  ode : ∀ z t, HasDerivAt (flow · z)
    ((center (flow t z).1, stable (flow t z).2) + forcing (flow t z)) t
  baseBlock : E →L[ℝ] E
  normalBlock : F ≃L[ℝ] F
  remainder : (E × F) →ᵇ (E × F)
  backward : flow (-1) = splitMap baseBlock normalBlock remainder
  s : ℝ≥0
  u : ℝ≥0
  k : ℝ≥0
  base_bound : ‖baseBlock‖ ≤ s
  normal_bound : ‖normalBlock.symm.toContinuousLinearMap‖ ≤ u
  lip : LipschitzWith k remainder
  gap : Gap s u k
  remainder_zero : remainder 0 = 0
  regular : ContDiff ℝ 1 remainder
  flat : HasFDerivAt remainder (0 : (E × F) →L[ℝ] (E × F)) 0

/-- The center time-one block and its inverse have subexponential growth.
This permits nilpotent Jordan blocks at neutral eigenvalues. -/
def SubexponentialCenter (B : E →L[ℝ] E) : Prop :=
  ∃ A : E ≃L[ℝ] E, A.toContinuousLinearMap = B ∧ ∀ ε > (0:ℝ), ∃ C > (0:ℝ),
    ∀ (n : ℕ) (x : E), ‖A^[n] x‖ ≤ C*Real.exp (ε*n)*‖x‖ ∧
      ‖A.symm^[n] x‖ ≤ C*Real.exp (ε*n)*‖x‖

/-- A center–stable cutoff has a neutral center block in addition to the
domination needed for the graph transform. -/
structure ModelAssumptions (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] extends DominatedModel E F where
  center_growth : SubexponentialCenter baseBlock

instance : Coe (ModelAssumptions E F) (DominatedModel E F) := ⟨ModelAssumptions.toDominatedModel⟩

/-- Data at the level of an autonomous cutoff ODE. The homogeneous
backward evolution is supplied together with its generator and endpoint
blocks. The last two inequalities are scalar smallness conditions. -/
structure DominatedODE (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  flow : Flow ℝ (E × F)
  fixed : ∀ t, flow t 0 = 0
  smooth : ContDiff ℝ 1 (flow (-1))
  center : E →L[ℝ] E
  stable : F →L[ℝ] F
  forcing : (E × F) →ᵇ (E × F)
  forcing_zero : forcing 0 = 0
  forcing_flat : HasFDerivAt forcing (0 : (E × F) →L[ℝ] (E × F)) 0
  L : ℝ≥0
  lip : LipschitzWith L forcing
  ode : ∀ z t, HasDerivAt (flow · z)
    ((center.prodMap stable) (flow t z) + forcing (flow t z)) t
  linearBack : ℝ → (E × F) →L[ℝ] (E × F)
  linear_zero : ∀ z, linearBack 0 z = z
  linear_ode : ∀ z t, HasDerivAt (linearBack · z) (-((center.prodMap stable) (linearBack t z))) t
  baseBlock : E →L[ℝ] E
  normalBlock : F ≃L[ℝ] F
  endpoint : linearBack 1 = baseBlock.prodMap normalBlock.toContinuousLinearMap
  s : ℝ≥0
  u : ℝ≥0
  k : ℝ≥0
  base_bound : ‖baseBlock‖ ≤ s
  normal_bound : ‖normalBlock.symm.toContinuousLinearMap‖ ≤ u
  perturbation_size :
    let b := ‖center.prodMap stable‖+1
    (Real.exp b-1)/b * (L * Real.exp (‖center.prodMap stable‖+L)) ≤ k
  gap : Gap s u k

/-- ODE data with a neutral center evolution. -/
structure ODEAssumptions (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] extends DominatedODE E F where
  center_growth : SubexponentialCenter baseBlock

namespace DominatedODE

variable (o : DominatedODE E F)

private abbrev A := o.center.prodMap o.stable
private abbrev b := ‖A o‖+1
private abbrev gain := (Real.exp (b o)-1)/b o
private abbrev amplification := Real.exp (‖A o‖+o.L)

private def orbit (z : E × F) (t : ℝ) := o.flow (-t) z
private def error (z : E × F) (t : ℝ) := orbit o z t-o.linearBack t z

private theorem back_deriv (z : E × F) (t : ℝ) : HasDerivAt (orbit o z)
    (-(A o (orbit o z t) + o.forcing (orbit o z t))) t := by
  simpa only [orbit,Function.comp_def,neg_one_smul] using!
    (o.ode z (-t)).scomp t (hasDerivAt_neg t)

private theorem separation (x y : E × F) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ‖orbit o x t-orbit o y t‖ ≤ amplification o*‖x-y‖ := by
  let K : ℝ := ‖A o‖+o.L
  let w (t : ℝ) := orbit o x t-orbit o y t
  let d (t : ℝ) := -(A o (w t) + (o.forcing (orbit o x t)-o.forcing (orbit o y t)))
  have hd (s : ℝ) : HasDerivAt w (d s) s := by
    convert (back_deriv o x s).sub (back_deriv o y s) using 1
    dsimp only [d,w]; rw [map_sub]; abel
  have init : w 0 = x-y := by simp [w,orbit]
  have bd (s : ℝ) : ‖d s‖ ≤ K*‖w s‖+0 := by
    have hf := o.lip.dist_le_mul (orbit o x s) (orbit o y s)
    simp only [dist_eq_norm] at hf
    rw [show ‖d s‖ = _ from norm_neg _,add_zero]
    exact (norm_add_le ..).trans ((add_le_add ((A o).le_opNorm _) hf).trans_eq (add_mul ..).symm)
  have gr := norm_le_gronwallBound_of_norm_deriv_right_le
    (HasDerivAt.continuousOn fun s _ => hd s) (fun s _ => (hd s).hasDerivWithinAt)
    (show ‖w 0‖ ≤ ‖x-y‖ by rw [init]) (fun s _ => bd s) t ht
  rw [gronwallBound_ε0,sub_zero,mul_comm] at gr
  exact gr.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_of_le_one_right (by dsimp [K]; positivity) ht.2)) (norm_nonneg _))

private theorem error_bound (x y : E × F) (D : ℝ)
    (bound : ∀ t ∈ Icc (0:ℝ) 1, ‖o.forcing (orbit o x t)-o.forcing (orbit o y t)‖ ≤ D) :
    ‖error o x 1-error o y 1‖ ≤ gain o*D := by
  let w (t : ℝ) := error o x t-error o y t
  let d (t : ℝ) := -(A o (w t) + (o.forcing (orbit o x t)-o.forcing (orbit o y t)))
  have hd (s : ℝ) : HasDerivAt w (d s) s := by
    convert ((back_deriv o x s).sub (o.linear_ode x s)).sub
      ((back_deriv o y s).sub (o.linear_ode y s)) using 1
    all_goals first | rfl | (dsimp only [d,w,error]; simp only [map_sub]; abel)
  have bd (s : ℝ) (hs : s ∈ Ico 0 1) : ‖d s‖ ≤ b o*‖w s‖+D := by
    rw [show ‖d s‖ = _ from norm_neg _]
    exact (norm_add_le ..).trans (add_le_add (((A o).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)))
      (bound s (Ico_subset_Icc_self hs)))
  have gr := norm_le_gronwallBound_of_norm_deriv_right_le
    (HasDerivAt.continuousOn fun s _ => hd s) (fun s _ => (hd s).hasDerivWithinAt)
    (show ‖w 0‖ ≤ 0 by simp [w,error,orbit,o.linear_zero]) bd 1 ⟨zero_le_one,le_rfl⟩
  have pos : 0 < b o := by dsimp [b]; positivity
  rw [gronwallBound_of_K_ne_0 pos.ne'] at gr
  simp only [sub_zero,mul_one,zero_mul,zero_add] at gr
  exact gr.trans_eq (by dsimp [gain]; ring)

private theorem error_zero (t : ℝ) : error o 0 t = 0 := by simp [error,orbit,o.fixed]

/-- Grönwall estimates construct the bounded, small, first-order flat
backward return-map remainder from the cutoff ODE data. -/
def model : DominatedModel E F := by
  have bp : 0 < b o := by dsimp [b]; positivity
  have gp : 0 < gain o := div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr bp)) bp
  have amp := Real.exp_pos (‖A o‖+o.L)
  let R : (E × F) →ᵇ (E × F) := ofNormedAddCommGroup (fun z => error o z 1)
    (by unfold error orbit; fun_prop) (gain o*‖o.forcing‖) (fun z => by
      have H := error_bound o z 0 ‖o.forcing‖ (fun t _ => by
        simp only [orbit,o.fixed,o.forcing_zero,sub_zero]
        exact o.forcing.norm_coe_le_norm _)
      simpa only [error_zero,sub_zero] using H)
  have lipR : LipschitzWith o.k R := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    change ‖error o x 1-error o y 1‖ ≤ _
    apply (error_bound o x y ((o.L : ℝ)*(amplification o*‖x-y‖)) (fun t ht => ?_)).trans
    · rw [← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by simpa only [mul_assoc] using o.perturbation_size : gain o * o.L * amplification o ≤ o.k) (norm_nonneg _)
    · have H := o.lip.dist_le_mul (orbit o x t) (orbit o y t)
      simp only [dist_eq_norm] at H
      exact H.trans (mul_le_mul_of_nonneg_left (separation o x y ht) o.L.2)
  have flatR : HasFDerivAt R (0 : (E × F) →L[ℝ] (E × F)) 0 := by
    rw [hasFDerivAt_iff_isLittleO,isLittleO_iff]
    intro η hη
    let ε := η/(gain o*amplification o)
    have hε : 0 < ε := div_pos hη (mul_pos gp amp)
    have tiny : ∀ᶠ z in 𝓝 0, ‖o.forcing z‖ ≤ ε*‖z‖ := by
      simpa [o.forcing_zero] using o.forcing_flat.isLittleO.bound hε
    obtain ⟨δ,hδ,near⟩ := Metric.eventually_nhds_iff.mp tiny
    filter_upwards [Metric.ball_mem_nhds (0:E × F) (div_pos hδ amp)] with z hz
    rw [Metric.mem_ball,dist_zero_right] at hz
    have H := error_bound o z 0 (ε*(amplification o*‖z‖)) (fun t ht => by
      have bd : ‖orbit o z t‖ ≤ amplification o*‖z‖ := by
        simpa only [orbit,o.fixed,sub_zero] using separation o z 0 ht
      have inside := bd.trans_lt (by simpa [mul_comm] using (lt_div_iff₀ amp).mp hz)
      simpa only [orbit,o.fixed,o.forcing_zero,sub_zero] using
        (near (by simpa only [dist_zero_right] using inside)).trans (mul_le_mul_of_nonneg_left bd hε.le))
    change ‖error o z 1-error o 0 1-(0 : (E × F) →L[ℝ] (E × F)) (z-0)‖ ≤ η*‖z-0‖
    simp only [zero_apply,sub_zero]
    exact H.trans_eq (by unfold ε; field_simp [gp.ne',amp.ne',(sub_pos.mpr (Real.one_lt_exp_iff.mpr bp)).ne'])
  refine { flow := o.flow, fixed := o.fixed, center := o.center, stable := o.stable,
           forcing := o.forcing, forcing_zero := o.forcing_zero, forcing_flat := o.forcing_flat,
           ode := o.ode, baseBlock := o.baseBlock, normalBlock := o.normalBlock, remainder := R,
           s := o.s, u := o.u, k := o.k, base_bound := o.base_bound, normal_bound := o.normal_bound,
           lip := lipR, gap := o.gap, flat := flatR, remainder_zero := error_zero o 1,
           regular := o.smooth.sub (o.linearBack 1).contDiff, backward := ?_ }
  funext z
  change o.flow (-1) z = _ + (o.flow (-1) z-o.linearBack 1 z)
  rw [o.endpoint]
  change o.flow (-1) z = (o.baseBlock.prodMap o.normalBlock.toContinuousLinearMap) z +
    (o.flow (-1) z - (o.baseBlock.prodMap o.normalBlock.toContinuousLinearMap) z)
  abel

end DominatedODE

/-- The return map of the cutoff ODE inherits its center spectral bound. -/
def ODEAssumptions.model (o : ODEAssumptions E F) : ModelAssumptions E F :=
  ⟨o.toDominatedODE.model,o.center_growth⟩


variable (m : DominatedModel E F)

/-- Center and normal velocities. -/
def DominatedModel.velocity (z : E × F) : E × F := (m.center z.1, m.stable z.2) + m.forcing z

private theorem center_deriv (z : E × F) (t : ℝ) :
    HasDerivAt (fun s => (m.flow s z).1) (m.velocity (m.flow t z)).1 t :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt t (m.ode z t)

private theorem normal_deriv (z : E × F) (t : ℝ) :
    HasDerivAt (fun s => (m.flow s z).2) (m.velocity (m.flow t z)).2 t :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt t (m.ode z t)

private theorem backward_bounded {h : E →ᵇ F} (hl : LipschitzWith 1 h)
    (hi : ∀ x, (m.flow (-1) (x,h x)).2 = h (m.flow (-1) (x,h x)).1) (z : E × F) :
    z.2 = h z.1 ↔ ∃ M : ℝ, ∀ n, ‖((m.flow (-1))^[n] z).2‖ ≤ M := by
  let T := m.flow (-1)
  let e (w : E × F) := dist w.2 (h w.1)
  have eqT (w : E × F) : T w = (m.baseBlock w.1, m.normalBlock w.2) + m.remainder w := by
    rw [show T = _ from m.backward]; rfl
  constructor
  · intro hz
    refine ⟨‖h‖,fun n => ?_⟩
    have mem (n : ℕ) : (T^[n] z).2 = h (T^[n] z).1 := by
      induction n with
      | zero => exact hz
      | succ n ih =>
        rw [iterate_succ_apply']
        convert hi (T^[n] z).1 using 1 <;> rw [← ih]
    exact (mem n ▸ h.norm_coe_le_norm _)
  · rintro ⟨M,hM⟩
    let q : ℝ := (m.u : ℝ) * (1 + 2*m.k)
    have hq : q < 1 := by exact_mod_cast m.gap.normal
    have hq0 : 0 ≤ q := by dsimp [q]; positivity
    have step (w : E × F) (b : ℝ) (he : e w ≤ b) (ht : e (T w) ≤ b) : e w ≤ q*b := by
      let v : E × F := (w.1,h w.1)
      have hv : dist w v = e w := max_eq_right (by simp [v])
      have dg := (m.lip.dist_le_mul w v).trans (mul_le_mul_of_nonneg_left (hv.le.trans he) m.k.2)
      have dx : dist (T w).1 (T v).1 ≤ m.k*b := by
        simp only [eqT,Prod.fst_add, v,dist_add_left]
        exact (le_max_left _ _).trans dg
      have dy : dist (T w).2 (T v).2 ≤ b + m.k*b := by
        rw [show (T v).2 = h (T v).1 from hi w.1]
        exact (dist_triangle _ (h (T w).1) _).trans
          (add_le_add ht (hl.dist_le_mul _ _ |>.trans (by simpa using dx)))
      have recover (a : E × F) : m.normalBlock.symm ((T a).2 - (m.remainder a).2) = a.2 := by
        simp [eqT]
      change dist w.2 v.2 ≤ _
      rw [← recover w,← recover v]
      apply (m.normalBlock.symm.toContinuousLinearMap.dist_le_opNorm _ _).trans
      apply (mul_le_mul m.normal_bound ((dist_sub_sub_le _ _ _ _).trans
        (add_le_add dy ((le_max_right _ _).trans dg))) dist_nonneg m.u.2).trans
      exact le_of_eq (by dsimp [q]; ring)
    have bd (j n : ℕ) : e (T^[n] z) ≤ q^j*(M+‖h‖) := by
      induction j generalizing n with
      | zero =>
        simpa [e] using (dist_le_norm_add_norm ..).trans (add_le_add (hM n) (h.norm_coe_le_norm _))
      | succ j ih =>
        rw [pow_succ',mul_assoc]
        exact step _ _ (ih n) (by simpa [iterate_succ_apply'] using ih (n+1))
    exact dist_le_zero.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).mul_const (M+‖h‖))
      (fun j => bd j 0))

/-- The dominated cutoff system has a nonexpansive graph. Restricting
the ODE to this graph gives the displayed invariance equation. -/
private theorem exists_dominatedGraph [CompleteSpace E] [CompleteSpace F] :
    ∃ h : E →ᵇ F, LipschitzWith 1 h ∧ h 0 = 0 ∧ ContDiff ℝ 1 h ∧
      HasFDerivAt h (0 : E →L[ℝ] F) 0 ∧
      (∀ t z, (m.flow t z).2 = h (m.flow t z).1 ↔ z.2 = h z.1) ∧
      ∀ x, fderiv ℝ h x (m.velocity (x,h x)).1 = (m.velocity (x,h x)).2 := by
  obtain ⟨h,⟨⟨hl,h0⟩,hi⟩,_⟩ := invariantGraph m.baseBlock m.normalBlock m.remainder
    m.base_bound m.normal_bound m.lip m.remainder_zero m.gap
  obtain ⟨hc,hd⟩ := invariantGraph_regular _ _ _ m.base_bound m.normal_bound m.lip
    m.remainder_zero m.gap m.regular m.flat h hl h0 hi
  rw [← m.backward] at hi
  have graph : TangentGraph (m.flow.reverse 1) h :=
    ⟨h0,hc,hd,hi,backward_bounded m hl hi⟩
  let f : (E × F) →ᵇ F := ofNormedAddCommGroup (fun z => -(m.forcing z).2)
    (by fun_prop) ‖m.forcing‖ (fun z => by simpa using (norm_snd_le _).trans (m.forcing.norm_coe_le_norm z))
  have inv := tangentGraph_flow_invariant m.flow.reverse h graph (-m.stable) f
    (fun z t => by
      have d := (normal_deriv m z (-t)).scomp t (hasDerivAt_neg t)
      simpa [Flow.reverse_apply, Function.comp_def,f,DominatedModel.velocity,neg_add,add_comm] using d)
  have alltime (t : ℝ) (z : E × F) := inv (-t) z
  simp only [Flow.reverse_apply,neg_neg] at alltime
  refine ⟨h,hl,h0,hc,hd,alltime,fun x => ?_⟩
  let z : E × F := (x,h x)
  have eqn : (fun t => h (m.flow t z).1) = fun t => (m.flow t z).2 :=
    funext fun t => ((alltime t z).mpr rfl).symm
  have d := ((hc.differentiable one_ne_zero (m.flow 0 z).1).hasFDerivAt).comp_hasDerivAt 0
    (center_deriv m z 0)
  simp only [Function.comp_def] at d
  rw [eqn] at d
  simpa [z] using d.unique (normal_deriv m z 0)

variable (m : ModelAssumptions E F)

/-- Center and stable velocities of the cutoff system. -/
def velocity (z : E × F) : E × F := (m.center z.1, m.stable z.2) + m.forcing z

/-- A continuously differentiable invariant graph and its infinitesimal
invariance equation for the cutoff vector field. -/
structure CenterGraph (h : E → F) : Prop where
  zero : h 0 = 0
  regular : ContDiff ℝ 1 h
  tangent : HasFDerivAt h (0 : E →L[ℝ] F) 0
  invariant : ∀ t z, (m.flow t z).2 = h (m.flow t z).1 ↔ z.2 = h z.1
  equation : ∀ x, fderiv ℝ h x (velocity m (x,h x)).1 = (velocity m (x,h x)).2

/-- Existence for a spectrally neutral center and a stable complement. -/
theorem exists_centerGraph [CompleteSpace E] [CompleteSpace F] :
    ∃ h : E →ᵇ F, LipschitzWith 1 h ∧ CenterGraph m h := by
  obtain ⟨h,hl,h0,reg,flat,inv,eqn⟩ := exists_dominatedGraph m.toDominatedModel
  exact ⟨h,hl,h0,reg,flat,inv,eqn⟩

/-- Two tangent graphs have the same value and derivative at zero, with
little-o difference in the base displacement. -/
theorem firstOrder_agreement {h₁ h₂ : E → F} (z₁ : h₁ 0 = 0) (z₂ : h₂ 0 = 0)
    (d₁ : HasFDerivAt h₁ (0 : E →L[ℝ] F) 0) (d₂ : HasFDerivAt h₂ (0 : E →L[ℝ] F) 0) :
    h₁ 0 = h₂ 0 ∧ fderiv ℝ h₁ 0 = fderiv ℝ h₂ 0 ∧
      (fun x => h₁ x - h₂ x) =o[𝓝 0] (fun x => x) := by
  exact ⟨z₁.trans z₂.symm,d₁.fderiv.trans d₂.fderiv.symm,by
    simpa [z₁,z₂] using (d₁.sub d₂).isLittleO⟩

/-- The flow in center coordinates induced by the invariant graph. -/
def reducedFlow {h : E → F} (g : CenterGraph m h) : Flow ℝ E where
  toFun t x := (m.flow t (x,h x)).1
  cont' := continuous_fst.comp (m.flow.cont'.comp (continuous_fst.prodMk
    (continuous_snd.prodMk (g.regular.continuous.comp continuous_snd))))
  map_zero' x := by simp
  map_add' s t x := by
    rw [m.flow.map_add]
    congr 2
    exact Prod.ext rfl ((g.invariant t (x,h x)).mpr rfl)

/-- The center coordinate evolves by the vector field restricted to the graph. -/
theorem reducedFlow_solves {h : E → F} (g : CenterGraph m h) (x : E) (t : ℝ) :
    HasDerivAt (reducedFlow m g · x)
      (velocity m (reducedFlow m g t x,h (reducedFlow m g t x))).1 t := by
  have eqn : m.flow t (x,h x) = (reducedFlow m g t x,h (reducedFlow m g t x)) :=
    Prod.ext rfl ((g.invariant t (x,h x)).mpr rfl)
  rw [← eqn]
  exact center_deriv m.toDominatedModel _ _

section Estimates

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {M : ModelAssumptions X Y}

/-- Quantitative center–stable splitting in real inner product coordinates.
The center generator is energy-neutral and the normal generator dissipates
energy at rate at least α. The cutoff Lipschitz constant is L. -/
structure RateAssumptions (M : ModelAssumptions X Y) where
  α : ℝ
  L : ℝ≥0
  neutral : ∀ x, ⟪x,M.center x⟫ = 0
  dissipative : ∀ v, ⟪v,M.stable v⟫ ≤ -α * ‖v‖^2
  lip : LipschitzWith L M.forcing
  small : 4 * (L : ℝ) < α

private theorem weighted_mono {f d : ℝ → ℝ} {a : ℝ} (hd : ∀ t, HasDerivAt f (d t) t)
    (bound : ∀ t, 0 ≤ d t + a*f t) : Monotone (fun t => Real.exp (a*t)*f t) := by
  have de (t : ℝ) := (((hasDerivAt_id t).const_mul a).exp).mul (hd t)
  apply monotone_of_deriv_nonneg (fun t => (de t).differentiableAt)
  intro t
  rw [(de t).deriv]
  simp only [id_eq,mul_one]
  nlinarith [mul_nonneg (Real.exp_pos (a*t)).le (bound t)]

private theorem force_distance (r : RateAssumptions M) (z v : X × Y) :
    ‖(M.forcing z).1 - (M.forcing v).1‖ ≤ r.L * dist z v ∧
    ‖(M.forcing z).2 - (M.forcing v).2‖ ≤ r.L * dist z v := by
  simpa only [← dist_eq_norm] using
    And.intro ((le_max_left _ _).trans (r.lip.dist_le_mul z v))
      ((le_max_right _ _).trans (r.lip.dist_le_mul z v))

/-- Defect in the infinitesimal invariance equation of a trial graph. -/
def graphResidual (M : ModelAssumptions X Y) (φ : X → Y) (x : X) : Y :=
  fderiv ℝ φ x (velocity M (x,φ x)).1 - (velocity M (x,φ x)).2

private theorem defect_energy (r : RateAssumptions M) (φ : X → Y) (z : X × Y)
    (op : ‖fderiv ℝ φ z.1‖ ≤ 1) :
    ⟪z.2-φ z.1,(velocity M z).2 - fderiv ℝ φ z.1 (velocity M z).1⟫ ≤
      -(r.α-2*r.L)*‖z.2-φ z.1‖^2 + ‖z.2-φ z.1‖*‖graphResidual M φ z.1‖ := by
  let v : X × Y := (z.1,φ z.1)
  let e := z.2-φ z.1
  let D := fderiv ℝ φ z.1
  have distv : dist z v = ‖e‖ := by change max (dist z.1 z.1) _ = _; simp [e,v,dist_eq_norm]
  have df := force_distance r z v
  rw [distv] at df
  let d := (M.forcing z).2 - (M.forcing v).2 - D ((M.forcing z).1 - (M.forcing v).1)
  have nd : ‖d‖ ≤ 2*r.L*‖e‖ := by
    apply (norm_sub_le ..).trans
    have dh := (D.le_opNorm ((M.forcing z).1 - (M.forcing v).1)).trans
      (mul_le_of_le_one_left (norm_nonneg _) op)
    linarith only [dh.trans df.1,df.2]
  have eqn : (velocity M z).2 - D (velocity M z).1 = M.stable e + d - graphResidual M φ z.1 := by
    dsimp [velocity,e,d,graphResidual,v,D]
    simp only [map_sub,map_add]
    abel
  change ⟪e,(velocity M z).2 - D (velocity M z).1⟫ ≤ _
  rw [eqn,inner_sub_right,inner_add_right]
  have hd := (real_inner_le_norm e d).trans (mul_le_mul_of_nonneg_left nd (norm_nonneg _))
  have hr := neg_le_of_abs_le (abs_real_inner_le_norm e (graphResidual M φ z.1))
  change _ ≤ -(r.α-2*r.L)*‖e‖^2 + ‖e‖*‖graphResidual M φ z.1‖
  linarith only [r.dissipative e,hd,hr]

private theorem normal_energy (r : RateAssumptions M) {h : X → Y}
    (g : CenterGraph M h) (hl : LipschitzWith 1 h) (z : X × Y) :
    ⟪z.2-h z.1,(velocity M z).2 - fderiv ℝ h z.1 (velocity M z).1⟫ ≤
      -(r.α-2*r.L)*‖z.2-h z.1‖^2 := by
  simpa [graphResidual,g.equation] using defect_energy r h z
    (by simpa using norm_fderiv_le_of_lipschitz ℝ hl (x₀ := z.1))

/-- All forward orbits approach the graph in the normal coordinate at rate α−2L. -/
theorem exponential_attraction (r : RateAssumptions M) {h : X → Y}
    (g : CenterGraph M h) (hl : LipschitzWith 1 h) (z : X × Y) (t : ℝ) (ht : 0 ≤ t) :
    ‖(M.flow t z).2 - h (M.flow t z).1‖ ≤ Real.exp (-(r.α-2*r.L)*t)*‖z.2-h z.1‖ := by
  let a := r.α-2*r.L
  let e (t : ℝ) := (M.flow t z).2 - h (M.flow t z).1
  let d (t : ℝ) := (velocity M (M.flow t z)).2 -
    fderiv ℝ h (M.flow t z).1 (velocity M (M.flow t z)).1
  have de (s : ℝ) : HasDerivAt e (d s) s := (normal_deriv M z s).sub
    (((g.regular.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt s (center_deriv M z s))
  have mono := weighted_mono (a := 2*a) (fun s => (de s).norm_sq.neg) (fun s => by
    have bd := normal_energy r g hl (M.flow s z)
    change 0 ≤ -(2*⟪e s,d s⟫)+2*a*(-‖e s‖^2)
    change ⟪e s,d s⟫ ≤ -a*‖e s‖^2 at bd
    linarith)
  have b := mono ht
  change Real.exp (2*a*0)*(-‖e 0‖^2) ≤ Real.exp (2*a*t)*(-‖e t‖^2) at b
  have pos := Real.exp_pos (-a*t)
  have cancel : Real.exp (2*a*t)*Real.exp (-a*t)^2 = 1 := by
    rw [sq,← Real.exp_add,← Real.exp_add,show 2*a*t+(-a*t+-a*t) = 0 by ring,Real.exp_zero]
  have bound := mul_le_mul_of_nonneg_right b (sq_nonneg (Real.exp (-a*t)))
  simp only [mul_zero,Real.exp_zero,one_mul] at bound
  have he : ‖e t‖ ≤ Real.exp (-a*t)*‖e 0‖ := by
    have cancel' := congrArg (fun b : ℝ => b*‖e t‖^2) cancel
    change Real.exp (2*a*t)*Real.exp (-a*t)^2*‖e t‖^2 = 1*‖e t‖^2 at cancel'
    nlinarith [mul_nonneg pos.le (norm_nonneg (e 0)),norm_nonneg (e t)]
  simpa [e,a] using he

private theorem center_energy (r : RateAssumptions M) {h : X → Y}
    (hl : LipschitzWith 1 h) (z : X × Y) (a : X) :
    -(r.L : ℝ)*‖z.1-a‖*(‖z.1-a‖+‖z.2-h z.1‖) ≤
      ⟪z.1-a,(velocity M z).1-(velocity M (a,h a)).1⟫ := by
  have dy : dist z.2 (h a) ≤ ‖z.1-a‖+‖z.2-h z.1‖ := by
    have lip : dist (h z.1) (h a) ≤ dist z.1 a := by simpa using hl.dist_le_mul z.1 a
    have H := (dist_triangle z.2 (h z.1) (h a)).trans (add_le_add_right lip (dist z.2 (h z.1)))
    simpa only [dist_eq_norm,add_comm] using H
  have bd : dist z (a,h a) ≤ ‖z.1-a‖+‖z.2-h z.1‖ :=
    max_le (by rw [dist_eq_norm]; exact le_add_of_nonneg_right (norm_nonneg _)) dy
  have df := (force_distance r z (a,h a)).1.trans (mul_le_mul_of_nonneg_left bd r.L.2)
  have H := neg_le_of_abs_le ((abs_real_inner_le_norm (z.1-a) _).trans
    (mul_le_mul_of_nonneg_left df (norm_nonneg _)))
  change _ ≤ ⟪_,(M.center z.1 + _) - (M.center a + _)⟫
  rw [add_sub_add_comm,← map_sub,inner_add_right,r.neutral,zero_add]
  linarith only [H]

private theorem terminal_tracking (r : RateAssumptions M) {h : X → Y} (g : CenterGraph M h)
    (hl : LipschitzWith 1 h) (z : X × Y) (a : X) {s T : ℝ} (hs : s ≤ T)
    (endpt : (M.flow T z).1 = reducedFlow M g T a) :
    ‖(M.flow s z).1 - reducedFlow M g s a‖ ≤ ‖(M.flow s z).2-h (M.flow s z).1‖ := by
  let w (t : ℝ) := M.flow t z
  let v (t : ℝ) := reducedFlow M g t a
  let b (t : ℝ) := (w t).1-v t
  let e (t : ℝ) := (w t).2-h (w t).1
  let db (t : ℝ) := (velocity M (w t)).1 - (velocity M (v t,h (v t))).1
  let de (t : ℝ) := (velocity M (w t)).2 - fderiv ℝ h (w t).1 (velocity M (w t)).1
  have hb (t : ℝ) : HasDerivAt b (db t) t :=
    (center_deriv M z t).sub (reducedFlow_solves M g a t)
  have he (t : ℝ) : HasDerivAt e (de t) t := (normal_deriv M z t).sub
    (((g.regular.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t (center_deriv M z t))
  have bound (t : ℝ) : 0 ≤ (2*⟪b t,db t⟫ - 2*⟪e t,de t⟫) +
      (3*(r.L : ℝ))*(‖b t‖^2-‖e t‖^2) := by
    have cb := center_energy r hl (w t) (v t)
    have eb := normal_energy r g hl (w t)
    change -(r.L : ℝ)*‖b t‖*(‖b t‖+‖e t‖) ≤ ⟪b t,db t⟫ at cb
    change ⟪e t,de t⟫ ≤ -(r.α-2*r.L)*‖e t‖^2 at eb
    have gap : 0 ≤ (r.α-4*(r.L : ℝ))*‖e t‖^2 :=
      mul_nonneg (sub_nonneg.mpr r.small.le) (sq_nonneg _)
    have sqb : 0 ≤ (r.L : ℝ)*(‖b t‖-‖e t‖)^2 := mul_nonneg r.L.2 (sq_nonneg _)
    linarith only [cb,eb,sqb,gap]
  have H := weighted_mono (fun t => (hb t).norm_sq.sub (he t).norm_sq) bound hs
  change Real.exp _*(‖b s‖^2-‖e s‖^2) ≤ Real.exp _*(‖b T‖^2-‖e T‖^2) at H
  have bz : b T = 0 := sub_eq_zero.mpr endpt
  have nonpos : ‖b s‖^2-‖e s‖^2 ≤ 0 := nonpos_of_mul_nonpos_right
    (H.trans (by
      rw [bz,norm_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by nlinarith [sq_nonneg ‖e T‖]))) (Real.exp_pos _)
  change ‖b s‖ ≤ ‖e s‖
  nlinarith [norm_nonneg (b s),norm_nonneg (e s)]

/-- A single reduced orbit tracks the center coordinate at every forward time.
The initial point of this orbit lies within the initial normal error. -/
theorem tracking [FiniteDimensional ℝ X] (r : RateAssumptions M) {h : X → Y}
    (g : CenterGraph M h) (hl : LipschitzWith 1 h) (z : X × Y) :
    ∃ a : X, ∀ t ≥ (0:ℝ), ‖(M.flow t z).1-reducedFlow M g t a‖ ≤
      ‖(M.flow t z).2-h (M.flow t z).1‖ := by
  let R := reducedFlow M g
  let a (n : ℕ) := R (-(n:ℝ)) (M.flow n z).1
  have finite (n : ℕ) {t : ℝ} (ht : t ≤ n) := terminal_tracking r g hl z (a n) ht
    (by simp [a,R,← Flow.map_add])
  have bd (n : ℕ) : a n ∈ Metric.closedBall z.1 ‖z.2-h z.1‖ := by
    simpa [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] using finite n (Nat.cast_nonneg n)
  obtain ⟨x,_,σ,hs,hx⟩ := (isCompact_closedBall _ _).tendsto_subseq bd
  refine ⟨x,fun t _ => ?_⟩
  have lim : Tendsto (fun j => ‖(M.flow t z).1 - R t (a (σ j))‖) atTop
      (𝓝 ‖(M.flow t z).1-R t x‖) :=
    (tendsto_const_nhds.sub ((R.continuous_toFun t).continuousAt.tendsto.comp hx)).norm
  exact le_of_tendsto lim (((tendsto_natCast_atTop_atTop.comp hs.tendsto_atTop).eventually
    (eventually_ge_atTop t)).mono fun j hj => finite (σ j) hj)

omit [InnerProductSpace ℝ X] [InnerProductSpace ℝ Y] in
private theorem graph_norm {h : X → Y} (hl : LipschitzWith 1 h) (hz : h 0 = 0) (x : X) :
    ‖h x‖ ≤ ‖x‖ := by simpa [hz] using hl.dist_le_mul x 0

private theorem comparison [FiniteDimensional ℝ X] (r : RateAssumptions M) {h : X → Y}
    (g : CenterGraph M h) (hl : LipschitzWith 1 h) (z : X × Y) :
    ∃ a : X, ‖a‖ ≤ 3*‖z‖ ∧ ∀ t ≥ (0:ℝ), ‖M.flow t z‖ ≤
      ‖reducedFlow M g t a‖ + Real.exp (-(r.α-2*r.L)*t)*(4*‖z‖) := by
  obtain ⟨a,ht⟩ := tracking r g hl z
  have ie : ‖z.2-h z.1‖ ≤ 2*‖z‖ := (norm_sub_le ..).trans
    (by linarith [norm_snd_le z,(graph_norm hl g.zero z.1).trans (norm_fst_le z)])
  have init := ht 0 le_rfl
  simp only [Flow.map_zero_apply] at init
  refine ⟨a,?_,fun t t0 => ?_⟩
  · have := norm_sub_le z.1 (z.1-a)
    rw [sub_sub_cancel] at this
    linarith [norm_fst_le z]
  · let w := M.flow t z
    let x := reducedFlow M g t a
    let B := Real.exp (-(r.α-2*r.L)*t)
    have err : ‖w.2-h w.1‖ ≤ B*(2*‖z‖) := (exponential_attraction r g hl z t t0).trans
      (mul_le_mul_of_nonneg_left ie (Real.exp_pos _).le)
    have dx : ‖w.1‖ ≤ ‖x‖ + ‖w.2-h w.1‖ := by
      have H := norm_add_le (w.1-x) x
      rw [sub_add_cancel] at H
      linarith [ht t t0]
    have dy := norm_add_le (w.2-h w.1) (h w.1)
    rw [sub_add_cancel] at dy
    change max ‖w.1‖ ‖w.2‖ ≤ ‖x‖ + B*(4*‖z‖)
    exact max_le (by linarith [norm_nonneg (w.2-h w.1)])
      (by linarith [graph_norm hl g.zero w.1])

/-- A neighborhood of the origin lies in the domain of attraction. -/
def LocallyAttracting {V : Type*} [NormedAddCommGroup V] (Φ : Flow ℝ V) : Prop :=
  ∃ δ > (0:ℝ), ∀ z, ‖z‖ < δ → Tendsto (Φ · z) atTop (𝓝 0)

/-- Lyapunov stability and local attraction are each equivalent for the
full and reduced equilibria. The stability equivalence also gives instability
by negation, and the conjunction gives asymptotic stability. -/
theorem reduction [FiniteDimensional ℝ X] (r : RateAssumptions M) {h : X → Y}
    (g : CenterGraph M h) (hl : LipschitzWith 1 h) :
    (LaSalle.StableAt M.flow 0 ↔ LaSalle.StableAt (reducedFlow M g) 0) ∧
    (LocallyAttracting M.flow ↔ LocallyAttracting (reducedFlow M g)) := by
  let R := reducedFlow M g
  have graph_bd (x : X) : ‖(x,h x)‖ = ‖x‖ := max_eq_left (graph_norm hl g.zero x)
  have gap : 0 < r.α-2*(r.L : ℝ) := by linarith only [r.small,show 0 ≤ (r.L : ℝ) from r.L.2]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro H ε hε
    obtain ⟨δ,hδ,bd⟩ := H ε hε
    refine ⟨δ,hδ,fun x hx t ht => ?_⟩
    simp only [dist_zero_right] at *
    exact (norm_fst_le _).trans_lt (bd (x,h x) (by rwa [graph_bd]) t ht)
  · intro H ε hε
    obtain ⟨δ,hδ,bd⟩ := H (ε/2) (half_pos hε)
    refine ⟨min (δ/3) (ε/8),lt_min (by positivity) (by positivity),fun z hz t ht => ?_⟩
    simp only [dist_zero_right] at *
    obtain ⟨a,ha,cmp⟩ := comparison r g hl z
    have small := lt_min_iff.mp hz
    have red := bd a (by linarith [small.1]) t ht
    have b : Real.exp (-(r.α-2*r.L)*t) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr gap.le) ht)
    linarith [cmp t ht,mul_le_mul_of_nonneg_right b (show 0 ≤ 4*‖z‖ by positivity),small.2]
  · rintro ⟨δ,hδ,H⟩
    exact ⟨δ,hδ,fun x hx => (continuous_fst.tendsto (0 : X × Y)).comp
      (H (x,h x) (by rwa [graph_bd]))⟩
  · rintro ⟨δ,hδ,H⟩
    refine ⟨δ/3,by positivity,fun z hz => ?_⟩
    obtain ⟨a,ha,cmp⟩ := comparison r g hl z
    have red := (H a (by linarith)).norm
    have ex := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop gap)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun t => norm_nonneg (M.flow t z))
      ((eventually_ge_atTop 0).mono (fun t ht => cmp t ht))
    simpa only [Function.comp_def,neg_mul,id_eq,norm_zero,zero_mul,add_zero] using red.add (ex.mul_const (4*‖z‖))

/-- Carr's approximation estimate. A C¹ trial graph with vanishing first
jet and invariance defect of order p differs from the center graph by
order p. Only the germ of the defect enters the estimate. -/
theorem carr_approximation [FiniteDimensional ℝ X] (r : RateAssumptions M) {h : X → Y}
    (g : CenterGraph M h) (hl : LipschitzWith 1 h) (φ : X → Y) (reg : ContDiff ℝ 1 φ)
    (φ0 : φ 0 = 0) (flat : HasFDerivAt φ (0 : X →L[ℝ] Y) 0) (p : ℕ) (hp : 2 ≤ p)
    (res : graphResidual M φ =O[𝓝 0] (fun x => ‖x‖^p)) :
    (fun x => h x-φ x) =O[𝓝 0] (fun x => ‖x‖^p) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  let a := r.α-2*(r.L : ℝ)
  have ha : 0 < a := by dsimp [a]; linarith only [r.small,show 0 ≤ (r.L : ℝ) from r.L.2]
  let β := a/(2*((n:ℝ)+1))
  have hβ : 0 < β := by dsimp [β]; positivity
  have rate : ((n:ℝ)+1)*β = a/2 := by dsimp [β]; field_simp
  obtain ⟨K,hK,hr⟩ := isBigO_iff'.mp res
  let e (x : X) := h x-φ x
  let V (x : X) := (velocity M (x,h x)).1
  have cn : Continuous (fun x => ‖e x‖) := (g.regular.continuous.sub reg.continuous).norm
  have cf : ContinuousAt (fun x => ‖fderiv ℝ φ x‖) 0 :=
    (reg.continuous_fderiv one_ne_zero).norm.continuousAt
  have op := cf.eventually_lt_const (show ‖fderiv ℝ φ 0‖ < 1 by simp [flat.fderiv])
  have little : M.forcing =o[𝓝 0] (fun z => z) := by
    simpa [M.forcing_zero] using M.forcing_flat.isLittleO
  have lift : Tendsto (fun x => (x,h x)) (𝓝 0) (𝓝 0) := by
    change Tendsto _ _ (𝓝 ((0:X),(0:Y)))
    simpa [g.zero] using (tendsto_id (x := 𝓝 (0:X))).prodMk_nhds g.regular.continuous.continuousAt.tendsto
  have loc := (op.and hr).and (lift.eventually (isLittleO_iff.mp little hβ))
  obtain ⟨δ,hδ,bd⟩ := Metric.eventually_nhds_iff.mp loc
  let R := δ/2
  have hR : 0 < R := half_pos hδ
  let S := Metric.closedBall (0:X) R
  have compact : IsCompact S := isCompact_closedBall _ _
  have ne : S.Nonempty := ⟨0,Metric.mem_closedBall_self hR.le⟩
  obtain ⟨y,_,ymax⟩ := compact.exists_isMaxOn ne cn.continuousOn
  let C := max (‖e y‖/R^(n+1)) (2*K/a) + 1
  have Cpos : 0 < C := by
    exact add_pos_of_nonneg_of_pos ((div_nonneg (norm_nonneg _) (pow_nonneg hR.le _)).trans
      (le_max_left _ _)) zero_lt_one
  have edge : ‖e y‖ ≤ C*R^(n+1) := (div_le_iff₀ (pow_pos hR _)).mp
    ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  have absorb : K ≤ a/2*C := by
    have H : 2*K/a ≤ C := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
    linarith only [(div_le_iff₀ ha).mp H]
  let W (x : X) := ‖e x‖^2 - C^2*(‖x‖^2)^(n+1)
  have cw : Continuous W := by
    unfold W
    fun_prop
  obtain ⟨x,hx,hmax⟩ := compact.exists_isMaxOn ne cw.continuousOn
  have weight (z : X) : C^2*(‖z‖^2)^(n+1) = (C*‖z‖^(n+1))^2 := by ring
  have max_nonpos : W x ≤ 0 := by
    by_contra! positive
    by_cases zero : x = 0
    · simp [zero,W,e,g.zero,φ0] at positive
    have exceeds : C*‖x‖^(n+1) < ‖e x‖ := by
      change 0 < ‖e x‖^2-_ at positive
      rw [weight] at positive
      nlinarith [norm_nonneg (e x),show 0 ≤ C*‖x‖^(n+1) by positivity]
    have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx
    have interior : ‖x‖ < R := lt_of_le_of_ne hxR (by
      intro eqn
      exact (not_lt_of_ge ((ymax hx).trans edge)) (eqn ▸ exceeds))
    have data := bd (y := x) (show dist x 0 < δ by rw [dist_zero_right]; exact interior.trans (half_lt_self hδ))
    have smallF : ‖M.forcing (x,h x)‖ ≤ β*‖x‖ := by
      simpa only [Prod.norm_def,max_eq_left (graph_norm hl g.zero x)] using data.2
    have radial : -β*‖x‖^2 ≤ ⟪x,V x⟫ := by
      change _ ≤ ⟪x,M.center x + _⟫
      rw [inner_add_right,r.neutral,zero_add]
      have H := neg_le_of_abs_le ((abs_real_inner_le_norm x (M.forcing (x,h x)).1).trans
        (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans smallF) (norm_nonneg _)))
      linarith only [H]
    let d := (velocity M (x,h x)).2 - fderiv ℝ φ x (V x)
    have energy := defect_energy r φ (x,h x) data.1.1.le
    change ⟪e x,d⟫ ≤ -a*‖e x‖^2 + ‖e x‖*‖graphResidual M φ x‖ at energy
    have residual : ‖graphResidual M φ x‖ ≤ K*‖x‖^(n+1) := by simpa using data.1.2
    have epos : 0 < ‖e x‖ := (show 0 ≤ C*‖x‖^(n+1) by positivity).trans_lt exceeds
    have force : ‖graphResidual M φ x‖ < a/2*‖e x‖ := calc
      _ ≤ K*‖x‖^(n+1) := residual
      _ ≤ (a/2*C)*‖x‖^(n+1) := mul_le_mul_of_nonneg_right absorb (by positivity)
      _ < a/2*‖e x‖ := by rw [mul_assoc]; exact mul_lt_mul_of_pos_left exceeds (half_pos ha)
    have upper : ⟪e x,d⟫ < -(a/2)*‖e x‖^2 := by
      linarith only [energy,mul_lt_mul_of_pos_left force epos]
    let path (t : ℝ) := x+t • V x
    have path0 : path 0 = x := by simp [path]
    have dp : HasDerivAt path (V x) 0 := by
      simpa [path] using ((hasDerivAt_id (0:ℝ)).smul_const (V x)).const_add x
    have de : HasDerivAt (e ∘ path) d 0 := by
      have H := (((g.regular.differentiable one_ne_zero (path 0)).hasFDerivAt).sub
        ((reg.differentiable one_ne_zero _).hasFDerivAt)).comp_hasDerivAt 0 dp
      simpa [e,d,sub_apply,path0,V,g.equation,Function.comp_def] using H
    have dw := de.norm_sq.sub (((dp.norm_sq.pow (n+1)).const_mul (C^2)))
    have maximum : IsLocalMax (W ∘ path) 0 := by
      apply IsLocalMax.comp_continuous _ dp.continuousAt
      rw [path0]
      exact hmax.isLocalMax (Metric.closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr interior))
    have eqn := maximum.hasDerivAt_eq_zero dw
    change 2*⟪e (path 0),d⟫ - C^2*((↑(n+1) : ℝ)*(‖path 0‖^2)^((n+1)-1)*(2*⟪path 0,V x⟫)) = 0 at eqn
    simp only [path0,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at eqn
    have lower := mul_le_mul_of_nonneg_left radial
      (show 0 ≤ C^2*((n:ℝ)+1)*(‖x‖^2)^n by positivity)
    have idw : C^2*((n:ℝ)+1)*(‖x‖^2)^n*(-β*‖x‖^2) = -(a/2)*(C*‖x‖^(n+1))^2 := by
      rw [← rate,pow_succ]; ring
    rw [idw] at lower
    have lt := mul_lt_mul_of_pos_left (sq_lt_sq' (by linarith only [epos,show 0 ≤ C*‖x‖^(n+1) by positivity]) exceeds)
      (half_pos ha)
    linarith only [lower,eqn,lt,upper]
  apply IsBigO.of_bound C
  filter_upwards [Metric.closedBall_mem_nhds (0:X) hR] with z hz
  have le := (hmax hz).trans max_nonpos
  change ‖e z‖^2 - C^2*(‖z‖^2)^(n+1) ≤ 0 at le
  rw [weight] at le
  have res' : ‖e z‖ ≤ C*‖z‖^(n+1) := by
    nlinarith [norm_nonneg (e z),show 0 ≤ C*‖z‖^(n+1) by positivity]
  simpa [e] using res'

/-- Center manifold and reduction directly for the cutoff ODE. The same
graph satisfies the invariance PDE, the forward normal error estimate and
both stability equivalences. -/
theorem ode_centerManifold [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (o : ODEAssumptions X Y) (r : RateAssumptions o.model) :
    ∃ (h : X →ᵇ Y) (g : CenterGraph o.model h), LipschitzWith 1 h ∧
      (∀ z t, 0 ≤ t → ‖(o.flow t z).2 - h (o.flow t z).1‖ ≤
        Real.exp (-(r.α-2*r.L)*t)*‖z.2-h z.1‖) ∧
      (LaSalle.StableAt o.flow 0 ↔ LaSalle.StableAt (reducedFlow o.model g) 0) ∧
      (LocallyAttracting o.flow ↔ LocallyAttracting (reducedFlow o.model g)) := by
  obtain ⟨h,hl,g⟩ := exists_centerGraph o.model
  exact ⟨h,g,hl,exponential_attraction r g hl,reduction r g hl⟩

end Estimates

section Planar

/-- The smooth flat graph for the planar ODE with velocities `-x²` and `-y`.
Its nonzero branch lies on the positive half-axis. -/
def flatGraph (c x : ℝ) : ℝ := c * expNegInvGlue x

/-- The zero extension on x ≤ 0 supplied by `expNegInvGlue` makes the graph
globally smooth and tangent to the horizontal axis at zero. -/
theorem flatGraph_smooth (c : ℝ) :
    ContDiff ℝ ∞ (flatGraph c) ∧ flatGraph c 0 = 0 ∧ HasDerivAt (flatGraph c) 0 0 := by
  refine ⟨by unfold flatGraph; fun_prop,by simp [flatGraph],?_⟩
  simpa [flatGraph] using!
    ((expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 0).const_mul c)

/-- Pointwise invariance PDE for the smooth flat family, including the junction. -/
theorem flatGraph_equation (c x : ℝ) : deriv (flatGraph c) x * (-x^2) = -flatGraph c x := by
  have d : HasDerivAt (flatGraph c) (c*(x⁻¹^2*expNegInvGlue x)) x := by
    simpa [flatGraph] using! (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x).const_mul c
  rw [d.deriv]
  rcases eq_or_ne x 0 with rfl | hx
  · simp [flatGraph]
  · unfold flatGraph
    field_simp

/-- Exact solution through `(x,y)` on its maximal interval `1+t*x > 0`. -/
def planarOrbit (x y t : ℝ) : ℝ × ℝ := (x / (1+t*x), Real.exp (-t)*y)

theorem planarOrbit_solves (x y t : ℝ) (ht : 0 < 1+t*x) :
    HasDerivAt (planarOrbit x y) (-((planarOrbit x y t).1)^2,-(planarOrbit x y t).2) t := by
  have dx := (hasDerivAt_const t x).div (((hasDerivAt_id t).mul_const x).const_add 1) ht.ne'
  have dy := ((hasDerivAt_neg t).exp).mul_const y
  apply HasDerivAt.prodMk
  · convert dx using 1
    · rfl
    change -(x / (1+t*x))^2 = _
    simp [sq, div_mul_div_comm, neg_div]
  · simpa [planarOrbit] using dy

/-- Exact invariance in both time directions throughout the solution interval. -/
theorem flatGraph_invariant (c x y t : ℝ) (ht : 0 < 1+t*x) :
    (planarOrbit x y t).2 = flatGraph c (planarOrbit x y t).1 ↔ y = flatGraph c x := by
  have eqn : flatGraph c (x / (1+t*x)) = Real.exp (-t) * flatGraph c x := by
    rcases le_or_gt x 0 with hx | hx
    · simp [flatGraph,expNegInvGlue.zero_of_nonpos hx,
        expNegInvGlue.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx ht.le)]
    · have he : -(x / (1+t*x))⁻¹ = -t + -x⁻¹ := by field_simp; ring
      simp only [flatGraph,expNegInvGlue,ite_eq_right hx.not_ge,ite_eq_right (div_pos hx ht).not_ge,he,Real.exp_add]
      ring
  change Real.exp (-t)*y = flatGraph c (x / (1+t*x)) ↔ _
  rw [eqn,mul_right_inj' (Real.exp_pos _).ne']

/-- Graph membership is preserved and reflected throughout the interval
of the rational solution, including for negative time. -/
theorem flatGraph_two_sided_invariant (c x y t : ℝ) (ht : 0 < 1+t*x) :
    Real.exp (-t)*y = flatGraph c (x/(1+t*x)) ↔ y = flatGraph c x :=
  flatGraph_invariant c x y t ht

/-- Distinct parameters give distinct graph germs at zero. -/
theorem flatGraph_distinct {a b : ℝ} (hab : a ≠ b) :
    ¬ flatGraph a =ᶠ[𝓝 0] flatGraph b := by
  intro h
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp h
  have hpos : 0 < r/2 := half_pos hr
  have eq := he (y := r/2) (by simpa [abs_of_pos hr] using half_lt_self hr)
  exact hab (mul_right_cancel₀ (expNegInvGlue.pos_of_pos hpos).ne' eq)

/-- On x < 0 the reflected graph is c exp(1/x). It solves
(−x²)h′ = +h for x′ = +x², y′ = −y. For x′ = −x², y′ = −y only the
zero member of this reflected family is invariant, as evaluation at −1 shows. -/
theorem reflected_graph_fails {c : ℝ} (hc : c ≠ 0) :
    deriv (fun x => flatGraph c (-x)) (-1) * (-(-1:ℝ)^2) ≠ -flatGraph c 1 := by
  have d : HasDerivAt (flatGraph c) (flatGraph c 1) 1 := by
    simpa [flatGraph] using! ((expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 1).const_mul c)
  have d' := (by simpa using d : HasDerivAt (flatGraph c) (flatGraph c 1) (-(-1:ℝ))).scomp
    (-1) (hasDerivAt_neg (-1:ℝ))
  have ne : flatGraph c 1 ≠ 0 := mul_ne_zero hc (expNegInvGlue.pos_of_pos zero_lt_one).ne'
  change deriv ((flatGraph c) ∘ fun x : ℝ => -x) (-1) * _ ≠ _
  rw [d'.deriv]
  simp only [smul_eq_mul,neg_one_mul,even_two.neg_pow,one_pow,neg_mul_neg,mul_one]
  exact fun eq => ne (by linarith)

/-- The invariance residual of the trial graph `x²` for `x'=xy, y'=-y+x²`. -/
theorem quadratic_residual :
    (fun x : ℝ => deriv (fun u : ℝ => u^2) x * (x*x^2) - (-x^2+x^2))
      =O[𝓝 0] (fun x => x^4) := by
  have d (x : ℝ) : deriv (fun u : ℝ => u^2) x = 2*x := by simp
  simpa only [d,show (fun x : ℝ => 2*x*(x*x^2)-(-x^2+x^2)) = fun x => 2*x^4 from
    funext fun x => by ring] using (isBigO_refl (fun x : ℝ => x^4) (𝓝 0)).const_mul_left (2:ℝ)

private theorem cubic_instability (Φ : Flow ℝ ℝ) (V : ℝ → ℝ)
    (ode : ∀ x t, HasDerivAt (Φ · x) (V (Φ t x)) t)
    (cubic : (fun x => V x-x^3) =O[𝓝 0] (fun x : ℝ => x^5)) : ¬ LaSalle.StableAt Φ 0 := by
  obtain ⟨K,hK,err⟩ := isBigO_iff'.mp cubic
  have cont : Continuous (fun x : ℝ => K*x^2) := by fun_prop
  have small := cont.continuousAt (x := 0) |>.eventually_lt_const (by norm_num : K*(0:ℝ)^2 < 1/2)
  have outward : ∀ᶠ x in 𝓝 (0:ℝ), x^4 ≤ 2*x*V x := by
    filter_upwards [err,small] with x hx hsmall
    have he : |x*(V x-x^3)| ≤ x^4/2 := calc
      _ = |x| *|V x-x^3| := abs_mul ..
      _ ≤ |x| *(K*|x|^5) := mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hx) (abs_nonneg x)
      _ = (K*x^2)*x^4 := by rw [show |x| *(K*|x|^5) = K*|x|^6 by ring, ← abs_pow,abs_of_nonneg (by positivity : 0 ≤ x^6)]; ring
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hsmall.le (show 0 ≤ x^4 by positivity)]
    linarith only [abs_le.mp he |>.1]
  obtain ⟨ε,hε,bd⟩ := Metric.eventually_nhds_iff.mp outward
  intro stable
  obtain ⟨δ,hδ,hs⟩ := stable ε hε
  let v := δ/2
  have hv : 0 < v := half_pos hδ
  have near (t : ℝ) (ht : 0 ≤ t) := hs v (by
    rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos hv]
    exact half_lt_self hδ) t ht
  let u (t : ℝ) := Φ t v
  have der (t : ℝ) : HasDerivAt (fun s => u s^2) (2*u t*V (u t)) t := by
    simpa [u] using! (ode v t).pow 2
  have mono : MonotoneOn (fun s => u s^2) (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun t _ => (der t).continuousAt.continuousWithinAt) (fun t _ => (der t).hasDerivWithinAt)
    (fun t ht => (show 0 ≤ u t^4 by positivity).trans (bd (near t (interior_subset ht))))
  have growth (t : ℝ) (ht : 0 ≤ t) : v^4 ≤ 2*u t*V (u t) := by
    have H := mono (show (0:ℝ) ∈ Ici 0 by simp) ht ht
    have H' : v^2 ≤ u t^2 := by simpa [u] using H
    exact (by nlinarith only [sq_le_sq' (by nlinarith [sq_nonneg v,sq_nonneg (u t)]) H'] :
      v^4 ≤ u t^4).trans (bd (near t ht))
  have dd (t : ℝ) := (der t).sub ((hasDerivAt_id t).const_mul (v^4))
  have linear : MonotoneOn (fun s => u s^2-v^4*s) (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun t _ => (dd t).continuousAt.continuousWithinAt) (fun t _ => (dd t).hasDerivWithinAt)
    (fun t ht => by simpa using sub_nonneg.mpr (growth t (interior_subset ht)))
  let T := ε^2/v^4
  have posT : 0 ≤ T := by dsimp [T]; positivity
  have endpt := linear (show (0:ℝ) ∈ Ici 0 by simp) posT posT
  have H : |u T| < ε := by simpa [Real.norm_eq_abs,u] using near T posT
  have cancel : v^4*T = ε^2 := by dsimp [T]; field_simp [hv.ne']
  change u 0^2-v^4*0 ≤ u T^2-v^4*T at endpt
  rw [cancel,show u 0 = v from Φ.map_zero_apply v] at endpt
  nlinarith [sq_lt_sq' (abs_lt.mp H).1 (abs_lt.mp H).2,sq_pos_of_pos hv]

/-- For a cutoff agreeing locally with x′ = xy, y′ = −y+x², the center
graph has quartic error about x² and the reduced cubic has quintic error.
Both the reduced and full equilibria are unstable. -/
theorem quadratic_reduction (M : ModelAssumptions ℝ ℝ) (r : RateAssumptions M)
    (localField : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), velocity M z = (z.1*z.2,-z.2+z.1^2)) :
    ∃ (h : ℝ →ᵇ ℝ) (g : CenterGraph M h),
      ((fun x => h x-x^2) =O[𝓝 0] (fun x : ℝ => x^4)) ∧
      ((fun x => (velocity M (x,h x)).1-x^3) =O[𝓝 0] (fun x : ℝ => x^5)) ∧
      ¬ LaSalle.StableAt (reducedFlow M g) 0 ∧ ¬ LaSalle.StableAt M.flow 0 := by
  obtain ⟨h,hl,g⟩ := exists_centerGraph M
  let φ (x : ℝ) := x^2
  have phi0 : φ 0 = 0 := by norm_num [φ]
  have along {f : ℝ → ℝ} (cf : Continuous f) (f0 : f 0 = 0) :
      ∀ᶠ x in 𝓝 0, velocity M (x,f x) = (x*f x,-f x+x^2) := by
    have H := (continuous_id.prodMk cf).continuousAt (x := 0) |>.tendsto
    rw [show (id (0:ℝ),f 0) = 0 by exact Prod.ext rfl f0] at H
    exact H.eventually localField
  have correct := along (f := φ) (by unfold φ; fun_prop) phi0
  have res : graphResidual M φ =O[𝓝 0] (fun x : ℝ => x^4) := quadratic_residual.congr' (by
    filter_upwards [correct] with x hx
    simp [graphResidual,hx,φ,smul_eq_mul,mul_comm]) .rfl
  have flat : HasDerivAt φ 0 0 := by simpa [φ] using! (hasDerivAt_id (0:ℝ)).pow 2
  have order := carr_approximation r g hl φ (by unfold φ; fun_prop) phi0
    (by simpa using flat.hasFDerivAt) 4 (by decide) (by simpa only [← norm_pow] using res.norm_right)
  have approx : (fun x => h x-x^2) =O[𝓝 0] (fun x : ℝ => x^4) := by
    exact (show (fun x => h x-x^2) =O[𝓝 0] (fun x : ℝ => ‖x^4‖) by simpa only [norm_pow] using order).of_norm_right
  have cubic := ((isBigO_refl (fun x : ℝ => x) (𝓝 0)).mul approx).congr'
    (g₂ := fun x : ℝ => x^5) (f₂ := fun x => (velocity M (x,h x)).1-x^3) (by
      filter_upwards [along h.continuous g.zero] with x hx
      rw [hx]; dsimp; ring) (Eventually.of_forall fun x => by dsimp; ring)
  have unstable := cubic_instability _ _ (reducedFlow_solves M g) cubic
  exact ⟨h,g,approx,cubic,unstable,fun stable => unstable ((reduction r g hl).1.mp stable)⟩

/-- An explicit polynomial graph for a second, triangular center–stable
system. The normal displacement from this graph satisfies e′ = −e. -/
def polynomialGraph (x : ℝ) := x^2+x^4

def triangularField (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1^3,(2*z.1+4*z.1^3)*z.1^3-(z.2-polynomialGraph z.1))

private theorem polynomialGraph_deriv (x : ℝ) :
    HasDerivAt polynomialGraph (2*x+4*x^3) x := by
  simpa [polynomialGraph] using! ((hasDerivAt_id x).pow 2).add ((hasDerivAt_id x).pow 4)

/-- For the triangular field the error of the quadratic trial graph is
exactly x⁴, its residual is −x⁴−4x⁶, and the exact reduced velocity is x³. -/
theorem triangular_approximation (x : ℝ) :
    HasDerivAt polynomialGraph 0 0 ∧ polynomialGraph 0 = 0 ∧
    polynomialGraph x-x^2 = x^4 ∧
    deriv (fun z : ℝ => z^2) x * (triangularField (x,x^2)).1-(triangularField (x,x^2)).2 =
      -x^4-4*x^6 ∧ (triangularField (x,polynomialGraph x)).1 = x^3 := by
  refine ⟨by simpa using polynomialGraph_deriv 0,by norm_num [polynomialGraph],
    by simp [polynomialGraph],?_,rfl⟩
  simp [triangularField,polynomialGraph]
  ring

/-- The exact local flow of the triangular field on 1−2tx² > 0. -/
def triangularOrbit (x y t : ℝ) : ℝ × ℝ :=
  let u := x / Real.sqrt (1-2*t*x^2)
  (u,polynomialGraph u + Real.exp (-t)*(y-polynomialGraph x))

theorem triangularOrbit_solves (x y t : ℝ) (ht : 0 < 1-2*t*x^2) :
    HasDerivAt (triangularOrbit x y) (triangularField (triangularOrbit x y t)) t ∧
    ((triangularOrbit x y t).2 = polynomialGraph (triangularOrbit x y t).1 ↔
      y = polynomialGraph x) := by
  let u (s : ℝ) := x / Real.sqrt (1-2*s*x^2)
  have d := ((hasDerivAt_const t (1:ℝ)).sub (((hasDerivAt_id t).const_mul 2).mul_const (x^2)))
  have root := (Real.hasDerivAt_sqrt ht.ne').comp t d
  have dx : HasDerivAt u (u t^3) t := by
    convert (hasDerivAt_const t x).div root (Real.sqrt_pos.mpr ht).ne' using 1
    · rfl
    · dsimp [u]; field_simp; ring
  have dy := ((polynomialGraph_deriv (u t)).comp t dx).add
    (((hasDerivAt_neg t).exp).mul_const (y-polynomialGraph x))
  refine ⟨dx.prodMk ?_,?_⟩
  · convert dy using 1
    · rfl
    change (2*u t+4*(u t)^3)*(u t)^3-((polynomialGraph (u t)+Real.exp (-t)*(y-polynomialGraph x))-polynomialGraph (u t)) = _
    ring
  · change polynomialGraph (u t) + Real.exp (-t)*(y-polynomialGraph x) = polynomialGraph (u t) ↔ _
    simp [(Real.exp_pos (-t)).ne',sub_eq_zero]

/-- Arbitrarily small initial graph points reach center coordinate 1 in
finite positive time, while remaining in the exact solution interval. -/
theorem triangular_escape (δ : ℝ) (hδ : 0 < δ) :
    ∃ x T : ℝ, 0 < x ∧ ‖(x,polynomialGraph x)‖ < δ ∧ 0 < T ∧
      (∀ s ∈ Icc 0 T, 0 < 1-2*s*x^2) ∧
      triangularOrbit x (polynomialGraph x) 0 = (x,polynomialGraph x) ∧
      (triangularOrbit x (polynomialGraph x) T).1 = 1 := by
  have near : ∀ᶠ x in 𝓝 (0:ℝ), ‖(x,polynomialGraph x)‖ < δ :=
    (show Continuous (fun x : ℝ => ‖(x,polynomialGraph x)‖) by unfold polynomialGraph; fun_prop).continuousAt.eventually_lt_const
      (by simpa [polynomialGraph] using hδ)
  have pos : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨x,hx,small,hx1⟩ := (pos.and
    ((near.and (gt_mem_nhds zero_lt_one)).filter_mono nhdsWithin_le_nhds)).exists
  change 0 < x at hx
  let T := (1-x^2)/(2*x^2)
  have sq : x^2 < 1 := by nlinarith [mul_pos hx (sub_pos.mpr hx1)]
  have eqn : 1-2*T*x^2 = x^2 := by dsimp [T]; field_simp [hx.ne']; ring
  refine ⟨x,T,hx,small,div_pos (sub_pos.mpr sq) (by positivity),fun s hs => ?_,?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right hs.2 (sq_nonneg x),sq_pos_of_pos hx]
  · simp [triangularOrbit]
  · change x / Real.sqrt (1-2*T*x^2) = 1
    rw [eqn,Real.sqrt_sq hx.le,div_self hx.ne']

end Planar

/-- A positive real multiplier of the center time-one block must equal
one. In particular neither exp(1) nor exp(−1) can occur on a center line. -/
theorem center_positive_multiplier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : E →L[ℝ] E} (growth : SubexponentialCenter B) {v : E} (hv : v ≠ 0)
    {μ : ℝ} (hμ : 0 < μ) (eigen : B v = μ • v) : μ = 1 := by
  obtain ⟨A,rfl,subexp⟩ := growth
  change A v = μ • v at eigen
  have bound (D : E ≃L[ℝ] E) {a : ℝ} (ha : 1 < a) (eqn : D v = a • v)
      (est : ∀ ε > (0:ℝ), ∃ C > (0:ℝ), ∀ n : ℕ, ‖D^[n] v‖ ≤ C*Real.exp (ε*n)*‖v‖) : False := by
    let ε := Real.log a / 2
    have pos : 0 < ε := half_pos (Real.log_pos ha)
    obtain ⟨C,_,bd⟩ := est ε pos
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C (Real.one_lt_exp_iff.mpr pos)
    have iter (j : ℕ) : D^[j] v = a^j • v := by
      induction j with
      | zero => simp
      | succ j ih => rw [iterate_succ_apply',ih,map_smul,eqn,smul_smul,pow_succ]
    have e := bd n
    rw [iter,norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos (zero_lt_one.trans ha) n),
      mul_le_mul_iff_left₀ (norm_pos_iff.mpr hv)] at e
    have repr : a = Real.exp ε * Real.exp ε := by
      rw [← Real.exp_add,show ε+ε = Real.log a by dsimp [ε]; ring,Real.exp_log (zero_lt_one.trans ha)]
    rw [repr,mul_pow, mul_comm ε (n:ℝ), Real.exp_nat_mul] at e
    exact hn.not_ge ((mul_le_mul_iff_left₀ (pow_pos (Real.exp_pos _) n)).mp e)
  rcases lt_trichotomy μ 1 with h | eq | h
  · have inv : A.symm v = μ⁻¹ • v := A.injective (by simp [map_smul,eigen,smul_smul,hμ.ne'])
    exact False.elim (bound A.symm (one_lt_inv_iff₀.mpr ⟨hμ,h⟩) inv (fun ε he => by
      obtain ⟨C,hC,bd⟩ := subexp ε he
      exact ⟨C,hC,fun n => (bd n v).2⟩))
  · exact eq
  · exact False.elim (bound A h eigen (fun ε he => by
      obtain ⟨C,hC,bd⟩ := subexp ε he
      exact ⟨C,hC,fun n => (bd n v).1⟩))

/-- Lyapunov stability together with attraction of a neighborhood of zero. -/
def AsymptoticallyStable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Φ : Flow ℝ V) : Prop := LaSalle.StableAt Φ 0 ∧ LocallyAttracting Φ

theorem asymptoticallyStable_reduction {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] {M : ModelAssumptions X Y} (r : RateAssumptions M)
    {h : X → Y} (g : CenterGraph M h) (hl : LipschitzWith 1 h) :
    AsymptoticallyStable M.flow ↔ AsymptoticallyStable (reducedFlow M g) :=
  and_congr (reduction r g hl).1 (reduction r g hl).2

/-- An original solution segment inside the cutoff ball follows the cutoff
orbit there. Graph membership at its endpoints is equivalent. -/
theorem local_cutoff_pullback {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (o : ODEAssumptions E F)
    {h : E → F} (g : CenterGraph o.model h) (original : E × F → E × F)
    {ρ : ℝ} (_hρ : 0 < ρ) (agree : ∀ z, ‖z‖ ≤ ρ → original z = velocity o.model z)
    {T : ℝ} (p : ℝ → E × F) (cont : ContinuousOn p (Icc 0 T))
    (sol : ∀ t ∈ Ico 0 T, HasDerivWithinAt p (original (p t)) (Ici t) t)
    (inside : ∀ t ∈ Icc 0 T, ‖p t‖ ≤ ρ) :
    ∀ t ∈ Icc 0 T, p t = o.flow t (p 0) ∧ ((p t).2 = h (p t).1 ↔ (p 0).2 = h (p 0).1) := by
  let A := o.center.prodMap o.stable
  have lip := A.lipschitzWith.add o.lip
  have eqn := ODE_solution_unique (v := fun _ => fun z => A z + o.forcing z)
    (fun _ => lip) cont (fun t ht => by
      have v := sol t ht
      rw [agree _ (inside t (Ico_subset_Icc_self ht))] at v
      exact v)
    (HasDerivAt.continuousOn fun t _ => o.ode (p 0) t)
    (fun t _ => (o.ode (p 0) t).hasDerivWithinAt) (o.flow.map_zero_apply _).symm
  intro t ht
  exact ⟨eqn ht, eqn ht ▸ g.invariant t (p 0)⟩

/-- The planar linear cutoff system x′ = 0, y′ = −y. -/
def linearExample : ODEAssumptions ℝ ℝ := by
  let I := ContinuousLinearMap.id ℝ ℝ
  let N : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ
    (Units.mk0 (Real.exp 1) (Real.exp_pos 1).ne')
  let Φ : Flow ℝ (ℝ × ℝ) :=
    { toFun := fun t z => (z.1, Real.exp (-t) * z.2)
      cont' := by fun_prop
      map_zero' := by simp
      map_add' := by intros; simp [Real.exp_add]; ring }
  refine { flow := Φ, fixed := by simp [Φ], smooth := ?_, center := 0, stable := -I,
           forcing := 0, forcing_zero := rfl, forcing_flat := hasFDerivAt_const _ _,
           L := 0, lip := LipschitzWith.const 0, ode := ?_,
           linearBack := fun t => I.prodMap (Real.exp t • I),
           linear_zero := ?_, linear_ode := ?_, baseBlock := I, normalBlock := N,
           endpoint := ?_, s := 1, u := ⟨Real.exp (-1), (Real.exp_pos _).le⟩, k := 0,
           base_bound := ?_, normal_bound := ?_, center_growth := ?_, perturbation_size := by simp, gap := ?_ }
  · change ContDiff ℝ 1 (fun z : ℝ × ℝ => (z.1, Real.exp (-(-1)) * z.2))
    fun_prop
  · intro z t
    convert (hasDerivAt_const t z.1).prodMk (((hasDerivAt_neg t).exp).mul_const z.2) using 1
    simp [Φ,I]
  · intro z
    simp [I]
  · intro z t
    change HasDerivAt (fun s => (z.1, Real.exp s * z.2)) (-(0, -(Real.exp t * z.2))) t
    simpa using (hasDerivAt_const t z.1).prodMk ((Real.hasDerivAt_exp t).mul_const z.2)
  · apply ContinuousLinearMap.ext
    intro z
    exact Prod.ext rfl (mul_comm _ _)
  · simp [I]
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
    intro x
    change ‖x * (Real.exp 1)⁻¹‖ ≤ Real.exp (-1) * ‖x‖
    simp [Real.exp_neg, norm_mul, mul_comm]
  · constructor
    · change Real.exp (-1) * (1 + 2*(0:ℝ)) < 1
      simpa only [mul_zero,add_zero,mul_one] using Real.exp_lt_one_iff.mpr (show (-1:ℝ) < 0 by norm_num)
    · change Real.exp (-1) * (1 + 3*(0:ℝ)) < 1
      simpa only [mul_zero,add_zero,mul_one] using Real.exp_lt_one_iff.mpr (show (-1:ℝ) < 0 by norm_num)
  · refine ⟨ContinuousLinearEquiv.refl ℝ ℝ,rfl,fun ε hε => ⟨1,zero_lt_one,fun n x => ?_⟩⟩
    have bound := mul_le_mul_of_nonneg_right (Real.one_le_exp (mul_nonneg hε.le (Nat.cast_nonneg n))) (norm_nonneg x)
    simpa using And.intro bound bound

/-- Dissipation and spectral gap for the linear example. -/
def linearExampleRates : RateAssumptions linearExample.model where
  α := 1
  L := 0
  neutral := by intro x; change ⟪x, (0 : ℝ)⟫ = 0; simp
  dissipative := by intro v; change ⟪v, -v⟫ ≤ -(1:ℝ) * ‖v‖^2; simp [sq]
  lip := LipschitzWith.const 0
  small := by norm_num

theorem linearExample_centerManifold :
    ∃ h : ℝ →ᵇ ℝ, LipschitzWith 1 h ∧ CenterGraph linearExample.model h := by
  obtain ⟨h,g,hl,_⟩ := ode_centerManifold linearExample linearExampleRates
  exact ⟨h,hl,g⟩

/-- Smooth scalar velocities with opposite radial signs. -/
def flatVelocity (a x : ℝ) := (a*x) * expNegInvGlue (x^2)

theorem flatVelocity_flat (a : ℝ) :
    ContDiff ℝ ∞ (flatVelocity a) ∧ ∀ n, iteratedDeriv n (flatVelocity a) 0 = 0 := by
  have jets (n : ℕ) (p : Polynomial ℝ) :
      iteratedDeriv n (fun x : ℝ => p.eval x⁻¹ * expNegInvGlue x) 0 = 0 := by
    induction n generalizing p with
    | zero => simp
    | succ n ih =>
      rw [iteratedDeriv_succ']
      have eqn := funext fun x => (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul p x).deriv
      rw [eqn]
      exact ih _
  have flat (n : ℕ) : iteratedDeriv n expNegInvGlue 0 = 0 := by simpa using jets n 1
  let q := fun x : ℝ => x^2
  have comp (n : ℕ) : iteratedDeriv n (expNegInvGlue ∘ q) 0 = 0 := by
    rw [iteratedDeriv_comp_eq_sum_orderedFinpartition (n := n) (by fun_prop) (by fun_prop) le_rfl]
    simp [q,flat]
  refine ⟨by unfold flatVelocity; fun_prop,fun n => ?_⟩
  change iteratedDeriv n ((fun x : ℝ => a*x) * (expNegInvGlue ∘ q)) 0 = 0
  rw [iteratedDeriv_mul (by fun_prop) (by dsimp [q]; fun_prop)]
  simp [comp]
private theorem symmetric_gronwall {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f d : ℝ → V} {t K ε : ℝ}
    (hd : ∀ s, |s| ≤ |t| → HasDerivAt f (d s) s)
    (hb : ∀ s, |s| ≤ |t| → ‖d s‖ ≤ K * ‖f s‖ + ε) :
    ‖f t‖ ≤ gronwallBound ‖f 0‖ K ε |t| := by
  have forward (a : ℝ) (ha : 0 ≤ a) (u v : ℝ → V)
      (hu : ∀ s ∈ Icc 0 a, HasDerivAt u (v s) s)
      (hv : ∀ s ∈ Icc 0 a, ‖v s‖ ≤ K * ‖u s‖ + ε) :
      ‖u a‖ ≤ gronwallBound ‖u 0‖ K ε a := by
    simpa using norm_le_gronwallBound_of_norm_deriv_right_le
      (HasDerivAt.continuousOn hu)
      (fun s hs => (hu s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
      le_rfl (fun s hs => hv s (Ico_subset_Icc_self hs)) a ⟨ha, le_rfl⟩
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    have h s (hs : s ∈ Icc 0 t) : |s| ≤ |t| := by simpa [abs_of_nonneg hs.1, abs_of_nonneg ht] using hs.2
    exact forward t ht f d (fun s hs => hd s (h s hs)) (fun s hs => hb s (h s hs))
  · have h s (hs : s ∈ Icc 0 (-t)) : |-s| ≤ |t| := by
      simpa [abs_of_nonneg hs.1, abs_of_nonpos ht] using hs.2
    have he := forward (-t) (neg_nonneg.mpr ht) (fun s => f (-s)) (fun s => -d (-s))
      (fun s hs => by simpa [Function.comp_def] using (hd _ (h s hs)).scomp s (hasDerivAt_neg s))
      (fun s hs => by simpa using hb _ (h s hs))
    simpa [abs_of_nonpos ht] using he



private theorem leading_fixed {V : ℝ → ℝ} (m : LaSalle.ModelAssumptions V) {k : ℕ}
    (hk : 2 ≤ k) {c : ℝ} (approx : (fun x => V x-c*x^k) =O[𝓝 0] (fun x : ℝ => x^(k+1)))
    (t : ℝ) : m.flow t 0 = 0 := by
  obtain ⟨K,hK,err⟩ := isBigO_iff'.mp approx
  have near : ∀ᶠ x in 𝓝 (0:ℝ), ‖V x‖ ≤ (K+|c|)*‖x‖ := by
    filter_upwards [err,Metric.ball_mem_nhds (0:ℝ) zero_lt_one] with x e h
    have small : |x| ≤ 1 := (mem_ball_zero_iff.mp h).le
    have power (n : ℕ) (hn : 1 ≤ n) : |x|^n ≤ |x| := by
      simpa using pow_le_pow_of_le_one (abs_nonneg x) small hn
    have bd := norm_add_le (V x-c*x^k) (c*x^k)
    rw [sub_add_cancel] at bd
    simp only [Real.norm_eq_abs,abs_mul,abs_pow] at e bd ⊢
    rw [add_mul]
    exact bd.trans (add_le_add (e.trans (mul_le_mul_of_nonneg_left (power _ (by omega)) hK.le))
      (mul_le_mul_of_nonneg_left (power _ (by omega)) (abs_nonneg c)))
  have lim : Tendsto (m.flow · 0) (𝓝 0) (𝓝 0) := by
    simpa using (m.solves 0 0).continuousAt.tendsto
  obtain ⟨r,hr,small⟩ := Metric.eventually_nhds_iff.mp (lim.eventually near)
  have fixed (s : ℝ) (hs : |s| < r) : m.flow s 0 = 0 := by
    have e := symmetric_gronwall (t := s) (K := K+|c|) (ε := 0)
      (fun u _ => m.solves 0 u) (fun u hu => by
        simpa using small (y := u) (by simpa [dist_zero_right,Real.norm_eq_abs] using hu.trans_lt hs))
    simpa [gronwallBound_ε0] using e
  obtain ⟨j,hj⟩ := exists_nat_gt (|t|/r)
  have hj' : (0:ℝ) < j := (div_nonneg (abs_nonneg _) hr.le).trans_lt hj
  have hstep : |t/(j:ℝ)| < r := by
    rw [abs_div,abs_of_pos hj',div_lt_iff₀ hj']
    linarith [(div_lt_iff₀ hr).mp hj]
  have allSteps (n : ℕ) : m.flow ((n:ℝ)*(t/j)) 0 = 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,m.flow.map_add,fixed _ hstep,ih]
  simpa only [mul_comm (j:ℝ),div_mul_cancel₀ _ hj'.ne'] using allSteps j

section Scalar

variable {V : ℝ → ℝ} (m : LaSalle.ModelAssumptions V)

private theorem limit_equilibrium {x l : ℝ} (lim : Tendsto (m.flow · x) atTop (𝓝 l)) : V l = 0 := by
  have fix (s : ℝ) : m.flow s l = l := by
    have a := ((m.flow.toHomeomorph s).continuous.tendsto l).comp lim
    have b := lim.comp (tendsto_atTop_add_const_left atTop s tendsto_id)
    apply tendsto_nhds_unique a
    change Tendsto (fun t => m.flow s (m.flow t x)) atTop (𝓝 l)
    simpa only [Function.comp_def, id_eq, m.flow.map_add] using b
  have d := m.solves l 0
  rw [show (m.flow · l) = fun _ => l from funext fix, m.flow.map_zero_apply] at d
  exact d.unique (hasDerivAt_const _ _)

private theorem fence {u d : ℝ → ℝ} (du : ∀ t, HasDerivAt u (d t) t)
    {b T : ℝ} (init : u 0 ≤ b) (bd : ∀ t ∈ Ico 0 T, u t = b → d t < 0) :
    ∀ t ∈ Icc 0 T, u t ≤ b :=
  fun _ ht => image_le_of_deriv_right_lt_deriv_boundary (HasDerivAt.continuousOn fun t _ => du t)
    (fun t _ => (du t).hasDerivWithinAt) init (fun t => hasDerivAt_const t b) bd ht

private theorem phase_limit {σ x : ℝ} (unit : σ*σ = 1) {l : ℝ}
    (lim : Tendsto (fun t => σ*m.flow t x) atTop (𝓝 l)) : V (σ*l) = 0 := by
  apply limit_equilibrium m
  simpa [← mul_assoc,unit] using lim.const_mul σ

private theorem phase_positive (fixed : ∀ t, m.flow t 0 = 0) {σ x : ℝ}
    (hx : 0 < σ*x) (t : ℝ) (ht : 0 ≤ t) : 0 < σ*m.flow t x := by
  by_contra! bad
  let u := fun s => σ*m.flow s x
  have hu : Continuous u := continuous_const.mul (continuous_iff_continuousAt.mpr
    (fun s => (m.solves x s).continuousAt))
  obtain ⟨s,_,hs⟩ := intermediate_value_Icc' ht hu.continuousOn
    (show (0:ℝ) ∈ Icc (u t) (u 0) from ⟨bad,by simpa [u] using hx.le⟩)
  rcases mul_eq_zero.mp hs with h | h
  · simp [h] at hx
  · have zero := (m.flow.toHomeomorph s).injective (h.trans (fixed s).symm)
    simp [zero] at hx

private theorem phase_inward (fixed : ∀ t, m.flow t 0 = 0) {σ R : ℝ} (unit : σ*σ = 1)
    (sign : ∀ y, 0 < σ*y → σ*y ≤ R → σ*V y < 0) (x : ℝ)
    (hx : 0 < σ*x) (hr : σ*x ≤ R) :
    (∀ t ≥ 0, σ*m.flow t x ≤ σ*x) ∧ Tendsto (m.flow · x) atTop (𝓝 0) := by
  let u := fun t => σ*m.flow t x
  have d (t : ℝ) := (m.solves x t).const_mul σ
  have trapped (t : ℝ) (ht : 0 ≤ t) : u t ≤ σ*x := by
    exact fence (T := t) (b := σ*x) d (by simp) (fun s _ eqn => sign _ (eqn.symm ▸ hx) (eqn.symm ▸ hr)) t ⟨ht,le_rfl⟩
  have mono : AntitoneOn u (Ici 0) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun t _ => (d t).continuousAt.continuousWithinAt) (fun t _ => (d t).hasDerivWithinAt)
    (fun t ht => (sign _ (phase_positive m fixed hx t (interior_subset ht))
      ((trapped t (interior_subset ht)).trans hr)).le)
  let w := fun t : ℝ => u (max t 0)
  have anti : Antitone w := fun {a b} h => mono (a := max a 0) (b := max b 0) (le_max_right a 0) (le_max_right b 0) (max_le_max_right 0 h)
  have nonneg (t : ℝ) : 0 ≤ w t := (phase_positive m fixed hx _ (le_max_right ..)).le
  let l := ⨅ t, w t
  have lim : Tendsto u atTop (𝓝 l) := (tendsto_atTop_ciInf anti
    ⟨0,forall_mem_range.mpr nonneg⟩).congr' ((eventually_ge_atTop (0:ℝ)).mono fun t ht =>
      by simp [w,max_eq_left ht])
  have low : 0 ≤ l := le_ciInf nonneg
  have high : l ≤ R := le_of_tendsto lim ((eventually_ge_atTop 0).mono fun t ht => (trapped t ht).trans hr)
  have zero : l = 0 := by
    by_contra h
    have neg := sign (σ*l) (by simpa [← mul_assoc,unit] using lt_of_le_of_ne low (Ne.symm h))
      (by rwa [← mul_assoc,unit,one_mul])
    rw [phase_limit m unit lim, mul_zero] at neg
    exact lt_irrefl _ neg
  refine ⟨trapped,?_⟩
  simpa [u,← mul_assoc,unit,zero] using lim.const_mul σ

private theorem phase_escape {σ R x : ℝ} (unit : σ*σ = 1)
    (sign : ∀ y, 0 < σ*y → σ*y ≤ R → 0 < σ*V y)
    (hx : 0 < σ*x) (hr : σ*x < R) : ∃ t ≥ 0, R ≤ σ*m.flow t x := by
  by_contra! bounded
  let u := fun t => σ*m.flow t x
  have d (t : ℝ) := (m.solves x t).const_mul σ
  have lower (t : ℝ) (ht : 0 ≤ t) : σ*x ≤ u t := by
    apply neg_le_neg_iff.mp
    exact fence (T := t) (b := -(σ*x)) (fun s => (d s).neg) (by simp)
      (fun s _ eqn => by
        have e : σ*m.flow s x = σ*x := neg_inj.mp eqn
        exact neg_lt_zero.mpr (sign _ (e.symm ▸ hx) (e.symm ▸ hr.le)))
      t ⟨ht,le_rfl⟩
  have mono : MonotoneOn u (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun t _ => (d t).continuousAt.continuousWithinAt) (fun t _ => (d t).hasDerivWithinAt)
    (fun t ht => (sign _ (hx.trans_le (lower t (interior_subset ht))) (bounded t (interior_subset ht)).le).le)
  let w := fun t : ℝ => u (max t 0)
  have inc : Monotone w := fun {a b} h => mono (a := max a 0) (b := max b 0) (le_max_right a 0) (le_max_right b 0) (max_le_max_right 0 h)
  let l := ⨆ t, w t
  have lim : Tendsto u atTop (𝓝 l) := (tendsto_atTop_ciSup inc
    ⟨R,forall_mem_range.mpr (fun t => (bounded _ (le_max_right t 0)).le)⟩).congr'
      ((eventually_ge_atTop (0:ℝ)).mono fun t ht => by simp [w,max_eq_left ht])
  have low : σ*x ≤ l := ge_of_tendsto lim ((eventually_ge_atTop 0).mono lower)
  have high : l ≤ R := le_of_tendsto lim ((eventually_ge_atTop 0).mono fun t ht => (bounded t ht).le)
  have pos := sign (σ*l) (by simpa [← mul_assoc,unit] using hx.trans_le low)
    (by simpa [← mul_assoc,unit] using high)
  rw [phase_limit m unit lim, mul_zero] at pos
  exact lt_irrefl _ pos

private theorem inward_stable (fixed : ∀ t, m.flow t 0 = 0) {R : ℝ} (hR : 0 < R)
    (inward : ∀ σ : ℝ, σ*σ = 1 → ∀ x, 0 < σ*x → σ*x ≤ R →
      (∀ t ≥ 0, σ*m.flow t x ≤ σ*x) ∧ Tendsto (m.flow · x) atTop (𝓝 0)) :
    AsymptoticallyStable m.flow := by
  have result (x : ℝ) (small : |x| ≤ R) :
      (∀ t ≥ 0, |m.flow t x| ≤ |x|) ∧ Tendsto (m.flow · x) atTop (𝓝 0) := by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have H := inward (-1) (by norm_num) x
        (by simpa) (by simpa [abs_of_neg hx] using small)
      refine ⟨fun t ht => ?_,H.2⟩
      have neg : m.flow t x < 0 := by simpa using phase_positive m fixed (σ := -1) (by simpa) t ht
      simpa [abs_of_neg neg,abs_of_neg hx] using H.1 t ht
    · simp [fixed]
    · have H := inward 1 (by norm_num) x
        (by simpa) (by simpa [abs_of_pos hx] using small)
      refine ⟨fun t ht => ?_,H.2⟩
      have pos : 0 < m.flow t x := by simpa using phase_positive m fixed (σ := 1) (by simpa) t ht
      simpa [abs_of_pos pos,abs_of_pos hx] using H.1 t ht
  constructor
  · intro ε hε
    refine ⟨min ε R,lt_min hε hR,fun x hx t ht => ?_⟩
    simp only [dist_zero_right,Real.norm_eq_abs,lt_min_iff] at hx ⊢
    exact ((result x hx.2.le).1 t ht).trans_lt hx.1
  · exact ⟨R,hR,fun x hx => (result x hx.le).2⟩

private theorem outward_unstable {R σ : ℝ} (hR : 0 < R) (unit : σ*σ = 1)
    (escape : ∀ x, 0 < σ*x → σ*x < R → ∃ t ≥ 0, R ≤ σ*m.flow t x) : ¬ LaSalle.StableAt m.flow 0 := by
  intro stable
  obtain ⟨δ,hδ,bd⟩ := stable R hR
  let v := (min δ R)/2
  have hv : 0 < v := half_pos (lt_min hδ hR)
  have sm := half_lt_self (lt_min hδ hR)
  have absσ : |σ| = 1 := by rcases mul_self_eq_one_iff.mp unit with h|h <;> simp [h]
  obtain ⟨t,ht,esc⟩ := escape (σ*v) (by simpa [← mul_assoc,unit])
    (by simpa [← mul_assoc,unit] using sm.trans_le (min_le_right δ R))
  have h := bd (σ*v) (by simpa [dist_zero_right,Real.norm_eq_abs,abs_mul,absσ,abs_of_pos hv]
    using (sm.trans_le (min_le_left δ R))) t ht
  have ab := le_abs_self (σ*m.flow t (σ*v))
  simp only [abs_mul,absσ,one_mul] at ab
  exact (esc.trans ab).not_gt (by simpa [dist_zero_right,Real.norm_eq_abs] using h)

end Scalar

/-- On each half-axis the first nonzero monomial has the same sign as
the true velocity throughout a punctured neighborhood. -/
private theorem leading_sign {V : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0) {k : ℕ}
    (approx : (fun x => V x-c*x^k) =O[𝓝 0] (fun x : ℝ => x^(k+1))) :
    ∃ R > (0:ℝ), ∀ x, 0 < |x| → |x| ≤ R → |V x-c*x^k| < |c*x^k| := by
  obtain ⟨K,hK,err⟩ := isBigO_iff'.mp approx
  obtain ⟨δ,hδ,bd⟩ := Metric.eventually_nhds_iff.mp err
  refine ⟨min (δ/2) (|c|/(2*K)),lt_min (half_pos hδ) (div_pos (abs_pos.mpr hc) (by positivity)),?_⟩
  intro x hx h
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp h
  have e := bd (y := x) (by simpa [dist_zero_right,Real.norm_eq_abs] using h₁.trans_lt (half_lt_self hδ))
  simp only [Real.norm_eq_abs,abs_pow] at e
  have size := (le_div_iff₀ (by positivity : 0 < 2*K)).mp h₂
  rw [abs_mul,abs_pow]
  apply e.trans_lt
  rw [pow_succ,mul_comm (|x|^k),← mul_assoc]
  apply mul_lt_mul_of_pos_right _ (pow_pos hx _)
  nlinarith [mul_pos hx hK]

/-- For each signed half-axis the leading coefficient determines convergence
to zero or finite escape to the boundary of a fixed neighborhood. -/
theorem leadingOrder_halfAxis {V : ℝ → ℝ} (m : LaSalle.ModelAssumptions V)
    {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc : c ≠ 0)
    (approx : (fun x => V x-c*x^k) =O[𝓝 0] (fun x : ℝ => x^(k+1))) :
    ∃ R > (0:ℝ), ∀ σ : ℝ, σ*σ = 1 →
      (σ*c*σ^k < 0 → ∀ x, 0 < σ*x → σ*x ≤ R →
        (∀ t ≥ 0, σ*m.flow t x ≤ σ*x) ∧ Tendsto (m.flow · x) atTop (𝓝 0)) ∧
      (0 < σ*c*σ^k → ∀ x, 0 < σ*x → σ*x < R → ∃ t ≥ 0, R ≤ σ*m.flow t x) := by
  have fixed := leading_fixed m hk approx
  obtain ⟨R,hR,err⟩ := leading_sign hc approx
  refine ⟨R,hR,fun σ unit => ?_⟩
  have absσ : |σ| = 1 := by rcases mul_self_eq_one_iff.mp unit with h|h <;> simp [h]
  have est (x : ℝ) (hx : 0 < σ*x) (hr : σ*x ≤ R) :
      |σ*V x-(σ*c*σ^k)*(σ*x)^k| < |(σ*c*σ^k)*(σ*x)^k| := by
    have eq : (σ*c*σ^k)*(σ*x)^k = σ*(c*x^k) := by
      rw [mul_pow]; calc
        _ = σ*(c*x^k)*(σ*σ)^k := by ring
        _ = _ := by simp [unit]
    have ax : |x| = σ*x := by simpa [abs_mul,absσ] using abs_of_pos hx
    rw [eq,← mul_sub,abs_mul,abs_mul σ,absσ,one_mul,one_mul]
    exact err x (ax ▸ hx) (ax ▸ hr)
  constructor
  · intro neg
    apply phase_inward m fixed unit
    intro x hx hr
    have v := est x hx hr
    have p := mul_neg_of_neg_of_pos neg (pow_pos hx k)
    rw [abs_of_neg p] at v
    linarith [(abs_lt.mp v).2]
  · intro pos y hy hr₀
    refine phase_escape m unit ?_ hy hr₀
    intro x hx hr
    have v := est x hx hr
    rw [abs_of_pos (mul_pos pos (pow_pos hx k))] at v
    linarith [(abs_lt.mp v).1]

/-- Classification of scalar equilibria by the first nonzero term. -/
theorem leadingOrder_stability {V : ℝ → ℝ} (m : LaSalle.ModelAssumptions V)
    {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc : c ≠ 0)
    (approx : (fun x => V x-c*x^k) =O[𝓝 0] (fun x : ℝ => x^(k+1))) :
    (Odd k → c < 0 → AsymptoticallyStable m.flow) ∧
    ((0 < c ∨ Even k) → ¬ LaSalle.StableAt m.flow 0) := by
  have fixed := leading_fixed m hk approx
  obtain ⟨R,hR,H⟩ := leadingOrder_halfAxis m hk hc approx
  constructor
  · intro odd neg
    apply inward_stable m fixed hR
    intro σ unit
    apply (H σ unit).1
    rcases mul_self_eq_one_iff.mp unit with rfl | rfl <;> simpa [odd.neg_one_pow] using neg
  · intro out
    rcases lt_or_gt_of_ne hc with neg | pos
    · have even := out.resolve_left neg.not_gt
      exact outward_unstable m hR (σ := -1) (by norm_num)
        ((H _ (by norm_num)).2 (by simpa [even.neg_one_pow] using neg))
    · exact outward_unstable m hR (σ := 1) (by norm_num)
        ((H _ (by norm_num)).2 (by simpa using pos))

/-- A trial graph determines the stability of the full center–stable system
when its reduced velocity has a nonzero leading term. -/
theorem carr_finiteDeterminacy {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] {M : ModelAssumptions ℝ Y} (r : RateAssumptions M)
    (φ : ℝ → Y) (reg : ContDiff ℝ 1 φ) (φ0 : φ 0 = 0)
    (flat : HasFDerivAt φ (0 : ℝ →L[ℝ] Y) 0) {k : ℕ} (hk : 2 ≤ k)
    {c : ℝ} (hc : c ≠ 0) (defect : graphResidual M φ =O[𝓝 0] (fun x => ‖x‖^(k+1)))
    (leading : (fun x => (velocity M (x,φ x)).1-c*x^k) =O[𝓝 0] (fun x : ℝ => x^(k+1))) :
    (Odd k → c < 0 → AsymptoticallyStable M.flow) ∧
    ((0 < c ∨ Even k) → ¬ LaSalle.StableAt M.flow 0) := by
  obtain ⟨h,hl,g⟩ := exists_centerGraph M
  have graph := carr_approximation r g hl φ reg φ0 flat (k+1) (by omega) defect
  have shift : (fun x => (velocity M (x,h x)).1-(velocity M (x,φ x)).1)
      =O[𝓝 0] (fun x => h x-φ x) := by
    apply IsBigO.of_bound (r.L : ℝ)
    apply Eventually.of_forall
    intro x
    have H := r.lip.dist_le_mul (x,h x) (x,φ x)
    have e := (le_max_left _ _).trans H
    simpa [velocity,Prod.dist_eq,dist_eq_norm] using e
  have order : (fun x => h x-φ x) =O[𝓝 0] (fun x : ℝ => x^(k+1)) :=
    (show (fun x => h x-φ x) =O[𝓝 0] (fun x : ℝ => ‖x^(k+1)‖) by simpa only [norm_pow] using graph).of_norm_right
  have exactField : (fun x => (velocity M (x,h x)).1-c*x^k) =O[𝓝 0] (fun x : ℝ => x^(k+1)) :=  ((shift.trans order).add leading).congr_left (fun x => by ring)
  let m : LaSalle.ModelAssumptions (fun x => (velocity M (x,h x)).1) :=
    ⟨reducedFlow M g,reducedFlow_solves M g⟩
  have classif := leadingOrder_stability m hk hc exactField
  exact ⟨fun odd neg => (asymptoticallyStable_reduction r g hl).mpr (classif.1 odd neg),
    fun out stable => classif.2 out ((reduction r g hl).1.mp stable)⟩

/-- The polynomial vector field with quadratic coupling in both components. -/
def quadraticField (z : ℝ × ℝ) : ℝ × ℝ := (z.1*z.2,-z.2+z.1^2)

private theorem time_lower {f d : ℝ → ℝ} {T a : ℝ}
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt f (d t) t) (bd : ∀ t ∈ Icc 0 T, a ≤ d t) :
    ∀ t ∈ Icc 0 T, f 0 + a*t ≤ f t := by
  have diff (t : ℝ) (ht : t ∈ Icc 0 T) := (hd t ht).sub ((hasDerivAt_id t).const_mul a)
  have mono : MonotoneOn (fun t => f t-a*t) (Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
      (fun t ht => (diff t ht).continuousAt.continuousWithinAt)
      (fun t ht => (diff t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => by simpa using sub_nonneg.mpr (bd t (interior_subset ht)))
  intro t ht
  have H := mono (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  dsimp at H
  linarith

private theorem quadratic_growth {p : ℝ → ℝ × ℝ} {x T : ℝ} (hx : 0 < x)
    (init : p 0 = (x,x^2)) (sol : ∀ t ∈ Icc 0 T, HasDerivAt p (quadraticField (p t)) t) :
    ∀ t ∈ Icc 0 T, x+(x^3/2)*t ≤ (p t).1 := by
  let X := fun t => (p t).1
  let Y := fun t => (p t).2
  have dx (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt X (X t*Y t) t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ (sol t ht)
  have dy (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt Y (-Y t+X t^2) t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ (sol t ht)
  have d (t : ℝ) (ht : t ∈ Icc 0 T) := (Real.hasDerivAt_exp t).mul (dy t ht)
  have pos (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < Y t := by
    have e := time_lower (a := 0) d (fun s _ => by
      nlinarith only [mul_nonneg (Real.exp_pos s).le (sq_nonneg (X s))]) t ht
    simp only [Pi.mul_apply, Real.exp_zero,one_mul,zero_mul,add_zero] at e
    exact pos_of_mul_pos_right ((by simpa [Y,init] using sq_pos_of_pos hx : 0 < Y 0).trans_le e)
      (Real.exp_pos _).le
  have xb (t : ℝ) (ht : t ∈ Icc 0 T) : x ≤ X t := by
    apply neg_le_neg_iff.mp
    apply image_le_of_deriv_right_lt_deriv_boundary
      (HasDerivAt.continuousOn (fun s hs => (dx s hs).neg))
      (fun s hs => (dx s (Ico_subset_Icc_self hs)).neg.hasDerivWithinAt)
      (by simp [X,init] : -(X 0) ≤ -x) (fun s => hasDerivAt_const s (-x)) _ ht
    intro s hs he
    have eq : X s = x := neg_inj.mp he
    exact neg_lt_zero.mpr (mul_pos (eq.symm ▸ hx) (pos s (Ico_subset_Icc_self hs)))
  have yb (t : ℝ) (ht : t ∈ Icc 0 T) : x^2/2 ≤ Y t := by
    apply neg_le_neg_iff.mp
    apply image_le_of_deriv_right_lt_deriv_boundary
      (HasDerivAt.continuousOn (fun s hs => (dy s hs).neg))
      (fun s hs => (dy s (Ico_subset_Icc_self hs)).neg.hasDerivWithinAt)
      (by simp [Y,init]; positivity : -(Y 0) ≤ -(x^2/2)) (fun s => hasDerivAt_const s (-(x^2/2))) _ ht
    intro s hs he
    have h := xb s (Ico_subset_Icc_self hs)
    have eq : Y s = x^2/2 := neg_inj.mp he
    nlinarith [sq_le_sq' (by linarith : -X s ≤ x) h,sq_pos_of_pos hx]
  intro t ht
  have e := time_lower (a := x^3/2) dx (fun s hs => by
    have H := mul_le_mul (xb s hs) (yb s hs) (by positivity) (hx.le.trans (xb s hs))
    linarith only [H]) t ht
  simpa [X,init] using e

/-- Any original solution defined through this time has left the open ball
by then. The bound uses y ≥ x₀²/2 and x ≥ x₀. -/
theorem quadratic_solution_escape {p : ℝ → ℝ × ℝ} {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε)
    (init : p 0 = (x,x^2))
    (sol : ∀ t ∈ Icc 0 (2*ε/x^3), HasDerivAt p (quadraticField (p t)) t) :
    ε < ‖p (2*ε/x^3)‖ := by
  have h := quadratic_growth hx init sol _ (right_mem_Icc.mpr (by positivity))
  have e : x^3/2*(2*ε/x^3) = ε := by field_simp [hx.ne']
  rw [e] at h
  exact (by linarith : ε < (p (2*ε/x^3)).1).trans_le
    ((le_abs_self _).trans (norm_fst_le (p (2*ε/x^3))))

private theorem bounded_segment {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace P] (v : P → P) {K : ℝ≥0} (lip : LipschitzWith K v) (B : ℝ≥0)
    (bound : ∀ x, ‖v x‖ ≤ B) (x : P) {T : ℝ} (hT : 0 < T) :
    ∃ p : ℝ → P, p 0 = x ∧ ∀ t ∈ Ioo (-T) T, HasDerivAt p (v (p t)) t := by
  let τ : Icc (-T) T := ⟨0,by constructor <;> linarith⟩
  have pic : IsPicardLindelof (fun _ => v) τ x (B*T.toNNReal) 0 B K := by
    refine ⟨fun _ _ => lip.lipschitzOnWith,fun _ _ => continuousOn_const,fun _ _ z _ => bound z,?_⟩
    simp [τ,Real.toNNReal_of_nonneg hT.le]
  obtain ⟨p,init,sol⟩ := pic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨p,init,fun t ht => (sol t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

/-- From every indicated initial point there exists an original polynomial
solution up to its first exit, where its norm equals the prescribed radius. -/
theorem quadratic_firstExit {x ε : ℝ} (hx : 0 < x) (small : ‖(x,x^2)‖ < ε) :
    ∃ (p : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ p 0 = (x,x^2) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt p (quadraticField (p t)) t) ∧
      (∀ t ∈ Ico 0 T, ‖p t‖ < ε) ∧ ‖p T‖ = ε := by
  have hε := (norm_nonneg _).trans_lt small
  let S := Metric.closedBall (0:ℝ × ℝ) ε
  let clip := fun u : ℝ => max (-ε) (min ε u)
  have clipLip : LipschitzWith 1 clip := (LipschitzWith.id.const_min ε).const_max (-ε)
  let P := fun z : ℝ × ℝ => (clip z.1,clip z.2)
  have lipP : LipschitzWith 1 P := by simpa [P] using
    (clipLip.comp LipschitzWith.prod_fst).prodMk (clipLip.comp LipschitzWith.prod_snd)
  have inS (z : ℝ × ℝ) : P z ∈ S := by
    rw [Metric.mem_closedBall,dist_zero_right]
    have bd (u : ℝ) : |clip u| ≤ ε := abs_le.mpr ⟨le_max_left ..,
      max_le (by linarith) (min_le_left ..)⟩
    exact max_le (bd _) (bd _)
  have agrees (z : ℝ × ℝ) (hz : ‖z‖ ≤ ε) : P z = z := by
    have idc (v : ℝ) (hv : ‖v‖ ≤ ε) : clip v = v :=
      (by simp [clip,min_eq_right (abs_le.mp hv).2,max_eq_right (abs_le.mp hv).1])
    exact Prod.ext (idc _ ((norm_fst_le z).trans hz)) (idc _ ((norm_snd_le z).trans hz))
  have reg : ContDiff ℝ 1 quadraticField := by unfold quadraticField; fun_prop
  obtain ⟨K,lip⟩ := reg.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall ..)
    (isCompact_closedBall (0:ℝ × ℝ) ε)
  obtain ⟨b,bd⟩ := (isCompact_closedBall (0:ℝ × ℝ) ε).exists_bound_of_continuousOn reg.continuous.continuousOn
  have vLip : LipschitzWith (K*1) (quadraticField ∘ P) :=
    LipschitzWith.of_dist_le_mul fun a c => (lip.dist_le_mul _ (inS a) _ (inS c)).trans
      (by simpa using mul_le_mul_of_nonneg_left (lipP.dist_le_mul a c) K.2)
  let T := 2*ε/x^3
  have hT : 0 < T := by dsimp [T]; positivity
  obtain ⟨p,init,ode⟩ := bounded_segment _ vLip (Real.toNNReal b)
    (fun z => (bd _ (inS z)).trans (Real.le_coe_toNNReal _)) (x,x^2) (T := T+1) (by linarith)
  have der (s : ℝ) (hs : s ∈ Icc 0 T) := ode s (show s ∈ Ioo (-(T+1)) (T+1) from
    ⟨by linarith [hs.1],by linarith [hs.2]⟩)
  have cont := HasDerivAt.continuousOn der
  have reaches : ∃ t ∈ Icc 0 T, ε ≤ ‖p t‖ := by
    by_contra! inside
    have H := quadratic_solution_escape hx hε init (fun t ht => by
      simpa [Function.comp_def,agrees _ (inside t ht).le] using der t ht)
    exact H.not_ge (inside T (right_mem_Icc.mpr hT.le)).le
  obtain ⟨s,hs,larger⟩ := reaches
  have init' : ‖p 0‖ < ε := by rwa [init]
  have crosses (s : ℝ) (hs : s ∈ Icc 0 T) (h : ε ≤ ‖p s‖) :
      ∃ t ∈ Icc 0 s, ‖p t‖ = ε := intermediate_value_Icc hs.1
        (cont.norm.mono (Icc_subset_Icc_right hs.2)) ⟨init'.le,h⟩
  obtain ⟨t,ht,eq⟩ := crosses s hs larger
  obtain ⟨a,ha⟩ := (isCompact_Icc.of_isClosed_subset (cont.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left).exists_isLeast
    (show (Icc 0 T ∩ (fun t => ‖p t‖) ⁻¹' {ε}).Nonempty from ⟨t,⟨ht.1,ht.2.trans hs.2⟩,eq⟩)
  obtain ⟨haT,haε⟩ := ha.1
  change ‖p a‖ = ε at haε
  have before (z : ℝ) (hz : z ∈ Ico 0 a) : ‖p z‖ < ε := by
    by_contra! high
    obtain ⟨w,hw,hit⟩ := crosses z ⟨hz.1,hz.2.le.trans haT.2⟩ high
    have aw := ha.2 (show w ∈ Icc 0 T ∩ (fun t => ‖p t‖) ⁻¹' {ε} from
      ⟨⟨hw.1,hw.2.trans (hz.2.le.trans haT.2)⟩,hit⟩)
    linarith [hw.2,hz.2]
  refine ⟨p,a,lt_of_le_of_ne haT.1 (by rintro rfl; linarith),init,fun z hz => ?_,before,haε⟩
  have bd' : ‖p z‖ ≤ ε := (lt_or_eq_of_le hz.2).elim (fun h => (before z ⟨hz.1,h⟩).le)
    (fun h => h ▸ haε.le)
  simpa [Function.comp_def,agrees _ bd'] using der z ⟨hz.1,hz.2.trans haT.2⟩

/-- Finite escape from every prescribed initial neighborhood witnesses
instability at the origin of the original polynomial ODE. -/
theorem quadratic_instability (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (x T : ℝ) (p : ℝ → ℝ × ℝ), 0 < x ∧ x < min ε (1/2) ∧ ‖(x,x^2)‖ < δ ∧
      0 < T ∧ p 0 = (x,x^2) ∧ (∀ t ∈ Icc 0 T, HasDerivAt p (quadraticField (p t)) t) ∧
      (∀ t ∈ Ico 0 T, ‖p t‖ < ε) ∧ ‖p T‖ = ε := by
  let x := min (min δ ε) (1/2) / 2
  have half : (0:ℝ) < 1/2 := by norm_num
  have pos : 0 < x := half_pos (lt_min (lt_min hδ hε) half)
  have sm := lt_min_iff.mp (half_lt_self (lt_min (lt_min hδ hε) half))
  have norm : ‖(x,x^2)‖ = x := by
    change max |x| |x^2| = x
    rw [abs_of_pos pos,abs_of_nonneg (sq_nonneg _),max_eq_left]
    have hhalf : x < 1/2 := sm.2
    have h : x ≤ 1 := by linarith
    nlinarith [mul_nonneg pos.le (sub_nonneg.mpr h)]
  obtain ⟨p,T,hT,init,sol,stay,exit⟩ := quadratic_firstExit pos (by rw [norm]; exact (lt_min_iff.mp sm.1).2)
  exact ⟨x,T,p,pos,lt_min (lt_min_iff.mp sm.1).2 sm.2,by rw [norm]; exact (lt_min_iff.mp sm.1).1,
    hT,init,sol,stay,exit⟩

private theorem quadratic_eqOn {p q : ℝ → ℝ × ℝ} {T : ℝ} (init : p 0 = q 0)
    (dp : ∀ t ∈ Icc 0 T, HasDerivAt p (quadraticField (p t)) t)
    (dq : ∀ t ∈ Icc 0 T, HasDerivAt q (quadraticField (q t)) t) : EqOn p q (Icc 0 T) := by
  have cp := HasDerivAt.continuousOn dp
  have cq := HasDerivAt.continuousOn dq
  obtain ⟨a,ha⟩ := isCompact_Icc.exists_bound_of_continuousOn cp
  obtain ⟨b,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn cq
  let ball := Metric.closedBall (0:ℝ × ℝ) (max a b)
  have reg : ContDiff ℝ 1 quadraticField := by unfold quadraticField; fun_prop
  obtain ⟨K,lip⟩ := reg.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall ..)
    (isCompact_closedBall (0:ℝ × ℝ) (max a b))
  apply ODE_solution_unique_of_mem_Icc_right (s := fun _ => ball) (v := fun _ => quadraticField)
    (fun _ _ => lip) cp (fun t ht => (dp t (Ico_subset_Icc_self ht)).hasDerivWithinAt) _ cq
    (fun t ht => (dq t (Ico_subset_Icc_self ht)).hasDerivWithinAt) _ init
  · intro t ht
    exact mem_closedBall_zero_iff.mpr ((ha t (Ico_subset_Icc_self ht)).trans (le_max_left ..))
  · intro t ht
    exact mem_closedBall_zero_iff.mpr ((hb t (Ico_subset_Icc_self ht)).trans (le_max_right ..))

/-- Every solution germ from the indicated initial point agrees with the
escaping solution on their common interval, including the first exit time
whenever its domain reaches that time. -/
theorem quadratic_escape_continuation {x ε : ℝ} (hx : 0 < x) (small : ‖(x,x^2)‖ < ε) :
    ∃ (p : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ p 0 = (x,x^2) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt p (quadraticField (p t)) t) ∧
      (∀ t ∈ Ico 0 T, ‖p t‖ < ε) ∧ ‖p T‖ = ε ∧
      ∀ (q : ℝ → ℝ × ℝ) (A : ℝ), q 0 = (x,x^2) →
        (∀ t ∈ Icc 0 A, HasDerivAt q (quadraticField (q t)) t) →
        EqOn q p (Icc 0 (min A T)) := by
  obtain ⟨p,T,hT,init,dp,stay,exit⟩ := quadratic_firstExit hx small
  exact ⟨p,T,hT,init,dp,stay,exit,fun q A start dq => quadratic_eqOn (start.trans init.symm)
    (fun t ht => dq t ⟨ht.1,ht.2.trans (min_le_left ..)⟩)
    (fun t ht => dp t ⟨ht.1,ht.2.trans (min_le_right ..)⟩)⟩
private theorem scalar_interval (v : ℝ → ℝ) (K : ℝ≥0) (lip : LipschitzWith K v)
    (zero : v 0 = 0) (x T : ℝ) (hT : 0 < T) :
    ∃ y : ℝ → ℝ, y 0 = x ∧ ∀ t ∈ Ioo (-T) T, HasDerivAt y (v (y t)) t := by
  let b := ‖x‖ * Real.exp (K * T) + 1
  have hb : 0 < b := by dsimp [b]; positivity
  let p := fun z : ℝ => max (-b) (min b z)
  have plip : LipschitzWith 1 p := (LipschitzWith.id.const_min b).const_max (-b)
  have hp (z : ℝ) : ‖p z‖ ≤ b := abs_le.mpr ⟨le_max_left ..,max_le (by linarith) (min_le_left ..)⟩
  have near (z : ℝ) (hz : ‖z‖ ≤ b) : p z = z := by
    simp [p,min_eq_right (abs_le.mp hz).2,max_eq_right (abs_le.mp hz).1]
  have vn (z : ℝ) : ‖v z‖ ≤ K * ‖z‖ := by simpa [zero] using lip.dist_le_mul z 0
  have pn (z : ℝ) : ‖p z‖ ≤ ‖z‖ := by
    simpa [near 0 (by simpa using hb.le)] using plip.dist_le_mul z 0
  obtain ⟨y,hy,der⟩ := bounded_segment (v ∘ p) (lip.comp plip) ⟨K*b,mul_nonneg K.2 hb.le⟩
    (fun z => (vn _).trans (mul_le_mul_of_nonneg_left (hp z) K.2)) x hT
  refine ⟨y, hy, fun t ht => ?_⟩
  have habs : |t| < T := abs_lt.mpr ht
  have he := symmetric_gronwall (t := t) (K := K) (ε := 0)
    (fun s hs => der s (abs_lt.mp (hs.trans_lt habs)))
    (fun s _ => by simpa using (vn (p (y s))).trans (mul_le_mul_of_nonneg_left (pn _) K.2))
  rw [gronwallBound_ε0, show y 0 = x from hy] at he
  have hbound : ‖y t‖ ≤ b := by
    apply he.trans
    calc ‖x‖ * Real.exp (K * |t|) ≤ ‖x‖ * Real.exp (K * T) := by gcongr
         _ ≤ _ := by dsimp [b]; linarith
  simpa [near _ hbound] using der t ht

private theorem scalar_trajectory (v : ℝ → ℝ) (K : ℝ≥0) (lip : LipschitzWith K v)
    (zero : v 0 = 0) (x : ℝ) :
    ∃ y : ℝ → ℝ, y 0 = x ∧ ∀ t, HasDerivAt y (v (y t)) t := by
  have h (r : ℝ) := scalar_interval v K lip zero x (|r| + 1) (by positivity)
  choose y init der using h
  let I (r : ℝ) := Ioo (-(|r| + 1)) (|r| + 1)
  have mem (r : ℝ) : r ∈ I r := abs_lt.mp (by linarith : |r| < |r| + 1)
  have agree (r s t : ℝ) (hr : t ∈ I r) (hs : t ∈ I s) : y r t = y s t := by
    let a := min (|r| + 1) (|s| + 1)
    have pos : 0 < a := lt_min (by positivity) (by positivity)
    have sub₁ : Ioo (-a) a ⊆ I r := Ioo_subset_Ioo (neg_le_neg (min_le_left ..)) (min_le_left ..)
    have sub₂ : Ioo (-a) a ⊆ I s := Ioo_subset_Ioo (neg_le_neg (min_le_right ..)) (min_le_right ..)
    exact ODE_solution_unique_of_mem_Ioo (s := fun _ => univ)
      (fun _ _ => lip.lipschitzOnWith) (show 0 ∈ Ioo (-a) a from ⟨neg_lt_zero.mpr pos, pos⟩)
      (fun z hz => ⟨der r z (sub₁ hz), trivial⟩) (fun z hz => ⟨der s z (sub₂ hz), trivial⟩)
      ((init r).trans (init s).symm) (abs_lt.mp (lt_min (abs_lt.mpr hr) (abs_lt.mpr hs)))
  refine ⟨fun t => y t t, init 0, fun t => ?_⟩
  apply (der t t (mem t)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (mem t)] with z hz
  exact agree z t z (mem z) hz

set_option maxHeartbeats 1000000 in
private theorem scalar_flow (v : ℝ → ℝ) (K : ℝ≥0) (lip : LipschitzWith K v) (zero : v 0 = 0) :
    ∃ Φ : Flow ℝ ℝ, ∀ x t, HasDerivAt (Φ · x) (v (Φ t x)) t := by
  choose y init der using scalar_trajectory v K lip zero
  have law (a b : ℝ) (x : ℝ) : y x (a + b) = y (y x b) a := by
    have he := ODE_solution_unique_univ (s := fun _ => univ) (v := fun _ => v)
      (t₀ := 0) (f := fun s => y x (s + b)) (g := y (y x b))
      (fun _ => lip.lipschitzOnWith)
      (fun t => ⟨by simpa [Function.comp_def] using (der x (t + b)).scomp t ((hasDerivAt_id t).add_const b), trivial⟩)
      (fun t => ⟨der _ t, trivial⟩) (by simp [init])
    exact congrFun he a
  have distLE (x z : ℝ) (t : ℝ) :
      dist (y x t) (y z t) ≤ Real.exp (K * |t|) * dist x z := by
    have he := symmetric_gronwall (f := fun t => y x t - y z t) (K := K) (ε := 0)
      (fun s _ => (der x s).sub (der z s))
      (fun s _ => by simpa [dist_eq_norm] using lip.dist_le_mul (y x s) (y z s)) (t := t)
    simpa [dist_eq_norm, init, gronwallBound_ε0, mul_comm] using he
  refine ⟨⟨fun t x => y x t, ?_, law, init⟩, der⟩
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t, x⟩
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hc : Continuous (fun z : ℝ × ℝ => Real.exp (K * |z.1|) * dist z.2 x +
      dist (y x z.1) (y x t)) := by
    have cy : Continuous (y x) := continuous_iff_continuousAt.mpr fun s => (der x s).continuousAt
    fun_prop
  change Tendsto (fun z : ℝ × ℝ => dist (y z.2 z.1) (y x t)) (𝓝 (t, x)) (𝓝 0)
  apply squeeze_zero (fun _ => dist_nonneg) (fun z : ℝ × ℝ =>
    (dist_triangle (y z.2 z.1) (y x z.1) (y x t)).trans
      (add_le_add_left (distLE _ _ _) _))
  simpa using hc.continuousAt (x := (t, x)) |>.tendsto


private theorem flat_plus_lipschitz : LipschitzWith 3 (flatVelocity 1) := by
  apply lipschitzWith_of_nnNorm_deriv_le ((flatVelocity_flat 1).1.differentiable (by simp))
  intro x
  have glue : HasDerivAt expNegInvGlue ((x^2)⁻¹^2*expNegInvGlue (x^2)) (x^2) := by
    simpa using! expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (x^2)
  have q : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by simpa using! (hasDerivAt_id x).pow 2
  have d := glue.comp x q
  have dv : HasDerivAt (flatVelocity 1)
      (expNegInvGlue (x^2) + x*((x^2)⁻¹^2*expNegInvGlue (x^2)*(2*x))) x := by
    rw [show flatVelocity 1 = id * (expNegInvGlue ∘ (fun y : ℝ => y^2)) from funext fun y => by simp [flatVelocity]]
    simpa [Function.comp_def,add_comm,mul_comm,mul_left_comm,mul_assoc] using! (hasDerivAt_id x).mul d
  rw [← NNReal.coe_le_coe,coe_nnNorm,dv.deriv]
  rcases eq_or_ne x 0 with rfl | hx
  · norm_num
  let a := (x^2)⁻¹
  have pos : 0 < a := inv_pos.mpr (sq_pos_of_ne_zero hx)
  have e : expNegInvGlue (x^2) = Real.exp (-a) := by simp [expNegInvGlue,a,(sq_pos_of_ne_zero hx).not_ge]
  have mul : x*((x^2)⁻¹^2*expNegInvGlue (x^2)*(2*x)) = 2*(a*Real.exp (-a)) := by
    rw [e]; dsimp [a]; field_simp
  have bd : a*Real.exp (-a) ≤ 1 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp a]
  rw [mul,e,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  norm_num
  linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr pos.le)]

/-- The two smooth flat fields have complete flows with identical jets.
The inward flow is asymptotically stable. Every positive outward orbit
is strictly increasing and tends to positive infinity. -/
theorem flatVelocity_counterexample :
    ∃ (minus : LaSalle.ModelAssumptions (flatVelocity (-1)))
      (plus : LaSalle.ModelAssumptions (flatVelocity 1)),
      (∀ n, iteratedDeriv n (flatVelocity (-1)) 0 = iteratedDeriv n (flatVelocity 1) 0) ∧
      AsymptoticallyStable minus.flow ∧ ¬ LaSalle.StableAt plus.flow 0 ∧
      ∀ x > 0, StrictMonoOn (plus.flow · x) (Ici 0) ∧ Tendsto (plus.flow · x) atTop atTop := by
  obtain ⟨Φ,d⟩ := scalar_flow _ 3 flat_plus_lipschitz (by simp [flatVelocity])
  let plus : LaSalle.ModelAssumptions (flatVelocity 1) := ⟨Φ,d⟩
  let minus : LaSalle.ModelAssumptions (flatVelocity (-1)) :=
    ⟨Φ.reverse,fun z t => by
      simpa [Flow.reverse_apply,flatVelocity,Function.comp_def] using!
        (d z (-t)).scomp t (hasDerivAt_neg t)⟩
  have eq0 := ODE_solution_unique_univ (s := fun _ => univ) (v := fun _ => flatVelocity 1)
    (f := fun t => Φ t 0) (g := fun _ => 0) (t₀ := 0) (fun _ => flat_plus_lipschitz.lipschitzOnWith)
    (fun t => ⟨d 0 t,trivial⟩) (fun t => ⟨by simpa [flatVelocity] using hasDerivAt_const t (0:ℝ),trivial⟩)
    (Φ.map_zero_apply 0)
  have fixed (t : ℝ) : Φ t 0 = 0 := congrFun eq0 t
  have pos (x : ℝ) (hx : 0 < x) : 0 < flatVelocity 1 x := by
    simpa [flatVelocity] using mul_pos hx (expNegInvGlue.pos_of_pos (sq_pos_of_pos hx))
  refine ⟨minus,plus,fun n => ((flatVelocity_flat _).2 n).trans ((flatVelocity_flat _).2 n).symm,
    inward_stable minus (fun t => fixed (-t)) zero_lt_one ?_,
    outward_unstable plus (σ := 1) zero_lt_one (by norm_num) ?_,?_⟩
  · intro σ unit
    apply phase_inward minus (fun t => fixed (-t)) unit
    intro y hy _
    have ne : y ≠ 0 := by rintro rfl; simp at hy
    have H := mul_pos hy (expNegInvGlue.pos_of_pos (sq_pos_of_ne_zero ne))
    simpa [flatVelocity,← mul_assoc] using neg_lt_zero.mpr H
  · intro x hx hr
    exact phase_escape plus (by norm_num : (1:ℝ)*1 = 1)
      (fun y h _ => by simpa using pos y (by simpa using h)) hx hr
  · intro x hx
    have ht (t : ℝ) (h : 0 ≤ t) : 0 < Φ t x := by
      simpa [plus] using phase_positive plus fixed (σ := 1) (by simpa using hx) t h
    have inc : StrictMonoOn (Φ · x) (Ici 0) := strictMonoOn_of_deriv_pos (convex_Ici 0)
      (HasDerivAt.continuousOn fun t _ => d x t) (fun t h => by rw [(d x t).deriv]; exact pos _ (ht t (interior_subset h)))
    refine ⟨inc,tendsto_atTop.mpr (fun b => ?_)⟩
    let R := max x b + 1
    have hr : x < R := (le_max_left x b).trans_lt (lt_add_one _)
    obtain ⟨t,ht,hit⟩ := phase_escape plus (σ := 1) (by norm_num)
      (fun y hy _ => by simpa using pos y (by simpa using hy)) (by simpa using hx) (by simpa using hr)
    filter_upwards [eventually_ge_atTop t] with s hs
    have reach : R ≤ Φ t x := by simpa [plus] using hit
    exact ((le_max_right x b).trans (le_add_of_nonneg_right zero_le_one)).trans
      (reach.trans (inc.monotoneOn ht (ht.trans hs) hs))

section Intersection

variable {E S U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]

local notation "P" => E × S × U

/-- Transverse intersection of two graphs tangent to the center–unstable
and center–stable planes. Subtracting their graph heights gives a chart
whose derivative at zero is the identity. -/
private theorem graph_intersection {a : E × U → S} {b : E × S → U}
    (ca : ContDiff ℝ 1 a) (cb : ContDiff ℝ 1 b) (a0 : a 0 = 0) (b0 : b 0 = 0)
    (da : HasFDerivAt a (0 : (E × U) →L[ℝ] S) 0) (db : HasFDerivAt b (0 : (E × S) →L[ℝ] U) 0) :
    ∃ h : E → S × U, h 0 = 0 ∧ ContDiffAt ℝ 1 h 0 ∧ HasFDerivAt h (0 : E →L[ℝ] (S × U)) 0 ∧
      ∀ᶠ z : E × S × U in 𝓝 0,
        (z.2 = h z.1 ↔ z.2.1 = a (z.1,z.2.2) ∧ z.2.2 = b (z.1,z.2.1)) := by
  let c := ContinuousLinearMap.fst ℝ E (S × U)
  let n := ContinuousLinearMap.snd ℝ E (S × U)
  let ps := c.prod ((ContinuousLinearMap.fst ℝ S U).comp n)
  let pu := c.prod ((ContinuousLinearMap.snd ℝ S U).comp n)
  let f := fun z : P => ((0:E),a (pu z),b (ps z))
  have df : HasFDerivAt f (0 : P →L[ℝ] P) 0 := by
    have d₁ := (show HasFDerivAt a (0 : (E × U) →L[ℝ] S) (pu 0) by simpa using da).comp 0 pu.hasFDerivAt
    have d₂ := (show HasFDerivAt b (0 : (E × S) →L[ℝ] U) (ps 0) by simpa using db).comp 0 ps.hasFDerivAt
    simpa [f,Function.comp_def] using! (hasFDerivAt_const (𝕜 := ℝ) (0:E) (0:P)).prodMk (d₁.prodMk d₂)
  let D := fun z : P => z-f z
  let I := ContinuousLinearEquiv.refl ℝ P
  have dD : HasFDerivAt D I.toContinuousLinearMap 0 := by
    simpa [D,I] using! (hasFDerivAt_id (0:P)).sub df
  have reg : ContDiffAt ℝ 1 D 0 := by
    apply contDiffAt_id.sub
    exact contDiffAt_const.prodMk ((ca.comp pu.contDiff).contDiffAt.prodMk (cb.comp ps.contDiff).contDiffAt)
  have zD : D 0 = 0 := by simp [D,f,a0,b0]
  let inv := reg.localInverse dD one_ne_zero
  let i := ContinuousLinearMap.inl ℝ E (S × U)
  let h := fun x => n (inv (i x))
  have iz : inv 0 = 0 := by
    simpa only [zD] using reg.localInverse_apply_image dD one_ne_zero
  have ci : ContDiffAt ℝ 1 inv 0 := zD ▸ reg.to_localInverse dD one_ne_zero
  have strict := reg.hasStrictFDerivAt dD one_ne_zero
  have di : HasFDerivAt inv I.symm.toContinuousLinearMap 0 := zD ▸ strict.to_localInverse.hasFDerivAt
  have hd := (n.hasFDerivAt (x := inv (i 0))).comp (0:E)
    ((show HasFDerivAt inv I.symm.toContinuousLinearMap (i 0) by simpa using di).comp (0:E) i.hasFDerivAt)
  have left : ∀ᶠ z in 𝓝 (0:P), inv (D z) = z := strict.eventually_left_inverse
  have right : ∀ᶠ z in 𝓝 (0:P), D (inv z) = z := zD ▸ strict.eventually_right_inverse
  have map : Tendsto (fun z : P => i (c z)) (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousLinearMap.coe_comp,Function.comp_def,map_zero] using (i.comp c).continuous.tendsto (0:P)
  refine ⟨h,by simp [h,iz],n.contDiff.contDiffAt.comp 0
    ((show ContDiffAt ℝ 1 inv (i 0) by simpa using ci).comp 0 i.contDiff.contDiffAt),?_,?_⟩
  · have eq : n.comp (I.symm.toContinuousLinearMap.comp i) = 0 := ContinuousLinearMap.ext fun _ => rfl
    rw [eq] at hd
    exact hd
  · filter_upwards [left,map.eventually right] with z hl hr
    change inv (D z) = z at hl
    change D (inv (i (c z))) = i (c z) at hr
    have Dfst (v : P) : (D v).1 = v.1 := sub_zero _
    have eqn (v : P) : D v = i v.1 ↔ v.2.1 = a (v.1,v.2.2) ∧ v.2.2 = b (v.1,v.2.1) := by
      change ((v.1-0,v.2.1-a (v.1,v.2.2),v.2.2-b (v.1,v.2.1)) = (v.1,(0:S),(0:U))) ↔ _
      simp [Prod.ext_iff,sub_eq_zero]
    constructor
    · intro hz
      have fst := congrArg Prod.fst hr
      rw [Dfst] at fst
      have idz : inv (i (c z)) = z := Prod.ext fst hz.symm
      rw [idz] at hr
      exact (eqn z).mp hr
    · intro hz
      rw [(eqn z).mpr hz] at hl
      exact (congrArg Prod.snd hl).symm

end Intersection

section Trichotomy

variable {E S U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- The stable and unstable normal blocks use opposite time orientations
of one cutoff flow. Each base block contains the center and the other
hyperbolic block. Nonlinearities may couple all three coordinates. -/
structure ThreeBlockCutoff (E S U : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup U] [NormedSpace ℝ U] where
  flow : Flow ℝ (E × S × U)
  forward : DominatedODE (E × U) S
  reverse : DominatedODE (E × S) U
  stable_coords : ∀ t (z : E × S × U), forward.flow t ((z.1,z.2.2),z.2.1) =
    (((flow t z).1,(flow t z).2.2),(flow t z).2.1)
  unstable_coords : ∀ t (z : E × S × U), reverse.flow (-t) ((z.1,z.2.1),z.2.2) =
    (((flow t z).1,(flow t z).2.1),(flow t z).2.2)
  centerBlock : E ≃L[ℝ] E
  center_growth : SubexponentialCenter centerBlock.toContinuousLinearMap
  forward_base : forward.baseBlock = centerBlock.symm.toContinuousLinearMap.prodMap
    reverse.normalBlock.symm.toContinuousLinearMap
  reverse_base : reverse.baseBlock = centerBlock.toContinuousLinearMap.prodMap
    forward.normalBlock.symm.toContinuousLinearMap

private theorem normal_rate {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (o : DominatedODE V W) :
    o.u < 1 ∧ ∀ (n : ℕ) (y : W), ‖o.normalBlock.symm^[n] y‖ ≤ (o.u:ℝ)^n*‖y‖ := by
  have hu : o.u < 1 := (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))).trans_lt o.gap.normal
  have lip := o.normalBlock.symm.toContinuousLinearMap.lipschitzWith.weaken
    (show ‖o.normalBlock.symm.toContinuousLinearMap‖₊ ≤ o.u from o.normal_bound)
  refine ⟨hu,fun n y => ?_⟩
  have d := (lip.iterate n).dist_le_mul y 0
  simpa [iterate_fixed (f := (o.normalBlock.symm : W → W)) (map_zero _) n] using d

private theorem return_linearization {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (o : DominatedODE V W) :
    HasFDerivAt (o.flow (-1)) (o.baseBlock.prodMap o.normalBlock.toContinuousLinearMap) 0 := by
  let m := o.model
  change HasFDerivAt (m.flow (-1)) (m.baseBlock.prodMap m.normalBlock.toContinuousLinearMap) 0
  rw [m.backward]
  simpa only [add_zero] using!
    ((m.baseBlock.prodMap m.normalBlock.toContinuousLinearMap).hasFDerivAt (x := 0)).add m.flat

/-- In center–stable–unstable coordinates both time-one derivatives are block diagonal. The stable block decays forward and the
unstable block decays backward at geometric rates. -/
theorem threeBlock_linearization (m : ThreeBlockCutoff E S U) :
    HasFDerivAt (m.reverse.flow (-1))
      ((m.centerBlock.toContinuousLinearMap.prodMap m.forward.normalBlock.symm.toContinuousLinearMap).prodMap
        m.reverse.normalBlock.toContinuousLinearMap) 0 ∧
    HasFDerivAt (m.forward.flow (-1))
      ((m.centerBlock.symm.toContinuousLinearMap.prodMap m.reverse.normalBlock.symm.toContinuousLinearMap).prodMap
        m.forward.normalBlock.toContinuousLinearMap) 0 ∧
    SubexponentialCenter m.centerBlock.toContinuousLinearMap ∧
    (m.forward.u < 1 ∧ ∀ (n : ℕ) (y : S), ‖m.forward.normalBlock.symm^[n] y‖ ≤ (m.forward.u:ℝ)^n*‖y‖) ∧
    (m.reverse.u < 1 ∧ ∀ (n : ℕ) (y : U), ‖m.reverse.normalBlock.symm^[n] y‖ ≤ (m.reverse.u:ℝ)^n*‖y‖) := by
  rw [← m.forward_base,← m.reverse_base]
  exact ⟨return_linearization m.reverse,return_linearization m.forward,
    m.center_growth,normal_rate m.forward,normal_rate m.reverse⟩

/-- A local C¹ center graph in the presence of stable and unstable blocks.
Membership is equivalent at any two orbit points within the chart. -/
theorem threeBlock_centerManifold [CompleteSpace E] [CompleteSpace S] [CompleteSpace U]
    (m : ThreeBlockCutoff E S U) : ∃ (h : E → S × U) (r : ℝ),
      0 < r ∧ h 0 = 0 ∧ ContDiffOn ℝ 1 h (Metric.ball 0 r) ∧ HasFDerivAt h (0 : E →L[ℝ] (S × U)) 0 ∧
      ∀ (t : ℝ) (z : E × S × U), ‖z‖ < r → ‖m.flow t z‖ < r →
        ((m.flow t z).2 = h (m.flow t z).1 ↔ z.2 = h z.1) := by
  obtain ⟨a,_,a0,ca,da,ia,_⟩ := exists_dominatedGraph m.forward.model
  obtain ⟨b,_,b0,cb,db,ib,_⟩ := exists_dominatedGraph m.reverse.model
  obtain ⟨h,h0,reg,dh,graph⟩ := graph_intersection ca cb a0 b0 da db
  obtain ⟨r,hr,eqn⟩ := Metric.eventually_nhds_iff.mp graph
  obtain ⟨N,hN,cN⟩ := reg.contDiffOn le_rfl (by simp)
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp hN
  refine ⟨h,min r δ,lt_min hr hδ,h0,cN.mono ((Metric.ball_subset_ball (min_le_right r δ)).trans sub),
    dh,fun t z hz ht => ?_⟩
  replace hz := hz.trans_le (min_le_left r δ)
  replace ht := ht.trans_le (min_le_left r δ)
  have hs := ia t ((z.1,z.2.2),z.2.1)
  have hu := ib (-t) ((z.1,z.2.1),z.2.2)
  change (m.forward.flow t _).2 = a (m.forward.flow t _).1 ↔ _ at hs
  change (m.reverse.flow (-t) _).2 = b (m.reverse.flow (-t) _).1 ↔ _ at hu
  rw [m.stable_coords] at hs
  rw [m.unstable_coords] at hu
  exact (eqn (by simpa using ht : dist (m.flow t z) 0 < r)).trans
    ((and_congr hs hu).trans (eqn (by simpa using hz : dist z 0 < r)).symm)

private def stableCoordinates : (E × S × U) ≃L[ℝ] ((E × U) × S) :=
  ((ContinuousLinearEquiv.refl ℝ E).prodCongr (ContinuousLinearEquiv.prodComm ℝ S U)).trans
    (ContinuousLinearEquiv.prodAssoc ℝ E U S).symm

/-- On a ball of agreement with the cutoff, every original solution segment
in the center chart preserves and reflects graph membership. -/
theorem threeBlock_cutoff_pullback [CompleteSpace E] [CompleteSpace S] [CompleteSpace U]
    (m : ThreeBlockCutoff E S U) (original : E × S × U → E × S × U)
    {ρ : ℝ} (hρ : 0 < ρ)
    (agree : ∀ z, ‖z‖ ≤ ρ → (((original z).1,(original z).2.2),(original z).2.1) =
      m.forward.model.velocity ((z.1,z.2.2),z.2.1)) :
    ∃ (h : E → S × U) (r : ℝ), 0 < r ∧ r ≤ ρ ∧ h 0 = 0 ∧ ContDiffOn ℝ 1 h (Metric.ball 0 r) ∧
      HasFDerivAt h (0 : E →L[ℝ] (S × U)) 0 ∧ ∀ (T : ℝ) (p : ℝ → E × S × U),
        ContinuousOn p (Icc 0 T) →
        (∀ t ∈ Ico 0 T, HasDerivWithinAt p (original (p t)) (Ici t) t) →
        (∀ t ∈ Icc 0 T, ‖p t‖ ≤ r) → ∀ t ∈ Icc 0 T,
        ((p t).2 = h (p t).1 ↔ (p 0).2 = h (p 0).1) := by
  obtain ⟨h,R,hR,h0,reg,dh,inv⟩ := threeBlock_centerManifold m
  refine ⟨h,min ρ (R/2),lt_min hρ (half_pos hR),min_le_left ..,h0,
    reg.mono (Metric.ball_subset_ball ((min_le_right ρ (R/2)).trans (half_le_self hR.le))),
    dh,fun T p cont sol inside t ht => ?_⟩
  let C : (E × S × U) ≃L[ℝ] ((E × U) × S) := stableCoordinates
  let o := m.forward
  let A := o.center.prodMap o.stable
  have v (z : E × S × U) (hz : ‖z‖ ≤ ρ) : C (original z) = A (C z) + o.forcing (C z) := agree z hz
  have same := ODE_solution_unique (v := fun _ z => A z + o.forcing z)
    (fun _ => A.lipschitzWith.add o.lip) (C.continuous.comp_continuousOn cont)
    (fun s hs => by
      dsimp only [Function.comp_apply]
      rw [← v _ ((inside s (Ico_subset_Icc_self hs)).trans (min_le_left ..))]
      exact C.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt.comp_hasDerivWithinAt s
        (sol s hs) (mapsTo_univ ..))
    (HasDerivAt.continuousOn fun s _ => o.ode (C (p 0)) s)
    (fun s _ => (o.ode (C (p 0)) s).hasDerivWithinAt) (o.flow.map_zero_apply _).symm
  have eq : p t = m.flow t (p 0) := C.injective ((same ht).trans (m.stable_coords t (p 0)))
  have near (s : ℝ) (hs : s ∈ Icc 0 T) := (inside s hs).trans_lt
    ((min_le_right ρ (R/2)).trans_lt (half_lt_self hR))
  exact eq ▸ inv t (p 0) (near 0 (left_mem_Icc.mpr (ht.1.trans ht.2))) (eq ▸ near t ht)

end Trichotomy

end ChemPaperLib.Dynamics.CenterManifold

end

namespace ChemPaperLib.Dynamics.CenterManifold

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions ℝ ℝ) :=
  ⟨linearExample.model⟩

end ChemPaperLib.Dynamics.CenterManifold
