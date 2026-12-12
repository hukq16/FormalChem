import ChemPaperLib.Dynamics.Flow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Johnson-Mehl-Avrami-Kolmogorov kinetics

At uniform temperature, nuclei appear randomly at a constant rate per unit
volume and grow isotropically at constant radial speed, starting at time zero.
A grain of radius r occupies c * r^d. The extended volume counts overlaps
with multiplicity. The Poisson impingement law weights each increment by the
remaining untransformed fraction. The model excludes incubation transients,
anisotropic growth, and diffusion-controlled growth with a varying exponent.

Reference: M. Avrami, Kinetics of Phase Change. I General Theory,
J. Chem. Phys. 7 (1939), 1103-1112, doi:10.1063/1.1750380.
-/

namespace ChemPaperLib.MaterialsAndSolidState.AvramiKinetics

open Set Filter
open scoped Topology

noncomputable section

/-- Integrate the volume at time t of grains nucleated at time s. -/
def extendedVolume (d : ℕ) (I c v t : ℝ) : ℝ :=
  ∫ s in 0..t, I * c * (v * (t - s)) ^ d

def rateConstant (d : ℕ) (I c v : ℝ) : ℝ := I * c * v ^ d / (d + 1)

def fraction (k n t : ℝ) : ℝ := 1 - Real.exp (-(k * t ^ n))

def rate (k n t : ℝ) : ℝ := k * n * t ^ (n - 1) * Real.exp (-(k * t ^ n))

def peakTime (k n : ℝ) : ℝ := ((n - 1) / (k * n)) ^ n⁻¹

def halfTime (k n : ℝ) : ℝ := (Real.log 2 / k) ^ n⁻¹

/-- Forward-time initial condition and Poisson correction for constant-rate growth. -/
structure ModelAssumptions (d : ℕ) (I c v : ℝ) (X : ℝ → ℝ) : Prop where
  nucleation_pos : 0 < I
  shape_pos : 0 < c
  speed_pos : 0 < v
  initial : X 0 = 0
  impingement : ∀ t ≥ 0, HasDerivWithinAt X
    ((1 - X t) * deriv (extendedVolume d I c v) t) (Ici 0) t

/-- Integration over birth times adds one power to the growth dimension. -/
theorem extendedVolume_eq (d : ℕ) (I c v t : ℝ) :
    extendedVolume d I c v t = rateConstant d I c v * t ^ (d + 1) := by
  unfold extendedVolume rateConstant
  simp_rw [mul_pow, ← mul_assoc]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ d) t]
  simp [integral_pow]
  ring

/-- The integrating factor exp(E) turns the untransformed fraction into a constant. -/
theorem poissonOverlap_solution {E X : ℝ → ℝ} (hE : DifferentiableOn ℝ E (Ici 0))
    (hE0 : E 0 = 0) (hX0 : X 0 = 0)
    (hX : ∀ t ≥ 0, HasDerivWithinAt X
      ((1 - X t) * derivWithin E (Ici 0) t) (Ici 0) t) {t : ℝ} (ht : 0 ≤ t) :
    X t = 1 - Real.exp (-E t) := by
  let F := fun s => (1 - X s) * Real.exp (E s)
  have hF (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt F 0 (Ici 0) s := by
    apply (((hX s hs).const_sub 1).mul (hE s hs).hasDerivWithinAt.exp).congr_deriv
    ring
  have heq : F t = F 0 := (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
    (fun s hs => (hF s hs).differentiableWithinAt)
    (fun s hs => by
      simpa using (hF s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici _ s hs))
    ht (show (0 : ℝ) ≤ 0 from le_rfl)
  simp [F, hX0, hE0] at heq
  rw [Real.exp_neg]
  have := (eq_div_iff (Real.exp_pos (E t)).ne').2 heq
  rw [one_div] at this
  linarith only [this]

/-- Continuous nucleation gives the Avrami exponent d + 1 on physical times. -/
theorem continuousNucleation_law {d : ℕ} {I c v : ℝ} {X : ℝ → ℝ}
    (hX0 : X 0 = 0) (hX : ∀ t ≥ 0, HasDerivWithinAt X
      ((1 - X t) * deriv (extendedVolume d I c v) t) (Ici 0) t) {t : ℝ} (ht : 0 ≤ t) :
    X t = fraction (rateConstant d I c v) (d + 1) t := by
  have hE : Differentiable ℝ (extendedVolume d I c v) := by
    rw [show extendedVolume d I c v = _ from funext (extendedVolume_eq d I c v)]
    fun_prop
  have hs := poissonOverlap_solution hE.differentiableOn (by simp [extendedVolume_eq]) hX0
    (fun s hs => by
      rw [(hE s).derivWithin (uniqueDiffOn_Ici _ s hs)]
      exact hX s hs) ht
  unfold fraction
  rw [← Nat.cast_succ, Real.rpow_natCast]
  simpa only [extendedVolume_eq] using hs

/-- Spherical grains have c = 4*pi/3, exponent four and k = pi*I*v^3/3. -/
theorem sphericalGrowth_law {I v : ℝ} {X : ℝ → ℝ}
    (h : ModelAssumptions 3 I (4 * Real.pi / 3) v X) {t : ℝ} (ht : 0 ≤ t) :
    X t = 1 - Real.exp (-(Real.pi * I * v ^ 3 / 3 * t ^ 4)) := by
  rw [continuousNucleation_law h.initial h.impingement ht]
  have hc : rateConstant 3 I (4 * Real.pi / 3) v = Real.pi * I * v ^ 3 / 3 := by
    unfold rateConstant
    norm_num
    ring
  rw [fraction, hc]
  norm_num [Real.rpow_ofNat]

theorem fraction_zero {k n : ℝ} (hn : 0 < n) : fraction k n 0 = 0 := by
  simp [fraction, Real.zero_rpow hn.ne']

theorem fraction_strictMonoOn {k n : ℝ} (hk : 0 < k) (hn : 0 < n) :
    StrictMonoOn (fraction k n) (Ici 0) := by
  intro a ha b _ hab
  apply sub_lt_sub_left
  apply Real.exp_lt_exp.mpr
  exact neg_lt_neg (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ha hab hn) hk)

theorem fraction_tendsto_one {k n : ℝ} (hk : 0 < k) (hn : 0 < n) :
    Tendsto (fraction k n) atTop (𝓝 1) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_rpow_atTop hn).const_mul_atTop hk)
  unfold fraction
  simpa [Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).sub h

theorem fraction_bounds {k n t : ℝ} (hk : 0 < k) (hn : 0 < n) (ht : 0 < t) :
    0 < fraction k n t ∧ fraction k n t < 1 := by
  constructor
  · rw [← fraction_zero (k := k) hn]
    exact fraction_strictMonoOn hk hn (show 0 ≤ (0 : ℝ) by rfl) ht.le ht
  · unfold fraction
    linarith [Real.exp_pos (-(k * t ^ n))]

theorem fraction_hasDerivAt {k n t : ℝ} (h : t ≠ 0 ∨ 1 ≤ n) :
    HasDerivAt (fraction k n) (rate k n t) t := by
  apply (((Real.hasDerivAt_rpow_const h).const_mul k).neg.exp.const_sub 1).congr_deriv
  dsimp [rate]
  ring

/-- Factor the second derivative so its sign is read from the last factor. -/
theorem rate_hasDerivAt {k n t : ℝ} (ht : 0 < t) :
    HasDerivAt (rate k n)
      (rate k n t / t * (n - 1 - k * n * t ^ n)) t := by
  have hp (p : ℝ) := Real.hasDerivAt_rpow_const (p := p) (x := t) (Or.inl ht.ne')
  apply (((hp (n - 1)).const_mul (k * n)).mul (((hp n).const_mul k).neg.exp)).congr_deriv
  dsimp [rate]
  rw [Real.rpow_sub_one ht.ne' (n - 1), Real.rpow_sub_one ht.ne' n]
  ring

/-- For n > 1 the curvature changes from positive to negative at peakTime. -/
theorem fraction_inflection {k n : ℝ} (hk : 0 < k) (hn : 1 < n) :
    0 < peakTime k n ∧ deriv (deriv (fraction k n)) (peakTime k n) = 0 ∧
    (∀ t ∈ Ioo 0 (peakTime k n), 0 < deriv (deriv (fraction k n)) t) ∧
    (∀ t > peakTime k n, deriv (deriv (fraction k n)) t < 0) := by
  have hn0 : 0 < n := zero_lt_one.trans hn
  have hkn := mul_pos hk hn0
  have hb := div_pos (sub_pos.mpr hn) hkn
  have hp : 0 < peakTime k n := Real.rpow_pos_of_pos hb _
  have hpower : peakTime k n ^ n = (n - 1) / (k * n) :=
    Real.rpow_inv_rpow hb.le hn0.ne'
  have hcrit : k * n * peakTime k n ^ n = n - 1 := by
    rw [hpower, ← mul_div_assoc, mul_div_cancel_left₀ _ hkn.ne']
  have hfac (t : ℝ) (ht : 0 < t) : 0 < rate k n t / t := by
    unfold rate
    positivity
  have hd : deriv (fraction k n) = rate k n := funext fun _ =>
    (fraction_hasDerivAt (Or.inr hn.le)).deriv
  rw [hd]
  refine ⟨hp, ?_, ?_, ?_⟩
  · rw [(rate_hasDerivAt hp).deriv, hcrit, sub_self, mul_zero]
  · intro t ht
    rw [(rate_hasDerivAt ht.1).deriv]
    apply mul_pos (hfac t ht.1)
    have hlt := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ht.1.le ht.2 hn0) hkn
    linarith only [hlt, hcrit]
  · intro t ht
    have ht0 := hp.trans ht
    rw [(rate_hasDerivAt ht0).deriv]
    apply mul_neg_of_pos_of_neg (hfac t ht0)
    have hlt := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hp.le ht hn0) hkn
    linarith only [hlt, hcrit]

/-- The transformation rate has a unique global maximum on nonnegative time. -/
theorem rate_unique_maximum {k n : ℝ} (hk : 0 < k) (hn : 1 < n) {t : ℝ}
    (ht : 0 ≤ t) (hne : t ≠ peakTime k n) : rate k n t < rate k n (peakTime k n) := by
  obtain ⟨hp, _, hleft, hright⟩ := fraction_inflection hk hn
  have hd : deriv (fraction k n) = rate k n := funext fun _ =>
    (fraction_hasDerivAt (Or.inr hn.le)).deriv
  rw [hd] at hleft hright
  have hcont : Continuous (rate k n) := by
    unfold rate
    fun_prop (disch := linarith)
  rcases lt_or_gt_of_ne hne with h | h
  · have hm : StrictMonoOn (rate k n) (Icc 0 (peakTime k n)) :=
      strictMonoOn_of_deriv_pos (convex_Icc ..) hcont.continuousOn (by
        simpa only [interior_Icc] using hleft)
    exact hm ⟨ht, h.le⟩ ⟨hp.le, le_rfl⟩ h
  · have hm : StrictAntiOn (rate k n) (Ici (peakTime k n)) :=
      strictAntiOn_of_deriv_neg (convex_Ici _) hcont.continuousOn (by
        simpa only [interior_Ici, mem_Ioi] using hright)
    exact hm (show peakTime k n ≤ _ from le_rfl) h.le h

theorem fraction_eq_half_iff {k n t : ℝ} (hk : 0 < k) (hn : 0 < n) (ht : 0 ≤ t) :
    fraction k n t = 1 / 2 ↔ t = halfTime k n := by
  have hb := div_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2)) hk
  have hp : 0 < halfTime k n := Real.rpow_pos_of_pos hb _
  have hpow : halfTime k n ^ n = Real.log 2 / k := Real.rpow_inv_rpow hb.le hn.ne'
  have heq : fraction k n (halfTime k n) = 1 / 2 := by
    rw [fraction, hpow, ← mul_div_assoc, mul_div_cancel_left₀ _ hk.ne',
      Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  rw [← heq]
  exact (fraction_strictMonoOn hk hn).injOn.eq_iff ht hp.le

theorem avramiPlot_affine {k n t : ℝ} (hk : 0 < k) (ht : 0 < t) :
    Real.log (-Real.log (1 - fraction k n t)) = Real.log k + n * Real.log t := by
  rw [fraction, sub_sub_cancel, Real.log_exp, neg_neg,
    Real.log_mul hk.ne' (Real.rpow_pos_of_pos ht n).ne', Real.log_rpow ht]

/-- With horizontal coordinate u = log(t), the measured slope is n. -/
theorem avramiPlot_slope {k n : ℝ} (hk : 0 < k) (u : ℝ) :
    HasDerivAt (fun z => Real.log (-Real.log (1 - fraction k n (Real.exp z)))) n u := by
  simp_rw [avramiPlot_affine hk (Real.exp_pos _), Real.log_exp]
  simpa using ((hasDerivAt_id u).const_mul n).const_add (Real.log k)

/-- All material and kinetic assumptions imply a positive coefficient,
the dimensional power law, and strictly increasing transformation. -/
theorem modelAssumptions_bridge {d : ℕ} {I c v : ℝ} {X : ℝ → ℝ}
    (h : ModelAssumptions d I c v X) :
    0 < rateConstant d I c v ∧ EqOn X (fraction (rateConstant d I c v) (d + 1)) (Ici 0) ∧
    StrictMonoOn X (Ici 0) := by
  have hk := div_pos (mul_pos (mul_pos h.nucleation_pos h.shape_pos) (pow_pos h.speed_pos d))
    (show 0 < (d : ℝ) + 1 by positivity)
  have hlaw := fun (t : ℝ) (ht : 0 ≤ t) => continuousNucleation_law h.initial h.impingement ht
  refine ⟨hk, fun _ ht => hlaw _ ht, ?_⟩
  intro a ha b hb hab
  rw [hlaw _ ha, hlaw _ hb]
  exact fraction_strictMonoOn hk (by positivity) ha hb hab

end

theorem modelAssumptions_nonempty : ModelAssumptions 0 1 1 1 (fun t => 1 - Real.exp (-t)) := by
  refine ⟨zero_lt_one, zero_lt_one, zero_lt_one, by simp, ?_⟩
  have hvol : extendedVolume 0 1 1 1 = id := by
    funext t
    simp [extendedVolume_eq, rateConstant]
  intro t _
  rw [hvol, deriv_id]
  simpa using (((hasDerivAt_id t).neg.exp).const_sub 1).hasDerivWithinAt

end ChemPaperLib.MaterialsAndSolidState.AvramiKinetics
