import ChemPaperLib.SurfaceAndCatalysis.EyringTST
import ChemPaperLib.Kinetics.ArrheniusLaw

/-!
# Transition-state theory of mineral dissolution

For one reversible elementary step M(s) ⇌ M(aq) on a uniform surface, the pure
solid has unit activity and the aqueous activity is the reaction quotient Q.
Fluxes are per unit surface area. The forward and reverse steps share a saddle.
The reaction Gibbs energy is ΔGᵣ = RT log(Q/K), and the dissolution affinity
is A = −ΔGᵣ. Positive net flux consumes solid. In the affinity response, u = RT
is the molar thermal energy. Temperature derivatives specify which quantity
is held fixed.

Reference: A. C. Lasaga, *Kinetic Theory in the Earth Sciences* (1998), Ch. 4.
-/

namespace ChemPaperLib.EnvironmentalAndGeochemistry.MineralDissolution

noncomputable section

open Filter Topology
open ChemPaperLib.SurfaceAndCatalysis.EyringTST (activationGibbs gibbsRate detailed_balance)
open ChemPaperLib.Kinetics.ArrheniusLaw
  (arrhenius arrhenius_pos arrhenius_hasDerivAt arrhenius_strictMonoOn_of_pos)

/-- The ratio of the aqueous reaction quotient to its equilibrium value. -/
def saturationRatio (Q K : ℝ) : ℝ := Q / K

def reactionGibbs (R T Q K : ℝ) : ℝ := R * T * Real.log (saturationRatio Q K)

def affinity (R T Q K : ℝ) : ℝ := -reactionGibbs R T Q K

theorem affinity_eq_log {Q K : ℝ} (hQ : 0 < Q) (hK : 0 < K) (R T : ℝ) :
    affinity R T Q K = R * T * Real.log (K / Q) := by
  simp only [affinity, reactionGibbs, saturationRatio, Real.log_div hQ.ne' hK.ne',
    Real.log_div hK.ne' hQ.ne']
  ring

theorem saturationRatio_eq_exp {R T Q K : ℝ} (hu : 0 < R * T) (hQ : 0 < Q) (hK : 0 < K) :
    saturationRatio Q K = Real.exp (-(affinity R T Q K) / (R * T)) := by
  simp [affinity, reactionGibbs, mul_div_cancel_left₀ _ hu.ne',
    Real.exp_log (show 0 < saturationRatio Q K from div_pos hQ hK)]

/-- Forward dissolution at unit solid activity minus elementary reverse precipitation. -/
def netRate (kf kr Q : ℝ) : ℝ := kf - kr * Q

/-- Equality of the two elementary fluxes when the aqueous activity equals K. -/
structure ModelAssumptions (kf kr K : ℝ) : Prop where
  forward_pos : 0 < kf
  reverse_pos : 0 < kr
  equilibrium_pos : 0 < K
  balance : kf = kr * K

/-- Eyring rates for a common saddle satisfy the equilibrium flux condition. -/
theorem eyring_balance {kB h R T : ℝ} (hk : 0 < kB) (hh : 0 < h) (hR : 0 < R)
    (hT : 0 < T) (saddle solid aqueous : ℝ) :
    ModelAssumptions (gibbsRate kB h R T (saddle - solid))
      (gibbsRate kB h R T (saddle - aqueous)) (Real.exp (-(aqueous - solid) / (R * T))) := by
  have hp (G : ℝ) : 0 < gibbsRate kB h R T G :=
    mul_pos (div_pos (mul_pos hk hT) hh) (Real.exp_pos _)
  refine ⟨hp _, hp _, Real.exp_pos _, ?_⟩
  rw [mul_comm]
  exact (div_eq_iff (hp _).ne').mp (detailed_balance hk hh hT hR saddle solid aqueous)

/-- Forward and reverse activated-complex equilibrium ratios F and B give
barriers −RT log F and −RT log B and a dissolution equilibrium constant F/B. -/
theorem eyring_balance_of_activationRatios {kB h R T F B : ℝ}
    (hk : 0 < kB) (hh : 0 < h) (hR : 0 < R) (hT : 0 < T) (hF : 0 < F) (hB : 0 < B) :
    ModelAssumptions (gibbsRate kB h R T (activationGibbs R T F))
      (gibbsRate kB h R T (activationGibbs R T B)) (F / B) := by
  have rate (X : ℝ) (hX : 0 < X) :
      gibbsRate kB h R T (activationGibbs R T X) = kB * T / h * X := by
    simp only [gibbsRate, activationGibbs, neg_mul, neg_neg,
      mul_div_cancel_left₀ _ (mul_pos hR hT).ne', Real.exp_log hX]
  rw [rate F hF, rate B hB]
  exact ⟨by positivity, by positivity, div_pos hF hB, by field_simp⟩

/-- Eliminating the reverse constant by detailed balance gives the saturation law. -/
theorem netRate_eq_saturation {kf kr K : ℝ} (m : ModelAssumptions kf kr K) (Q : ℝ) :
    netRate kf kr Q = kf * (1 - saturationRatio Q K) := by
  rw [netRate, saturationRatio, m.balance]
  field_simp [m.equilibrium_pos.ne']

/-- In saturation units the equilibrium quotient is one, so both rate constants equal k. -/
def affinityRate (k u A : ℝ) : ℝ := netRate k k (Real.exp (-A / u))

theorem affinityRate_eq (k u A : ℝ) :
    affinityRate k u A = k * (1 - Real.exp (-A / u)) := by
  simp only [affinityRate, netRate]
  ring

/-- The physical flux difference at Q equals the rate in affinity coordinates. -/
theorem netRate_eq_affinityRate {kf kr K R T Q : ℝ} (m : ModelAssumptions kf kr K)
    (hu : 0 < R * T) (hQ : 0 < Q) :
    netRate kf kr Q = affinityRate kf (R * T) (affinity R T Q K) := by
  rw [netRate_eq_saturation m, affinityRate_eq, saturationRatio_eq_exp hu hQ m.equilibrium_pos]

theorem netRate_eq_lasaga {kf kr K R T Q : ℝ} (m : ModelAssumptions kf kr K)
    (hu : 0 < R * T) (hQ : 0 < Q) :
    netRate kf kr Q = kf * (1 - Real.exp (-(affinity R T Q K) / (R * T))) := by
  rw [netRate_eq_affinityRate m hu hQ, affinityRate_eq]

private theorem exp_hasDerivAt (u A : ℝ) :
    HasDerivAt (fun a : ℝ => Real.exp (-a / u)) (Real.exp (-A / u) * (-1 / u)) A := by
  simpa using (((hasDerivAt_id A).neg.div_const u).exp)

theorem affinityRate_hasDerivAt (k u A : ℝ) :
    HasDerivAt (affinityRate k u) (k / u * Real.exp (-A / u)) A := by
  simp_rw [show affinityRate k u = fun a => k * (1 - Real.exp (-a / u)) from
    funext (affinityRate_eq k u)]
  apply (((exp_hasDerivAt u A).const_sub 1).const_mul k).congr_deriv
  ring

theorem affinityRate_deriv_pos {k u : ℝ} (hk : 0 < k) (hu : 0 < u) (A : ℝ) :
    0 < deriv (affinityRate k u) A := by
  rw [(affinityRate_hasDerivAt k u A).deriv]
  positivity

theorem affinityRate_strictMono {k u : ℝ} (hk : 0 < k) (hu : 0 < u) :
    StrictMono (affinityRate k u) :=
  strictMono_of_deriv_pos (affinityRate_deriv_pos hk hu)

theorem affinityRate_deriv2_neg {k u : ℝ} (hk : 0 < k) (hu : 0 < u) (A : ℝ) :
    deriv (deriv (affinityRate k u)) A < 0 := by
  rw [show deriv (affinityRate k u) = fun a => k / u * Real.exp (-a / u) from
    funext fun a => (affinityRate_hasDerivAt k u a).deriv,
    ((exp_hasDerivAt u A).const_mul (k / u)).deriv]
  exact mul_neg_of_pos_of_neg (div_pos hk hu)
    (mul_neg_of_pos_of_neg (Real.exp_pos _) (div_neg_of_neg_of_pos (by norm_num) hu))

theorem affinityRate_strictConcaveOn {k u : ℝ} (hk : 0 < k) (hu : 0 < u) :
    StrictConcaveOn ℝ Set.univ (affinityRate k u) :=
  strictConcaveOn_univ_of_deriv2_neg
    (continuous_iff_continuousAt.mpr fun a => (affinityRate_hasDerivAt k u a).continuousAt)
    (affinityRate_deriv2_neg hk hu)

/-- Equilibrium, dissolution and precipitation correspond to zero, positive and
negative affinity respectively. -/
theorem netRate_sign {kf kr K R T Q : ℝ} (m : ModelAssumptions kf kr K)
    (hu : 0 < R * T) (hQ : 0 < Q) :
    (netRate kf kr Q = 0 ↔ affinity R T Q K = 0) ∧
    (0 < netRate kf kr Q ↔ 0 < affinity R T Q K) ∧
    (netRate kf kr Q < 0 ↔ affinity R T Q K < 0) := by
  have hm := affinityRate_strictMono m.forward_pos hu
  have hz : affinityRate kf (R * T) 0 = 0 := by simp [affinityRate_eq]
  rw [netRate_eq_affinityRate m hu hQ]
  exact ⟨by simpa only [hz] using hm.injective.eq_iff (a := affinity R T Q K) (b := 0),
    by simpa only [hz] using hm.lt_iff_lt (a := 0) (b := affinity R T Q K),
    by simpa only [hz] using hm.lt_iff_lt (a := affinity R T Q K) (b := 0)⟩

theorem equilibrium_hasDerivAt (k u : ℝ) :
    HasDerivAt (affinityRate k u) (k / u) 0 := by
  simpa using affinityRate_hasDerivAt k u 0

theorem nearEquilibrium_ratio {k u : ℝ} (hk : 0 < k) (hu : 0 < u) :
    Tendsto (fun A => affinityRate k u A / (k * A / u)) (𝓝[≠] 0) (𝓝 1) := by
  have hs := (equilibrium_hasDerivAt k u).tendsto_slope_zero.div_const (k / u)
  rw [div_self (div_pos hk hu).ne'] at hs
  refine hs.congr fun A => ?_
  simp only [zero_add, affinityRate_eq k u 0, neg_zero, zero_div, Real.exp_zero, sub_self,
    mul_zero, sub_zero, smul_eq_mul]
  simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

theorem affinityRate_le_linear {k : ℝ} (hk : 0 < k) (u A : ℝ) :
    affinityRate k u A ≤ k * A / u := by
  rw [affinityRate_eq, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hk.le
  rw [neg_div]
  linarith only [Real.add_one_le_exp (-(A / u))]

theorem affinityRate_lt_forward {k : ℝ} (hk : 0 < k) (u A : ℝ) :
    affinityRate k u A < k := by
  rw [affinityRate_eq]
  exact mul_lt_of_lt_one_right hk (by linarith [Real.exp_pos (-A / u)])

theorem farFromEquilibrium_plateau (k : ℝ) {u : ℝ} (hu : 0 < u) :
    Tendsto (affinityRate k u) atTop (𝓝 k) := by
  have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const hu))
  change Tendsto (fun a => k - k * Real.exp (-a / u)) atTop (𝓝 k)
  simpa [Function.comp_def, ← neg_div] using
    (tendsto_const_nhds (x := k)).sub (he.const_mul k)

/-- At fixed Ω the reverse flux is k(T) Ω, with the equilibrium quotient normalized to one. -/
theorem fixedSaturation_strictMonoOn {C E R Ω : ℝ} (hC : 0 < C) (hE : 0 < E)
    (hR : 0 < R) (hΩ : Ω ∈ Set.Ioo 0 1) :
    StrictMonoOn (fun T => netRate (arrhenius C E R T) (arrhenius C E R T) Ω) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have h := arrhenius_strictMonoOn_of_pos hC hE hR hx hy hxy
  simpa only [netRate, mul_sub, mul_one] using mul_lt_mul_of_pos_right h (sub_pos.mpr hΩ.2)

/-- At fixed A the temperature derivative contains both the Arrhenius derivative
and the temperature derivative of the reverse flux factor. -/
theorem fixedAffinity_hasDerivAt {C R T : ℝ} (hC : 0 < C) (hR : 0 < R) (hT : 0 < T)
    (E A : ℝ) :
    HasDerivAt (fun t => affinityRate (arrhenius C E R t) (R * t) A)
      (arrhenius C E R T * Real.exp (-(A / (R * T))) / (R * T ^ 2) *
        (E * (Real.exp (A / (R * T)) - 1) - A)) T := by
  have hrev := (arrhenius_hasDerivAt (Ea := A) one_pos hR hT).const_sub 1
  have hd := (arrhenius_hasDerivAt (Ea := E) hC hR hT).fun_mul hrev
  simp only [arrhenius, one_mul] at hd
  simp only [affinityRate_eq, neg_div, arrhenius]
  apply hd.congr_deriv
  rw [Real.exp_neg (A / (R * T))]
  field_simp
  ring

theorem fixedAffinity_deriv_pos_iff {C R T A : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hT : 0 < T) (hA : 0 < A) (E : ℝ) :
    0 < deriv (fun t => affinityRate (arrhenius C E R t) (R * t) A) T ↔
      A / (Real.exp (A / (R * T)) - 1) < E := by
  have hd := sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hA (mul_pos hR hT)))
  rw [(fixedAffinity_hasDerivAt hC hR hT E A).deriv, mul_pos_iff_of_pos_left
    (div_pos (mul_pos (arrhenius_pos hC) (Real.exp_pos _)) (mul_pos hR (sq_pos_of_pos hT))),
    sub_pos, div_lt_iff₀ hd]

theorem fixedAffinity_deriv_pos_of_thermalEnergy_le {C R T A E : ℝ} (hC : 0 < C)
    (hR : 0 < R) (hT : 0 < T) (hA : 0 < A) (hE : R * T ≤ E) :
    0 < deriv (fun t => affinityRate (arrhenius C E R t) (R * t) A) T := by
  rw [fixedAffinity_deriv_pos_iff hC hR hT hA]
  have hu := mul_pos hR hT
  have hx := div_pos hA hu
  apply lt_of_lt_of_le _ hE
  rw [div_lt_iff₀ (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)), mul_comm (R * T)]
  apply (div_lt_iff₀ hu).mp
  linarith [Real.add_one_lt_exp hx.ne']

/-- For each positive activation energy and fixed reference temperature, the local
temperature derivative is positive for all sufficiently large affinities. -/
theorem fixedAffinity_deriv_pos_eventually {C R T E : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hT : 0 < T) (hE : 0 < E) :
    ∀ᶠ A in atTop, 0 < deriv (fun t => affinityRate (arrhenius C E R t) (R * t) A) T := by
  have hu := mul_pos hR hT
  have hlim := (Real.tendsto_mul_exp_add_div_pow_atTop 1 (-1) 1 one_pos).comp
    (tendsto_id.atTop_div_const hu)
  filter_upwards [hlim.eventually_gt_atTop (R * T / E), eventually_gt_atTop (0 : ℝ)] with A h hA
  have hx := div_pos hA hu
  simp only [Function.comp_apply, id_eq, one_mul, pow_one, ← sub_eq_add_neg] at h
  rw [fixedAffinity_deriv_pos_iff hC hR hT hA, div_lt_iff₀ (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx))]
  have h' := (lt_div_iff₀ hx).mp h
  rw [show R * T / E * (A / (R * T)) = A / E by field_simp] at h'
  simpa only [mul_comm E] using (div_lt_iff₀ hE).mp h'

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions 1 1 1) :=
  ⟨⟨one_pos, one_pos, one_pos, (one_mul 1).symm⟩⟩

end ChemPaperLib.EnvironmentalAndGeochemistry.MineralDissolution
