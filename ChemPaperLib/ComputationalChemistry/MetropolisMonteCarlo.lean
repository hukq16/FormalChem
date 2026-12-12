import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-!
# Metropolis sampling in a finite configuration space

Rejected proposals contribute to the probability of staying at the current state.
Irreducibility means that each ordered pair communicates in some number of steps.
For convergence of the iterates we use the finite ergodic condition that some
common power has strictly positive entries.

Sampling error is the standard deviation of the empirical mean of a stationary
observable. The integrated autocorrelation time convention here counts both signs
of each positive lag. The variance-equivalent sample count can exceed the actual
count for anticorrelated observations.
-/

namespace ChemPaperLib.ComputationalChemistry.MetropolisMonteCarlo

noncomputable section

open Finset Matrix Filter MeasureTheory ProbabilityTheory
open scoped Matrix Topology ProbabilityTheory

variable {S : Type*}

/-- Canonical weight at thermal energy T. -/
def weight (E : S → ℝ) (T : ℝ) (i : S) := Real.exp (-E i / T)

/-- Accept a proposed move by clipping the weight ratio to one. -/
def acceptance (E : S → ℝ) (T : ℝ) (i j : S) := min 1 (weight E T j / weight E T i)

theorem acceptance_energy (E : S → ℝ) (T : ℝ) (i j : S) :
    acceptance E T i j = min 1 (Real.exp (-(E j - E i) / T)) := by
  unfold acceptance weight
  rw [← Real.exp_sub]
  congr 2
  ring

theorem acceptance_downhill {E : S → ℝ} {T : ℝ} (hT : 0 < T) {i j : S} (h : E j ≤ E i) :
    acceptance E T i j = 1 := by
  rw [acceptance_energy, min_eq_left]
  exact Real.one_le_exp_iff.mpr (div_nonneg (by linarith) hT.le)

variable [Fintype S] [DecidableEq S]

/-- Normalized Boltzmann mass. -/
def boltzmann (E : S → ℝ) (T : ℝ) (i : S) := weight E T i / ∑ j, weight E T j

omit [DecidableEq S] in
theorem boltzmann_probability [Nonempty S] (E : S → ℝ) (T : ℝ) :
    (∀ i, 0 < boltzmann E T i) ∧ ∑ i, boltzmann E T i = 1 := by
  have hZ := sum_pos (s := (univ : Finset S)) (fun i _ => Real.exp_pos (-E i / T))
    univ_nonempty
  exact ⟨fun i => div_pos (Real.exp_pos _) hZ, by simp [boltzmann, ← sum_div, hZ.ne', weight]⟩

/-- The proposal is followed either by acceptance or by a return to the source. -/
def transition (E : S → ℝ) (T : ℝ) (Q : Matrix S S ℝ) : Matrix S S ℝ :=
  fun i j => Q i j * acceptance E T i j +
    if i = j then ∑ k, Q i k * (1 - acceptance E T i k) else 0

theorem transition_stochastic (E : S → ℝ) (T : ℝ) {Q : Matrix S S ℝ}
    (hQ : Q ∈ rowStochastic ℝ S) : transition E T Q ∈ rowStochastic ℝ S := by
  apply mem_rowStochastic_iff_sum.mpr
  have ha (i j : S) : 0 ≤ acceptance E T i j :=
    le_min zero_le_one (div_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  constructor
  · intro i j
    unfold transition
    refine add_nonneg (mul_nonneg (hQ.1 i j) (ha i j)) ?_
    split_ifs
    · exact sum_nonneg fun k _ => mul_nonneg (hQ.1 i k) (sub_nonneg.mpr (min_le_left _ _))
    · rfl
  · intro i
    simp only [transition, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
    rw [← sum_add_distrib]
    refine Eq.trans ?_ (sum_row_of_mem_rowStochastic hQ i)
    exact sum_congr rfl fun j _ => by ring

omit [Fintype S] [DecidableEq S] in
private theorem accepted_weight (E : S → ℝ) (T : ℝ) (i j : S) :
    weight E T i * acceptance E T i j = min (weight E T i) (weight E T j) := by
  have hi : 0 < weight E T i := Real.exp_pos _
  rw [acceptance, mul_min_of_nonneg _ _ hi.le, mul_one, mul_div_cancel₀ _ hi.ne']

theorem detailed_balance (E : S → ℝ) (T : ℝ) {Q : Matrix S S ℝ}
    (hs : ∀ i j, Q i j = Q j i) (i j : S) :
    boltzmann E T i * transition E T Q i j = boltzmann E T j * transition E T Q j i := by
  rcases eq_or_ne i j with rfl | h
  · rfl
  simp only [transition, ite_eq_right h, ite_eq_right (Ne.symm h), add_zero, boltzmann]
  rw [hs i j]
  have hab := (accepted_weight E T i j).trans
    ((min_comm _ _).trans (accepted_weight E T j i).symm)
  linear_combination Q j i * (∑ k, weight E T k)⁻¹ * hab

theorem boltzmann_stationary (E : S → ℝ) (T : ℝ) {Q : Matrix S S ℝ}
    (hQ : Q ∈ rowStochastic ℝ S) (hs : ∀ i j, Q i j = Q j i) :
    boltzmann E T ᵥ* transition E T Q = boltzmann E T := by
  funext j
  change ∑ i, _ * _ = _
  simp_rw [detailed_balance E T hs _ j]
  rw [← mul_sum, sum_row_of_mem_rowStochastic (transition_stochastic E T hQ), mul_one]

private theorem stationary_power {K : Matrix S S ℝ} {x : S → ℝ} (hx : x ᵥ* K = x) (n : ℕ) :
    x ᵥ* K ^ n = x := by
  induction n with
  | zero => simp
  | succ n ih => rwa [pow_succ, ← vecMul_vecMul, ih]

/-- Each pair of states need only communicate at its own lag. -/
theorem unique_stationary [Nonempty S] (E : S → ℝ) (T : ℝ) {Q : Matrix S S ℝ}
    (hQ : Q ∈ rowStochastic ℝ S) (hs : ∀ i j, Q i j = Q j i)
    (hirr : ∀ i j, ∃ n : ℕ, 0 < (transition E T Q ^ n) i j)
    {p : S → ℝ} (hmass : ∑ i, p i = 1) (hp : p ᵥ* transition E T Q = p) :
    p = boltzmann E T := by
  let b := boltzmann E T
  obtain ⟨hb, hsum⟩ := boltzmann_probability E T
  obtain ⟨j, _, hj⟩ := univ.exists_min_image (fun i => p i / b i) univ_nonempty
  let c := p j / b j
  have hlow (i : S) : 0 ≤ p i - c * b i :=
    sub_nonneg.mpr ((le_div_iff₀ (hb i)).mp (hj i (mem_univ i)))
  have hzero : p j - c * b j = 0 := by simp [c, (hb j).ne', b]
  have hprop (i : S) : p i = c * b i := by
    obtain ⟨n, hn⟩ := hirr i j
    let A := transition E T Q ^ n
    have hA : A ∈ rowStochastic ℝ S := (rowStochastic ℝ S).pow_mem (transition_stochastic E T hQ) n
    have hnon (k : S) : 0 ≤ (p k - c * b k) * A k j := mul_nonneg (hlow k) (hA.1 k j)
    have hz : ∑ k, (p k - c * b k) * A k j = 0 := by
      simp_rw [sub_mul, mul_assoc c, sum_sub_distrib, ← mul_sum]
      change (p ᵥ* A) j - c * (b ᵥ* A) j = 0
      rw [stationary_power hp, stationary_power (boltzmann_stationary E T hQ hs)]
      exact hzero
    exact sub_eq_zero.mp ((mul_eq_zero.mp
      ((sum_eq_zero_iff_of_nonneg (fun k _ => hnon k)).mp hz i (mem_univ i))).resolve_right hn.ne')
  have hc : c = 1 := by
    calc
      c = c * ∑ i, b i := by rw [show ∑ i, b i = 1 from hsum, mul_one]
      _ = ∑ i, p i := by rw [mul_sum]; exact sum_congr rfl fun i _ => (hprop i).symm
      _ = 1 := hmass
  funext i
  simpa [hc] using hprop i

omit [DecidableEq S] in
private theorem bound_vecMul (A : Matrix S S ℝ) (x : S → ℝ) {r : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hr : ∀ i, ∑ j, A i j = r) :
    ∑ j, |(x ᵥ* A) j| ≤ r * ∑ i, |x i| := by
  calc
    _ ≤ ∑ j, ∑ i, |x i * A i j| := sum_le_sum fun j _ => abs_sum_le_sum_abs _ _
    _ = _ := by
      simp_rw [abs_mul, abs_of_nonneg (ha _ _)]
      rw [sum_comm]
      simp_rw [← mul_sum, hr, ← sum_mul, mul_comm r]

/-- Convergence from any initial probability mass for a primitive transition matrix. -/
theorem converge_to_boltzmann [Nonempty S] (E : S → ℝ) (T : ℝ) {Q : Matrix S S ℝ}
    (hQ : Q ∈ rowStochastic ℝ S) (hs : ∀ i j, Q i j = Q j i)
    (herg : ∃ m : ℕ, ∀ i j, 0 < (transition E T Q ^ m) i j)
    {p : S → ℝ} (hp : ∑ i, p i = 1) (j : S) :
    Tendsto (fun n : ℕ => (p ᵥ* transition E T Q ^ n) j) atTop (𝓝 (boltzmann E T j)) := by
  let K := transition E T Q
  let b := boltzmann E T
  let x (n : ℕ) := (p - b) ᵥ* K ^ n
  let d (n : ℕ) := ∑ i, |x n i|
  have hk := transition_stochastic E T hQ
  have evolve (n k : ℕ) : x (n+k) = x n ᵥ* K ^ k := by simp [x, pow_add, vecMul_vecMul]
  have mass (n : ℕ) : ∑ i, x n i = 0 := by
    have hkn := (rowStochastic ℝ S).pow_mem hk n
    calc
      _ = ∑ i, (p i - b i) * ∑ k, (K ^ n) i k := by
        simp only [x, vecMul, dotProduct, Pi.sub_apply, mul_sum]; rw [sum_comm]
      _ = 0 := by simp [sum_row_of_mem_rowStochastic hkn, sum_sub_distrib, hp, b,
                          (boltzmann_probability E T).2, K]
  have hmono : Antitone d := antitone_nat_of_succ_le fun n => by
    simpa [d, evolve n 1] using
      bound_vecMul K (x n) hk.1 (sum_row_of_mem_rowStochastic hk)
  obtain ⟨m, hm⟩ := herg
  obtain ⟨i₀, _, hmin⟩ := univ.exists_min_image (fun i => (K ^ m) i j) univ_nonempty
  let e := (K ^ m) i₀ j
  let B : Matrix S S ℝ := fun i k => (K ^ m) i k - if k = j then e else 0
  have hkm := (rowStochastic ℝ S).pow_mem hk m
  have hB (i k : S) : 0 ≤ B i k := by
    by_cases h : k = j
    · subst k
      simpa [B, e] using hmin i (mem_univ i)
    · simpa [B, h] using hkm.1 i k
  have rows (i : S) : ∑ k, B i k = 1 - e := by
    simp [B, sum_sub_distrib, sum_row_of_mem_rowStochastic hkm, K]
  have hstep (n : ℕ) : d (n+m) ≤ (1-e) * d n := by
    have heq : x n ᵥ* B = x (n+m) := by
      rw [evolve]
      funext k
      by_cases h : k = j
      · simp [vecMul, dotProduct, B, h, mul_sub, sum_sub_distrib, ← sum_mul, mass]
      · simp [vecMul, dotProduct, B, h]
    simpa only [← heq, d] using bound_vecMul B (x n) hB rows
  have hd (n : ℕ) : 0 ≤ d n := sum_nonneg fun _ _ => abs_nonneg _
  have hl := tendsto_atTop_ciInf hmono (show BddBelow (Set.range d) from
    ⟨0, by rintro _ ⟨n, rfl⟩; exact hd n⟩)
  have hlim := le_of_tendsto_of_tendsto' (hl.comp (tendsto_add_atTop_nat m))
    (tendsto_const_nhds.mul hl) hstep
  have he : 0 < e := hm i₀ j
  have hz : iInf d = 0 := by
    have := le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := (0 : ℝ))) hl hd
    nlinarith
  rw [hz] at hl
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => dist_nonneg)
  intro n
  have hj := single_le_sum (s := univ) (f := fun i => |x n i|) (fun i _ => abs_nonneg _) (mem_univ j)
  simpa [Real.dist_eq, x, sub_vecMul, stationary_power (boltzmann_stationary E T hQ hs), K, b, d]
    using hj

section Sampling

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : ℕ → Ω → ℝ}

/-- The empirical mean of the first n observations. -/
def sampleMean (X : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ := (n : ℝ)⁻¹ • ∑ i ∈ range n, X i

/-- Matching the variance of independent draws defines the effective count. -/
def effectiveCount (μ : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) :=
  variance (X 0) μ / variance (sampleMean X n) μ

omit [IsProbabilityMeasure μ] in
theorem independent_mean_variance (n : ℕ) (hn : 0 < n) (hX : ∀ i, MemLp (X i) 2 μ)
    (hi : Pairwise fun i j => IndepFun (X i) (X j) μ) {v : ℝ} (hv : ∀ i, variance (X i) μ = v) :
    variance (sampleMean X n) μ = v / n := by
  rw [sampleMean, variance_smul, IndepFun.variance_sum (fun i _ => hX i) (fun _ _ _ _ hij => hi hij)]
  simp_rw [hv]
  simp [field]

omit [IsProbabilityMeasure μ] in
theorem independent_standard_error (n : ℕ) (hn : 0 < n) (hX : ∀ i, MemLp (X i) 2 μ)
    (hi : Pairwise fun i j => IndepFun (X i) (X j) μ) :
    (∀ i, variance (X i) μ = variance (X 0) μ) →
    Real.sqrt (variance (sampleMean X n) μ) = Real.sqrt (variance (X 0) μ) / Real.sqrt n := by
  intro hv
  rw [independent_mean_variance n hn hX hi hv, Real.sqrt_div (variance_nonneg _ _)]

/-- Covariance stationarity identifies the positive lag k at every time origin. -/
def LagCovariance (μ : Measure Ω) (X : ℕ → Ω → ℝ) (c : ℕ → ℝ) : Prop :=
  ∀ i k, covariance (X i) (X (i+k)) μ = c k

private theorem sum_variance (hX : ∀ i, MemLp (X i) 2 μ) {c : ℕ → ℝ}
    (hc : LagCovariance μ X c) (n : ℕ) :
    variance (∑ i ∈ range n, X i) μ =
      n * c 0 + 2 * ∑ m ∈ range n, ∑ k ∈ range m, c (k+1) := by
  induction n with
  | zero => simp [variance_zero]
  | succ n ih =>
    have hv : variance (X n) μ = c 0 := by
      simpa [covariance_self (hX n).aemeasurable] using hc n 0
    have hcross : covariance (∑ i ∈ range n, X i) (X n) μ = ∑ k ∈ range n, c (k+1) := by
      rw [covariance_sum_left' (fun i _ => hX i) (hX n), ← sum_range_reflect (fun k => c (k+1)) n]
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      simpa only [show i + (n - 1 - i + 1) = n by omega] using hc i (n - 1 - i + 1)
    rw [sum_range_succ, variance_add (memLp_finsetSum' _ (fun i _ => hX i)) (hX n),
        ih, hv, hcross, sum_range_succ, Nat.cast_succ]
    ring

/-- Exact finite-sample correction: lag k+1 occurs in n-k-1 prefixes. -/
theorem correlated_mean_variance (hX : ∀ i, MemLp (X i) 2 μ) {c : ℕ → ℝ}
    (hc : LagCovariance μ X c) (n : ℕ) (hn : 0 < n) :
    (n : ℝ) * variance (sampleMean X n) μ =
      c 0 + 2 * ((n : ℝ)⁻¹ * ∑ m ∈ range n, ∑ k ∈ range m, c (k+1)) := by
  rw [sampleMean, variance_smul, sum_variance hX hc]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- The ordinary sum of the lag covariances suffices, even without absolute convergence. -/
theorem asymptotic_mean_variance (hX : ∀ i, MemLp (X i) 2 μ) {c : ℕ → ℝ}
    (hc : LagCovariance μ X c) {s : ℝ}
    (hs : Tendsto (fun n => ∑ k ∈ range n, c (k+1)) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ => n * variance (sampleMean X n) μ) atTop (𝓝 (c 0 + 2*s)) := by
  apply (tendsto_const_nhds.add (tendsto_const_nhds.mul hs.cesaro)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (correlated_mean_variance hX hc n hn).symm

/-- The limiting effective sample fraction is the reciprocal integrated autocorrelation time. -/
theorem effective_sample_fraction (hX : ∀ i, MemLp (X i) 2 μ) {c : ℕ → ℝ}
    (hc : LagCovariance μ X c) {s : ℝ}
    (hs : Tendsto (fun n => ∑ k ∈ range n, c (k+1)) atTop (𝓝 s))
    (hv : 0 < c 0) (ha : 0 < c 0 + 2*s) :
    Tendsto (fun n : ℕ => effectiveCount μ X n / n) atTop (𝓝 ((1 + 2*s/c 0)⁻¹)) := by
  have hzero : variance (X 0) μ = c 0 := by
    simpa [covariance_self (hX 0).aemeasurable] using hc 0 0
  have heq : (1 + 2*s/c 0)⁻¹ = c 0 / (c 0 + 2*s) := by
    rw [show 1 + 2*s/c 0 = (c 0 + 2*s)/c 0 by field_simp]
    simp
  rw [heq]
  apply (tendsto_const_nhds.div (asymptotic_mean_variance hX hc hs) ha.ne').congr
  intro n
  simp [effectiveCount, hzero, div_div, mul_comm]

/-- With positive marginal and long-run variance, loss of information is equivalent
to strictly positive total covariance at positive lags. -/
theorem effective_fraction_lt_one_iff {v s : ℝ} (hv : 0 < v) (ha : 0 < v + 2*s) :
    (1 + 2*s/v)⁻¹ < 1 ↔ 0 < s := by
  have hp : 0 < 1 + 2*s/v := by
    rw [show 1 + 2*s/v = (v+2*s)/v by field_simp]
    exact div_pos ha hv
  rw [inv_lt_one₀ hp]
  constructor <;> intro h
  · have := sub_pos.mpr h
    have hh : 0 < 2*s/v := by linarith
    exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right hv).mp hh) (by norm_num)
  · linarith [div_pos (mul_pos (by norm_num : (0:ℝ) < 2) h) hv]

end Sampling

/-- Stationary lag covariance computed from the joint mass b(i) K^n(i,j). -/
def chainCovariance (b : S → ℝ) (K : Matrix S S ℝ) (f : S → ℝ) (n : ℕ) : ℝ :=
  let g i := f i - ∑ k, b k * f k
  ∑ i, b i * g i * ((K ^ n) *ᵥ g) i

private def flipProposal : Matrix Bool Bool ℝ := fun i j => if i = j then 1/4 else 3/4

private theorem flip_transition :
    transition (fun _ : Bool => 0) 1 flipProposal = flipProposal := by
  ext i j
  simp [transition, acceptance, weight]

private theorem flip_stochastic : flipProposal ∈ rowStochastic ℝ Bool := by
  apply mem_rowStochastic_iff_sum.mpr
  constructor
  · intro i j
    cases i <;> cases j <;> norm_num [flipProposal]
  · intro i
    cases i <;> norm_num [flipProposal, Fintype.sum_bool]

/-- A positive, symmetric two-state Metropolis chain can give three effective
draws per step asymptotically. The sign observable alternates preferentially. -/
theorem anticorrelated_two_state :
    ∃ (Q : Matrix Bool Bool ℝ) (f : Bool → ℝ), Q ∈ rowStochastic ℝ Bool ∧
      (∀ i j, Q i j = Q j i) ∧
      let K := transition (fun _ : Bool => 0) 1 Q
      let c := chainCovariance (boltzmann (fun _ : Bool => 0) 1) K f
      (∀ i j, 0 < K i j) ∧ (∀ n, c n = (-1/2 : ℝ)^n) ∧
      HasSum (fun n => c (n+1)) (-1/3 : ℝ) ∧ (1 + 2*(∑' n, c (n+1))/c 0)⁻¹ = 3 := by
  let f (i : Bool) : ℝ := if i then 1 else -1
  refine ⟨flipProposal, f, flip_stochastic, fun i j => by simp [flipProposal, eq_comm], ?_⟩
  dsimp only
  rw [flip_transition]
  have half (i : Bool) : boltzmann (fun _ : Bool => 0) 1 i = 1/2 := by
    norm_num [boltzmann, weight, Fintype.sum_bool]
  have avg : ∑ i, boltzmann (fun _ : Bool => 0) 1 i * f i = 0 := by
    norm_num [half, Fintype.sum_bool, f]
  have heigen : flipProposal *ᵥ f = (-1/2 : ℝ) • f := by
    funext i
    cases i <;> norm_num [mulVec, dotProduct, Fintype.sum_bool, flipProposal, f]
  have hpow (n : ℕ) : (flipProposal ^ n) *ᵥ f = ((-1/2 : ℝ)^n) • f := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mulVec_mulVec, heigen, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  let c := chainCovariance (boltzmann (fun _ : Bool => 0) 1) flipProposal f
  have hc (n : ℕ) : c n = (-1/2 : ℝ)^n := by
    unfold c chainCovariance
    rw [avg]
    simp only [sub_zero]
    rw [hpow]
    simp [half, f]
    ring
  have hsum : HasSum (fun n => c (n+1)) (-1/3 : ℝ) := by
    have hg := (hasSum_geometric_of_abs_lt_one (r := (-1/2 : ℝ)) (by norm_num)).mul_left (-1/2)
    convert hg using 1
    · funext n
      rw [hc, pow_succ, mul_comm]
    · norm_num
  refine ⟨fun i j => ?_, hc, hsum, ?_⟩
  · cases i <;> cases j <;> norm_num [flipProposal]
  · change (1 + 2 * (∑' n, c (n+1)) / c 0)⁻¹ = 3
    rw [hsum.tsum_eq, hc]
    norm_num

/-- Physical inputs and finite ergodicity of the resulting transition kernel. -/
structure ModelAssumptions (S : Type*) [Fintype S] [DecidableEq S] where
  energy : S → ℝ
  thermalEnergy : ℝ
  thermalEnergy_pos : 0 < thermalEnergy
  proposal : Matrix S S ℝ
  stochastic : proposal ∈ rowStochastic ℝ S
  symmetric : ∀ i j, proposal i j = proposal j i
  nonempty : Nonempty S
  primitive : ∃ n : ℕ, ∀ i j, 0 < (transition energy thermalEnergy proposal ^ n) i j

private def twoStateModel : ModelAssumptions Bool where
  energy := fun _ => 0
  thermalEnergy := 1
  thermalEnergy_pos := zero_lt_one
  proposal := flipProposal
  stochastic := flip_stochastic
  symmetric := fun i j => by simp [flipProposal, eq_comm]
  nonempty := inferInstance
  primitive := ⟨1, fun i j => by
    cases i <;> cases j <;> norm_num [flip_transition, flipProposal]⟩

theorem modelAssumptions_bridge (M : ModelAssumptions S) :
    let K := transition M.energy M.thermalEnergy M.proposal
    let b := boltzmann M.energy M.thermalEnergy
    (∀ i j, M.energy j ≤ M.energy i → acceptance M.energy M.thermalEnergy i j = 1) ∧
    (∑ i, b i = 1) ∧ b ᵥ* K = b ∧
    (∀ p : S → ℝ, ∑ i, p i = 1 → p ᵥ* K = p → p = b) ∧
    (∀ p : S → ℝ, ∑ i, p i = 1 → ∀ j, Tendsto (fun n : ℕ => (p ᵥ* K ^ n) j) atTop (𝓝 (b j))) := by
  let := M.nonempty
  obtain ⟨n, hn⟩ := M.primitive
  exact ⟨fun _ _ => acceptance_downhill M.thermalEnergy_pos,
    (boltzmann_probability _ _).2, boltzmann_stationary _ _ M.stochastic M.symmetric,
    fun _ => unique_stationary _ _ M.stochastic M.symmetric (fun i j => ⟨n, hn i j⟩),
    fun _ hp => converge_to_boltzmann _ _ M.stochastic M.symmetric M.primitive hp⟩

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions Bool) :=
  ⟨twoStateModel⟩

end ChemPaperLib.ComputationalChemistry.MetropolisMonteCarlo
