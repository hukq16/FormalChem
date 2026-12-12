import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ideal step-growth polymerization

The conversion is `p`, and `r` is the initial ratio of limiting to excess functional
groups. The Schulz–Flory distributions use index `k` for a chain of length `k + 1`.
The branching model describes tree-like clusters below the gel point.
-/

namespace ChemPaperLib.PolymerAndSoftMatter.StepGrowth

open Filter Set
open scoped Topology
noncomputable section

def carothersDPn (p : ℝ) : ℝ := 1 / (1 - p)

def carothersNonStoichDPn (r p : ℝ) : ℝ := (1 + r) / (1 + r - 2 * r * p)

theorem carothersNonStoichDPn_one (p : ℝ) : carothersNonStoichDPn 1 p = carothersDPn p := by
  unfold carothersNonStoichDPn carothersDPn
  rw [show 1 + (1 : ℝ) - 2 * 1 * p = 2 * (1 - p) by ring, div_mul_eq_div_div]
  norm_num

theorem carothersNonStoichDPn_denom_pos {r p : ℝ} (hr : r ∈ Ioc 0 1) (hp : p < 1) :
    0 < 1 + r - 2 * r * p := by
  rw [show 1 + r - 2 * r * p = (1 - r) + 2 * r * (1 - p) by ring]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hr.2)
    (mul_pos (mul_pos (by norm_num) hr.1) (sub_pos.mpr hp))

theorem carothersNonStoichDPn_ge_one {r p : ℝ} (hr : r ∈ Ioc 0 1) (hp : p ∈ Ico 0 1) :
    1 ≤ carothersNonStoichDPn r p := by
  apply (le_div_iff₀ (carothersNonStoichDPn_denom_pos hr hp.2)).2
  nlinarith [mul_nonneg hr.1.le hp.1]

theorem carothersNonStoichDPn_strictMono_p {r : ℝ} (hr : r ∈ Ioc 0 1) :
    StrictMonoOn (carothersNonStoichDPn r) (Ico 0 1) := by
  intro a ha b hb hab
  apply div_lt_div_of_pos_left (by linarith [hr.1] : 0 < 1 + r)
    (carothersNonStoichDPn_denom_pos hr hb.2)
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left hab (mul_pos (by norm_num) hr.1)) _

theorem carothersDPn_strictMonoOn : StrictMonoOn carothersDPn (Ico 0 1) := by
  intro a ha b hb hab
  rw [← carothersNonStoichDPn_one, ← carothersNonStoichDPn_one]
  exact carothersNonStoichDPn_strictMono_p (r := 1) ⟨by norm_num, le_rfl⟩ ha hb hab

theorem carothersNonStoichDPn_strictMono_r {p : ℝ} (hp : p ∈ Ioo 0 1) :
    StrictMonoOn (fun r => carothersNonStoichDPn r p) (Ioc 0 1) := by
  intro a ha b hb hab
  apply (div_lt_div_iff₀ (carothersNonStoichDPn_denom_pos ha hp.2)
    (carothersNonStoichDPn_denom_pos hb hp.2)).2
  nlinarith [mul_pos (sub_pos.mpr hab) hp.1]

theorem carothersNonStoichDPn_complete_conversion {r : ℝ} (_hr : r ∈ Ioo 0 1) :
    carothersNonStoichDPn r 1 = (1 + r) / (1 - r) := by
  unfold carothersNonStoichDPn
  ring_nf

def sfNumber (p : ℝ) (k : ℕ) : ℝ := (1 - p) * p ^ k

def sfNumberAt (p : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else (1 - p) * p ^ (n - 1)

def sfWeight (p : ℝ) (k : ℕ) : ℝ := ((k + 1 : ℕ) : ℝ) * (1 - p) ^ 2 * p ^ k

abbrev numberFrac := sfNumber
abbrev weightFrac := sfWeight

def sfDPn (p : ℝ) : ℝ := ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * sfNumber p k

def sfDPw (p : ℝ) : ℝ := ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * sfWeight p k

def dispersity (p : ℝ) : ℝ := sfDPw p / sfDPn p

/-- Conditional probabilities per chain length. Ring closure is a subset of reaction
events, so the probability of extending the chain is `reacted k - cyclized k`. -/
structure ModelAssumptions (p : ℝ) (reacted cyclized : ℕ → ℝ) : Prop where
  conversion : p ∈ Ico 0 1
  equalReactivity : ∀ k, reacted k = p
  noCyclization : ∀ k, cyclized k = 0

/-- If `survive k` is the fraction reaching length `k + 1`, the fraction terminating
at that length is the difference between consecutive survival fractions. -/
theorem sfNumber_of_model {p : ℝ} {reacted cyclized survive : ℕ → ℝ}
    (h : ModelAssumptions p reacted cyclized) (initial : survive 0 = 1)
    (step : ∀ k, survive (k + 1) = survive k * (reacted k - cyclized k)) (k : ℕ) :
    survive k - survive (k + 1) = sfNumber p k := by
  have survival (n : ℕ) : survive n = p ^ n := by
    induction n with
    | zero => simpa using initial
    | succ n ih => simp [step, ih, h.equalReactivity, h.noCyclization, pow_succ]
  rw [survival, survival, pow_succ, sfNumber]
  ring

private theorem norm_conversion_lt_one {p : ℝ} (hp : p ∈ Ico 0 1) : ‖p‖ < 1 := by
  simpa [Real.norm_eq_abs, abs_of_nonneg hp.1] using hp.2

theorem hasSum_sfNumber {p : ℝ} (hp : p ∈ Ico 0 1) : HasSum (sfNumber p) 1 := by
  change HasSum (fun k : ℕ => (1 - p) * p ^ k) 1
  simpa [ne_of_gt (sub_pos.mpr hp.2)] using
    (hasSum_geometric_of_lt_one hp.1 hp.2).mul_left (1 - p)

theorem tsum_sfNumber {p : ℝ} (hp : p ∈ Ico 0 1) : ∑' k, sfNumber p k = 1 :=
  (hasSum_sfNumber hp).tsum_eq

theorem tsum_sfNumberAt {p : ℝ} (hp : p ∈ Ico 0 1) : ∑' n, sfNumberAt p n = 1 := by
  apply HasSum.tsum_eq
  rw [← hasSum_nat_add_iff' 1]
  simp [sfNumberAt]
  exact hasSum_sfNumber hp

private theorem hasSum_length_geometric {p : ℝ} (hp : p ∈ Ico 0 1) :
    HasSum (fun k : ℕ => ((k : ℝ) + 1) * p ^ k) (1 / (1 - p) ^ 2) := by
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one (norm_conversion_lt_one hp)).add
    (hasSum_geometric_of_lt_one hp.1 hp.2)
  convert h using 1
  · funext k
    ring
  · field_simp [ne_of_gt (sub_pos.mpr hp.2)]
    ring

theorem hasSum_sfWeight {p : ℝ} (hp : p ∈ Ico 0 1) : HasSum (sfWeight p) 1 := by
  convert (hasSum_length_geometric hp).mul_left ((1 - p) ^ 2) using 1
  · funext k
    simp only [sfWeight, Nat.cast_add_one]
    ring
  · field_simp [ne_of_gt (sub_pos.mpr hp.2)]

theorem tsum_sfWeight {p : ℝ} (hp : p ∈ Ico 0 1) : ∑' k, sfWeight p k = 1 :=
  (hasSum_sfWeight hp).tsum_eq

theorem sfDPn_eq_carothers {p : ℝ} (hp : p ∈ Ico 0 1) : sfDPn p = carothersDPn p := by
  apply HasSum.tsum_eq
  convert (hasSum_length_geometric hp).mul_left (1 - p) using 1
  · funext k
    simp only [sfNumber, Nat.cast_add_one]
    ring
  · unfold carothersDPn
    field_simp [ne_of_gt (sub_pos.mpr hp.2)]

theorem sfDPw_eq {p : ℝ} (hp : p ∈ Ico 0 1) : sfDPw p = (1 + p) / (1 - p) := by
  have hn := norm_conversion_lt_one hp
  have h := ((hasSum_sq_mul_geometric_of_norm_lt_one hn).add
    ((hasSum_coe_mul_geometric_of_norm_lt_one hn).mul_left 2)).add
    (hasSum_geometric_of_lt_one hp.1 hp.2)
  apply HasSum.tsum_eq
  convert h.mul_left ((1 - p) ^ 2) using 1
  · funext k
    simp only [sfWeight, Nat.cast_add_one]
    ring
  · field_simp [ne_of_gt (sub_pos.mpr hp.2)]
    ring

theorem dispersity_eq {p : ℝ} (hp : p ∈ Ico 0 1) : dispersity p = 1 + p := by
  rw [dispersity, sfDPw_eq hp, sfDPn_eq_carothers hp, carothersDPn]
  field_simp [ne_of_gt (sub_pos.mpr hp.2)]

theorem dispersity_lt_two {p : ℝ} (hp : p ∈ Ico 0 1) :
    1 ≤ dispersity p ∧ dispersity p < 2 := by
  rw [dispersity_eq hp]
  constructor <;> linarith [hp.1, hp.2]

def gelPoint (f : ℕ) : ℝ := 1 / ((f : ℝ) - 1)

def floryStockmayerDPw (f : ℕ) (p : ℝ) : ℝ := (1 + p) / (1 - ((f : ℝ) - 1) * p)

abbrev pCrit := gelPoint
abbrev branchedDPw := floryStockmayerDPw

private theorem functionality_pos {f : ℕ} (hf : 3 ≤ f) : 0 < (f : ℝ) - 1 := by
  have : (3 : ℝ) ≤ f := by exact_mod_cast hf
  linarith

theorem gelPoint_pos {f : ℕ} (hf : 3 ≤ f) : 0 < gelPoint f :=
  one_div_pos.mpr (functionality_pos hf)

theorem gelPoint_le_half {f : ℕ} (hf : 3 ≤ f) : gelPoint f ≤ 1 / 2 := by
  apply one_div_le_one_div_of_le (by norm_num)
  have : (3 : ℝ) ≤ f := by exact_mod_cast hf
  linarith

private theorem pregel_denom_pos {f : ℕ} {p : ℝ} (hf : 3 ≤ f) (hp : p < gelPoint f) :
    0 < 1 - ((f : ℝ) - 1) * p := by
  rw [gelPoint, lt_div_iff₀ (functionality_pos hf), mul_comm] at hp
  exact sub_pos.mpr hp

theorem floryStockmayerDPw_ge_one {f : ℕ} {p : ℝ} (hf : 3 ≤ f) (hp : p ∈ Ico 0 (gelPoint f)) :
    1 ≤ floryStockmayerDPw f p := by
  apply (le_div_iff₀ (pregel_denom_pos hf hp.2)).2
  linarith [mul_nonneg (functionality_pos hf).le hp.1, hp.1]

theorem floryStockmayerDPw_strictMonoOn {f : ℕ} (hf : 3 ≤ f) :
    StrictMonoOn (floryStockmayerDPw f) (Ico 0 (gelPoint f)) := by
  intro a ha b hb hab
  apply (div_lt_div_iff₀ (pregel_denom_pos hf ha.2) (pregel_denom_pos hf hb.2)).2
  nlinarith [mul_pos (functionality_pos hf) (sub_pos.mpr hab)]

theorem tendsto_floryStockmayerDPw_atTop {f : ℕ} (hf : 3 ≤ f) :
    Tendsto (floryStockmayerDPw f) (𝓝[<] (gelPoint f)) atTop := by
  have hden : Tendsto (fun p : ℝ => 1 - ((f : ℝ) - 1) * p) (𝓝[<] (gelPoint f)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h : Continuous (fun p : ℝ => 1 - ((f : ℝ) - 1) * p) :=
        continuous_const.sub (continuous_const.mul continuous_id)
      have hz : 1 - ((f : ℝ) - 1) * gelPoint f = 0 := by
        simp [gelPoint, ne_of_gt (functionality_pos hf)]
      rw [← hz]
      exact h.continuousWithinAt
    · exact eventually_mem_nhdsWithin.mono fun _ hp => pregel_denom_pos hf hp
  have hnum : Tendsto (fun p : ℝ => 1 + p) (𝓝[<] (gelPoint f)) (𝓝 (1 + gelPoint f)) :=
    tendsto_const_nhds.add nhdsWithin_le_nhds
  change Tendsto (fun p : ℝ => (1 + p) / (1 - ((f : ℝ) - 1) * p)) _ _
  simpa only [div_eq_mul_inv, Pi.inv_apply] using
    hnum.pos_mul_atTop (by linarith [gelPoint_pos hf]) hden.inv_tendsto_nhdsGT_zero

/-- Second-order chain depletion on the half-line, with a right derivative at the initial time. -/
def SolvesSecondOrderKinetics (k c0 : ℝ) (M : ℝ → ℝ) : Prop :=
  M 0 = c0 ∧
  HasDerivWithinAt M (-k * M 0 ^ 2) (Set.Ici 0) 0 ∧
  ∀ t > 0, HasDerivAt M (-k * M t ^ 2) t

/-- Total chain concentration defined directly by summing all chain-length concentrations `n ≥ 1`. -/
noncomputable def totalChainConc (c : ℕ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑' m, c (m + 1) t

/-- Gain from ordered binary splits and loss by collision with any chain in the population. -/
noncomputable def florySmoluchowskiRHS (k : ℝ) (c : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  k * (∑ i ∈ Finset.Ico 1 n, c i t * c (n - i) t) - 2 * k * totalChainConc c t * c n t

/-- The constant-kernel coagulation equations with monomeric initial data. On each finite
time interval the chain-length derivatives have a common summable majorant. -/
structure SolvesFlorySmoluchowski (k c0 : ℝ) (c : ℕ → ℝ → ℝ) : Prop where
  init_monomer : c 1 0 = c0
  init_higher : ∀ n, c (n + 2) 0 = 0
  nonneg : ∀ n ≥ 1, ∀ t ≥ 0, 0 ≤ c n t
  summable : ∀ t ≥ 0, Summable (fun m => c (m + 1) t)
  total_pos : ∀ t ≥ 0, 0 < totalChainConc c t
  ode_zero : ∀ n ≥ 1,
    HasDerivWithinAt (c n) (florySmoluchowskiRHS k c n 0) (Set.Ici 0) 0
  ode_pos : ∀ n ≥ 1, ∀ t > 0,
    HasDerivAt (c n) (florySmoluchowskiRHS k c n t) t
  deriv_bound : ∀ T > 0, ∃ g : ℕ → ℝ, Summable g ∧
    ∀ m, ∀ s ∈ Set.Icc 0 T, ‖florySmoluchowskiRHS k c (m + 1) s‖ ≤ g m

/-- Self-consistent expected weight of one branch arm in an `f`-functional Flory–Stockmayer tree
at bond conversion `p`: `W_arm = p * (1 + (f - 1) * W_arm)`. -/
def SatisfiesTreeBranchExpectation (f : ℕ) (p Warm : ℝ) : Prop :=
  Warm = p * (1 + ((f : ℝ) - 1) * Warm)

theorem carothersNonStoichDPn_of_group_balance {NA0 NB0 p : ℝ}
    (hA : 0 < NA0) (hB : 0 < NB0) (hAB : NA0 ≤ NB0) (hp : p < 1) :
    let N0 := (NA0 + NB0) / 2
    let Nbonds := p * NA0
    N0 / (N0 - Nbonds) = carothersNonStoichDPn (NA0 / NB0) p := by
  have hr : NA0 / NB0 ∈ Ioc 0 1 := ⟨div_pos hA hB, (div_le_one hB).2 hAB⟩
  have hd := carothersNonStoichDPn_denom_pos hr hp
  dsimp [carothersNonStoichDPn]
  have he : (NA0 + NB0) / 2 - p * NA0 =
      NB0 / 2 * (1 + NA0 / NB0 - 2 * (NA0 / NB0) * p) := by field_simp; ring
  have hden : 0 < (NA0 + NB0) / 2 - p * NA0 := he ▸ mul_pos (half_pos hB) hd
  apply (div_eq_div_iff hden.ne' hd.ne').2
  field_simp
  ring

private theorem continuousOn_forward {u : ℝ → ℝ} {T : ℝ}
    (hz : ContinuousWithinAt u (Ici 0) 0) (hi : ∀ s > 0, ContinuousAt u s) :
    ContinuousOn u (Icc 0 T) := by
  intro s hs
  rcases hs.1.eq_or_lt with he | hp
  · subst s
    exact hz.mono fun _ h => h.1
  · exact (hi s hp).continuousWithinAt

private theorem constant_forward {u : ℝ → ℝ}
    (hz : ContinuousWithinAt u (Ici 0) 0) (hi : ∀ s > 0, HasDerivAt u 0 s)
    {t : ℝ} (ht : 0 ≤ t) : u t = u 0 := by
  rcases ht.eq_or_lt with rfl | hp
  · rfl
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope u (fun _ => 0) hp
    (continuousOn_forward hz fun s hs => (hi s hs).continuousAt) (fun s hs => hi s hs.1)
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr hp.ne'))

theorem secondOrder_conversion_of_ode {k c0 : ℝ} {c : ℝ → ℝ}
    (hk : 0 < k) (hc0 : 0 < c0) (hpos : ∀ t ≥ 0, 0 < c t)
    (hode : SolvesSecondOrderKinetics k c0 c) {t : ℝ} (ht : 0 ≤ t) :
    c t = c0 / (1 + k * c0 * t) ∧
    1 - c t / c0 = k * c0 * t / (1 + k * c0 * t) ∧
    carothersDPn (1 - c t / c0) = 1 + k * c0 * t := by
  have he := constant_forward (u := fun s => 1 / c s - k * s)
    ((continuousWithinAt_const.div hode.2.1.continuousWithinAt
      (hpos 0 le_rfl).ne').sub (continuous_const.mul continuous_id).continuousWithinAt)
    (fun s hs => by
      apply (((hasDerivAt_const s (1 : ℝ)).div (hode.2.2 s hs)
        (hpos s hs.le).ne').sub ((hasDerivAt_id s).const_mul k)).congr_deriv
      field_simp [(hpos s hs.le).ne']
      ring) ht
  simp only [hode.1, mul_zero, sub_zero] at he
  have hd : 0 < 1 + k * c0 * t := by positivity
  have hc : c t = c0 / (1 + k * c0 * t) := by
    apply (eq_div_iff hd.ne').2
    field_simp [(hpos t ht).ne', hc0.ne'] at he
    linarith only [show c t * (1 + k * c0 * t) = c t + k * t * c t * c0 by ring, he]
  refine ⟨hc, ?_, ?_⟩
  · rw [hc]
    field_simp
    ring
  · simp only [carothersDPn, sub_sub_cancel, hc, div_div, one_div]
    field_simp

private theorem hasSum_master_rhs {k c0 : ℝ} {c : ℕ → ℝ → ℝ}
    (h : SolvesFlorySmoluchowski k c0 c) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun m => florySmoluchowskiRHS k c (m + 1) t) (-k * totalChainConc c t ^ 2) := by
  let a (m : ℕ) := c (m + 1) t
  let gain (m : ℕ) := ∑ i ∈ Finset.Ico 1 (m + 1), c i t * c (m + 1 - i) t
  have ha : Summable fun m => ‖a m‖ := by
    simpa only [a, Real.norm_eq_abs, abs_of_nonneg (h.nonneg _ (Nat.succ_pos _) t ht)]
      using h.summable t ht
  have hshift (m : ℕ) : gain (m + 1) = ∑ ij ∈ Finset.antidiagonal m, a ij.1 * a ij.2 := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a i * a j)]
    simp only [gain, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    dsimp [a]
    rw [Nat.add_comm 1 i, show m + 1 + 1 - (i + 1) = m - i + 1 by omega]
  have hg : HasSum gain (totalChainConc c t ^ 2) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, show gain 0 = 0 by simp [gain], sub_zero, hshift]
    rw [pow_two, totalChainConc, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha ha]
    exact (summable_norm_sum_mul_antidiagonal_of_summable_norm ha ha).of_norm.hasSum
  convert (hg.mul_left k).sub ((h.summable t ht).hasSum.mul_left (2 * k * totalChainConc c t))
    using 1
  · rfl
  change -k * totalChainConc c t ^ 2 = k * _ - 2 * k * totalChainConc c t * totalChainConc c t
  ring

private theorem totalChainConc_deriv_zero {k c0 : ℝ} {c : ℕ → ℝ → ℝ}
    (h : SolvesFlorySmoluchowski k c0 c) :
    HasDerivWithinAt (totalChainConc c) (-k * totalChainConc c 0 ^ 2) (Ici 0) 0 := by
  obtain ⟨g, hg, hb⟩ := h.deriv_bound 1 zero_lt_one
  have hlim (m : ℕ) : Tendsto (slope (c (m + 1)) 0) (𝓝[>] 0)
      (𝓝 (florySmoluchowskiRHS k c (m + 1) 0)) := by
    simpa only [Ici_sdiff_left] using hasDerivWithinAt_iff_tendsto_slope.mp
      (h.ode_zero (m + 1) (by omega))
  have hdom : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ m : ℕ, ‖slope (c (m + 1)) 0 s‖ ≤ g m := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with s hs hs1 m
    obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope (c (m + 1))
      (florySmoluchowskiRHS k c (m + 1)) hs
      (continuousOn_forward (h.ode_zero _ (by omega)).continuousWithinAt
        fun x hx => (h.ode_pos _ (by omega) x hx).continuousAt)
      (fun x hx => h.ode_pos _ (by omega) x hx.1)
    rw [slope_def_field, ← he]
    exact hb m x ⟨hx.1.le, (hx.2.trans hs1).le⟩
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left, ← (hasSum_master_rhs h le_rfl).tsum_eq]
  apply (tendsto_tsum_of_dominated_convergence (f := fun s m => slope (c (m + 1)) 0 s)
    hg hlim hdom).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [slope_def_field, tsum_div_const, totalChainConc,
    (h.summable s (le_of_lt hs)).tsum_sub (h.summable 0 le_rfl)]

theorem florySmoluchowski_totalChains_ode {k c0 : ℝ} {c : ℕ → ℝ → ℝ}
    (hk : 0 < k) (hc0 : 0 < c0) (h : SolvesFlorySmoluchowski k c0 c) :
    SolvesSecondOrderKinetics k c0 (totalChainConc c) ∧
    (∀ t ≥ 0, totalChainConc c t = c0 / (1 + k * c0 * t)) := by
  have hode : SolvesSecondOrderKinetics k c0 (totalChainConc c) := by
    refine ⟨HasSum.tsum_eq ?_, totalChainConc_deriv_zero h, ?_⟩
    · rw [← hasSum_nat_add_iff' 1]
      simp [h.init_monomer, h.init_higher]
    · intro t ht
      obtain ⟨g, hg, hb⟩ := h.deriv_bound (t + 1) (by linarith)
      have hm : t ∈ Ioo 0 (t + 1) := ⟨ht, by linarith⟩
      rw [← (hasSum_master_rhs h ht.le).tsum_eq]
      exact hasDerivAt_tsum_of_isPreconnected hg isOpen_Ioo isPreconnected_Ioo
        (fun m s hs => h.ode_pos (m + 1) (by omega) s hs.1)
        (fun m s hs => hb m s ⟨hs.1.le, hs.2.le⟩) hm (h.summable t ht.le) hm
  exact ⟨hode, fun t ht => (secondOrder_conversion_of_ode hk hc0 h.total_pos hode ht).1⟩

private def conversion (a t : ℝ) : ℝ := a * t / (1 + a * t)

private def chainProfile (k c0 : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  let p := conversion (k * c0) t
  if n = 0 then 0 else c0 * (1 - p) ^ 2 * p ^ (n - 1)

private theorem conversion_mem {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    conversion a t ∈ Ico 0 1 := by
  unfold conversion
  have hd : 0 < 1 + a * t := by positivity
  exact ⟨by positivity, (div_lt_one hd).2 (by linarith)⟩

private theorem chainProfile_succ (k c0 : ℝ) (m : ℕ) (t : ℝ) :
    chainProfile k c0 (m + 1) t =
      c0 * (1 - conversion (k * c0) t) ^ 2 * conversion (k * c0) t ^ m := by
  simp [chainProfile]

private theorem hasSum_chainProfile {k c0 t : ℝ} (hk : 0 < k) (hc0 : 0 < c0) (ht : 0 ≤ t) :
    HasSum (fun m => chainProfile k c0 (m + 1) t) (c0 * (1 - conversion (k * c0) t)) := by
  have hp := conversion_mem (mul_pos hk hc0) ht
  convert (hasSum_sfNumber hp).mul_left (c0 * (1 - conversion (k * c0) t)) using 1
  · funext m
    rw [chainProfile_succ, sfNumber]
    ring
  · rw [mul_one]

/-- The gain for length m+1 has m identical terms, one for each ordered split. -/
private theorem chainProfile_rhs {k c0 t : ℝ} (hk : 0 < k) (hc0 : 0 < c0)
    (ht : 0 ≤ t) (m : ℕ) :
    let p := conversion (k * c0) t
    florySmoluchowskiRHS k (chainProfile k c0) (m + 1) t =
      k * c0 ^ 2 * m * (1 - p) ^ 4 * p ^ (m - 1) -
        2 * k * c0 ^ 2 * (1 - p) ^ 3 * p ^ m := by
  let p := conversion (k * c0) t
  have hs : (∑ i ∈ Finset.Ico 1 (m + 1),
      chainProfile k c0 i t * chainProfile k c0 (m + 1 - i) t) =
      m * (c0 ^ 2 * (1 - p) ^ 4 * p ^ (m - 1)) := by
    calc
      _ = ∑ _i ∈ Finset.Ico 1 (m + 1), c0 ^ 2 * (1 - p) ^ 4 * p ^ (m - 1) := by
        apply Finset.sum_congr rfl
        intro i hi
        obtain ⟨hil, hir⟩ := Finset.mem_Ico.mp hi
        have hn : m + 1 - i ≠ 0 := by omega
        simp [chainProfile, show i ≠ 0 by omega, hn]
        change _ * p ^ (i - 1) * (_ * p ^ (m + 1 - i - 1)) = _
        rw [show m - 1 = (i - 1) + (m + 1 - i - 1) by omega, pow_add]
        ring
      _ = _ := by simp [Nat.card_Ico]
  rw [florySmoluchowskiRHS, hs, totalChainConc, (hasSum_chainProfile hk hc0 ht).tsum_eq,
    chainProfile_succ]
  dsimp only [p]
  ring

private theorem chainProfile_deriv {k c0 t : ℝ} (hk : 0 < k) (hc0 : 0 < c0)
    (ht : 0 ≤ t) (m : ℕ) : HasDerivAt (chainProfile k c0 (m + 1))
      (florySmoluchowskiRHS k (chainProfile k c0) (m + 1) t) t := by
  let a := k * c0
  have hd : 0 < 1 + a * t := by dsimp [a]; positivity
  have hl := (hasDerivAt_id t).const_mul a
  have hp : HasDerivAt (conversion a) (a * (1 - conversion a t) ^ 2) t := by
    apply (hl.div (hl.const_add 1) hd.ne').congr_deriv
    dsimp [conversion]
    field_simp
    ring
  simp only [funext (chainProfile_succ k c0 m), chainProfile_rhs hk hc0 ht]
  apply ((((hp.const_sub 1).pow 2).const_mul c0).mul (hp.pow m)).congr_deriv
  dsimp [a]
  ring

private theorem chainProfile_bound {k c0 T : ℝ} (hk : 0 < k) (hc0 : 0 < c0) (hT : 0 < T) :
    ∃ g : ℕ → ℝ, Summable g ∧ ∀ m, ∀ s ∈ Icc 0 T,
      ‖florySmoluchowskiRHS k (chainProfile k c0) (m + 1) s‖ ≤ g m := by
  let q := conversion (k * c0) T
  have hq : q ∈ Ico 0 1 := conversion_mem (mul_pos hk hc0) hT.le
  have hgeom := (hasSum_geometric_of_lt_one hq.1 hq.2).summable
  have hpoly := summable_pow_mul_geometric_of_norm_lt_one 1 (norm_conversion_lt_one hq)
  have hshift : Summable (fun m : ℕ => (m : ℝ) * q ^ (m - 1)) := by
    apply (summable_nat_add_iff 1).mp
    simpa [Nat.cast_add_one, add_mul, pow_one] using hpoly.add hgeom
  refine ⟨fun m => k * c0 ^ 2 * ((m : ℝ) * q ^ (m - 1)) + 2 * k * c0 ^ 2 * q ^ m,
    (hshift.mul_left _).add (hgeom.mul_left _), ?_⟩
  intro m s hs
  let p := conversion (k * c0) s
  have hp : p ∈ Ico 0 1 := conversion_mem (mul_pos hk hc0) hs.1
  have hpq : p ≤ q := by
    dsimp [p, q, conversion]
    have hs0 := hs.1
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_left hs.2 (mul_pos hk hc0).le]
  have hu := sub_nonneg.mpr hp.2.le
  have hpow (j : ℕ) := pow_le_one₀ hu (by linarith [hp.1] : 1 - p ≤ 1) (n := j)
  rw [chainProfile_rhs hk hc0 hs.1]
  change ‖k * c0 ^ 2 * m * (1 - p) ^ 4 * p ^ (m - 1) -
    2 * k * c0 ^ 2 * (1 - p) ^ 3 * p ^ m‖ ≤ _
  apply (norm_sub_le _ _).trans
  have hp0 := hp.1
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ k * c0 ^ 2 * m * 1 * q ^ (m - 1) + 2 * k * c0 ^ 2 * 1 * q ^ m := by
      gcongr <;> apply hpow
    _ = _ := by ring

theorem florySmoluchowski_masterEq_solution {k c0 : ℝ} (hk : 0 < k) (hc0 : 0 < c0) :
    let p : ℝ → ℝ := fun t => k * c0 * t / (1 + k * c0 * t)
    let cSol : ℕ → ℝ → ℝ := fun n t =>
      if n = 0 then 0 else c0 * (1 - p t) ^ 2 * p t ^ (n - 1)
    SolvesFlorySmoluchowski k c0 cSol := by
  change SolvesFlorySmoluchowski k c0 (chainProfile k c0)
  constructor
  · simp [chainProfile, conversion]
  · intro n
    simp [chainProfile, conversion]
  · rintro (_ | m) hn t ht
    · omega
    · rw [chainProfile_succ]
      have hp := (conversion_mem (mul_pos hk hc0) ht).1
      positivity
  · exact fun t ht => (hasSum_chainProfile hk hc0 ht).summable
  · intro t ht
    rw [totalChainConc, (hasSum_chainProfile hk hc0 ht).tsum_eq]
    exact mul_pos hc0 (sub_pos.mpr (conversion_mem (mul_pos hk hc0) ht).2)
  · rintro (_ | m) hn
    · omega
    · exact (chainProfile_deriv hk hc0 le_rfl m).hasDerivWithinAt
  · rintro (_ | m) hn t ht
    · omega
    · exact chainProfile_deriv hk hc0 ht.le m
  · exact fun _ hT => chainProfile_bound hk hc0 hT

theorem florySmoluchowski_masterEq_unique {k c0 : ℝ} {c₁ c₂ : ℕ → ℝ → ℝ}
    (hk : 0 < k) (hc0 : 0 < c0)
    (h₁ : SolvesFlorySmoluchowski k c0 c₁) (h₂ : SolvesFlorySmoluchowski k c0 c₂) :
    (∀ t ≥ 0, totalChainConc c₁ t = totalChainConc c₂ t) ∧
    (∀ n ≥ 1, ∀ t ≥ 0, c₁ n t = c₂ n t) := by
  have hM₁ := (florySmoluchowski_totalChains_ode hk hc0 h₁).2
  have hM₂ := (florySmoluchowski_totalChains_ode hk hc0 h₂).2
  refine ⟨fun t ht => (hM₁ t ht).trans (hM₂ t ht).symm, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn t ht
    let d (s : ℝ) := c₁ n s - c₂ n s
    have hzero : d 0 = 0 := by
      change c₁ n 0 - c₂ n 0 = 0
      match n with
      | 0 => omega
      | 1 => exact sub_eq_zero.mpr (h₁.init_monomer.trans h₂.init_monomer.symm)
      | m + 2 => exact sub_eq_zero.mpr ((h₁.init_higher m).trans (h₂.init_higher m).symm)
    have hd (s : ℝ) (hs : 0 < s) :
        HasDerivAt d (-2 * k * (c0 / (1 + k * c0 * s)) * d s) s := by
      have hg : (∑ i ∈ Finset.Ico 1 n, c₁ i s * c₁ (n - i) s) =
          ∑ i ∈ Finset.Ico 1 n, c₂ i s * c₂ (n - i) s := by
        apply Finset.sum_congr rfl
        intro i hi
        obtain ⟨hil, hir⟩ := Finset.mem_Ico.mp hi
        rw [ih i hir hil s hs.le, ih (n - i) (by omega) (by omega) s hs.le]
      apply ((h₁.ode_pos n hn s hs).sub (h₂.ode_pos n hn s hs)).congr_deriv
      simp only [florySmoluchowskiRHS, hg, hM₁ s hs.le, hM₂ s hs.le, d]
      ring
    let W (s : ℝ) := (1 + k * c0 * s) ^ 2
    have hW (s : ℝ) : HasDerivAt W (2 * (1 + k * c0 * s) * (k * c0)) s := by
      apply ((((hasDerivAt_id s).const_mul (k * c0)).const_add 1).fun_pow 2).congr_deriv
      simp
    have he := constant_forward (u := fun s => W s * d s)
      ((hW 0).continuousAt.continuousWithinAt.mul
        ((h₁.ode_zero n hn).sub (h₂.ode_zero n hn)).continuousWithinAt)
      (fun s hs => by
        apply ((hW s).mul (hd s hs)).congr_deriv
        have hden : 0 < 1 + k * c0 * s := by positivity
        dsimp only [W]
        field_simp
        ring) ht
    have hw : W t ≠ 0 := by dsimp [W]; positivity
    rw [hzero, mul_zero] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hw)

theorem sfNumber_sfWeight_of_masterEq {k c0 : ℝ} {c : ℕ → ℝ → ℝ}
    (hk : 0 < k) (hc0 : 0 < c0) (h : SolvesFlorySmoluchowski k c0 c)
    {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    let p := k * c0 * t / (1 + k * c0 * t)
    totalChainConc c t = c0 / (1 + k * c0 * t) ∧
    c (m + 1) t / totalChainConc c t = sfNumber p m ∧
    ((m + 1 : ℕ) : ℝ) * c (m + 1) t / c0 = sfWeight p m := by
  have hsol : SolvesFlorySmoluchowski k c0 (chainProfile k c0) :=
    florySmoluchowski_masterEq_solution hk hc0
  obtain ⟨hTotals, hLengths⟩ := florySmoluchowski_masterEq_unique hk hc0 h hsol
  have he := hLengths (m + 1) (by omega) t ht
  have hM := (florySmoluchowski_totalChains_ode hk hc0 h).2 t ht
  let p := conversion (k * c0) t
  have hp := conversion_mem (mul_pos hk hc0) ht
  have hmass : totalChainConc c t = c0 * (1 - p) :=
    (hTotals t ht).trans
      (hasSum_chainProfile hk hc0 ht).tsum_eq
  refine ⟨hM, ?_, ?_⟩ <;> rw [he, chainProfile_succ]
  · change c0 * (1 - p) ^ 2 * p ^ m / totalChainConc c t = (1 - p) * p ^ m
    rw [hmass]
    apply (div_eq_iff (mul_pos hc0 (sub_pos.mpr hp.2)).ne').2
    ring
  · change (m + 1 : ℕ) * (c0 * (1 - p) ^ 2 * p ^ m) / c0 =
        ((m + 1 : ℕ) : ℝ) * (1 - p) ^ 2 * p ^ m
    field_simp

theorem floryStockmayerDPw_of_branching_expectation {f : ℕ} {p : ℝ}
    (hf : 3 ≤ f) (hp0 : 0 < p) :
    ((∃ Warm > 0, SatisfiesTreeBranchExpectation f p Warm) ↔ p < gelPoint f) ∧
    (∀ Warm, SatisfiesTreeBranchExpectation f p Warm → p < gelPoint f →
      1 + (f : ℝ) * Warm = floryStockmayerDPw f p) := by
  have hbalance (W : ℝ) : SatisfiesTreeBranchExpectation f p W ↔
      (1 - ((f : ℝ) - 1) * p) * W = p := by
    unfold SatisfiesTreeBranchExpectation
    constructor <;> intro he <;> linarith only [he]
  constructor
  · constructor
    · rintro ⟨W, hW, he⟩
      have hd := pos_of_mul_pos_left ((hbalance W).mp he ▸ hp0) hW.le
      rw [gelPoint, lt_div_iff₀ (functionality_pos hf)]
      linarith only [hd]
    · intro hp
      have hd := pregel_denom_pos hf hp
      exact ⟨_, div_pos hp0 hd, (hbalance _).mpr (mul_div_cancel₀ p hd.ne')⟩
  · intro W he hp
    apply (eq_div_iff (pregel_denom_pos hf hp).ne').2
    have hb := (hbalance W).mp he
    linear_combination ((f : ℝ)) * hb

theorem firstPrinciples_stepGrowth_witness :
    ∃ c : ℕ → ℝ → ℝ, SolvesFlorySmoluchowski 1 1 c ∧
      totalChainConc c 1 = 1 / 2 ∧ carothersDPn (1 - totalChainConc c 1 / 1) = 2 ∧
      (∀ m, c (m + 1) 1 / totalChainConc c 1 = sfNumber (1 / 2) m ∧
        ((m + 1 : ℕ) : ℝ) * c (m + 1) 1 / 1 = sfWeight (1 / 2) m) ∧
      gelPoint 3 = 1 / 2 ∧ (1 / 4 : ℝ) < gelPoint 3 ∧
      SatisfiesTreeBranchExpectation 3 (1 / 4) (1 / 2) ∧
      (1 + 3 * (1 / 2 : ℝ)) = 5 / 2 ∧ floryStockmayerDPw 3 (1 / 4) = 5 / 2 := by
  have h : SolvesFlorySmoluchowski 1 1 (chainProfile 1 1) :=
    florySmoluchowski_masterEq_solution zero_lt_one zero_lt_one
  have dist (m : ℕ) := sfNumber_sfWeight_of_masterEq zero_lt_one zero_lt_one h
    (t := 1) zero_le_one m
  have hm : totalChainConc (chainProfile 1 1) 1 = 1 / 2 := by convert (dist 0).1 using 1; norm_num
  refine ⟨_, h, hm, ?_, ?_, ?_⟩
  · norm_num [hm, carothersDPn]
  · intro m
    convert (dist m).2 using 2 <;> norm_num
  · norm_num [gelPoint, SatisfiesTreeBranchExpectation, floryStockmayerDPw]

end

theorem modelAssumptions_nonempty : ModelAssumptions (1 / 2) (fun _ => 1 / 2) (fun _ => 0) :=
  ⟨⟨by norm_num, by norm_num⟩, fun _ => rfl, fun _ => rfl⟩

end ChemPaperLib.PolymerAndSoftMatter.StepGrowth
