import ChemPaperLib.ChemicalEngineering.McCabeThiele
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Topology.Algebra.Order.Field

/-! # Underwood equations for minimum reflux

## ModelAssumptions

A single feed with quality `q` enters a column with constant relative volatilities and
constant molar overflow. The feed has positive mole fractions summing to one. Components
with equal volatilities are grouped. A heavy key and a light key bound an open interval
containing no other volatility. The feed equation uses the convention
`∑ αᵢ zᵢ / (αᵢ - θ) = 1 - q`. The distillate fractions are nonnegative and sum to one.
For a specified split the second Underwood equation is the minimum-vapor balance at an
active key interval. In the ternary distributed-split example, both active intervals give
the same vapor requirement for the specified distillate composition.

## Scope and Catalog Clarifications

For `n` distinct volatilities there are `n - 1` candidate roots, one strictly between
each consecutive pair. The degree-`n` feed polynomial for `q ≠ 1` can also have an
exterior root. For example, at `q = 0` normalization gives the root `θ = 0`, below every
volatility. At `q = 1` the degree-`n` term vanishes.

On each key interval the feed and distillate sums increase strictly in the root. Hence
increasing feed quality decreases the root and the algebraic minimum reflux, reversing
the feed-quality sign in the catalog. Increasing purity means transferring distillate
mole fraction from the heavy key to the light key at fixed feed and fixed other fractions.

`minReflux` is the algebraic Underwood pinch threshold for the selected active root.
At feed composition it equals `-q`, so for `q ≥ 0` its maximum with zero tends to zero
as the distillate approaches the feed. A two-section column also requires nonnegative
stripping vapor `V_B = (R + 1) D - (1 - q) F`. For `D > 0` this imposes the additional
bound `R ≥ (1 - q) F / D - 1`. For example, at `q = 0` and `D/F = 1/2` it requires
`R ≥ 1` even in the zero-separation limit. For `q ≥ 1` the stripping condition follows
from nonnegative reflux, feed and distillate flows. At saturated liquid feed the binary
pinch threshold agrees with the equilibrium-pinch formula of McCabe and Thiele.

Reference: A. J. V. Underwood, *Fractional distillation of multicomponent mixtures*,
Chemical Engineering Progress **44** (1948), 603–614.
-/

namespace ChemPaperLib.ChemicalEngineering.UnderwoodReflux

noncomputable section

open Set Filter
open scoped Topology BigOperators

variable {ι : Type*} [Fintype ι]

/-- Volatilities, feed composition, and two adjacent keys in order of increasing volatility. -/
structure ModelAssumptions (ι : Type*) [Fintype ι] where
  vol : ι → ℝ
  feed : ι → ℝ
  heavy : ι
  light : ι
  vol_pos : ∀ i, 0 < vol i
  distinct : Function.Injective vol
  feed_pos : ∀ i, 0 < feed i
  feed_sum : ∑ i, feed i = 1
  ordered : vol heavy < vol light
  adjacent : ∀ i, vol i ≤ vol heavy ∨ vol light ≤ vol i

/-- Underwood's sum for either the feed or the distillate composition. -/
def underwoodSum (a x : ι → ℝ) (t : ℝ) : ℝ := ∑ i, a i * x i / (a i - t)

variable (m : ModelAssumptions ι)

private theorem offPole {t : ℝ} (ht : t ∈ Ioo (m.vol m.heavy) (m.vol m.light)) (i : ι) :
    m.vol i - t ≠ 0 := by
  rcases m.adjacent i with hi | hi
  · exact (sub_neg.mpr (hi.trans_lt ht.1)).ne
  · exact (sub_pos.mpr (ht.2.trans_le hi)).ne'

/-- Strict increase also holds for a distillate with absent components. -/
theorem sum_strictMonoOn (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hp : ∃ i, 0 < x i) :
    StrictMonoOn (underwoodSum m.vol x) (Ioo (m.vol m.heavy) (m.vol m.light)) := by
  intro s hs t ht hst
  have hinv (i : ι) : (m.vol i - s)⁻¹ < (m.vol i - t)⁻¹ := by
    rcases m.adjacent i with hi | hi
    · exact (inv_lt_inv_of_neg (sub_neg.mpr (hi.trans_lt hs.1))
        (sub_neg.mpr (hi.trans_lt ht.1))).2 (by linarith)
    · exact strictAntiOn_inv_pos (sub_pos.mpr (ht.2.trans_le hi))
        (sub_pos.mpr (hs.2.trans_le hi)) (by linarith)
  obtain ⟨j, hj⟩ := hp
  unfold underwoodSum
  simp only [div_eq_mul_inv]
  exact Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hinv i).le
    (mul_nonneg (m.vol_pos i).le (hx i))) ⟨j, Finset.mem_univ j,
    mul_lt_mul_of_pos_left (hinv j) (mul_pos (m.vol_pos j) hj)⟩

theorem feed_strictMonoOn : StrictMonoOn (underwoodSum m.vol m.feed)
    (Ioo (m.vol m.heavy) (m.vol m.light)) :=
  sum_strictMonoOn m _ (fun i => (m.feed_pos i).le) ⟨_, m.feed_pos m.heavy⟩

private theorem feed_continuousOn : ContinuousOn (underwoodSum m.vol m.feed)
    (Ioo (m.vol m.heavy) (m.vol m.light)) := by
  apply continuousOn_finsetSum
  intro i _
  exact continuousOn_const.div (continuousOn_const.sub continuousOn_id) (fun t ht => offPole m ht i)

private theorem regularPart [DecidableEq ι] (j : ι) :
    ContinuousAt (fun t => ∑ i ∈ Finset.univ.erase j, m.vol i * m.feed i / (m.vol i - t))
      (m.vol j) := by
  apply tendsto_finsetSum
  intro i hi
  exact continuousAt_const.div (continuousAt_const.sub continuousAt_id)
    (sub_ne_zero.mpr (m.distinct.ne (Finset.ne_of_mem_erase hi)))

/-- Approaching the heavy-key volatility from above gives the negative vertical asymptote. -/
theorem feed_tendsto_atBot : Tendsto (underwoodSum m.vol m.feed) (𝓝[>] (m.vol m.heavy)) atBot := by
  classical
  let j := m.heavy
  have hz : Tendsto (fun t => m.vol j - t) (𝓝[>] (m.vol j)) (𝓝[<] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa [id_def] using (tendsto_const_nhds (x := m.vol j)).sub
        (continuousWithinAt_id.tendsto : Tendsto (fun t : ℝ => t) (𝓝[>] (m.vol j)) (𝓝 (m.vol j)))
    · filter_upwards [self_mem_nhdsWithin] with t ht using (show m.vol j - t < 0 from sub_neg.mpr ht)
  have hp := (tendsto_inv_nhdsLT_zero.comp hz).const_mul_atBot (mul_pos (m.vol_pos j) (m.feed_pos j))
  convert (regularPart m j).continuousWithinAt.tendsto.add_atBot hp using 1
  funext t
  simpa only [underwoodSum, div_eq_mul_inv, Function.comp_apply] using
    (Finset.sum_erase_add _ (fun i => m.vol i * m.feed i * (m.vol i - t)⁻¹)
      (Finset.mem_univ j)).symm

/-- Approaching the light-key volatility from below gives the positive vertical asymptote. -/
theorem feed_tendsto_atTop : Tendsto (underwoodSum m.vol m.feed) (𝓝[<] (m.vol m.light)) atTop := by
  classical
  let j := m.light
  have hz : Tendsto (fun t => m.vol j - t) (𝓝[<] (m.vol j)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa [id_def] using (tendsto_const_nhds (x := m.vol j)).sub
        (continuousWithinAt_id.tendsto : Tendsto (fun t : ℝ => t) (𝓝[<] (m.vol j)) (𝓝 (m.vol j)))
    · filter_upwards [self_mem_nhdsWithin] with t ht using (show 0 < m.vol j - t from sub_pos.mpr ht)
  have hp := (tendsto_inv_nhdsGT_zero.comp hz).const_mul_atTop (mul_pos (m.vol_pos j) (m.feed_pos j))
  convert (regularPart m j).continuousWithinAt.tendsto.add_atTop hp using 1
  funext t
  simpa only [underwoodSum, div_eq_mul_inv, Function.comp_apply] using
    (Finset.sum_erase_add _ (fun i => m.vol i * m.feed i * (m.vol i - t)⁻¹)
      (Finset.mem_univ j)).symm

/-- Each consecutive pair brackets exactly one candidate root at any feed quality.
With `n` volatilities this gives `n - 1` inter-volatility candidates. The feed polynomial
can also have an exterior root, such as zero at `q = 0`. -/
theorem existsUnique_root (q : ℝ) : ∃! t, t ∈ Ioo (m.vol m.heavy) (m.vol m.light) ∧
    underwoodSum m.vol m.feed t = 1 - q := by
  obtain ⟨t, ht, he⟩ := isPreconnected_Ioo.intermediate_value_Iii
    (le_principal_iff.mpr (Ioo_mem_nhdsGT m.ordered))
    (le_principal_iff.mpr (Ioo_mem_nhdsLT m.ordered)) (feed_continuousOn m)
    (feed_tendsto_atBot m) (feed_tendsto_atTop m) (mem_univ (1-q))
  exact ⟨t, ⟨ht, he⟩, fun s hs => (feed_strictMonoOn m).injOn hs.1 ht (hs.2.trans he.symm)⟩

/-- The unique Underwood root for the selected active key interval. -/
def root (q : ℝ) : ℝ := (existsUnique_root m q).exists.choose

theorem root_spec (q : ℝ) : root m q ∈ Ioo (m.vol m.heavy) (m.vol m.light) ∧
    underwoodSum m.vol m.feed (root m q) = 1 - q := (existsUnique_root m q).exists.choose_spec

theorem root_strictAnti : StrictAnti (root m) := by
  intro q r h
  apply ((feed_strictMonoOn m).lt_iff_lt (root_spec m r).1 (root_spec m q).1).mp
  rw [(root_spec m r).2, (root_spec m q).2]
  linarith

/-- Clearing the feed denominators gives a polynomial with one factor omitted per summand. -/
def feedPolynomial (a z : ι → ℝ) (q : ℝ) : Polynomial ℝ := by
  classical
  let p := fun i => Polynomial.C (a i) - Polynomial.X
  exact (∑ i, Polynomial.C (a i * z i) * ∏ j ∈ Finset.univ.erase i, p j) -
    Polynomial.C (1 - q) * ∏ i, p i

/-- Off the poles the polynomial and rational feed equations have exactly the same roots.
This includes exterior roots (e.g. zero at `q = 0` for a normalized positive-volatility
feed) in addition to the inter-volatility candidates characterized by `existsUnique_root`. -/
theorem polynomial_eq_zero_iff (a z : ι → ℝ) (q t : ℝ) (h : ∀ i, a i - t ≠ 0) :
    (feedPolynomial a z q).eval t = 0 ↔ underwoodSum a z t = 1 - q := by
  classical
  have hterm (i : ι) : a i * z i / (a i - t) * (∏ j, (a j - t)) =
      a i * z i * ∏ j ∈ Finset.univ.erase i, (a j - t) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j => a j - t) (Finset.mem_univ i),
      ← mul_assoc, div_mul_cancel₀ _ (h i)]
  have hd := Finset.prod_ne_zero_iff.mpr (fun i (_ : i ∈ Finset.univ) => h i)
  simp only [feedPolynomial, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_X, sub_eq_zero]
  conv_rhs => rw [← mul_left_inj' hd, underwoodSum, Finset.sum_mul]
  simp only [hterm]

/-- Algebraic feed-pinch threshold on the chosen branch, in moles reflux per mole distillate. -/
def minReflux (x : ι → ℝ) (q : ℝ) : ℝ := underwoodSum m.vol x (root m q) - 1

theorem reflux_equation (x : ι → ℝ) (q : ℝ) :
    minReflux m x q + 1 = underwoodSum m.vol x (root m q) := by simp [minReflux]

/-- For either section, the homogeneous constant-volatility tray map sends a normalized mode
`v` to `((L vᵢ + dᵢ) / αᵢ)ᵢ`, where `dᵢ` is signed net product flow. Its eigenvalue `k`
and characteristic root satisfy `k θ = L`. Summing component balances with the pole factors
eliminated gives the section vapor rate. The mode can have signed entries. -/
private theorem section_vapor (t L k : ℝ) (d v : ι → ℝ) (ht : ∀ i, m.vol i - t ≠ 0)
    (hv : ∑ i, v i = 1) (hk : k * t = L)
    (balance : ∀ i, k * m.vol i * v i = L * v i + d i) :
    underwoodSum m.vol d t = L + ∑ i, d i := by
  subst L
  have term (i : ι) : m.vol i * d i / (m.vol i - t) = k * t * v i + d i := by
    rw [div_eq_iff (ht i), ← balance i]
    linear_combination -(m.vol i) * balance i
  simp only [underwoodSum, term, Finset.sum_add_distrib, ← Finset.mul_sum, hv, mul_one]

/-- On a one-mole feed basis, let `d` and `b` denote component flows to the products and
`L` and `S` the upper and lower liquid rates. Applying the two section balances at their
common characteristic root gives the feed equation from `L + q = S` and `d + b = z`.
The normalized characteristic modes `v` and `w` may have signed entries. -/
theorem root_of_section_balances (t q L S k u : ℝ) (d b v w : ι → ℝ)
    (ht : t ∈ Ioo (m.vol m.heavy) (m.vol m.light))
    (material : ∀ i, d i + b i = m.feed i) (liquid : L + q = S)
    (hv : ∑ i, v i = 1) (hw : ∑ i, w i = 1) (hk : k * t = L) (hu : u * t = S)
    (rect : ∀ i, k * m.vol i * v i = L * v i + d i)
    (strip : ∀ i, u * m.vol i * w i = S * w i - b i) : t = root m q := by
  have top := section_vapor m t L k d v (offPole m ht) hv hk rect
  have bot := section_vapor m t S u (fun i => -b i) w (offPole m ht) hw hu
    (by simpa only [sub_eq_add_neg] using strip)
  have total : (∑ i, d i) + ∑ i, b i = 1 := by
    simpa only [← Finset.sum_add_distrib, material] using
      (m.feed_sum : ∑ i, m.feed i = 1)
  have split : underwoodSum m.vol m.feed t =
      underwoodSum m.vol d t - underwoodSum m.vol (fun i => -b i) t := by
    simp only [underwoodSum, ← material, mul_add, add_div, mul_neg, neg_div,
      Finset.sum_neg_distrib, sub_neg_eq_add, Finset.sum_add_distrib]
  apply (existsUnique_root m q).unique _ (root_spec m q)
  refine ⟨ht, ?_⟩
  rw [split, top, bot, Finset.sum_neg_distrib]
  linarith

/-- On a one-mole distillate basis the rectifying liquid rate equals the reflux ratio.
Its normalized characteristic mode gives the second Underwood equation. -/
theorem reflux_of_rectifying_mode (x v : ι → ℝ) (q R k : ℝ) (hx : ∑ i, x i = 1)
    (hv : ∑ i, v i = 1) (hk : k * root m q = R)
    (balance : ∀ i, k * m.vol i * v i = R * v i + x i) :
    R = minReflux m x q := by
  rw [minReflux, section_vapor m _ R k x v (offPole m (root_spec m q).1) hv hk balance, hx]
  ring

/-- Given the two vapor balances, the combined reflux bound is equivalent to meeting the
active-root vapor requirement with nonnegative stripping vapor and reflux. -/
theorem physical_reflux_bound_iff (x : ι → ℝ) (q F D R V_T V_B : ℝ) (hD : 0 < D)
    (rect : V_T = (R + 1) * D) (strip : V_B = V_T - (1 - q) * F) :
    max (max (minReflux m x q) ((1 - q) * F / D - 1)) 0 ≤ R ↔
      underwoodSum m.vol x (root m q) * D ≤ V_T ∧ 0 ≤ V_B ∧ 0 ≤ R := by
  rw [strip, rect, ← reflux_equation, mul_le_mul_iff_left₀ hD, add_le_add_iff_right,
    sub_nonneg, ← div_le_iff₀ hD, ← sub_le_iff_le_add]
  simp only [max_le_iff, and_assoc]

/-- When the active-root vapor rate covers the feed vapor contribution and the pinch
reflux is nonnegative, that reflux attains the combined bound with nonnegative vapor
in both sections. -/
theorem active_root_feasible (x : ι → ℝ) (q F D : ℝ) (hD : 0 < D)
    (hR : 0 ≤ minReflux m x q)
    (hfeed : (1 - q) * F ≤ (minReflux m x q + 1) * D) :
    let V_T := (minReflux m x q + 1) * D
    0 ≤ V_T ∧ 0 ≤ V_T - (1 - q) * F ∧
      max (max (minReflux m x q) ((1 - q) * F / D - 1)) 0 = minReflux m x q := by
  dsimp only
  have hstrip := sub_nonneg.mpr hfeed
  refine ⟨mul_nonneg (by linarith) hD.le, hstrip, le_antisymm ?_ ?_⟩
  · apply (physical_reflux_bound_iff m x q F D _ _ _ hD rfl rfl).2
    exact ⟨by rw [reflux_equation], hstrip, hR⟩
  · exact (le_max_left _ _).trans (le_max_left _ _)

/-- A saturated or subcooled liquid feed leaves nonnegative vapor below the feed stage
whenever reflux and both external flow rates are nonnegative. -/
theorem stripping_vapor_nonneg_of_liquid_feed {q F D R : ℝ} (hq : 1 ≤ q) (hF : 0 ≤ F)
    (hD : 0 ≤ D) (hR : 0 ≤ R) : 0 ≤ (R + 1) * D - (1 - q) * F :=
  sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq) hF).trans
    (mul_nonneg (by linarith) hD))

/-- A normalized split is on the nonnegative-reflux branch precisely when the signed
reciprocal-volatility gaps, weighted by distillate fraction, sum to a nonnegative value.
This also covers a sharp split supported above the active root. -/
theorem minReflux_nonneg_iff (x : ι → ℝ) (q : ℝ) (hx : ∑ i, x i = 1) :
    0 ≤ minReflux m x q ↔ 0 ≤ ∑ i, x i / (m.vol i - root m q) := by
  have hterm (i : ι) : m.vol i * x i / (m.vol i - root m q) =
      x i + root m q * (x i / (m.vol i - root m q)) := by
    field_simp [offPole m (root_spec m q).1 i]
    ring
  have ht := (m.vol_pos m.heavy).trans (root_spec m q).1.1
  simp only [minReflux, underwoodSum, hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hx]
  rw [add_comm, add_sub_cancel_right, mul_nonneg_iff_of_pos_left ht]

theorem sharp_split_nonneg (x : ι → ℝ) (q : ℝ) (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1)
    (sharp : ∀ i, m.vol i ≤ m.vol m.heavy → x i = 0) : 0 ≤ minReflux m x q := by
  apply (minReflux_nonneg_iff m x q hs).2
  apply Finset.sum_nonneg
  intro i _
  rcases m.adjacent i with hi | hi
  · simp [sharp i hi]
  · exact div_nonneg (hx i) (sub_nonneg.mpr ((root_spec m q).1.2.le.trans hi))

theorem minReflux_strictAnti_quality (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1) :
    StrictAnti (minReflux m x) := by
  have hp := (Finset.sum_pos_iff_of_nonneg (fun i (_ : i ∈ Finset.univ) => hx i)).mp
    (show 0 < ∑ i, x i by rw [hs]; norm_num)
  obtain ⟨i, _, hi⟩ := hp
  intro q r h
  exact sub_lt_sub_right ((sum_strictMonoOn m x hx ⟨i, hi⟩)
    (root_spec m r).1 (root_spec m q).1 (root_strictAnti m h)) _

/-- Move an amount of distillate fraction from the heavy key to the light key. The physical
range for a nonnegative initial composition is from zero to the initial heavy-key fraction. -/
def enrich (x : ι → ℝ) (p : ℝ) (i : ι) : ℝ := by
  classical
  exact x i + (if i = m.light then p else 0) - (if i = m.heavy then p else 0)

theorem minReflux_enrich (x : ι → ℝ) (q p : ℝ) :
    minReflux m (enrich m x p) q = minReflux m x q +
      (m.vol m.light / (m.vol m.light - root m q) -
        m.vol m.heavy / (m.vol m.heavy - root m q)) * p := by
  classical
  simp [minReflux, underwoodSum, enrich, mul_sub, mul_add, add_div, sub_div, mul_ite, ite_div,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

theorem minReflux_strictMono_purity (x : ι → ℝ) (q : ℝ) :
    StrictMono (fun p => minReflux m (enrich m x p) q) := by
  intro p r h
  dsimp only
  rw [minReflux_enrich, minReflux_enrich]
  have ht := (root_spec m q).1
  exact add_lt_add_right (mul_lt_mul_of_pos_left h (sub_pos.mpr
    ((div_neg_of_pos_of_neg (m.vol_pos _) (sub_neg.mpr ht.1)).trans
      (div_pos (m.vol_pos _) (sub_pos.mpr ht.2))))) _

/-- Removing separation demand gives the exact algebraic limit for every feed quality. -/
theorem tendsto_minReflux_feed (q : ℝ) :
    Tendsto (fun x => minReflux m x q) (𝓝 m.feed) (𝓝 (-q)) := by
  have hc : Continuous (fun x => minReflux m x q) := by
    unfold minReflux underwoodSum
    fun_prop
  have he : minReflux m m.feed q = -q := by rw [minReflux, (root_spec m q).2]; ring
  rw [← he]
  exact hc.continuousAt

/-- The pinch threshold clipped at zero tends to zero. The stripping-flow bound at fixed
product recovery is a separate term in `physical_reflux_bound_iff`. -/
theorem tendsto_physicalReflux_zero (q : ℝ) (hq : 0 ≤ q) :
    Tendsto (fun x => max 0 (minReflux m x q)) (𝓝 m.feed) (𝓝 0) := by
  simpa [max_eq_left (neg_nonpos.mpr hq)] using
    (tendsto_const_nhds (x := (0 : ℝ))).max (tendsto_minReflux_feed m q)

/-- Binary composition indexed by the light component (`true`) and heavy component (`false`). -/
def binaryFraction (x : ℝ) (i : Bool) : ℝ := if i then x else 1 - x

/-- Binary feed with heavy-component volatility normalized to one. -/
def binaryModel (a z : ℝ) (ha : 1 < a) (hz : z ∈ Ioo 0 1) : ModelAssumptions Bool where
  vol := fun i => if i then a else 1
  feed := binaryFraction z
  heavy := false
  light := true
  vol_pos := by intro i; cases i <;> simp [zero_lt_one.trans ha]
  distinct := by intro i j; cases i <;> cases j <;> simp [ha.ne, ha.ne']
  feed_pos := by intro i; cases i <;> simp [binaryFraction, hz.1, hz.2]
  feed_sum := by simp [binaryFraction]
  ordered := ha
  adjacent := by intro i; cases i <;> simp

private theorem root_eq_of_solution {q t : ℝ} (ht : t ∈ Ioo (m.vol m.heavy) (m.vol m.light))
    (he : underwoodSum m.vol m.feed t = 1 - q) : root m q = t :=
  (existsUnique_root m q).unique (root_spec m q) ⟨ht, he⟩

private theorem binary_bounds {a z : ℝ} (ha : 1 < a) (hz : z ∈ Ioo 0 1) :
    a / (1 + (a - 1) * z) ∈ Ioo 1 a := by
  have hd := McCabeThiele.yStar_denom_pos ha hz.1.le
  constructor
  · rw [lt_div_iff₀ hd]
    nlinarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hz.2)]
  · rw [div_lt_iff₀ hd]
    nlinarith [mul_pos (mul_pos (zero_lt_one.trans ha) (sub_pos.mpr ha)) hz.1]

private theorem binary_sum_liquid {a z : ℝ} (ha : 1 < a) (hz : z ∈ Ioo 0 1) (x : ℝ) :
    underwoodSum (binaryModel a z ha hz).vol (binaryFraction x) (a / (1 + (a-1)*z)) =
      (x - z) / (McCabeThiele.yStar a z - z) := by
  have hd := McCabeThiele.yStar_denom_pos ha hz.1.le
  have ht := binary_bounds ha hz
  have hg := McCabeThiele.yStar_gt_self ha hz.1 hz.2
  simp only [underwoodSum, binaryModel, binaryFraction, Fintype.sum_bool, Bool.false_eq_true,
    ite_false, ite_true, one_mul]
  have hl := (sub_pos.mpr ht.2).ne'
  have hh := (sub_neg.mpr ht.1).ne
  rw [div_add_div _ _ hl hh, div_eq_div_iff (mul_ne_zero hl hh) (sub_pos.mpr hg).ne',
    McCabeThiele.yStar]
  set d := 1 + (a - 1) * z with he
  field_simp [hd.ne']
  rw [he]
  ring

theorem binary_root_liquid {a z : ℝ} (ha : 1 < a) (hz : z ∈ Ioo 0 1) :
    root (binaryModel a z ha hz) 1 = a / (1 + (a - 1) * z) := by
  apply root_eq_of_solution _ (binary_bounds ha hz)
  simpa [binaryModel] using binary_sum_liquid ha hz z

theorem binary_reflux_liquid {a z : ℝ} (ha : 1 < a) (hz : z ∈ Ioo 0 1) (x : ℝ) :
    minReflux (binaryModel a z ha hz) (binaryFraction x) 1 =
      (x - McCabeThiele.yStar a z) / (McCabeThiele.yStar a z - z) := by
  rw [minReflux, binary_root_liquid, binary_sum_liquid]
  field_simp [(sub_pos.mpr (McCabeThiele.yStar_gt_self ha hz.1 hz.2)).ne']
  ring

/-- The saturated-liquid binary Underwood threshold is exactly the upstream column threshold. -/
theorem binary_eq_mccabeThiele (c : McCabeThiele.Column) :
    minReflux (binaryModel c.vol c.feed c.vol_gt_one
      ⟨c.bottoms_pos.trans c.bottoms_lt_feed, c.feed_lt_distillate.trans c.distillate_lt_one⟩)
      (binaryFraction c.distillate) 1 = c.minReflux :=
  binary_reflux_liquid _ _ _

/-- At pure light distillate the saturated-liquid threshold is positive and vanishes as the
relative volatility grows, with exact value `1 / ((a - 1) * z)`. -/
theorem binary_pure_reflux {a z : ℝ} (ha : 1 < a) (hz : z ∈ Ioo 0 1) :
    minReflux (binaryModel a z ha hz) (binaryFraction 1) 1 = 1 / ((a - 1) * z) := by
  rw [binary_reflux_liquid, div_eq_div_iff (sub_pos.mpr (McCabeThiele.yStar_gt_self ha hz.1 hz.2)).ne'
    (mul_pos (sub_pos.mpr ha) hz.1).ne', McCabeThiele.yStar]
  set d := 1 + (a - 1) * z with he
  have hd : 0 < d := McCabeThiele.yStar_denom_pos ha hz.1.le
  field_simp [hd.ne']
  rw [he]
  ring

theorem tendsto_binary_pure_reflux {z : ℝ} (hz : z ∈ Ioo 0 1) :
    Tendsto (fun a : Ioi (1 : ℝ) => minReflux (binaryModel a z a.property hz) (binaryFraction 1) 1)
      atTop (𝓝 0) := by
  simp only [binary_pure_reflux]
  simp only [one_div]
  apply tendsto_inv_atTop_zero.comp (f := fun a : Ioi (1 : ℝ) => ((a : ℝ) - 1) * z)
  apply Tendsto.atTop_mul_const hz.1
  apply (tendsto_comp_val_Ioi_atTop (f := fun a : ℝ => a - 1)).mpr
  simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id

/-- Exact feed-quality comparison at equal binary feed fractions and pure light distillate. -/
theorem binary_example :
    let m := binaryModel 2 (1/2) (by norm_num) (by constructor <;> norm_num)
    root m 0 = 3/2 ∧ root m 1 = 4/3 ∧
      minReflux m (binaryFraction 1) 0 = 3 ∧ minReflux m (binaryFraction 1) 1 = 2 := by
  dsimp only
  have hq : root (binaryModel 2 (1/2) (by norm_num) (by constructor <;> norm_num)) 0 = 3/2 := by
    apply root_eq_of_solution
    · constructor <;> norm_num [binaryModel]
    · norm_num [underwoodSum, binaryModel, binaryFraction, Fintype.sum_bool]
  refine ⟨hq, ?_, ?_, ?_⟩
  · rw [binary_root_liquid]; norm_num
  · rw [minReflux, hq]; norm_num [underwoodSum, binaryModel, binaryFraction, Fintype.sum_bool]
  · rw [binary_pure_reflux]; norm_num

/-- Worked three-component feed with a choice of lower or upper adjacent interval. -/
def ternaryModel (upper : Bool) : ModelAssumptions (Fin 3) where
  vol := ![1, 2, 4]
  feed := ![16/27, 6/27, 5/27]
  heavy := if upper then 1 else 0
  light := if upper then 2 else 1
  vol_pos := by intro i; fin_cases i <;> norm_num
  distinct := by intro i j; fin_cases i <;> fin_cases j <;> norm_num
  feed_pos := by intro i; fin_cases i <;> norm_num
  feed_sum := by norm_num [Fin.sum_univ_succ]
  ordered := by cases upper <;> norm_num
  adjacent := by intro i; cases upper <;> fin_cases i <;> norm_num

/-- Both active roots give the same positive reflux for the distributed ternary distillate
`(0, 2/7, 5/7)`, with normalized feed `(16/27, 6/27, 5/27)` and volatilities `(1, 2, 4)`. -/
theorem ternary_example :
    let x : Fin 3 → ℝ := ![0, 2/7, 5/7]
    (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧
      root (ternaryModel false) 1 = 3/2 ∧ root (ternaryModel true) 1 = 3 ∧
      minReflux (ternaryModel false) x 1 = 9/7 ∧ minReflux (ternaryModel true) x 1 = 9/7 := by
  have hlo : root (ternaryModel false) 1 = 3/2 := by
    apply root_eq_of_solution
    · constructor <;> norm_num [ternaryModel]
    · norm_num [ternaryModel, underwoodSum, Fin.sum_univ_succ]
  -- For the upper interval, derive the root directly from both section modes. Per mole of
  -- saturated liquid feed the product rates are 7/27 overhead and 20/27 bottoms.
  have hhi : root (ternaryModel true) 1 = 3 := by
    symm
    apply root_of_section_balances (ternaryModel true) 3 1 (1/3) (4/3) (1/9) (4/9)
      ![0, 2/27, 5/27] ![16/27, 4/27, 0] ![0, -2/3, 5/3] ![2/3, 1/3, 0]
    · constructor <;> norm_num [ternaryModel]
    · intro i; fin_cases i <;> norm_num [ternaryModel]
    · norm_num
    · norm_num [Fin.sum_univ_succ]
    · norm_num [Fin.sum_univ_succ]
    · norm_num
    · norm_num
    · intro i; fin_cases i <;> norm_num [ternaryModel]
    · intro i; fin_cases i <;> norm_num [ternaryModel]
  dsimp only
  refine ⟨?_, ?_, hlo, hhi, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_succ]
  · rw [minReflux, hlo]; norm_num [ternaryModel, underwoodSum, Fin.sum_univ_succ]
  · rw [minReflux, hhi]; norm_num [ternaryModel, underwoodSum, Fin.sum_univ_succ]

end

/-- Unconditional realizability witness for three-component Underwood reflux assumptions. -/
theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions (Fin 3)) :=
  ⟨ternaryModel false⟩

end ChemPaperLib.ChemicalEngineering.UnderwoodReflux
