import ChemPaperLib.Kinetics.ArrheniusLaw
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Radical halogenation at competing C-H sites

Within one halogen series the Arrhenius prefactor is common to the sites.
The activation barrier interpolates between a site-independent early barrier
and a late barrier shifted by the bond dissociation energy (BDE). The
intercept absorbs the common energy reference. Bond energies and barriers
are molar energies in the units of R*T.

Each abstraction gives one product. Constant available site abundances and
the same integrated carrier exposure give the two product amounts. This
model omits termination, steric, polar and diffusion effects. Chlorination
and bromination can have different prefactors and intercepts. Their ordering
in Hammond sensitivity and the ordering of the three BDEs are physical inputs.
-/

namespace ChemPaperLib.OrganicAndInorganic.RadicalHalogenationSelectivity

noncomputable section

open ChemPaperLib.Kinetics.ArrheniusLaw (arrhenius arrhenius_pos)
open Filter Topology

/-- Site-independent kinetic parameters for one halogen. -/
structure Halogen where
  prefactor : ℝ
  intercept : ℝ

/-- Linear interpolation of the early and late barrier estimates. -/
def barrier (h : Halogen) (alpha bond : ℝ) : ℝ :=
  (1 - alpha) * h.intercept + alpha * (h.intercept + bond)

/-- Per-site propagation constant for abstraction at the specified bond. -/
def siteRate (h : Halogen) (alpha R T bond : ℝ) : ℝ :=
  arrhenius h.prefactor (barrier h alpha bond) R T

/-- Amount formed by mass action over a common integrated radical exposure. -/
def amount (exposure sites k : ℝ) : ℝ := exposure * (sites * k)

/-- Fraction of the first product among the two products. -/
def fraction (first second : ℝ) : ℝ := first / (first + second)

/-- Per-site selectivity for the first bond relative to the reference bond. -/
def selectivity (h : Halogen) (alpha R T bond reference : ℝ) : ℝ :=
  siteRate h alpha R T bond / siteRate h alpha R T reference

private theorem rate_pos {h : Halogen} (hp : 0 < h.prefactor) (alpha R T bond : ℝ) :
    0 < siteRate h alpha R T bond := arrhenius_pos hp

/-- Given positive total production, the common exposure cancels from both
fractions and the two yields exhaust the product mixture. -/
theorem product_fractions {e : ℝ} (he : 0 < e) (s t k l : ℝ) (htotal : 0 < s * k + t * l) :
    fraction (amount e s k) (amount e t l) = s * k / (s * k + t * l) ∧
    fraction (amount e t l) (amount e s k) = t * l / (s * k + t * l) ∧
    fraction (amount e s k) (amount e t l) + fraction (amount e t l) (amount e s k) = 1 := by
  simp only [fraction, amount, ← mul_add, mul_div_mul_left _ _ he.ne', add_comm (t * l)]
  exact ⟨trivial, trivial, by rw [← add_div, div_self htotal.ne']⟩

/-- Product odds include the ratio of available site abundances. -/
theorem product_ratio_with_sites {e : ℝ} (he : 0 < e) (s t k l : ℝ) :
    amount e s k / amount e t l = (s / t) * (k / l) := by
  rw [amount, amount, mul_div_mul_left _ _ he.ne', div_mul_div_comm]

/-- For active channels, per-site rate odds give bulk odds exactly at equal abundance. -/
theorem product_ratio_eq_rate_ratio_iff {e s t k l : ℝ} (he : 0 < e)
    (ht : 0 < t) (hk : 0 < k) (hl : 0 < l) :
    amount e s k / amount e t l = k / l ↔ s = t := by
  rw [product_ratio_with_sites he, mul_eq_right₀ (div_pos hk hl).ne', div_eq_one_iff_eq ht.ne']

/-- Cancellation of the common Arrhenius prefactor and the early barrier. -/
theorem selectivity_eq_exp {h : Halogen} (hp : 0 < h.prefactor) (alpha R T b d : ℝ) :
    selectivity h alpha R T b d = Real.exp (alpha * (d - b) / (R * T)) := by
  unfold selectivity siteRate arrhenius
  rw [mul_div_mul_left _ _ hp.ne', ← Real.exp_sub]
  congr 1
  unfold barrier
  ring

/-- The bulk distribution combines site multiplicity with barrier discrimination. -/
theorem product_ratio_eq_weighted_exp {h : Halogen} (hp : 0 < h.prefactor)
    {e : ℝ} (he : 0 < e) (s t alpha R T b d : ℝ) :
    amount e s (siteRate h alpha R T b) / amount e t (siteRate h alpha R T d) =
      (s / t) * Real.exp (alpha * (d - b) / (R * T)) := by
  rw [product_ratio_with_sites he]
  exact congrArg ((s / t) * ·) (selectivity_eq_exp hp alpha R T b d)

/-- The physical interpolation coefficient is the slope in natural-log units. -/
theorem hammond_log {h : Halogen} (hp : 0 < h.prefactor) (alpha R T b d : ℝ) :
    Real.log (selectivity h alpha R T b d) = alpha * (d - b) / (R * T) := by
  rw [selectivity_eq_exp hp, Real.log_exp]

/-- Decimal-log slope for the same energy interpolation coefficient. -/
theorem hammond_log10 {h : Halogen} (hp : 0 < h.prefactor) (alpha R T b d : ℝ) :
    Real.logb 10 (selectivity h alpha R T b d) =
      alpha * (d - b) / (R * T * Real.log 10) := by
  rw [Real.logb, hammond_log hp, div_div]

/-- With physical positive parameters, omitting the base conversion is exact
only for equal bond energies. Every unequal pair is a counterexample. -/
theorem uncorrected_log10_iff {h : Halogen} (hp : 0 < h.prefactor)
    {alpha R T : ℝ} (ha : 0 < alpha) (hR : 0 < R) (hT : 0 < T) (b d : ℝ) :
    Real.logb 10 (selectivity h alpha R T b d) = alpha * (d - b) / (R * T) ↔ b = d := by
  have hlog : 1 < Real.log 10 := (Real.lt_log_iff_exp_lt (by norm_num)).2
    (Real.exp_one_lt_three.trans (by norm_num))
  rw [Real.logb, hammond_log hp, div_eq_iff (by linarith : Real.log 10 ≠ 0)]
  constructor
  · intro eq
    have prod : alpha * (d - b) / (R * T) * (Real.log 10 - 1) = 0 := by linarith
    have hz := (mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr hlog.ne')
    have hn := (div_eq_zero_iff.mp hz).resolve_right (mul_pos hR hT).ne'
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hn).resolve_left ha.ne')).symm
  · rintro rfl
    simp

/-- For an interior transition state the barrier shift is strictly partial. -/
theorem partial_barrier_shift (h : Halogen) {alpha b d : ℝ} (ha : 0 < alpha)
    (ha1 : alpha < 1) (hbd : b < d) :
    0 < barrier h alpha d - barrier h alpha b ∧
      barrier h alpha d - barrier h alpha b < d - b := by
  have eq : barrier h alpha d - barrier h alpha b = alpha * (d - b) := by
    unfold barrier
    ring
  rw [eq]
  exact ⟨mul_pos ha (sub_pos.mpr hbd), mul_lt_of_lt_one_left (sub_pos.mpr hbd) ha1⟩

private theorem one_lt_selectivity {h : Halogen} (hp : 0 < h.prefactor)
    {alpha R T b d : ℝ} (ha : 0 < alpha) (hRT : 0 < R * T) (hbd : b < d) :
    1 < selectivity h alpha R T b d := by
  rw [selectivity_eq_exp hp, Real.one_lt_exp_iff]
  exact div_pos (mul_pos ha (sub_pos.mpr hbd)) hRT

/-- Ordered primary, secondary and tertiary BDEs reverse the per-site rate order. -/
theorem tertiary_secondary_primary_rates {h : Halogen} (hp : 0 < h.prefactor)
    {alpha R T p s t : ℝ} (ha : 0 < alpha) (hRT : 0 < R * T) (hts : t < s) (hsp : s < p) :
    siteRate h alpha R T p < siteRate h alpha R T s ∧
    siteRate h alpha R T s < siteRate h alpha R T t := by
  exact ⟨(one_lt_div (rate_pos hp _ _ _ _)).mp (one_lt_selectivity hp ha hRT hsp),
    (one_lt_div (rate_pos hp _ _ _ _)).mp (one_lt_selectivity hp ha hRT hts)⟩

/-- Every favored-to-reference rate ratio grows with sensitivity. -/
theorem selectivity_strictMono {h : Halogen} (hp : 0 < h.prefactor)
    {R T b d : ℝ} (hRT : 0 < R * T) (hbd : b < d) :
    StrictMono (fun alpha => selectivity h alpha R T b d) := by
  intro x y hxy
  simp only [selectivity_eq_exp hp, Real.exp_lt_exp]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hxy (sub_pos.mpr hbd)) hRT

private theorem continuous_selectivity {h : Halogen} (hp : 0 < h.prefactor) (R T b d : ℝ) :
    Continuous (fun alpha => selectivity h alpha R T b d) := by
  simp only [selectivity_eq_exp hp]
  fun_prop

/-- The limit at zero sensitivity gives equal per-site rates. -/
theorem selectivity_limit_zero {h : Halogen} (hp : 0 < h.prefactor) (R T b d : ℝ) :
    Tendsto (fun alpha => selectivity h alpha R T b d) (𝓝 0) (𝓝 1) := by
  simpa only [selectivity_eq_exp hp, zero_mul, zero_div, Real.exp_zero] using
    (continuous_selectivity hp R T b d).tendsto (0 : ℝ)

/-- The limit at unit sensitivity gives the full BDE discrimination. -/
theorem selectivity_limit_one {h : Halogen} (hp : 0 < h.prefactor) (R T b d : ℝ) :
    Tendsto (fun alpha => selectivity h alpha R T b d) (𝓝 1)
      (𝓝 (Real.exp ((d - b) / (R * T)))) := by
  simpa only [selectivity_eq_exp hp, one_mul] using
    (continuous_selectivity hp R T b d).tendsto (1 : ℝ)

/-- The favored-site enrichment is strictly between the two limiting factors. -/
theorem selectivity_bounds {h : Halogen} (hp : 0 < h.prefactor)
    {alpha R T b d : ℝ} (ha : 0 < alpha) (ha1 : alpha < 1)
    (hRT : 0 < R * T) (hbd : b < d) :
    1 < selectivity h alpha R T b d ∧
      selectivity h alpha R T b d < Real.exp ((d - b) / (R * T)) := by
  refine ⟨one_lt_selectivity hp ha hRT hbd, ?_⟩
  simpa only [selectivity_eq_exp hp, one_mul] using (selectivity_strictMono hp hRT hbd ha1)

private theorem compare_halogens {cl br : Halogen} (hc : 0 < cl.prefactor) (hb : 0 < br.prefactor)
    {aCl aBr R T b d : ℝ} (hab : aCl < aBr) (hRT : 0 < R * T) (hbd : b < d) :
    selectivity cl aCl R T b d < selectivity br aBr R T b d := by
  simpa only [selectivity_eq_exp hc, selectivity_eq_exp hb] using
    (selectivity_strictMono hc hRT hbd hab)

/-- Bromination discriminates more strongly than chlorination on all three pairs. -/
theorem bromination_more_selective {cl br : Halogen} (hc : 0 < cl.prefactor)
    (hb : 0 < br.prefactor) {aCl aBr R T p s t : ℝ} (hab : aCl < aBr)
    (hRT : 0 < R * T) (hts : t < s) (hsp : s < p) :
    selectivity cl aCl R T s p < selectivity br aBr R T s p ∧
    selectivity cl aCl R T t s < selectivity br aBr R T t s ∧
    selectivity cl aCl R T t p < selectivity br aBr R T t p :=
  ⟨compare_halogens hc hb hab hRT hsp, compare_halogens hc hb hab hRT hts,
   compare_halogens hc hb hab hRT (hts.trans hsp)⟩

/-- Physical inputs for comparing the halogens on the same substrate. -/
structure ModelAssumptions where
  chlorine : Halogen
  bromine : Halogen
  chlorine_pos : 0 < chlorine.prefactor
  bromine_pos : 0 < bromine.prefactor
  R : ℝ
  T : ℝ
  R_pos : 0 < R
  T_pos : 0 < T
  alphaCl : ℝ
  alphaBr : ℝ
  alphaCl_pos : 0 < alphaCl
  alpha_lt : alphaCl < alphaBr
  alphaBr_lt_one : alphaBr < 1
  primary : ℝ
  secondary : ℝ
  tertiary : ℝ
  tertiary_lt : tertiary < secondary
  secondary_lt : secondary < primary

private theorem assumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨⟨1, 1⟩, ⟨2, 3⟩, by norm_num, by norm_num, 1, 1, by norm_num, by norm_num,
    1/10, 9/10, by norm_num, by norm_num, by norm_num, 3, 2, 1, by norm_num, by norm_num⟩⟩

/-- Each favored pair has chlorine and bromine selectivities strictly ordered
between no discrimination and the full energy-discrimination factor. -/
theorem modelAssumptions_bridge (m : ModelAssumptions) :
    ∀ (b d : ℝ), ((b, d) = (m.tertiary, m.secondary) ∨
      (b, d) = (m.secondary, m.primary) ∨ (b, d) = (m.tertiary, m.primary)) →
      1 < selectivity m.chlorine m.alphaCl m.R m.T b d ∧
      selectivity m.chlorine m.alphaCl m.R m.T b d < selectivity m.bromine m.alphaBr m.R m.T b d ∧
      selectivity m.bromine m.alphaBr m.R m.T b d < Real.exp ((d - b) / (m.R * m.T)) := by
  intro b d hpair
  have hbd : b < d := by
    rcases hpair with h | h | h <;> cases h
    · exact m.tertiary_lt
    · exact m.secondary_lt
    · exact m.tertiary_lt.trans m.secondary_lt
  have hRT := mul_pos m.R_pos m.T_pos
  exact ⟨one_lt_selectivity m.chlorine_pos m.alphaCl_pos hRT hbd,
    compare_halogens m.chlorine_pos m.bromine_pos m.alpha_lt hRT hbd,
    (selectivity_bounds m.bromine_pos (m.alphaCl_pos.trans m.alpha_lt) m.alphaBr_lt_one hRT hbd).2⟩

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  assumptions_nonempty

end ChemPaperLib.OrganicAndInorganic.RadicalHalogenationSelectivity
