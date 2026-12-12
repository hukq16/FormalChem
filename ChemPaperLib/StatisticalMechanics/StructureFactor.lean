import ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Pair distribution function, structure factor and the compressibility sum rule

The Fourier variable is angular wave number. We use the orthogonal splitting
of physical space into one longitudinal coordinate and a transverse complex
plane, both with ordinary Lebesgue volume.

## ModelAssumptions

The classical homogeneous fluid has positive number density, volume, temperature
and Boltzmann constant. Its connected pair correlation is integrable. The
spherical transform additionally takes a radial pair distribution. The grand
ensemble has nonnegative canonical coefficients, a positive vacuum coefficient
and convergent moments through order two at a larger chemical potential.
The compressibility calculation uses the Gibbs–Duhem density derivative at
fixed temperature and the thermodynamic-limit pair-count identity. Spatial
clustering is an independent hypothesis in the decorrelation result.

Reference: Hansen and McDonald, *Theory of Simple Liquids*, 4th ed. (2013), Ch. 4.
-/

namespace ChemPaperLib.StatisticalMechanics.StructureFactor

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace FourierTransform ComplexConjugate

/-- Three-dimensional Euclidean space, with a distinguished coordinate for integration. -/
abbrev Space := WithLp 2 (ℝ × ℂ)

def totalCorrelation {X : Type*} (g : X → ℝ) (x : X) : ℝ := g x - 1

private def wave (k x : Space) : ℂ := Complex.exp (((-inner ℝ x k : ℝ) : ℂ) * Complex.I)

/-- Fourier integral in the angular-wave-number convention. -/
def correlationTransform (h : Space → ℝ) (k : Space) : ℂ := ∫ x, wave k x * h x

def structureFactor (ρ : ℝ) (g : Space → ℝ) (k : Space) : ℂ :=
  1 + ρ * correlationTransform (totalCorrelation g) k

theorem structureFactor_eq_integral (ρ : ℝ) (g : Space → ℝ) (k : Space) :
    structureFactor ρ g k = 1 + ρ * ∫ x, Complex.exp (((-inner ℝ x k : ℝ) : ℂ) * Complex.I) *
      ((g x - 1 : ℝ) : ℂ) := rfl

/-- Mathlib's Fourier character uses cycles per unit length. -/
theorem structureFactor_fourier (ρ : ℝ) (g : Space → ℝ) (k : Space) :
    structureFactor ρ g k = 1 + ρ * 𝓕 (fun x => (totalCorrelation g x : ℂ))
      ((2 * π)⁻¹ • k) := by
  rw [structureFactor, correlationTransform, Real.fourier_eq']
  apply congrArg (fun z : ℂ => 1 + ρ * z)
  apply integral_congr_ae
  filter_upwards with x
  simp only [wave, real_inner_smul_right, smul_eq_mul]
  congr 4
  field_simp

theorem structureFactor_even (ρ : ℝ) {g : Space → ℝ} (hg : ∀ x, g (-x) = g x) (k : Space) :
    structureFactor ρ g (-k) = structureFactor ρ g k := by
  unfold structureFactor correlationTransform
  rw [← integral_neg_eq_self (fun x => wave k x * (totalCorrelation g x : ℂ))]
  simp [wave, totalCorrelation, hg]

private theorem wave_conj (k x : Space) : conj (wave k x) = wave (-k) x := by
  simp only [wave, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    inner_neg_right, neg_neg, Complex.ofReal_neg, map_neg, neg_mul_neg]

theorem structureFactor_real (ρ : ℝ) {g : Space → ℝ} (hg : ∀ x, g (-x) = g x) (k : Space) :
    (structureFactor ρ g k).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  conv_rhs => rw [← structureFactor_even ρ hg k]
  simp [structureFactor, correlationTransform, ← integral_conj, wave_conj]

theorem structureFactor_idealGas (ρ : ℝ) (k : Space) :
    structureFactor ρ (fun _ => 1) k = 1 := by
  simp [structureFactor, correlationTransform, totalCorrelation]

theorem structureFactor_zero (ρ : ℝ) (g : Space → ℝ) :
    structureFactor ρ g 0 = ((1 + ρ * ∫ x, totalCorrelation g x : ℝ) : ℂ) := by
  simp [structureFactor, correlationTransform, wave, integral_complex_ofReal]

private theorem wave_continuous (k : Space) : Continuous (wave k) := by
  unfold wave
  fun_prop

private theorem wave_norm (k x : Space) : ‖wave k x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem wave_integrable {h : Space → ℝ} (hh : Integrable h) (k : Space) :
    Integrable (fun x => wave k x * (h x : ℂ)) :=
  hh.norm.mono' ((wave_continuous k).aestronglyMeasurable.mul hh.ofReal.aestronglyMeasurable)
    (.of_forall fun x => by simp [wave_norm])

theorem structureFactor_tendsto_zeroWave (ρ : ℝ) {g : Space → ℝ} (hg : Integrable (totalCorrelation g)) :
    Tendsto (structureFactor ρ g) (𝓝 0) (𝓝 (structureFactor ρ g 0)) := by
  apply Tendsto.const_add
  apply Tendsto.const_mul
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖totalCorrelation g x‖)
  · exact .of_forall fun k => (wave_integrable hg k).aestronglyMeasurable
  · exact .of_forall fun k => .of_forall fun x => by simp [wave_norm]
  · exact hg.norm
  · apply Eventually.of_forall
    intro x
    apply Continuous.tendsto
    unfold wave
    fun_prop

theorem structureFactor_highWave (ρ : ℝ) (g : Space → ℝ) :
    Tendsto (structureFactor ρ g) (cocompact Space) (𝓝 1) := by
  change Tendsto (fun k => structureFactor ρ g k) _ _
  simp_rw [structureFactor_fourier]
  let e : Space ≃ₜ Space := Homeomorph.smulOfNeZero ((2 * π)⁻¹) (by positivity)
  have he : Tendsto (fun k : Space => (2 * π)⁻¹ • k) (cocompact Space) (cocompact Space) :=
    e.isClosedEmbedding.tendsto_cocompact
  have hl := (tendsto_integral_exp_inner_smul_cocompact
    (fun x => (totalCorrelation g x : ℂ))).comp he
  simp only [Real.fourier_eq]
  simpa only [Function.comp_apply, mul_zero, add_zero] using
    (hl.const_mul (ρ : ℂ)).const_add 1

theorem structureFactor_of_norm_tendsto_atTop {ι : Type*} {L : Filter ι} {k : ι → Space}
    (ρ : ℝ) (g : Space → ℝ) (hk : Tendsto (fun i => ‖k i‖) L atTop) :
    Tendsto (fun i => structureFactor ρ g (k i)) L (𝓝 1) := by
  apply (structureFactor_highWave ρ g).comp
  rw [← Metric.cobounded_eq_cocompact]
  exact tendsto_norm_atTop_iff_cobounded.mp hk

theorem pairDistribution_tendsto_one {g : ℝ → ℝ} (hg : Tendsto (totalCorrelation g) atTop (𝓝 0)) :
    Tendsto g atTop (𝓝 1) := by
  simpa [totalCorrelation] using hg.add_const 1

theorem pairDistribution_of_cluster {g : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hc : Tendsto (fun r => ρ ^ 2 * g r) atTop (𝓝 (ρ ^ 2))) : Tendsto g atTop (𝓝 1) := by
  convert hc.div_const (ρ ^ 2) using 1
  · funext x
    field_simp
  · congr 1
    field_simp

/-- A radially integrable correlation has arbitrarily small values on each
tail. Eventual monotonicity then upgrades this to a pointwise limit. -/
theorem pairDistribution_of_monotone_tail {g : ℝ → ℝ} {b : ℝ}
    (hi : IntegrableOn (fun r => r ^ 2 * totalCorrelation g r) (Ioi 0))
    (hm : MonotoneOn g (Ioi b) ∨ AntitoneOn g (Ioi b)) : Tendsto g atTop (𝓝 1) := by
  have small (R ε : ℝ) (hε : 0 < ε) : ∃ r > R, |g r - 1| < ε := by
    by_contra! h
    let a := max R 1
    have hsub : Ioi a ⊆ Ioi 0 := Ioi_subset_Ioi (zero_le_one.trans (le_max_right R 1))
    have hc : IntegrableOn (fun _ : ℝ => ε) (Ioi a) := by
      apply (hi.mono_set hsub).norm.mono' aestronglyMeasurable_const
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hrR : R < r := (le_max_left R 1).trans_lt hr
      have hr1 : 1 < r := (le_max_right R 1).trans_lt hr
      simp only [Real.norm_eq_abs, abs_of_pos hε, totalCorrelation, abs_mul, abs_of_nonneg (sq_nonneg r)]
      exact (h r hrR).trans (le_mul_of_one_le_left (abs_nonneg _) (by nlinarith))
    simp [IntegrableOn, integrable_const_iff, isFiniteMeasure_iff, hε.ne'] at hc
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨x, hx, hs⟩ := small b ε hε
  filter_upwards [Ici_mem_atTop x] with r hr
  obtain ⟨y, hy, ht⟩ := small r ε hε
  have hrb := hx.trans_le hr
  have hyb := hrb.trans hy
  rw [Real.dist_eq, abs_lt]
  rw [abs_lt] at hs ht
  rcases hm with hm | hm
  · have hxr := hm hx hrb hr
    have hry := hm hrb hyb hy.le
    constructor <;> linarith
  · have hxr := hm hx hrb hr
    have hry := hm hrb hyb hy.le
    constructor <;> linarith

open ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble (energyShell)

/-- Canonical coefficients can be computed by weighting the microcanonical shell counts. -/
theorem canonical_from_shells {α : Type*} (states : Finset α) (E : α → ℝ) (β : ℝ) :
    ∑ u ∈ states.image E, ((energyShell states E u).card : ℝ) * exp (-β * u) =
      ∑ x ∈ states, exp (-β * E x) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (fun x => Finset.mem_image_of_mem E (a := x))
    (fun x => exp (-β * E x))]
  apply Finset.sum_congr rfl
  intro u _
  unfold energyShell
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro x hx
  rw [(Finset.mem_filter.mp hx).2]

/-- Unnormalized particle-number moment of order j; order zero is the grand partition function. -/
def momentTerm (Z : ℕ → ℝ) (β : ℝ) (j : ℕ) (μ : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ j * (exp (β * μ * n) * Z n)

def momentSum (Z : ℕ → ℝ) (β : ℝ) (j : ℕ) (μ : ℝ) : ℝ := ∑' n, momentTerm Z β j μ n

abbrev grandPartition (Z : ℕ → ℝ) (β : ℝ) := momentSum Z β 0

theorem grandPartition_eq_tsum (Z : ℕ → ℝ) (β μ : ℝ) :
    grandPartition Z β μ = ∑' n : ℕ, exp (β * μ * n) * Z n := by
  simp [grandPartition, momentSum, momentTerm]

/-- Regroup the canonical coefficients inside the grand ensemble by their exact energy fibers. -/
theorem grandPartition_from_shells {α : ℕ → Type*} (states : (n : ℕ) → Finset (α n))
    (E : (n : ℕ) → α n → ℝ) (β μ : ℝ) :
    grandPartition (fun n => ∑ x ∈ states n, exp (-β * E n x)) β μ =
      ∑' n : ℕ, exp (β * μ * n) * ∑ u ∈ (states n).image (E n),
        ((energyShell (states n) (E n) u).card : ℝ) * exp (-β * u) := by
  simp_rw [canonical_from_shells, grandPartition_eq_tsum]

def meanNumber (Z : ℕ → ℝ) (β μ : ℝ) : ℝ := momentSum Z β 1 μ / grandPartition Z β μ

def numberVariance (Z : ℕ → ℝ) (β μ : ℝ) : ℝ :=
  momentSum Z β 2 μ / grandPartition Z β μ - meanNumber Z β μ ^ 2

/-- Convergence through the second moment at an upper chemical potential gives
local domination at every smaller chemical potential. -/
structure GrandDomain (Z : ℕ → ℝ) (β b : ℝ) : Prop where
  beta_pos : 0 < β
  nonneg : ∀ n, 0 ≤ Z n
  vacuum : 0 < Z 0
  summable : ∀ j ≤ 2, Summable (momentTerm Z β j b)

private theorem term_nonneg {Z : ℕ → ℝ} {β b : ℝ} (D : GrandDomain Z β b)
    (j : ℕ) (μ : ℝ) (n : ℕ) : 0 ≤ momentTerm Z β j μ n := by
  have := D.nonneg n
  unfold momentTerm
  positivity

private theorem term_le {Z : ℕ → ℝ} {β b μ : ℝ} (D : GrandDomain Z β b) (hμ : μ ≤ b)
    (j n : ℕ) : momentTerm Z β j μ n ≤ momentTerm Z β j b n := by
  unfold momentTerm
  have := D.nonneg n
  have := D.beta_pos
  gcongr

private theorem moment_derivative {Z : ℕ → ℝ} {β b μ : ℝ} (D : GrandDomain Z β b) (hμ : μ < b)
    (j : ℕ) (hj : j < 2) :
    HasDerivAt (momentSum Z β j) (β * momentSum Z β (j + 1) μ) μ := by
  have hterm (n : ℕ) (x : ℝ) : HasDerivAt (fun y => momentTerm Z β j y n)
      (β * momentTerm Z β (j + 1) x n) x := by
    have d := ((((hasDerivAt_id x).const_mul β).mul_const (n : ℝ)).exp.mul_const (Z n)).const_mul
      ((n : ℝ) ^ j)
    apply d.congr_deriv
    simp only [momentTerm, pow_succ, id_eq]
    ring
  unfold momentSum
  rw [← tsum_mul_left]
  apply hasDerivAt_tsum_of_isPreconnected (t := Iio b) (y₀ := μ)
    (g := fun n y => momentTerm Z β j y n) (g' := fun n y => β * momentTerm Z β (j + 1) y n)
    ((D.summable (j + 1) (by omega)).mul_left β) isOpen_Iio isPreconnected_Iio
  · exact fun n y _ => hterm n y
  · intro n y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg D.beta_pos.le (term_nonneg D _ _ _))]
    exact mul_le_mul_of_nonneg_left (term_le D (le_of_lt hy) _ _) D.beta_pos.le
  · exact hμ
  · exact .of_nonneg_of_le (term_nonneg D j μ) (term_le D hμ.le j) (D.summable j (by omega))
  · exact hμ

private theorem partition_pos {Z : ℕ → ℝ} {β b μ : ℝ} (D : GrandDomain Z β b) (hμ : μ < b) :
    0 < grandPartition Z β μ := by
  have hs := Summable.of_nonneg_of_le (term_nonneg D 0 μ) (term_le D hμ.le 0) (D.summable 0 (by decide))
  exact hs.tsum_pos (term_nonneg D 0 μ) 0 (by simpa [momentTerm] using D.vacuum)

theorem log_grandPartition_hasDerivAt {Z : ℕ → ℝ} {β b μ : ℝ}
    (D : GrandDomain Z β b) (hμ : μ < b) :
    HasDerivAt (fun x => log (grandPartition Z β x)) (β * meanNumber Z β μ) μ := by
  simpa [meanNumber, mul_div_assoc] using
    (moment_derivative D hμ 0 (by decide)).log (partition_pos D hμ).ne'

theorem meanNumber_hasDerivAt {Z : ℕ → ℝ} {β b μ : ℝ} (D : GrandDomain Z β b) (hμ : μ < b) :
    HasDerivAt (meanNumber Z β) (β * numberVariance Z β μ) μ := by
  have hz := (partition_pos D hμ).ne'
  apply HasDerivAt.congr_deriv ((moment_derivative D hμ 1 (by decide)).div
    (moment_derivative D hμ 0 (by decide)) hz)
  unfold numberVariance meanNumber grandPartition at *
  norm_num
  field_simp

theorem log_grandPartition_secondDeriv {Z : ℕ → ℝ} {β b μ : ℝ}
    (D : GrandDomain Z β b) (hμ : μ < b) :
    HasDerivAt (deriv (fun x => log (grandPartition Z β x))) (β ^ 2 * numberVariance Z β μ) μ := by
  rw [pow_two, mul_assoc]
  apply ((meanNumber_hasDerivAt D hμ).const_mul β).congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hμ] with x hx
  exact (log_grandPartition_hasDerivAt D hx).deriv

theorem fluctuation_response {Z : ℕ → ℝ} {β b μ kB T : ℝ} (D : GrandDomain Z β b) (hμ : μ < b)
    (hβ : kB * T * β = 1) :
    numberVariance Z β μ = kB * T * deriv (meanNumber Z β) μ := by
  rw [(meanNumber_hasDerivAt D hμ).deriv, ← mul_assoc, hβ, one_mul]

/-- Thermodynamic state and the two physical identities relating pair counts
and the fixed-temperature density response to the grand ensemble. -/
structure ModelAssumptions where
  Z : ℕ → ℝ
  β : ℝ
  μ : ℝ
  upper : ℝ
  ρ : ℝ
  V : ℝ
  kB : ℝ
  T : ℝ
  κ : ℝ
  g : Space → ℝ
  domain : GrandDomain Z β upper
  interior : μ < upper
  inverseTemperature : kB * T * β = 1
  density_pos : 0 < ρ
  volume_pos : 0 < V
  boltzmann_pos : 0 < kB
  temperature_pos : 0 < T
  correlation_integrable : Integrable (totalCorrelation g)
  mean_eq : meanNumber Z β μ = ρ * V
  gibbsDuhem : HasDerivAt (fun x => meanNumber Z β x / V) (ρ ^ 2 * κ) μ
  pairCount : numberVariance Z β μ = meanNumber Z β μ * (1 + ρ * ∫ x, totalCorrelation g x)

/-- Equal weights for the empty and two-particle sectors give mean and variance one. -/
theorem modelAssumptions_nonempty : Nonempty ModelAssumptions := by
  let sectors : Finset ℕ := {0, 2}
  let Z : ℕ → ℝ := fun n => if n ∈ sectors then 1 else 0
  have outside (j : ℕ) (μ : ℝ) (n : ℕ) (hn : n ∉ sectors) : momentTerm Z 1 j μ n = 0 := by
    simp [momentTerm, Z, hn]
  have D : GrandDomain Z 1 1 :=
    ⟨one_pos, fun n => by simp [Z]; split <;> norm_num,
      by simp [Z, sectors], fun j _ => summable_of_ne_finset_zero (outside j 1)⟩
  have moments (j : ℕ) : momentSum Z 1 j 0 = (0 : ℝ) ^ j + 2 ^ j := by
    rw [momentSum, tsum_eq_sum (outside j 0)]
    simp [sectors, momentTerm, Z]
  have mean : meanNumber Z 1 0 = 1 := by norm_num [meanNumber, grandPartition, moments]
  have variance : numberVariance Z 1 0 = 1 := by
    norm_num [numberVariance, grandPartition, mean, moments]
  refine ⟨{
    Z := Z, β := 1, μ := 0, upper := 1, ρ := 1, V := 1, kB := 1, T := 1, κ := 1
    g := fun _ => 1
    domain := D
    interior := one_pos
    inverseTemperature := by norm_num
    density_pos := one_pos
    volume_pos := one_pos
    boltzmann_pos := one_pos
    temperature_pos := one_pos
    correlation_integrable := by
      change Integrable (fun _ : Space => (1 : ℝ) - 1)
      simp
    mean_eq := by simp [mean]
    gibbsDuhem := by simpa [variance] using meanNumber_hasDerivAt D (μ := 0) one_pos
    pairCount := by simp [variance, mean, totalCorrelation] }⟩

theorem compressibility_sum_rule (M : ModelAssumptions) :
    structureFactor M.ρ M.g 0 = (numberVariance M.Z M.β M.μ / meanNumber M.Z M.β M.μ : ℝ) ∧
      numberVariance M.Z M.β M.μ / meanNumber M.Z M.β M.μ = M.ρ * M.kB * M.T * M.κ := by
  have hn : meanNumber M.Z M.β M.μ ≠ 0 := M.mean_eq ▸ (mul_pos M.density_pos M.volume_pos).ne'
  constructor
  · rw [structureFactor_zero, M.pairCount, mul_div_cancel_left₀ _ hn]
  · have hd := M.gibbsDuhem.unique ((meanNumber_hasDerivAt M.domain M.interior).div_const M.V)
    have hV := M.volume_pos.ne'
    have hρ := M.density_pos.ne'
    rw [M.mean_eq]
    field_simp at hd ⊢
    linear_combination -(M.kB * M.T) * hd - numberVariance M.Z M.β M.μ * M.inverseTemperature

private theorem structureFactor_zero_thermodynamic (M : ModelAssumptions) :
    structureFactor M.ρ M.g 0 = ((M.ρ * M.kB * M.T * M.κ : ℝ) : ℂ) := by
  obtain ⟨hS, hV⟩ := compressibility_sum_rule M
  rw [hS, hV]

theorem compressibility_limit (M : ModelAssumptions) :
    Tendsto (structureFactor M.ρ M.g) (𝓝 0) (𝓝 ((M.ρ * M.kB * M.T * M.κ : ℝ) : ℂ)) := by
  rw [← structureFactor_zero_thermodynamic]
  exact structureFactor_tendsto_zeroWave M.ρ M.correlation_integrable

theorem zeroWave_pos (M : ModelAssumptions) (hκ : 0 < M.κ) :
    0 < (structureFactor M.ρ M.g 0).re := by
  rw [structureFactor_zero_thermodynamic, Complex.ofReal_re]
  exact mul_pos (mul_pos (mul_pos M.density_pos M.boltzmann_pos) M.temperature_pos) hκ

theorem ideal_compressibility (M : ModelAssumptions) (hκ : M.κ = 1 / (M.ρ * M.kB * M.T)) :
    structureFactor M.ρ M.g 0 = 1 := by
  have hp := mul_pos (mul_pos M.density_pos M.boltzmann_pos) M.temperature_pos
  rw [structureFactor_zero_thermodynamic, hκ, one_div, mul_inv_cancel₀ hp.ne', Complex.ofReal_one]

private theorem space_dim : Module.finrank ℝ Space = 3 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℂ)).finrank_eq, Module.finrank_prod]
  simp

theorem radial_integrable_iff (h : ℝ → ℝ) :
    Integrable (fun x : Space => h ‖x‖) ↔ IntegrableOn (fun r => r ^ 2 * h r) (Ioi 0) := by
  simpa [space_dim, smul_eq_mul] using (integrable_fun_norm_addHaar (volume : Measure Space) (f := h))

/-- The substitution u = s²+c on a positive half-line, including its Jacobian. -/
private theorem square_slice (f : ℝ → ℝ) {a : ℝ} (ha : 0 ≤ a) (c : ℝ) :
    (∫ u in Ioi (a ^ 2 + c), f u) = 2 * ∫ s in Ioi a, s * f (s ^ 2 + c) := by
  have him : (fun s : ℝ => s ^ 2 + c) '' Ioi a = Ioi (a ^ 2 + c) := by
    ext u
    constructor
    · rintro ⟨s, hs : a < s, rfl⟩
      change a ^ 2 + c < s ^ 2 + c
      nlinarith
    · intro hu
      change a ^ 2 + c < u at hu
      have hs := Real.sq_sqrt (show 0 ≤ u - c by nlinarith [sq_nonneg a])
      exact ⟨√(u - c), by change a < √(u - c); nlinarith [Real.sqrt_nonneg (u - c)], by linarith⟩
  rw [← him, integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi
    (f' := fun s => 2 * s), ← integral_const_mul]
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro s _
    simp [mul_assoc]
  · intro s _
    convert (((hasDerivAt_pow 2 s).add_const c).hasDerivWithinAt) using 1
    simp
  · intro x hx y _ hxy
    change x ^ 2 + c ≤ y ^ 2 + c
    exact add_le_add_left (pow_le_pow_left₀ (ha.trans (le_of_lt hx)) hxy 2) c

/-- Each transverse plane has area element 2πs ds. At fixed z, s ds = r dr. -/
private theorem transverse_slice (h : ℝ → ℝ) (z : ℝ) :
    (∫ w : ℂ, h (√(z ^ 2 + ‖w‖ ^ 2))) = 2 * π * ∫ r in Ioi |z|, r * h r := by
  have hs := square_slice (fun u => h (√u)) (a := 0) le_rfl (z ^ 2)
  have hr := square_slice (fun u => h (√u)) (a := |z|) (abs_nonneg z) 0
  simp only [zero_pow (by decide : 2 ≠ 0), zero_add, sq_abs, add_zero] at hs hr
  have he : (∫ s in Ioi (0 : ℝ), s * h (√(z ^ 2 + s ^ 2))) = ∫ r in Ioi |z|, r * h r := by
    simp_rw [add_comm (z ^ 2)]
    have heq : (∫ r in Ioi |z|, r * h (√(r ^ 2))) = ∫ r in Ioi |z|, r * h r := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr'
      dsimp only
      rw [Real.sqrt_sq ((abs_nonneg z).trans (le_of_lt hr'))]
    linarith
  rw [integral_fun_norm_addHaar (volume : Measure ℂ) (fun s => h (√(z ^ 2 + s ^ 2)))]
  simp [Measure.real, smul_eq_mul, nsmul_eq_mul, he, mul_assoc]

private def sliceWeight (h : ℝ → ℝ) (z r : ℝ) : ℝ :=
  if |z| < r then r * h r else 0

private theorem slice_as_interval (h : ℝ → ℝ) (r : ℝ) :
    (fun z => sliceWeight h z r) = (Ioo (-r) r).indicator (fun _ => r * h r) := by
  funext z
  simp [sliceWeight, indicator, abs_lt, mem_Ioo]

private theorem slice_integrable {h : ℝ → ℝ}
    (hi : IntegrableOn (fun r => r ^ 2 * h r) (Ioi 0)) :
    Integrable (fun p : ℝ × ℝ => sliceWeight h p.1 p.2)
      (volume.prod (volume.restrict (Ioi 0))) := by
  have hm : AEStronglyMeasurable (fun r => r * h r) (volume.restrict (Ioi 0)) := by
    apply (hi.aestronglyMeasurable.div₀ aestronglyMeasurable_id).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    change 0 < r at hr
    change r ^ 2 * h r / r = r * h r
    field_simp
  have hm' : AEStronglyMeasurable (fun p : ℝ × ℝ => sliceWeight h p.1 p.2)
      (volume.prod (volume.restrict (Ioi 0))) :=
    hm.comp_snd.indicator (s := {p : ℝ × ℝ | |p.1| < p.2}) (measurableSet_lt (by fun_prop) (by fun_prop))
  apply (integrable_prod_iff' hm').2
  constructor
  · apply Eventually.of_forall
    intro r
    rw [slice_as_interval]
    exact (integrableOn_const measure_Ioo_lt_top.ne).integrable_indicator measurableSet_Ioo
  · apply (hi.norm.const_mul 2).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    change 0 < r at hr
    change 2 * ‖r ^ 2 * h r‖ = ∫ z, ‖(fun z => sliceWeight h z r) z‖
    rw [slice_as_interval]
    simp_rw [norm_indicator_eq_indicator_norm]
    rw [integral_indicator measurableSet_Ioo, setIntegral_const, Real.volume_real_Ioo_of_le (by linarith)]
    simp [Real.norm_eq_abs, abs_of_pos hr, sq, smul_eq_mul]
    ring

private theorem longitudinal_integral {q r : ℝ} (hq : 0 < q) (hr : 0 < r) :
    (∫ z in Ioo (-r) r, cos (q * z)) = 2 * sin (q * r) / q := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  have hc := intervalIntegral.mul_integral_comp_mul_left (a := -r) (b := r) (f := cos) q
  rw [integral_cos, mul_neg, sin_neg] at hc
  apply (eq_div_iff hq.ne').2
  linarith [mul_comm q (∫ z in -r..r, cos (q * z))]

/-- Interchange the longitudinal and radial integrals over |z| < r. -/
private theorem integrate_slices {h : ℝ → ℝ}
    (hi : IntegrableOn (fun r => r ^ 2 * h r) (Ioi 0)) {q : ℝ} (hq : 0 < q) :
    (∫ z, cos (q * z) * ∫ r in Ioi |z|, r * h r) =
      2 * ∫ r in Ioi 0, r ^ 2 * (sin (q * r) / (q * r)) * h r := by
  have hf : Integrable (fun p : ℝ × ℝ => cos (q * p.1) * sliceWeight h p.1 p.2)
      (volume.prod (volume.restrict (Ioi 0))) := by
    apply (slice_integrable hi).bdd_mul (c := 1) (f := fun p => cos (q * p.1)) (by fun_prop)
    exact Eventually.of_forall fun p => Real.abs_cos_le_one (q * p.1)
  calc
    _ = ∫ z : ℝ, ∫ r in Ioi (0 : ℝ), cos (q * z) * sliceWeight h z r := by
      apply integral_congr_ae
      filter_upwards with z
      rw [integral_const_mul]
      congr 1
      change _ = ∫ r in Ioi (0 : ℝ), (Ioi |z|).indicator (fun r => r * h r) r
      rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict_of_subset
        (Ioi_subset_Ioi (abs_nonneg z))]
    _ = ∫ r in Ioi (0 : ℝ), ∫ z, cos (q * z) * sliceWeight h z r := integral_integral_swap hf
    _ = _ := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      change 0 < r at hr
      have he : (fun z => cos (q * z) * sliceWeight h z r) =
          (Ioo (-r) r).indicator (fun z => cos (q * z) * (r * h r)) := by
        funext z
        simp [sliceWeight, indicator, abs_lt, mem_Ioo, mul_ite]
      dsimp only
      rw [he, integral_indicator measurableSet_Ioo, integral_mul_const, longitudinal_integral hq hr]
      field_simp [hq.ne', hr.ne']

private def axis (q : ℝ) : Space := WithLp.toLp 2 (q, 0)

private theorem radial_rotate (h : ℝ → ℝ) {k l : Space} (he : ‖k‖ = ‖l‖) :
    (∫ x : Space, cos (inner ℝ x k) * h ‖x‖) = ∫ x : Space, cos (inner ℝ x l) * h ‖x‖ := by
  let U := (ℝ ∙ (k - l))ᗮ.reflection
  have hu : U k = l := Submodule.reflection_sub he
  rw [← U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding
    (fun x => cos (inner ℝ x l) * h ‖x‖)]
  simp only [← hu, U.inner_map_map, U.norm_map]

private theorem cosine_radial {h : ℝ → ℝ}
    (hi : IntegrableOn (fun r => r ^ 2 * h r) (Ioi 0)) (k : Space) (hk : 0 < ‖k‖) :
    (∫ x : Space, cos (inner ℝ x k) * h ‖x‖) =
      4 * π * ∫ r in Ioi 0, r ^ 2 * (sin (‖k‖ * r) / (‖k‖ * r)) * h r := by
  let q := ‖k‖
  have hn : ‖k‖ = ‖axis q‖ := by simp [axis, WithLp.prod_norm_eq_of_L2, q, abs_of_nonneg (sqrt_nonneg _)]
  let f := fun x : Space => cos (inner ℝ x (axis q)) * h ‖x‖
  have hf : Integrable f := ((radial_integrable_iff h).2 hi).bdd_mul (by fun_prop)
    (.of_forall fun x => (abs_le.mpr ⟨neg_one_le_cos _, cos_le_one _⟩ : |cos (inner ℝ x (axis q))| ≤ 1))
  have hp := WithLp.volume_preserving_toLp ℝ ℂ
  have hem := (WithLp.homeomorphProd 2 ℝ ℂ).symm.measurableEmbedding
  rw [radial_rotate h hn, ← hp.integral_comp hem f]
  change (∫ p : ℝ × ℂ, f (WithLp.toLp 2 p) ∂volume.prod volume) = _
  rw [integral_prod (fun p : ℝ × ℂ => f (WithLp.toLp 2 p)) ((hp.integrable_comp_emb hem).2 hf)]
  have hpart (z : ℝ) : (∫ w : ℂ, f (WithLp.toLp 2 (z, w))) =
      (2 * π) * (cos (q * z) * ∫ r in Ioi |z|, r * h r) := by
    simp only [f, axis, WithLp.prod_inner_apply, WithLp.prod_norm_eq_of_L2,
      WithLp.toLp_fst, WithLp.toLp_snd, inner_zero_right, add_zero, RCLike.inner_apply,
      conj_trivial, Real.norm_eq_abs, sq_abs]
    rw [integral_const_mul, transverse_slice]
    ring
  change (∫ z : ℝ, ∫ w : ℂ, f (WithLp.toLp 2 (z, w))) = _
  simp_rw [hpart]
  rw [integral_const_mul, integrate_slices hi (q := q) hk]
  ring

/-- Spherical shells of radius r contribute the angular average sin(|k|r)/(|k|r). -/
theorem structureFactor_spherical (ρ : ℝ) {g : ℝ → ℝ}
    (hi : IntegrableOn (fun r => r ^ 2 * totalCorrelation g r) (Ioi 0)) (k : Space) (hk : 0 < ‖k‖) :
    structureFactor ρ (fun x => g ‖x‖) k =
      ((1 + 4 * π * ρ * ∫ r in Ioi 0, r ^ 2 * (sin (‖k‖ * r) / (‖k‖ * r)) * totalCorrelation g r : ℝ) : ℂ) := by
  apply Complex.ext
  · have h := integral_re (wave_integrable ((radial_integrable_iff _).2 hi) k)
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, wave, Complex.exp_ofReal_mul_I_re, Real.cos_neg] at h
    simp only [structureFactor, correlationTransform, Complex.add_re, Complex.one_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change 1 + ρ * (∫ x : Space, Complex.exp (((-inner ℝ x k : ℝ) : ℂ) * Complex.I) *
      (totalCorrelation g ‖x‖ : ℂ)).re = _
    rw [← h, cosine_radial (h := totalCorrelation g) hi k hk]
    ring
  · exact structureFactor_real ρ (fun x => by simp) k

/-- The value assigned at the origin does not affect the Fourier integral. -/
def yukawaPair (A ξ r : ℝ) : ℝ := 1 + A * exp (-ξ⁻¹ * r) / r

theorem yukawa_decorrelation (A : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (yukawaPair A ξ) atTop (𝓝 1) := by
  unfold yukawaPair
  have he := tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (inv_pos.mpr hξ))
  simpa [Function.comp_def, neg_mul] using
    (((he.const_mul A).div_atTop tendsto_id).const_add 1)

private theorem yukawa_integrable (A : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    IntegrableOn (fun r => r ^ 2 * totalCorrelation (yukawaPair A ξ) r) (Ioi 0) := by
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (by norm_num)
    zero_lt_one (inv_pos.mpr hξ)
  simp only [rpow_one] at hi
  apply (hi.const_mul A).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  change 0 < r at hr
  simp [totalCorrelation, yukawaPair]
  field_simp [hr.ne']

/-- The imaginary part of the one-sided exponential integral evaluates the
real damped sine integral. -/
private theorem damped_sine {a : ℝ} (ha : 0 < a) (q : ℝ) :
    (∫ r in Ioi 0, exp (-a * r) * sin (q * r)) = q / (q ^ 2 + a ^ 2) := by
  let c : ℂ := ⟨-a, q⟩
  have hc : c.re < 0 := neg_lt_zero.mpr ha
  have hh := integral_im (integrableOn_exp_mul_complex_Ioi hc 0)
  rw [integral_exp_mul_complex_Ioi hc] at hh
  simpa [c, Complex.exp_im, Complex.mul_im, Complex.mul_re, Complex.div_im,
    Complex.inv_im, Complex.normSq_apply, sq, add_comm, neg_div] using hh

/-- Ornstein–Zernike Lorentzian, including its continuous value at zero wave number. -/
theorem yukawa_structureFactor (ρ A : ℝ) {ξ : ℝ} (hξ : 0 < ξ) (k : Space) :
    structureFactor ρ (fun x => yukawaPair A ξ ‖x‖) k =
      ((1 + 4 * π * ρ * A / (‖k‖ ^ 2 + (ξ⁻¹) ^ 2) : ℝ) : ℂ) := by
  have hi := yukawa_integrable A hξ
  have pos_case (l : Space) (hl : l ≠ 0) :
      structureFactor ρ (fun x => yukawaPair A ξ ‖x‖) l =
        ((1 + 4 * π * ρ * A / (‖l‖ ^ 2 + (ξ⁻¹) ^ 2) : ℝ) : ℂ) := by
    have hq := norm_pos_iff.mpr hl
    rw [structureFactor_spherical ρ (g := yukawaPair A ξ) hi l hq]
    have hi' : (∫ r in Ioi 0, r ^ 2 * (sin (‖l‖ * r) / (‖l‖ * r)) * totalCorrelation (yukawaPair A ξ) r) =
        (A / ‖l‖) * ∫ r in Ioi 0, exp (-ξ⁻¹ * r) * sin (‖l‖ * r) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      change 0 < r at hr
      dsimp only [totalCorrelation, yukawaPair]
      field_simp [hq.ne', hr.ne']
      ring
    rw [hi', damped_sine (inv_pos.mpr hξ)]
    congr 1
    field_simp
  by_cases hk : k = 0
  · subst k
    have h3 := (radial_integrable_iff (totalCorrelation (yukawaPair A ξ))).2 hi
    have hs := (structureFactor_tendsto_zeroWave ρ (g := fun x => yukawaPair A ξ ‖x‖) h3).mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set Space)) (a := (0 : Space)))
    apply tendsto_nhds_unique hs
    apply Tendsto.congr' (f₁ := fun l : Space => ((1 + 4 * π * ρ * A / (‖l‖ ^ 2 + (ξ⁻¹) ^ 2) : ℝ) : ℂ))
    · filter_upwards [self_mem_nhdsWithin] with l hl using (pos_case l hl).symm
    · apply ContinuousAt.continuousWithinAt
      fun_prop (disch := positivity)
  · exact pos_case k hk

end

end ChemPaperLib.StatisticalMechanics.StructureFactor
