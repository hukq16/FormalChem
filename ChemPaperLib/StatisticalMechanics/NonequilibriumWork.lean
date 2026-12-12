import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Distributions.Gaussian.Real
import ChemPaperLib.StatisticalMechanics.KuboLinearResponse
import ChemPaperLib.StatisticalMechanics.BoltzmannGibbs

/-!
# Nonequilibrium work

An isolated classical protocol is represented by its Liouville map between the
endpoint phase spaces. Volume preservation is the dynamical input. The reverse
experiment starts in the final canonical ensemble and reverses momentum at both
ends of the inverse flow. Work is positive for energy supplied to the system.

References: C. Jarzynski, Phys. Rev. Lett. 78 (1997), 2690–2693;
G. E. Crooks, Phys. Rev. E 60 (1999), 2721–2726.
-/

noncomputable section

namespace ChemPaperLib.StatisticalMechanics.NonequilibriumWork

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

def partition (μ : Measure Ω) (β : ℝ) (H : Ω → ℝ) : ℝ :=
  ∫ x, exp (-β * H x) ∂μ

def helmholtz (β Z : ℝ) : ℝ := -log Z / β

/-- A positive real Bochner integral also ensures integrability of the Boltzmann weight. -/
structure Canonical (μ : Measure Ω) (β : ℝ) where
  energy : Ω → ℝ
  measurable : Measurable energy
  partition_pos : 0 < partition μ β energy

namespace Canonical

variable {μ : Measure Ω} {β : ℝ} (A : Canonical μ β)

def Z := partition μ β A.energy
def freeEnergy := helmholtz β A.Z
def density (x : Ω) := exp (-β * A.energy x) / A.Z
def law := μ.withDensity (fun x => ENNReal.ofReal (A.density x))

@[fun_prop] theorem measurable_density : Measurable A.density :=
  ((measurable_const.mul A.measurable).exp).div_const _

theorem density_pos (x : Ω) : 0 < A.density x := div_pos (exp_pos _) A.partition_pos

theorem density_integral : ∫ x, A.density x ∂μ = 1 := by
  unfold density
  rw [integral_div]
  exact div_self A.partition_pos.ne'

instance : IsProbabilityMeasure A.law where
  measure_univ := by
    rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one A.density_integral)
        (ae_of_all _ fun x => (A.density_pos x).le), A.density_integral, ENNReal.ofReal_one]

theorem integral_law (g : Ω → ℝ) :
    ∫ x, g x ∂A.law = ∫ x, A.density x * g x ∂μ := by
  rw [law, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  simp [ENNReal.toReal_ofReal (A.density_pos _).le, smul_eq_mul]

private theorem density_exp (hb : β ≠ 0) (x : Ω) :
    A.density x = exp (-β * (A.energy x - A.freeEnergy)) := by
  rw [density, show -β * (A.energy x - A.freeEnergy) = -β * A.energy x - log A.Z by
    unfold freeEnergy helmholtz; field_simp; ring, exp_sub, exp_log (show 0 < A.Z from A.partition_pos)]

end Canonical

/-- Endpoint data, phase volume, exact protocol and microscopic time reversal. -/
structure ModelAssumptions (Ω : Type*) [MeasurableSpace Ω] where
  volume : Measure Ω
  beta : ℝ
  beta_pos : 0 < beta
  initial : Canonical volume beta
  final : Canonical volume beta
  flow : Ω ≃ᵐ Ω
  liouville : MeasurePreserving flow volume volume
  reversal : Ω ≃ᵐ Ω
  reversal_preserves : MeasurePreserving reversal volume volume
  involutive : Function.Involutive reversal
  initial_even : ∀ x, initial.energy (reversal x) = initial.energy x
  final_even : ∀ x, final.energy (reversal x) = final.energy x

variable (M : ModelAssumptions Ω)

def deltaF := M.final.freeEnergy - M.initial.freeEnergy
def work (x : Ω) := M.final.energy (M.flow x) - M.initial.energy x
def reverseFlow := (M.reversal.trans M.flow.symm).trans M.reversal
def reverseWork (x : Ω) := M.initial.energy (reverseFlow M x) - M.final.energy x

theorem reverse_liouville : MeasurePreserving (reverseFlow M) M.volume M.volume :=
  M.reversal_preserves.comp ((MeasurePreserving.symm M.flow M.liouville).comp M.reversal_preserves)

@[fun_prop] theorem measurable_work : Measurable (work M) :=
  (M.final.measurable.comp M.flow.measurable).sub M.initial.measurable

@[fun_prop] theorem measurable_reverseWork : Measurable (reverseWork M) :=
  (M.initial.measurable.comp (reverseFlow M).measurable).sub M.final.measurable

theorem work_antisymmetry (x : Ω) : reverseWork M (M.reversal (M.flow x)) = -work M x := by
  simp [work, reverseWork, reverseFlow, M.involutive _, M.initial_even, M.final_even]

theorem exp_freeEnergy : exp (-M.beta * deltaF M) = M.final.Z / M.initial.Z := by
  rw [show -M.beta * deltaF M = log M.final.Z - log M.initial.Z by
    unfold deltaF Canonical.freeEnergy helmholtz; field_simp [M.beta_pos.ne']; ring,
    exp_sub, exp_log (show 0 < M.final.Z from M.final.partition_pos), exp_log (show 0 < M.initial.Z from M.initial.partition_pos)]

theorem jarzynski_partition :
    ∫ x, exp (-M.beta * work M x) ∂M.initial.law = M.final.Z / M.initial.Z := by
  rw [Canonical.integral_law]
  change _ = (∫ y, exp (-M.beta * M.final.energy y) ∂M.volume) / M.initial.Z
  rw [← integral_div]
  apply Eq.trans _ (M.liouville.integral_comp' (fun x => exp (-M.beta * M.final.energy x) / M.initial.Z))
  apply integral_congr_ae
  filter_upwards with x
  unfold Canonical.density work
  rw [div_mul_eq_mul_div, ← exp_add]
  congr 2
  ring

theorem jarzynski : ∫ x, exp (-M.beta * work M x) ∂M.initial.law = exp (-M.beta * deltaF M) :=
  (jarzynski_partition M).trans (exp_freeEnergy M).symm

private theorem tilt_density (x : Ω) :
    M.initial.density x * exp (-M.beta * (work M x - deltaF M)) =
      M.final.density (M.reversal (M.flow x)) := by
  rw [Canonical.density_exp _ M.beta_pos.ne', Canonical.density_exp _ M.beta_pos.ne',
    ← exp_add, M.final_even]
  congr 1
  unfold work deltaF
  ring

/-- Test-function version of Crooks. Change of variables also respects the convention
that the Bochner integral of a nonintegrable function is zero. -/
theorem crooks (f : ℝ → ℝ) :
    ∫ x, f (work M x) * exp (-M.beta * (work M x - deltaF M)) ∂M.initial.law =
      ∫ y, f (-reverseWork M y) ∂M.final.law := by
  rw [Canonical.integral_law, Canonical.integral_law]
  let pair := M.flow.trans M.reversal
  have h : MeasurePreserving pair M.volume M.volume := M.reversal_preserves.comp M.liouville
  rw [← h.integral_comp' (fun y => M.final.density y * f (-reverseWork M y))]
  apply integral_congr_ae
  filter_upwards with x
  change _ = M.final.density (M.reversal (M.flow x)) * f (-reverseWork M (M.reversal (M.flow x)))
  rw [work_antisymmetry, neg_neg, ← tilt_density]
  ring

theorem jarzynski_of_crooks :
    ∫ x, exp (-M.beta * work M x) ∂M.initial.law = exp (-M.beta * deltaF M) := by
  have h := crooks M (fun _ => 1)
  simp only [one_mul, integral_const, probReal_univ, one_smul] at h
  simp_rw [mul_sub, exp_sub, integral_div] at h
  exact (div_eq_one_iff_eq (exp_pos _).ne').mp h

def forwardLaw := M.initial.law.map (work M)
/-- The reflected reverse work law assigns to a set S the reverse probability of −S. -/
def reflectedLaw := M.final.law.map (fun y => -reverseWork M y)

theorem crooks_pushforward :
    reflectedLaw M = (forwardLaw M).withDensity
      (fun w => ENNReal.ofReal (exp (-M.beta * (w - deltaF M)))) := by
  let pair := M.flow.trans M.reversal
  have h : MeasurePreserving pair M.volume M.volume := M.reversal_preserves.comp M.liouville
  apply Measure.ext_of_lintegral
  intro f hf
  rw [reflectedLaw, lintegral_map hf (g := fun y => -reverseWork M y) (by fun_prop), Canonical.law,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    ← h.lintegral_comp (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf,
    forwardLaw, lintegral_map (by fun_prop) (measurable_work M), Canonical.law,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  apply lintegral_congr
  intro x
  change ENNReal.ofReal (M.final.density (M.reversal (M.flow x))) *
    f (-reverseWork M (M.reversal (M.flow x))) = _
  rw [work_antisymmetry, neg_neg, ← tilt_density, ENNReal.ofReal_mul (M.initial.density_pos x).le]
  simp only [Pi.mul_apply, mul_assoc]

/-- Lebesgue densities are determined almost everywhere. The reverse density here is
that of reflected work, evaluated at the same argument as the forward density. -/
theorem crooks_density_ratio (p r : ℝ → ℝ≥0) (hp : Measurable p) (hr : Measurable r)
    (hF : forwardLaw M = volume.withDensity (fun w => (p w : ℝ≥0∞)))
    (hR : reflectedLaw M = volume.withDensity (fun w => (r w : ℝ≥0∞))) :
    ∀ᵐ w ∂volume, 0 < r w → (p w : ℝ) / (r w : ℝ) = exp (M.beta * (w - deltaF M)) := by
  have h := crooks_pushforward M
  rw [hF, hR, ← withDensity_mul _ (by fun_prop) (by fun_prop)] at h
  have ha := (withDensity_eq_iff_of_sigmaFinite (by fun_prop) (by fun_prop)).mp h
  filter_upwards [ha] with w hw
  intro hpos
  have hh := congrArg ENNReal.toReal hw
  simp only [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (exp_pos _).le, Pi.mul_apply] at hh
  change (r w : ℝ) = (p w : ℝ) * _ at hh
  rw [div_eq_iff (NNReal.coe_ne_zero.mpr hpos.ne'), hh, ← mul_assoc]
  rw [mul_comm _ (p w : ℝ), mul_assoc, ← exp_add]
  simp

def reverseLaw := M.final.law.map (reverseWork M)

/-- For Lebesgue densities of the two unreflected work laws, reflection contributes
no Jacobian factor. The ratio holds wherever the denominator is positive, a.e. -/
theorem crooks_work_density (p r : ℝ → ℝ≥0) (hp : Measurable p) (hr : Measurable r)
    (hF : forwardLaw M = volume.withDensity (fun w => (p w : ℝ≥0∞)))
    (hR : reverseLaw M = volume.withDensity (fun w => (r w : ℝ≥0∞))) :
    ∀ᵐ w ∂volume, 0 < r (-w) → (p w : ℝ) / (r (-w) : ℝ) = exp (M.beta * (w - deltaF M)) := by
  apply crooks_density_ratio M p (fun w => r (-w)) hp (by fun_prop) hF
  have hrfl : reflectedLaw M = (reverseLaw M).map (fun w => -w) := by
    rw [reverseLaw, Measure.map_map (by fun_prop) (measurable_reverseWork M)]
    rfl
  rw [hrfl, hR]
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
    (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  have hn := (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp
    (f := fun w => (r (-w) : ℝ≥0∞) * f w) (by fun_prop)
  simpa only [neg_neg, Pi.mul_apply] using hn

/-- Continuous density representatives satisfy the ratio at each work value
with positive reverse density. -/
theorem crooks_continuous_density (p r : ℝ → ℝ≥0) (hp : Continuous p) (hr : Continuous r)
    (hF : forwardLaw M = volume.withDensity (fun w => (p w : ℝ≥0∞)))
    (hR : reverseLaw M = volume.withDensity (fun w => (r w : ℝ≥0∞)))
    (w : ℝ) (hw : 0 < r (-w)) :
    (p w : ℝ) / (r (-w) : ℝ) = exp (M.beta * (w - deltaF M)) := by
  let U := {x : ℝ | 0 < r (-x)}
  have ho : IsOpen U := isOpen_lt continuous_const (hr.comp continuous_neg)
  have ha := crooks_work_density M p r hp.measurable hr.measurable hF hR
  have he : (fun x => (p x : ℝ) / (r (-x) : ℝ)) =ᵐ[volume.restrict U]
      (fun x => exp (M.beta * (x - deltaF M))) := (ae_restrict_iff' ho.measurableSet).mpr ha
  have hn : Continuous (fun x => (p x : ℝ)) := NNReal.continuous_coe.comp hp
  have hd : Continuous (fun x => (r (-x) : ℝ)) := NNReal.continuous_coe.comp (hr.comp continuous_neg)
  have hdiv := hn.continuousOn.div (s := U) hd.continuousOn
    (fun x hx => NNReal.coe_ne_zero.mpr (show 0 < r (-x) from hx).ne')
  exact Measure.eqOn_open_of_ae_eq he ho hdiv (by fun_prop) (show w ∈ U from hw)

private theorem exp_integrable : Integrable (fun x => exp (-M.beta * work M x)) M.initial.law :=
  .of_integral_ne_zero ((jarzynski M) ▸ (exp_pos _).ne')

theorem second_law (hw : Integrable (work M) M.initial.law) :
    deltaF M ≤ ∫ x, work M x ∂M.initial.law := by
  have hj := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ => mem_univ _) (hw.const_mul (-M.beta)) (exp_integrable M)
  rw [integral_const_mul, jarzynski, exp_le_exp] at hj
  nlinarith [M.beta_pos]

theorem dissipated_work_nonneg (hw : Integrable (work M) M.initial.law) :
    0 ≤ (∫ x, work M x ∂M.initial.law) - deltaF M := sub_nonneg.mpr (second_law M hw)

theorem second_law_eq_iff (hw : Integrable (work M) M.initial.law) :
    (∫ x, work M x ∂M.initial.law) = deltaF M ↔ ∀ᵐ x ∂M.initial.law, work M x = deltaF M := by
  constructor
  · intro he
    have hj := strictConvexOn_exp.ae_eq_const_or_map_average_lt continuous_exp.continuousOn
      isClosed_univ (ae_of_all _ fun _ => mem_univ _) (hw.const_mul (-M.beta)) (exp_integrable M)
    simp only [average_eq_integral, integral_const_mul, jarzynski, he, lt_self_iff_false,
      or_false] at hj
    filter_upwards [hj] with x hx
    exact mul_left_cancel₀ (neg_ne_zero.mpr M.beta_pos.ne') hx
  · intro he
    rw [integral_congr_ae he]
    simp

theorem violation_tail (ξ : ℝ) (_hξ : 0 ≤ ξ) :
    M.initial.law.real {x | work M x ≤ deltaF M - ξ} ≤ exp (-M.beta * ξ) := by
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => (exp_pos _).le)
    (exp_integrable M) (exp (-M.beta * (deltaF M - ξ)))
  have hs : {x | exp (-M.beta * (deltaF M - ξ)) ≤ exp (-M.beta * work M x)} =
      {x | work M x ≤ deltaF M - ξ} := by
    ext x
    change exp _ ≤ exp _ ↔ work M x ≤ deltaF M - ξ
    rw [exp_le_exp, neg_mul, neg_mul, neg_le_neg_iff, mul_le_mul_iff_right₀ M.beta_pos]
  rw [hs, jarzynski] at h
  refine ((le_div_iff₀' (exp_pos _)).mpr h).trans_eq ?_
  rw [← exp_sub]
  congr 1
  ring

/-- For Gaussian work the cumulant expansion terminates exactly at its variance. -/
theorem gaussian_freeEnergy {m : ℝ} {v : ℝ≥0}
    (h : HasLaw (work M) (gaussianReal m v) M.initial.law) :
    deltaF M = m - M.beta * v / 2 := by
  have he := (mgf_gaussianReal h (-M.beta)).symm.trans (jarzynski M)
  have hh := exp_injective he
  apply mul_left_cancel₀ M.beta_pos.ne'
  linarith only [hh]

/-- The variance in the Gaussian dissipation formula is Kubo's connected
equal-time work autocorrelation in the initial canonical ensemble. -/
theorem gaussian_dissipation {m : ℝ} {v : ℝ≥0}
    (h : HasLaw (work M) (gaussianReal m v) M.initial.law) :
    (∫ x, work M x ∂M.initial.law) - deltaF M = M.beta / 2 *
      KuboLinearResponse.equilibriumCorrelation M.initial.law (fun _ => work M) (work M) 0 := by
  have hv := h.variance_eq.trans variance_id_gaussianReal
  rw [variance_eq_integral h.aemeasurable] at hv
  unfold KuboLinearResponse.equilibriumCorrelation
  simp_rw [← sq]
  rw [hv, h.integral_eq, integral_id_gaussianReal, gaussian_freeEnergy M h]
  ring

/-- Ratio of exact atom probabilities, allowing multiple trajectories with the same work. -/
theorem crooks_atom_ratio (w : ℝ) (hr : 0 < (reflectedLaw M).real {w}) :
    (forwardLaw M).real {w} / (reflectedLaw M).real {w} = exp (M.beta * (w - deltaF M)) := by
  have he : (reflectedLaw M).real {w} =
      exp (-M.beta * (w - deltaF M)) * (forwardLaw M).real {w} := by
    rw [measureReal_def, crooks_pushforward, withDensity_apply _ (measurableSet_singleton w),
      lintegral_singleton, ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le]
    rfl
  rw [div_eq_iff hr.ne', he, ← mul_assoc, ← exp_add]
  simp

namespace FiniteProtocol

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- An isolated finite stochastic protocol with transition probabilities K(i,j).
Microscopic reversal uses the transpose. Normalization in both directions makes
K doubly stochastic; no symmetry assumption K(i,j) = K(j,i) is needed. -/
structure ModelAssumptions (S : Type*) [Fintype S] where
  beta : ℝ
  beta_pos : 0 < beta
  initial : S → ℝ
  final : S → ℝ
  transition : S → S → ℝ
  nonneg : ∀ i j, 0 ≤ transition i j
  rows : ∀ i, ∑ j, transition i j = 1
  columns : ∀ j, ∑ i, transition i j = 1

variable (K : ModelAssumptions S)

/-- Reference measure on endpoint pairs (i,j), with mass K(i,j). -/
def paths : Measure (S × S) := Measure.count.withDensity
  (fun z => ENNReal.ofReal (K.transition z.1 z.2))

theorem integral_paths (g : S × S → ℝ) :
    (∫ z, g z ∂paths K) = ∑ i, ∑ j, K.transition i j * g (i,j) := by
  rw [paths, integral_withDensity_eq_integral_toReal_smul (measurable_of_countable _) (by simp),
    integral_count, Fintype.sum_prod_type]
  simp [ENNReal.toReal_ofReal (K.nonneg _ _), smul_eq_mul]

private theorem initial_partition :
    partition (paths K) K.beta (fun z => K.initial z.1) = BoltzmannGibbs.Z K.beta K.initial := by
  simp [partition, integral_paths, ← Finset.sum_mul, K.rows, BoltzmannGibbs.Z]

private theorem final_partition :
    partition (paths K) K.beta (fun z => K.final z.2) = BoltzmannGibbs.Z K.beta K.final := by
  rw [partition, integral_paths, Finset.sum_comm]
  simp [← Finset.sum_mul, K.columns, BoltzmannGibbs.Z]

variable [Nonempty S]

/-- The endpoints label the same path in each experiment. In the reverse
experiment the second coordinate is the starting state and the first is the endpoint. -/
def model : NonequilibriumWork.ModelAssumptions (S × S) where
  volume := paths K
  beta := K.beta
  beta_pos := K.beta_pos
  initial := ⟨fun z => K.initial z.1, measurable_of_countable _,
    (initial_partition K) ▸ BoltzmannGibbs.Z_pos _ _ K.beta_pos⟩
  final := ⟨fun z => K.final z.2, measurable_of_countable _,
    (final_partition K) ▸ BoltzmannGibbs.Z_pos _ _ K.beta_pos⟩
  flow := MeasurableEquiv.refl _
  reversal := MeasurableEquiv.refl _
  liouville := MeasurePreserving.id _
  reversal_preserves := MeasurePreserving.id _
  involutive := fun _ => rfl
  initial_even := fun _ => rfl
  final_even := fun _ => rfl

theorem forward_expectation (g : S × S → ℝ) :
    (∫ z, g z ∂(model K).initial.law) =
      ∑ i, ∑ j, BoltzmannGibbs.boltz K.beta K.initial i * K.transition i j * g (i,j) := by
  rw [Canonical.integral_law]
  change (∫ z, (model K).initial.density z * g z ∂paths K) = _
  rw [integral_paths]
  simp [Canonical.density, Canonical.Z, model, initial_partition, BoltzmannGibbs.boltz, mul_left_comm,
    mul_assoc]

theorem reverse_expectation (g : S × S → ℝ) :
    (∫ z, g z ∂(model K).final.law) =
      ∑ j, ∑ i, BoltzmannGibbs.boltz K.beta K.final j * K.transition i j * g (i,j) := by
  rw [Canonical.integral_law]
  change (∫ z, (model K).final.density z * g z ∂paths K) = _
  rw [integral_paths, Finset.sum_comm]
  simp [Canonical.density, Canonical.Z, model, final_partition, BoltzmannGibbs.boltz, mul_left_comm,
    mul_assoc]

theorem exponential_work :
    (∑ i, ∑ j, BoltzmannGibbs.boltz K.beta K.initial i * K.transition i j *
      exp (-K.beta * (K.final j - K.initial i))) =
        BoltzmannGibbs.Z K.beta K.final / BoltzmannGibbs.Z K.beta K.initial := by
  have h := jarzynski_partition (model K)
  rw [forward_expectation] at h
  simpa only [Canonical.Z, model, work, MeasurableEquiv.refl_apply, initial_partition,
    final_partition] using h

theorem mean_work_bound :
    deltaF (model K) ≤ ∑ i, ∑ j, BoltzmannGibbs.boltz K.beta K.initial i * K.transition i j *
      (K.final j - K.initial i) := by
  have h := second_law (model K) Integrable.of_finite
  rw [forward_expectation] at h
  exact h

/-- Exact probability of a forward work value, summing all contributing state pairs. -/
def forwardBin (w : ℝ) := ∑ i, ∑ j, BoltzmannGibbs.boltz K.beta K.initial i *
  K.transition i j * (if K.final j - K.initial i = w then 1 else 0)

/-- The reversed experiment starts from the final Gibbs probabilities and uses Kᵀ. -/
def reverseBin (w : ℝ) := ∑ j, ∑ i, BoltzmannGibbs.boltz K.beta K.final j *
  K.transition i j * (if K.initial i - K.final j = w then 1 else 0)

theorem histogram_ratio (w : ℝ) (hr : 0 < reverseBin K (-w)) :
    forwardBin K w / reverseBin K (-w) = exp (K.beta * (w - deltaF (model K))) := by
  have hf : (forwardLaw (model K)).real {w} = forwardBin K w := by
    rw [forwardLaw, measureReal_def, Measure.map_apply (measurable_work _) (measurableSet_singleton _)]
    change (model K).initial.law.real _ = _
    rw [← integral_indicator_one (measurable_work (model K) (measurableSet_singleton w)),
      forward_expectation]
    rfl
  have hb : (reflectedLaw (model K)).real {w} = reverseBin K (-w) := by
    have hm : Measurable (fun z => -reverseWork (model K) z) := by fun_prop
    rw [reflectedLaw, measureReal_def, Measure.map_apply hm (measurableSet_singleton _)]
    change (model K).final.law.real _ = _
    rw [← integral_indicator_one (hm (measurableSet_singleton w)),
      reverse_expectation]
    unfold reverseBin
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      congrArg (fun t : ℝ => BoltzmannGibbs.boltz K.beta K.final j * K.transition i j * t) ?_
    change ({z : S × S | -(K.initial z.1 - K.final z.2) = w}.indicator 1 (i,j)) = _
    have he : K.initial i - K.final j = -w ↔ K.final j - K.initial i = w := by
      constructor <;> intro h <;> linarith
    simp [Set.indicator, he]
  rw [← hf, ← hb]
  exact crooks_atom_ratio _ w (hb.symm ▸ hr)

end FiniteProtocol

namespace TranslatingTrap

/-- Instantaneous displacement of a one-dimensional classical harmonic trap. -/
structure ModelAssumptions where
  beta : ℝ
  mass : ℝ
  stiffness : ℝ
  shift : ℝ
  beta_pos : 0 < beta
  mass_pos : 0 < mass
  stiffness_pos : 0 < stiffness

variable (T : ModelAssumptions)

def energy (a : ℝ) (z : ℝ × ℝ) : ℝ :=
  z.2 ^ 2 / (2 * T.mass) + T.stiffness * (z.1 - a) ^ 2 / 2

def positionVariance : ℝ≥0 :=
  ⟨(T.beta * T.stiffness)⁻¹, (inv_pos.mpr (mul_pos T.beta_pos T.stiffness_pos)).le⟩

def momentumVariance : ℝ≥0 := ⟨T.mass / T.beta, (div_pos T.mass_pos T.beta_pos).le⟩

private theorem vx_pos : 0 < (positionVariance T : ℝ) := inv_pos.mpr (mul_pos T.beta_pos T.stiffness_pos)
private theorem vp_pos : 0 < (momentumVariance T : ℝ) := div_pos T.mass_pos T.beta_pos

def normalizer : ℝ := √(2 * π * positionVariance T) * √(2 * π * momentumVariance T)

private theorem normalizer_pos : 0 < normalizer T := by
  unfold normalizer
  have := vx_pos T
  have := vp_pos T
  positivity

private theorem boltzmann_factor (a : ℝ) (z : ℝ × ℝ) :
    exp (-T.beta * energy T a z) = normalizer T *
      (gaussianPDFReal a (positionVariance T) z.1 * gaussianPDFReal 0 (momentumVariance T) z.2) := by
  have hx : 0 < √(2 * π * (positionVariance T : ℝ)) := by have := vx_pos T; positivity
  have hp : 0 < √(2 * π * (momentumVariance T : ℝ)) := by have := vp_pos T; positivity
  unfold normalizer gaussianPDFReal
  simp only [sub_zero]
  calc
    _ = exp (-(z.1 - a)^2 / (2 * (positionVariance T : ℝ))) *
        exp (-z.2^2 / (2 * (momentumVariance T : ℝ))) := by
      rw [← exp_add]
      congr 1
      change -T.beta * (z.2^2 / (2 * T.mass) + T.stiffness * (z.1-a)^2 / 2) =
        -(z.1-a)^2 / (2 * (T.beta * T.stiffness)⁻¹) + -z.2^2 / (2 * (T.mass / T.beta))
      field_simp [T.mass_pos.ne', T.beta_pos.ne', T.stiffness_pos.ne']
      ring
    _ = _ := by
      generalize √(2 * π * (positionVariance T : ℝ)) = u at hx ⊢
      generalize √(2 * π * (momentumVariance T : ℝ)) = v at hp ⊢
      field_simp

theorem trap_partition (a : ℝ) :
    partition (volume : Measure (ℝ × ℝ)) T.beta (energy T a) = normalizer T := by
  unfold partition
  simp_rw [boltzmann_factor, integral_const_mul]
  rw [Measure.volume_eq_prod, integral_prod_mul,
    integral_gaussianPDFReal_eq_one a (NNReal.coe_ne_zero.mp (vx_pos T).ne'),
    integral_gaussianPDFReal_eq_one 0 (NNReal.coe_ne_zero.mp (vp_pos T).ne')]
  simp

def endpoint (a : ℝ) : Canonical (volume : Measure (ℝ × ℝ)) T.beta where
  energy := energy T a
  measurable := by unfold energy; fun_prop
  partition_pos := (trap_partition T a) ▸ normalizer_pos T

theorem canonical_law (a : ℝ) : (endpoint T a).law =
    (gaussianReal a (positionVariance T)).prod (gaussianReal 0 (momentumVariance T)) := by
  rw [gaussianReal_of_var_ne_zero _ (NNReal.coe_ne_zero.mp (vx_pos T).ne'),
    gaussianReal_of_var_ne_zero _ (NNReal.coe_ne_zero.mp (vp_pos T).ne'),
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _)]
  unfold Canonical.law
  apply withDensity_congr_ae
  filter_upwards with z
  change ENNReal.ofReal (exp (-T.beta * energy T a z) / partition volume T.beta (energy T a)) = _
  rw [trap_partition, boltzmann_factor, mul_div_cancel_left₀ _ (normalizer_pos T).ne',
    ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  rfl

/-- The quench fixes phase points. Physical time reversal acts by (x,p) ↦ (x,−p). -/
def model : NonequilibriumWork.ModelAssumptions (ℝ × ℝ) where
  volume := volume
  beta := T.beta
  beta_pos := T.beta_pos
  initial := endpoint T 0
  final := endpoint T T.shift
  flow := MeasurableEquiv.refl _
  liouville := MeasurePreserving.id _
  reversal := (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ)
  reversal_preserves := (MeasurePreserving.id (volume : Measure ℝ)).prod (Measure.measurePreserving_neg _)
  involutive := by rintro ⟨x,p⟩; change (x, - -p) = (x,p); simp
  initial_even := by intro z; change (-z.2)^2 / _ + _ = z.2^2 / _ + _; rw [neg_sq]; rfl
  final_even := by intro z; change (-z.2)^2 / _ + _ = z.2^2 / _ + _; rw [neg_sq]; rfl

theorem freeEnergy_difference : deltaF (model T) = 0 := by
  simp [deltaF, model, Canonical.freeEnergy, Canonical.Z, endpoint, trap_partition]

theorem quench_work (z : ℝ × ℝ) :
    work (model T) z = T.stiffness * T.shift^2 / 2 - T.stiffness * T.shift * z.1 := by
  change energy T T.shift z - energy T 0 z = _
  unfold energy
  ring

def quenchMean := T.stiffness * T.shift^2 / 2
def quenchVariance : ℝ≥0 := ⟨T.stiffness * T.shift^2 / T.beta,
  div_nonneg (mul_nonneg T.stiffness_pos.le (sq_nonneg _)) T.beta_pos.le⟩

private theorem position_law (a : ℝ) :
    HasLaw Prod.fst (gaussianReal a (positionVariance T)) (endpoint T a).law := by
  rw [canonical_law]
  exact ⟨measurable_fst.aemeasurable, measurePreserving_fst.map_eq⟩

private theorem affine_law (a : ℝ) :
    HasLaw (work (model T)) (gaussianReal (quenchMean T - T.stiffness * T.shift * a)
      (quenchVariance T)) (endpoint T a).law := by
  have h := gaussianReal_const_sub (gaussianReal_const_mul (position_law T a)
    (T.stiffness * T.shift)) (quenchMean T)
  let c : ℝ≥0 := ⟨(T.stiffness * T.shift)^2, sq_nonneg _⟩
  have hv : c * positionVariance T =
      quenchVariance T := by
    apply NNReal.eq
    change (T.stiffness * T.shift)^2 * (T.beta * T.stiffness)⁻¹ = _
    change _ = T.stiffness * T.shift^2 / T.beta
    field_simp [T.stiffness_pos.ne', T.beta_pos.ne']
  change HasLaw (fun z : ℝ × ℝ => quenchMean T - T.stiffness * T.shift * z.1)
    (gaussianReal _ (c * positionVariance T)) _ at h
  rw [hv] at h
  rw [show work (model T) = (fun z => quenchMean T - T.stiffness * T.shift * z.1)
    from funext (quench_work T)]
  exact h

theorem forward_work_law : HasLaw (work (model T))
    (gaussianReal (quenchMean T) (quenchVariance T)) (model T).initial.law := by
  change HasLaw _ _ (endpoint T 0).law
  simpa only [mul_zero, sub_zero] using affine_law T 0

theorem reflected_work_law : HasLaw (fun z => -reverseWork (model T) z)
    (gaussianReal (-quenchMean T) (quenchVariance T)) (model T).final.law := by
  have h := affine_law T T.shift
  rw [show quenchMean T - T.stiffness * T.shift * T.shift = -quenchMean T by unfold quenchMean; ring] at h
  have he : (fun z => -reverseWork (model T) z) = work (model T) := by
    funext z
    change -(energy T 0 (z.1, - -z.2) - energy T T.shift z) = energy T T.shift z - energy T 0 z
    simp
  rwa [he]

theorem mean_work : (∫ z, work (model T) z ∂(model T).initial.law) = T.stiffness * T.shift^2 / 2 :=
  (forward_work_law T).integral_eq.trans integral_id_gaussianReal

theorem mean_work_pos (hs : T.shift ≠ 0) : 0 < ∫ z, work (model T) z ∂(model T).initial.law := by
  rw [mean_work]
  exact div_pos (mul_pos T.stiffness_pos (sq_pos_of_ne_zero hs)) (by norm_num)

theorem work_variance : Var[work (model T); (model T).initial.law] = T.stiffness * T.shift^2 / T.beta :=
  (forward_work_law T).variance_eq.trans variance_id_gaussianReal

theorem exponential_work : ∫ z, exp (-T.beta * work (model T) z) ∂(model T).initial.law = 1 := by
  change (∫ z, exp (-(model T).beta * work (model T) z) ∂(model T).initial.law) = 1
  rw [jarzynski, freeEnergy_difference, mul_zero, exp_zero]

/-- For nonzero displacement the two Gaussian densities are everywhere positive,
so their Crooks ratio holds pointwise for these continuous representatives. -/
theorem density_ratio (hs : T.shift ≠ 0) (w : ℝ) :
    gaussianPDFReal (quenchMean T) (quenchVariance T) w /
      gaussianPDFReal (-quenchMean T) (quenchVariance T) w = exp (T.beta * w) := by
  have hv : 0 < (quenchVariance T : ℝ) :=
    div_pos (mul_pos T.stiffness_pos (sq_pos_of_ne_zero hs)) T.beta_pos
  have hc : 0 < √(2 * π * (quenchVariance T : ℝ)) := by positivity
  rw [gaussianPDFReal, gaussianPDFReal, mul_div_mul_left _ _ (inv_ne_zero hc.ne'), ← exp_sub]
  congr 1
  change -(w - T.stiffness * T.shift^2 / 2)^2 / (2 * (T.stiffness * T.shift^2 / T.beta)) -
    -(w - -(T.stiffness * T.shift^2 / 2))^2 / (2 * (T.stiffness * T.shift^2 / T.beta)) = _
  field_simp [T.beta_pos.ne', T.stiffness_pos.ne', hs]
  ring

/-- With the trap switched off for time t, the kinetic Hamiltonian transports
each position by t p/m while keeping its momentum fixed. -/
def freeFlight (t : ℝ) : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun z := (z.1 + t * (z.2 / T.mass), z.2)
  invFun z := (z.1 - t * (z.2 / T.mass), z.2)
  left_inv := by rintro ⟨x,p⟩; simp
  right_inv := by rintro ⟨x,p⟩; simp
  measurable_toFun := by change Measurable (fun z : ℝ × ℝ => (z.1 + t * (z.2 / T.mass), z.2)); fun_prop
  measurable_invFun := by change Measurable (fun z : ℝ × ℝ => (z.1 - t * (z.2 / T.mass), z.2)); fun_prop

theorem freeFlight_hamilton_equations (z : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s => (freeFlight T s z).1)
      (deriv (fun p : ℝ => p^2 / (2 * T.mass)) (freeFlight T t z).2) t ∧
    HasDerivAt (fun s => (freeFlight T s z).2)
      (-deriv (fun _ : ℝ => (freeFlight T t z).2^2 / (2 * T.mass)) (freeFlight T t z).1) t := by
  have hp : HasDerivAt (fun p : ℝ => p^2 / (2 * T.mass)) (z.2 / T.mass) z.2 := by
    convert (((hasDerivAt_id z.2).pow 2).div_const (2 * T.mass)) using 1 <;> simp
    ring
  change HasDerivAt (fun s => z.1 + s * (z.2 / T.mass)) (deriv _ z.2) t ∧
    HasDerivAt (fun _ => z.2) (-deriv (fun _ : ℝ => z.2^2 / (2 * T.mass)) _) t
  rw [hp.deriv, deriv_const, neg_zero]
  refine ⟨?_, hasDerivAt_const _ _⟩
  simpa only [id_eq, one_mul] using ((hasDerivAt_id t).mul_const (z.2 / T.mass)).const_add z.1

/-- Liouville volume preservation follows from translation invariance in each
fixed-momentum fiber and Fubini. -/
theorem freeFlight_liouville (t : ℝ) : MeasurePreserving (freeFlight T t) volume volume := by
  let μ : Measure ℝ := volume
  have hs : MeasurePreserving Prod.swap (μ.prod μ) (μ.prod μ) := Measure.measurePreserving_swap
  have ht := (MeasurePreserving.id μ).skew_product (μc := μ) (μd := μ)
    (g := fun p x : ℝ => x + t * (p / T.mass)) (by unfold Function.uncurry; fun_prop)
    (ae_of_all μ fun p => (measurePreserving_add_right μ (t * (p / T.mass))).map_eq)
  exact hs.comp (ht.comp hs)

/-- Release the initial trap and restore the displaced final trap after free flight. -/
def releaseProtocol (t : ℝ) : NonequilibriumWork.ModelAssumptions (ℝ × ℝ) :=
  { model T with flow := freeFlight T t, liouville := freeFlight_liouville T t }

theorem release_exponential_work (t : ℝ) :
    ∫ z, exp (-T.beta * (energy T T.shift (freeFlight T t z) - energy T 0 z))
      ∂(endpoint T 0).law = 1 := by
  have h := jarzynski (releaseProtocol T t)
  change _ = exp (-T.beta * deltaF (model T)) at h
  rw [freeEnergy_difference, mul_zero, exp_zero] at h
  exact h

end TranslatingTrap
theorem TranslatingTrap.modelAssumptions_nonempty : Nonempty TranslatingTrap.ModelAssumptions :=
  ⟨⟨1, 1, 1, 1, one_pos, one_pos, one_pos⟩⟩

theorem FiniteProtocol.modelAssumptions_nonempty : Nonempty (FiniteProtocol.ModelAssumptions (Fin 2)) := by
  refine ⟨⟨1, one_pos, fun i => i.val, fun i => i.val, fun i j => if i = j then 1 else 0,
    ?_, ?_, ?_⟩⟩
  · intro i j
    split <;> norm_num
  · intro i
    simp
  · intro j
    simp

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions (ℝ × ℝ)) :=
  TranslatingTrap.modelAssumptions_nonempty.map TranslatingTrap.model

end ChemPaperLib.StatisticalMechanics.NonequilibriumWork
