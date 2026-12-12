import Mathlib.Analysis.Calculus.Deriv.Add
import ChemPaperLib.AnalyticalChemistry.UncertaintyPropagation

/-!
# Two-isotope dilution mass spectrometry

The isotope ratio is numerator atoms per denominator atom. The numerator isotope
is labelled so that the spike ratio y exceeds the sample ratio x. Amounts are
total analyte amounts in moles of atoms. After complete equilibration and
homogenisation, recovery and instrument response multiply both isotope signals
by the same factor. The optimum assumes constant relative blend-ratio precision.
The first-order variance budget assumes uncorrelated inputs.

Catalog reference: J. H. Gross, Mass Spectrometry: A Textbook, 3rd ed. (2017),
Ch. 12 (Electrospray Ionization). Ch. 15 (Inorganic Mass Spectrometry)
contains references on isotope dilution analysis.
-/

namespace ChemPaperLib.AnalyticalChemistry.IsotopeDilutionMassSpectrometry

noncomputable section

/-- Denominator-isotope amount in a material with total amount n and ratio r. -/
def denominatorAmount (n r : ℝ) : ℝ := n / (1 + r)

/-- Sum each isotope inventory before taking the measured ratio. -/
def blendRatio (a b x y : ℝ) : ℝ :=
  (x * denominatorAmount a x + y * denominatorAmount b y) /
    (denominatorAmount a x + denominatorAmount b y)

/-- IDMS estimate for the total sample amount from total spike amount b. -/
def sampleAmount (b x y r : ℝ) : ℝ := b * ((1 + x) / (1 + y)) * ((y - r) / (r - x))

/-- Magnitude of the relative sensitivity to the measured blend ratio. -/
def amplification (x y r : ℝ) : ℝ := (y - x) * r / ((r - x) * (y - r))

/-- Relative sensitivities to the certified sample and spike isotope ratios. -/
def sampleRatioSensitivity (x r : ℝ) : ℝ := x * (1 + r) / ((1 + x) * (r - x))

def spikeRatioSensitivity (y r : ℝ) : ℝ := y * (1 + r) / ((1 + y) * (y - r))

/-- The ratio and the two-isotope total uniquely determine both inventories. -/
theorem isotope_inventory {p q n r : ℝ} (ht : p + q = n) (hr : p = r * q)
    (h : 0 ≤ r) : q = denominatorAmount n r ∧ p = r * denominatorAmount n r := by
  have hq : q = denominatorAmount n r := by
    apply (eq_div_iff (by positivity : (1 + r : ℝ) ≠ 0)).2
    linarith [mul_comm r q]
  exact ⟨hq, hr.trans (congrArg (r * ·) hq)⟩

/-- Positive contributions of both materials place the blend strictly between them. -/
theorem blendRatio_between {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hxy : x < y) : x < blendRatio a b x y ∧ blendRatio a b x y < y := by
  have hy := hx.trans hxy
  have hp : 0 < denominatorAmount a x := by unfold denominatorAmount; positivity
  have hq : 0 < denominatorAmount b y := by unfold denominatorAmount; positivity
  unfold blendRatio
  constructor
  · apply (lt_div_iff₀ (add_pos hp hq)).2
    nlinarith [mul_pos (sub_pos.mpr hxy) hq]
  · apply (div_lt_iff₀ (add_pos hp hq)).2
    nlinarith [mul_pos (sub_pos.mpr hxy) hp]

/-- Solving the conserved isotope inventories for the original sample amount. -/
theorem isotope_dilution_equation {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hxy : x < y) : sampleAmount b x y (blendRatio a b x y) = a := by
  let r := blendRatio a b x y
  have hr : x < r := (blendRatio_between ha hb hx hxy).1
  have hy := hx.trans hxy
  have hden : 0 < denominatorAmount a x + denominatorAmount b y := by
    unfold denominatorAmount
    positivity
  have hbal : r * (denominatorAmount a x + denominatorAmount b y) =
      x * denominatorAmount a x + y * denominatorAmount b y := (eq_div_iff hden.ne').mp rfl
  change sampleAmount b x y r = a
  unfold denominatorAmount at hbal
  unfold sampleAmount
  field_simp [sub_ne_zero.mpr hr.ne', (by positivity : 1 + y ≠ 0)]
  field_simp [(by positivity : 1 + x ≠ 0), (by positivity : 1 + y ≠ 0)] at hbal
  linarith only [hbal]

/-- Any common positive recovery preserves the measured isotope ratio exactly. -/
theorem recovered_ratio {k : ℝ} (hk : 0 < k) (p q : ℝ) : (k * p) / (k * q) = p / q := by
  exact mul_div_mul_left _ _ hk.ne'

/-- Reconstruction after a common recovery gives the original sample amount. -/
theorem recovered_sampleAmount {a b x y k : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hxy : x < y) (hk : 0 < k) :
    sampleAmount b x y ((k * (x * denominatorAmount a x + y * denominatorAmount b y)) /
      (k * (denominatorAmount a x + denominatorAmount b y))) = a := by
  rw [recovered_ratio hk]
  exact isotope_dilution_equation ha hb hx hxy

/-- Derivative of the inverse equation with respect to the measured blend ratio. -/
theorem sampleAmount_hasDerivAt {b x y r : ℝ} (h : x < r) :
    HasDerivAt (sampleAmount b x y) (-(b * ((1 + x) / (1 + y)) * (y - x)) / (r - x) ^ 2) r := by
  have hd := (((hasDerivAt_const r y).sub (hasDerivAt_id r)).div
    ((hasDerivAt_id r).sub_const x) (sub_ne_zero.mpr h.ne')).const_mul (b * ((1 + x) / (1 + y)))
  convert hd using 1
  · rfl
  · dsimp
    ring

/-- Absolute logarithmic derivative of the amount, in ratio coordinates. -/
theorem relative_sensitivity_eq_amplification {b x y r : ℝ} (hb : 0 < b) (hx : 0 < x)
    (hl : x < r) (hu : r < y) :
    |r * deriv (sampleAmount b x y) r / sampleAmount b x y r| = amplification x y r := by
  have hr := hx.trans hl
  have hy := hr.trans hu
  rw [(sampleAmount_hasDerivAt hl).deriv]
  have hneg : r * (-(b * ((1 + x) / (1 + y)) * (y - x)) / (r - x) ^ 2) /
      sampleAmount b x y r = -amplification x y r := by
    unfold sampleAmount amplification
    field_simp [hb.ne', (by positivity : 1 + x ≠ 0), (by positivity : 1 + y ≠ 0),
      sub_ne_zero.mpr hl.ne', sub_ne_zero.mpr hu.ne']
  rw [hneg, abs_neg, abs_of_pos]
  exact div_pos (mul_pos (sub_pos.mpr (hl.trans hu)) hr)
    (mul_pos (sub_pos.mpr hl) (sub_pos.mpr hu))

/-- The derivative changes sign with r squared minus the product of the end ratios. -/
theorem amplification_hasDerivAt {x y r : ℝ} (hl : x < r) (hu : r < y) :
    HasDerivAt (amplification x y)
      ((y - x) * (r ^ 2 - x * y) / ((r - x) * (y - r)) ^ 2) r := by
  have hd := ((hasDerivAt_id r).const_mul (y - x)).div
    (((hasDerivAt_id r).sub_const x).mul ((hasDerivAt_const r y).sub (hasDerivAt_id r)))
    (mul_ne_zero (sub_ne_zero.mpr hl.ne') (sub_ne_zero.mpr hu.ne'))
  convert hd using 1
  · rfl
  · dsimp
    ring

theorem amplification_stationary_iff {x y r : ℝ} (hx : 0 < x) (hl : x < r) (hu : r < y) :
    deriv (amplification x y) r = 0 ↔ r = Real.sqrt (x * y) := by
  have hr := hx.trans hl
  have hy := hr.trans hu
  rw [(amplification_hasDerivAt hl hu).deriv, div_eq_zero_iff]
  have hd := pow_ne_zero 2 (mul_ne_zero (sub_ne_zero.mpr hl.ne') (sub_ne_zero.mpr hu.ne'))
  simp only [hd, or_false, mul_eq_zero, sub_ne_zero.mpr (hl.trans hu).ne', false_or, sub_eq_zero]
  exact ⟨fun h => by rw [← h, Real.sqrt_sq hr.le],
    fun h => h ▸ Real.sq_sqrt (mul_nonneg hx.le hy.le)⟩

/-- The geometric mean is interior and can be realised with any positive spike amount. -/
theorem optimum_attainable {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    Real.sqrt (x * y) ∈ Set.Ioo x y ∧
      ∀ b : ℝ, 0 < b → ∃ a : ℝ, 0 < a ∧ blendRatio a b x y = Real.sqrt (x * y) := by
  let g := Real.sqrt (x * y)
  have hl : x < g := by
    apply Real.lt_sqrt_of_sq_lt
    nlinarith [mul_pos hx (sub_pos.mpr hxy)]
  have hu : g < y := by
    apply (Real.sqrt_lt' (hx.trans hxy)).2
    nlinarith [mul_pos (hx.trans hxy) (sub_pos.mpr hxy)]
  refine ⟨⟨hl, hu⟩, ?_⟩
  intro b hb
  let q := denominatorAmount b y
  have hy := hx.trans hxy
  have hq : 0 < q := by dsimp [q, denominatorAmount]; positivity
  let p := q * (y - g) / (g - x)
  have hp : 0 < p := div_pos (mul_pos hq (sub_pos.mpr hu)) (sub_pos.mpr hl)
  refine ⟨p * (1 + x), mul_pos hp (by positivity), ?_⟩
  have hden : denominatorAmount (p * (1 + x)) x = p :=
    mul_div_cancel_right₀ _ (by positivity)
  unfold blendRatio
  rw [hden]
  change (x * p + y * q) / (p + q) = g
  apply (div_eq_iff (add_pos hp hq).ne').2
  have hbal : p * (g - x) = q * (y - g) := (eq_div_iff (sub_pos.mpr hl).ne').mp rfl
  linarith only [hbal]

/-- For any fixed positive relative ratio uncertainty u, every other admissible
blend has strictly larger propagated relative measurement error. -/
theorem optimum_strict_minimum {x y r u : ℝ} (hx : 0 < x) (hl : x < r) (hu : r < y)
    (hu0 : 0 < u) (hne : r ≠ Real.sqrt (x * y)) :
    u * amplification x y (Real.sqrt (x * y)) < u * amplification x y r := by
  let g := Real.sqrt (x * y)
  have hxy := hl.trans hu
  obtain ⟨hgx, hgy⟩ := (optimum_attainable hx hxy).1
  have hg : 0 < g := hx.trans hgx
  have hsq : g ^ 2 = x * y := Real.sq_sqrt (mul_pos hx (hx.trans hxy)).le
  apply mul_lt_mul_of_pos_left _ hu0
  change (y - x) * g / ((g - x) * (y - g)) < (y - x) * r / ((r - x) * (y - r))
  apply (div_lt_div_iff₀ (mul_pos (sub_pos.mpr hgx) (sub_pos.mpr hgy))
    (mul_pos (sub_pos.mpr hl) (sub_pos.mpr hu))).2
  have hdiff : r * ((g - x) * (y - g)) - g * ((r - x) * (y - r)) = g * (r - g) ^ 2 := by
    linear_combination (r - g) * hsq
  nlinarith only [mul_pos (sub_pos.mpr hxy) (mul_pos hg (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))),
    congrArg ((y - x) * ·) hdiff]

/-- Perturb an input by t times a specified relative deviation. -/
def perturb (v d t : ℝ) : ℝ := v + t * (v * d)

/-- The four directional coefficients of the total-amount estimate. -/
theorem sampleAmount_relative_differential {b x y r : ℝ} (hx : 0 < x) (hl : x < r)
    (hu : r < y) (db dx dy dr : ℝ) :
    HasDerivAt (fun t => sampleAmount (perturb b db t) (perturb x dx t)
      (perturb y dy t) (perturb r dr t))
      (sampleAmount b x y r * (db + sampleRatioSensitivity x r * dx +
        spikeRatioSensitivity y r * dy - amplification x y r * dr)) 0 := by
  have hp (v d : ℝ) : HasDerivAt (perturb v d) (v * d) 0 := by
    change HasDerivAt (fun t : ℝ => v + t * (v * d)) (v * d) 0
    simpa only [id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const (v * d)).const_add v
  have hbase (v d : ℝ) : perturb v d 0 = v := by simp [perturb]
  have hy := (hx.trans hl).trans hu
  have h1 := ((hp x dx).const_add 1).div ((hp y dy).const_add 1)
    (by dsimp; rw [hbase]; positivity)
  have h2 := ((hp y dy).sub (hp r dr)).div ((hp r dr).sub (hp x dx))
    (by change perturb r dr 0 - perturb x dx 0 ≠ 0; rw [hbase, hbase]; exact sub_ne_zero.mpr hl.ne')
  convert ((hp b db).mul h1).mul h2 using 1
  · rfl
  simp only [Pi.mul_apply, Pi.div_apply, Pi.sub_apply, hbase]
  unfold sampleAmount sampleRatioSensitivity spikeRatioSensitivity amplification
  field_simp [(by positivity : 1 + x ≠ 0), (by positivity : 1 + y ≠ 0),
    sub_ne_zero.mpr hl.ne', sub_ne_zero.mpr hu.ne']
  ring

/-- First-order relative variance for uncorrelated errors, obtained from the
four partial derivatives of the estimate along relative coordinate directions. -/
theorem relative_variance_budget {b x y r : ℝ} (hb : 0 < b) (hx : 0 < x)
    (hl : x < r) (hu : r < y) (u : Fin 4 → ℝ) :
    UncertaintyPropagation.propagatedVariance (fun i : Fin 4 =>
      deriv (fun t => sampleAmount (perturb b (if i = 0 then 1 else 0) t)
        (perturb x (if i = 1 then 1 else 0) t) (perturb y (if i = 2 then 1 else 0) t)
        (perturb r (if i = 3 then 1 else 0) t)) 0 / sampleAmount b x y r) u =
      (u 0) ^ 2 + (sampleRatioSensitivity x r * u 1) ^ 2 +
      (spikeRatioSensitivity y r * u 2) ^ 2 + (amplification x y r * u 3) ^ 2 := by
  have hy := (hx.trans hl).trans hu
  have hpos : 0 < sampleAmount b x y r := by
    unfold sampleAmount
    exact mul_pos (mul_pos hb (div_pos (by positivity) (by positivity)))
      (div_pos (sub_pos.mpr hu) (sub_pos.mpr hl))
  simp only [UncertaintyPropagation.propagatedVariance, Fin.sum_univ_four,
    (sampleAmount_relative_differential hx hl hu _ _ _ _).deriv,
    mul_div_cancel_left₀ _ hpos.ne']
  norm_num

/-- The blend has the largest absolute relative sensitivity throughout the physical interval. -/
theorem blend_sensitivity_dominates {x y r : ℝ} (hx : 0 < x) (hl : x < r) (hu : r < y) :
    1 < amplification x y r ∧ sampleRatioSensitivity x r < amplification x y r ∧
      spikeRatioSensitivity y r < amplification x y r := by
  have hr := hx.trans hl
  have hy := hr.trans hu
  have hp := sub_pos.mpr hl
  have hq := sub_pos.mpr hu
  have hsplit : amplification x y r = r / (r - x) + r / (y - r) := by
    unfold amplification
    field_simp [hp.ne', hq.ne']
    ring
  have hfirst : 1 < r / (r - x) := (lt_div_iff₀ hp).2 (by linarith)
  rw [hsplit]
  refine ⟨by linarith [div_pos hr hq], ?_, ?_⟩
  · have hsmall : sampleRatioSensitivity x r < r / (r - x) := by
      unfold sampleRatioSensitivity
      rw [← div_div]
      apply div_lt_div_of_pos_right _ hp
      apply (div_lt_iff₀ (by positivity)).2
      nlinarith
    linarith [div_pos hr hq]
  · have hdiff : r / (r - x) + r / (y - r) - spikeRatioSensitivity y r =
        x / (r - x) + y / (1 + y) := by
      unfold spikeRatioSensitivity
      field_simp [hp.ne', hq.ne', (by positivity : 1 + y ≠ 0)]
      ring
    linarith [div_pos hx hp, (by positivity : 0 < y / (1 + y))]

/-- If the other three relative standard uncertainties do not exceed the blend
uncertainty, its variance term is strictly largest, including at the optimum. -/
theorem blend_variance_dominates {x y r ub ux uy ur : ℝ} (hx : 0 < x) (hl : x < r)
    (hu : r < y) (hur : 0 < ur) (hb : ub ∈ Set.Icc 0 ur) (hs : ux ∈ Set.Icc 0 ur)
    (ht : uy ∈ Set.Icc 0 ur) :
    ub ^ 2 < (amplification x y r * ur) ^ 2 ∧
      (sampleRatioSensitivity x r * ux) ^ 2 < (amplification x y r * ur) ^ 2 ∧
      (spikeRatioSensitivity y r * uy) ^ 2 < (amplification x y r * ur) ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := blend_sensitivity_dominates hx hl hu
  have hr := hx.trans hl
  have hy := hr.trans hu
  have hp := sub_pos.mpr hl
  have hq := sub_pos.mpr hu
  have hs0 : 0 ≤ sampleRatioSensitivity x r := by unfold sampleRatioSensitivity; positivity
  have ht0 : 0 ≤ spikeRatioSensitivity y r := by unfold spikeRatioSensitivity; positivity
  have step {c d : ℝ} (hc : 0 ≤ c) (hd : d ∈ Set.Icc 0 ur) (h : c < amplification x y r) :
      (c * d) ^ 2 < (amplification x y r * ur) ^ 2 := by
    apply (sq_lt_sq₀ (mul_nonneg hc hd.1) (mul_nonneg (hc.trans h.le) hur.le)).2
    exact (mul_le_mul_of_nonneg_left hd.2 hc).trans_lt (mul_lt_mul_of_pos_right h hur)
  exact ⟨by simpa using step zero_le_one hb h1, step hs0 hs h2, step ht0 ht h3⟩

/-- Experimental inputs. A single recovery fraction acts on the equilibrated
isotope inventories; the detector reports their ratio without mass discrimination. -/
structure ModelAssumptions where
  sample : ℝ
  spike : ℝ
  sampleRatio : ℝ
  spikeRatio : ℝ
  recovery : ℝ
  observedRatio : ℝ
  sample_pos : 0 < sample
  spike_pos : 0 < spike
  sampleRatio_pos : 0 < sampleRatio
  enriched : sampleRatio < spikeRatio
  recovery_mem : recovery ∈ Set.Ioc 0 1
  observed : observedRatio =
    (recovery * (sampleRatio * denominatorAmount sample sampleRatio +
      spikeRatio * denominatorAmount spike spikeRatio)) /
    (recovery * (denominatorAmount sample sampleRatio + denominatorAmount spike spikeRatio))

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions := by
  refine ⟨⟨1, 1, 1, 2, 1, 7 / 5, zero_lt_one, zero_lt_one, zero_lt_one,
    by norm_num, ⟨zero_lt_one, le_rfl⟩, ?_⟩⟩
  norm_num [denominatorAmount]

theorem modelAssumptions_bridge (m : ModelAssumptions) :
    sampleAmount m.spike m.sampleRatio m.spikeRatio m.observedRatio = m.sample ∧
      m.observedRatio ∈ Set.Ioo m.sampleRatio m.spikeRatio ∧
      m.recovery * (m.sample + m.spike) ≤ m.sample + m.spike := by
  rw [m.observed]
  refine ⟨recovered_sampleAmount m.sample_pos m.spike_pos m.sampleRatio_pos m.enriched
    m.recovery_mem.1, ?_, ?_⟩
  · rw [recovered_ratio m.recovery_mem.1]
    exact blendRatio_between m.sample_pos m.spike_pos m.sampleRatio_pos m.enriched
  · exact mul_le_of_le_one_left (add_pos m.sample_pos m.spike_pos).le m.recovery_mem.2

end
end ChemPaperLib.AnalyticalChemistry.IsotopeDilutionMassSpectrometry
