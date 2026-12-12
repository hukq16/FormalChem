import ChemPaperLib.Thermodynamics.MaxwellRelations
import ChemPaperLib.Thermodynamics.VanDerWaals

/-!
# Joule–Thomson throttling at fixed composition

In the single-phase Gibbs chart the coordinates are (temperature, pressure).
Steady adiabatic throttling with negligible changes in kinetic and potential
energy selects a level curve of enthalpy. The slope formulas apply on regular
branches with nonzero isobaric heat capacity. The virial calculation uses the
truncated molar volume as its equation of state.

Reference: M. W. Zemansky and R. H. Dittman, *Heat and Thermodynamics*,
7th ed. (1997), chapters 10–11.
-/

namespace ChemPaperLib.Thermodynamics.JouleThomson

open MaxwellRelations Set Filter
open scoped Topology

noncomputable section

def entropy (G : Field) : Field := -firstPartial G
abbrev volume (G : Field) : Field := secondPartial G
def gibbsEnthalpy (G : Field) (z : State) : ℝ := G z + z.1 * entropy G z
def heatCapacity (G : Field) : Field := firstPartial (gibbsEnthalpy G)

/-- The state-function expression for the coefficient; its path interpretation is proved below. -/
def coefficient (G : Field) (z : State) : ℝ :=
  (z.1 * firstPartial (volume G) z - volume G z) / heatCapacity G z

variable {G : Field} {z : State}

private theorem partial_regular (hG : ContDiffAt ℝ 2 G z) (v : State) :
    DifferentiableAt ℝ (fun y => fderiv ℝ G y v) z :=
  (ContinuousLinearMap.apply ℝ ℝ v).differentiableAt.comp z
    (hG.fderiv_right (m := 1) (by decide)).differentiableAt_one

private theorem entropy_regular (hG : ContDiffAt ℝ 2 G z) :
    DifferentiableAt ℝ (entropy G) z := (partial_regular hG (1, 0)).neg

private theorem enthalpy_regular (hG : ContDiffAt ℝ 2 G z) :
    DifferentiableAt ℝ (gibbsEnthalpy G) z :=
  (hG.differentiableAt (by decide)).add (differentiableAt_fst.mul (entropy_regular hG))

/-- Maxwell symmetry for a Gibbs potential supplied directly in its natural coordinates. -/
theorem entropy_pressure_partial (hG : ContDiffAt ℝ 2 G z) :
    secondPartial (entropy G) z = -firstPartial (volume G) z := by
  rw [← mixedPartials_commute hG]
  simp [entropy, secondPartial, fderiv_neg]

theorem enthalpy_pressure_partial (hG : ContDiffAt ℝ 2 G z) :
    secondPartial (gibbsEnthalpy G) z = volume G z - z.1 * firstPartial (volume G) z := by
  have h := (hG.differentiableAt (by decide)).hasFDerivAt.add
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.mul (entropy_regular hG).hasFDerivAt)
  change fderiv ℝ (G + (ContinuousLinearMap.fst ℝ ℝ ℝ : State → ℝ) * entropy G) z (0, 1) = _
  rw [h.fderiv]
  change volume G z + (z.1 * secondPartial (entropy G) z + entropy G z * 0) = _
  rw [entropy_pressure_partial hG]
  ring

/-- On the inverse (T,p) chart of an internal energy, the Gibbs-derived entropy
and volume recover the chart coordinates. The enthalpy pressure derivative can
equivalently be written using the chart entropy response. -/
theorem gibbsChart_enthalpy_response {U : Field} {q : State → State} {x : State}
    (hU : ContDiffAt ℝ 2 U x) (c : ChartAt (tp U) q x) :
    entropy (gibbs U q) (tp U x) = (q (tp U x)).1 ∧
    volume (gibbs U q) (tp U x) = (q (tp U x)).2 ∧
    secondPartial (gibbsEnthalpy (gibbs U q)) (tp U x) =
      (q (tp U x)).2 + (tp U x).1 * secondPartial (fun z => (q z).1) (tp U x) := by
  have hu : ContDiffAt ℝ 2 U (q (tp U x)) := c.through.symm ▸ hU
  have hg : ContDiffAt ℝ 2 (gibbs U q) (tp U x) :=
    ((hu.comp _ c.smooth).sub (contDiffAt_fst.mul c.smooth.fst)).add
      (contDiffAt_snd.mul c.smooth.snd)
  have hd : ∀ᶠ y in 𝓝 (tp U x),
      HasFDerivAt (gibbs U q) (oneForm (-(q y).1) (q y).2) y := by
    filter_upwards [c.smooth.continuousAt.tendsto.eventually (hu.eventually (by decide)),
      c.smooth.eventually (by decide), c.solves] with y hy hq he
    exact gibbs_differential (hy.differentiableAt (by decide)) (hq.differentiableAt (by decide))
      (congrArg Prod.fst he) (congrArg Prod.snd he)
  have hv : volume (gibbs U q) =ᶠ[𝓝 (tp U x)] fun z => (q z).2 := by
    filter_upwards [hd] with y hy
    simp [volume, secondPartial, hy.fderiv, oneForm]
  refine ⟨?_, hv.self_of_nhds, ?_⟩
  · simp [entropy, firstPartial, hd.self_of_nhds.fderiv, oneForm]
  · rw [enthalpy_pressure_partial hg, maxwell_gibbs hU c]
    have hv' : firstPartial (volume (gibbs U q)) (tp U x) =
        firstPartial (fun z => (q z).2) (tp U x) := by
      simp only [firstPartial, hv.fderiv_eq]
    rw [hv', hv.self_of_nhds]
    ring

/-- The chain rule on a differentiable isenthalp. Local constancy is enough. -/
theorem isenthalpic_slope {θ : ℝ → ℝ} {p H₀ : ℝ}
    (hG : ContDiffAt ℝ 2 G (θ p, p)) (hθ : DifferentiableAt ℝ θ p)
    (hH : (fun s => gibbsEnthalpy G (θ s, s)) =ᶠ[𝓝 p] fun _ => H₀)
    (hc : heatCapacity G (θ p, p) ≠ 0) :
    deriv θ p = -secondPartial (gibbsEnthalpy G) (θ p, p) / heatCapacity G (θ p, p) ∧
    deriv θ p = coefficient G (θ p, p) := by
  let L := fderiv ℝ (gibbsEnthalpy G) (θ p, p)
  have hpath := (enthalpy_regular hG).hasFDerivAt.comp_hasDerivAt (f := fun s => (θ s, s)) p
    (hθ.hasDerivAt.prodMk (hasDerivAt_id p))
  have hz : L (deriv θ p, 1) = 0 :=
    hpath.unique ((hasDerivAt_const p H₀).congr_of_eventuallyEq hH)
  have split : ((deriv θ p, 1) : State) = deriv θ p • ((1, 0) : State) + (0, 1) := by
    ext <;> simp
  rw [split, map_add, map_smul, smul_eq_mul] at hz
  have hs : deriv θ p = -secondPartial (gibbsEnthalpy G) (θ p, p) / heatCapacity G (θ p, p) :=
    (eq_div_iff hc).2 (by change deriv θ p * L (1, 0) = -L (0, 1); linarith)
  refine ⟨hs, ?_⟩
  rw [hs, enthalpy_pressure_partial hG, coefficient, neg_sub]

theorem inversion_iff (hc : heatCapacity G z ≠ 0) :
    coefficient G z = 0 ↔ z.1 * firstPartial (volume G) z = volume G z := by
  simp [coefficient, div_eq_zero_iff, hc, sub_eq_zero]

/-- All ideal-gas responses follow from the EOS on the local isobar. -/
theorem idealGas_responses (hG : ContDiffAt ℝ 2 G z) {n R : ℝ} (hp : z.2 ≠ 0)
    (heos : ∀ᶠ t in 𝓝 z.1, z.2 * volume G (t, z.2) = n * R * t) :
    firstPartial (volume G) z = n * R / z.2 ∧
    secondPartial (gibbsEnthalpy G) z = 0 ∧ coefficient G z = 0 := by
  have he : (fun t => volume G (t, z.2)) =ᶠ[𝓝 z.1] fun t => n * R * t / z.2 := by
    filter_upwards [heos] with t ht using (eq_div_iff hp).2 ((mul_comm _ _).trans ht)
  have hd : firstPartial (volume G) z = n * R / z.2 := by
    rw [firstPartial_eq_deriv (volume G) z (partial_regular hG (0, 1)), he.deriv_eq]
    simp
  have hval : z.1 * firstPartial (volume G) z = volume G z := by
    have hv : volume G z = n * R * z.1 / z.2 := he.self_of_nhds
    rw [hd, hv]
    ring
  simp [hd, enthalpy_pressure_partial hG, coefficient, ← hval]

theorem idealGas_thermal_expansion (hG : ContDiffAt ℝ 2 G z) {n R : ℝ}
    (hp : z.2 ≠ 0) (ht : z.1 ≠ 0)
    (heos : ∀ᶠ t in 𝓝 z.1, z.2 * volume G (t, z.2) = n * R * t) :
    firstPartial (volume G) z = volume G z / z.1 := by
  rw [(idealGas_responses hG hp heos).1, eq_div_iff ht, div_mul_eq_mul_div, div_eq_iff hp]
  exact heos.self_of_nhds.symm.trans (mul_comm _ _)

/-- One pressure interval on a single regular isenthalp. Endpoint continuity
suffices; all response hypotheses are needed only in the interior. -/
structure ModelAssumptions (G : Field) (θ : ℝ → ℝ) (lo hi H₀ : ℝ) : Prop where
  continuous : ContinuousOn θ (Icc lo hi)
  enthalpy_eq : ∀ p ∈ Icc lo hi, gibbsEnthalpy G (θ p, p) = H₀
  smooth : ∀ p ∈ Ioo lo hi, ContDiffAt ℝ 2 G (θ p, p)
  temperature_diff : ∀ p ∈ Ioo lo hi, DifferentiableAt ℝ θ p
  capacity_ne : ∀ p ∈ Ioo lo hi, heatCapacity G (θ p, p) ≠ 0

/-- A quadratic Gibbs field has positive heat capacity along the unit isotherm. -/
theorem modelAssumptions_nonempty :
    Nonempty (ModelAssumptions (fun z => -(z.1 ^ 2)) (fun _ => 1) 1 2 1) := by
  let G : Field := fun z => -(z.1 ^ 2)
  have enthalpy : gibbsEnthalpy G = fun z => z.1 ^ 2 := by
    funext z
    have hd : DifferentiableAt ℝ G z := by unfold G; fun_prop
    change G z + z.1 * -firstPartial G z = _
    rw [firstPartial_eq_deriv G z hd]
    simp [G]
    ring
  refine ⟨⟨continuousOn_const, ?_, ?_, fun _ _ => differentiableAt_const _, ?_⟩⟩
  · intro p _
    change gibbsEnthalpy G (1, p) = 1
    rw [enthalpy]
    norm_num
  · intro p _
    fun_prop
  · intro p _
    change firstPartial (gibbsEnthalpy G) (1, p) ≠ 0
    rw [enthalpy, firstPartial_eq_deriv _ _ (by fun_prop)]
    norm_num

variable {θ : ℝ → ℝ} {lo hi H₀ : ℝ}

private theorem path_slope (M : ModelAssumptions G θ lo hi H₀) {p : ℝ} (hp : p ∈ Ioo lo hi) :
    deriv θ p = coefficient G (θ p, p) :=
  (isenthalpic_slope (M.smooth p hp) (M.temperature_diff p hp)
    (mem_of_superset (Ioo_mem_nhds hp.1 hp.2) (fun s hs => M.enthalpy_eq s ⟨hs.1.le, hs.2.le⟩))
    (M.capacity_ne p hp)).2

private theorem mean_slope (M : ModelAssumptions G θ lo hi H₀) (h : lo < hi) :
    ∃ p ∈ Ioo lo hi, coefficient G (θ p, p) = (θ hi - θ lo) / (hi - lo) := by
  obtain ⟨p, hp, he⟩ := exists_deriv_eq_slope θ h M.continuous
    (fun s hs => (M.temperature_diff s hs).differentiableWithinAt)
  exact ⟨p, hp, (path_slope M hp).symm.trans he⟩

theorem pressureDrop_cools (M : ModelAssumptions G θ lo hi H₀) (h : lo < hi)
    (hc : ∀ p ∈ Ioo lo hi, 0 < coefficient G (θ p, p)) : θ lo < θ hi := by
  obtain ⟨p, hp, he⟩ := mean_slope M h
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr h)).1 (he ▸ hc p hp))

theorem pressureDrop_heats (M : ModelAssumptions G θ lo hi H₀) (h : lo < hi)
    (hc : ∀ p ∈ Ioo lo hi, coefficient G (θ p, p) < 0) : θ hi < θ lo := by
  obtain ⟨p, hp, he⟩ := mean_slope M h
  have hn := (div_lt_iff₀ (sub_pos.mpr h)).1 (he ▸ hc p hp)
  linarith

/-- Ideal-gas throttling conserves temperature and internal energy H − pV
at every pressure of the closed interval. -/
theorem idealGas_throttling (M : ModelAssumptions G θ lo hi H₀) {n R : ℝ}
    (hp : 0 < lo) (heos : ∀ p ∈ Icc lo hi, ∀ᶠ t in 𝓝 (θ p),
      p * volume G (t, p) = n * R * t) {p : ℝ} (h : p ∈ Icc lo hi) :
    θ p = θ lo ∧ gibbsEnthalpy G (θ p, p) - p * volume G (θ p, p) = H₀ - n * R * θ lo := by
  have ht : θ p = θ lo := by
    rcases h.1.eq_or_lt with rfl | hlt
    · rfl
    have hsub : Icc lo p ⊆ Icc lo hi := Icc_subset_Icc_right h.2
    obtain ⟨s, hs, he⟩ := exists_deriv_eq_slope θ hlt (M.continuous.mono hsub)
      (fun x hx => (M.temperature_diff x ⟨hx.1, hx.2.trans_le h.2⟩).differentiableWithinAt)
    have hi' : s ∈ Ioo lo hi := ⟨hs.1, hs.2.trans_le h.2⟩
    rw [path_slope M hi', (idealGas_responses (M.smooth s hi') (hp.trans hs.1).ne'
      (heos s ⟨hi'.1.le, hi'.2.le⟩)).2.2] at he
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_pos.mpr hlt).ne')
  exact ⟨ht, by rw [M.enthalpy_eq p h, (heos p h).self_of_nhds, ht]⟩

/-- Response of the truncated molar virial EOS, using its local temperature dependence. -/
theorem virial_responses (hG : ContDiffAt ℝ 2 G z) {B : ℝ → ℝ} {R B' : ℝ}
    (hB : HasDerivAt B B' z.1) (hc : heatCapacity G z ≠ 0)
    (heos : (fun t => volume G (t, z.2)) =ᶠ[𝓝 z.1] fun t => R * t / z.2 + B t) :
    coefficient G z = (z.1 * B' - B z.1) / heatCapacity G z ∧
    (coefficient G z = 0 ↔ z.1 * B' = B z.1) := by
  have hv : volume G z = R * z.1 / z.2 + B z.1 := heos.self_of_nhds
  have hd : firstPartial (volume G) z = R / z.2 + B' := by
    rw [firstPartial_eq_deriv (volume G) z (partial_regular hG (0, 1)), heos.deriv_eq]
    simpa only [mul_one, Pi.add_def, id_eq] using
      ((((hasDerivAt_id z.1).const_mul R).div_const z.2).add hB).deriv
  have he : coefficient G z = (z.1 * B' - B z.1) / heatCapacity G z := by
    rw [coefficient, hd, hv]
    ring
  exact ⟨he, by rw [he]; simp [div_eq_zero_iff, hc, sub_eq_zero]⟩

def secondVirial (a b R t : ℝ) : ℝ := b - a / (R * t)

theorem virial_boyle_iff {a b R t : ℝ} (hb : b ≠ 0) (hR : R ≠ 0) (ht : t ≠ 0) :
    secondVirial a b R t = 0 ↔ t = a / (R * b) := by
  unfold secondVirial
  rw [sub_eq_zero, eq_div_iff (mul_ne_zero hR ht), eq_div_iff (mul_ne_zero hR hb)]
  ring_nf

theorem virial_vanDerWaals_inversion (hG : ContDiffAt ℝ 2 G z) {a b R : ℝ}
    (hb : b ≠ 0) (hR : R ≠ 0) (ht : z.1 ≠ 0) (hc : heatCapacity G z ≠ 0)
    (heos : (fun t => volume G (t, z.2)) =ᶠ[𝓝 z.1]
      fun t => R * t / z.2 + secondVirial a b R t) :
    (coefficient G z = 0 ↔ z.1 = 2 * a / (R * b)) ∧
    2 * a / (R * b) = 2 * (a / (R * b)) := by
  have hd : HasDerivAt (secondVirial a b R) (a / (R * z.1 ^ 2)) z.1 := by
    apply ((hasDerivAt_const z.1 b).sub ((hasDerivAt_const z.1 a).div
      ((hasDerivAt_id z.1).const_mul R) (mul_ne_zero hR ht))).congr_deriv
    simp only [id_eq, mul_one]
    field_simp
    ring
  refine ⟨(virial_responses hG hd hc heos).2.trans ?_, by ring⟩
  unfold secondVirial
  rw [eq_div_iff (mul_ne_zero hR hb)]
  constructor <;> intro he
  · field_simp [hR, ht] at he
    linear_combination -he
  · field_simp [hR, ht]
    linear_combination -he

/-- Implicit differentiation of the pressure EOS along a fixed-pressure slice.
A nonzero thermal pressure derivative forces a regular volume derivative on
any such differentiable slice. -/
theorem inversion_iff_pressure_partials (hG : ContDiffAt ℝ 2 G z) (hc : heatCapacity G z ≠ 0)
    {P : Field} (hP : DifferentiableAt ℝ P (z.1, volume G z))
    (hT : firstPartial P (z.1, volume G z) ≠ 0)
    (heos : (fun t => P (t, volume G (t, z.2))) =ᶠ[𝓝 z.1] fun _ => z.2) :
    coefficient G z = 0 ↔ z.1 * firstPartial P (z.1, volume G z) +
      volume G z * secondPartial P (z.1, volume G z) = 0 := by
  have hd : HasDerivAt (fun t => volume G (t, z.2)) (firstPartial (volume G) z) z.1 :=
    (partial_regular hG (0, 1)).hasFDerivAt.comp_hasDerivAt
      (f := fun t => (t, z.2)) z.1 ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))
  have hdP := (internalEnergy_differential hP).comp_hasDerivAt
    (f := fun t => (t, volume G (t, z.2))) z.1 ((hasDerivAt_id z.1).prodMk hd)
  have he := hdP.unique ((hasDerivAt_const z.1 z.2).congr_of_eventuallyEq heos)
  change firstPartial P (z.1, volume G z) * 1 +
    -(-secondPartial P (z.1, volume G z)) * firstPartial (volume G) z = 0 at he
  simp only [neg_neg, mul_one] at he
  have hV : secondPartial P (z.1, volume G z) ≠ 0 := by
    intro hv
    simp [hv, hT] at he
  rw [inversion_iff hc]
  constructor
  · intro hinv
    linear_combination z.1 * he - secondPartial P (z.1, volume G z) * hinv
  · intro hinv
    apply mul_right_cancel₀ hV
    linear_combination z.1 * he - hinv

def inversionTemperature (a b R V : ℝ) : ℝ := (2 * a / (R * b)) * (1 - b / V) ^ 2
def inversionPressure (a b V : ℝ) : ℝ := (a / b ^ 2) * (2 * b / V - 3 * (b / V) ^ 2)

/-- Exact inversion locus on a physical, differentiable van der Waals branch. -/
theorem vanDerWaals_inversion (hG : ContDiffAt ℝ 2 G z) (hc : heatCapacity G z ≠ 0)
    {a b R : ℝ} (M : VanDerWaals.ModelAssumptions a b R) (hV : b < volume G z)
    (heos : ∀ᶠ t in 𝓝 z.1, (z.2 + a / volume G (t, z.2) ^ 2) *
      (volume G (t, z.2) - b) = R * t) :
    coefficient G z = 0 ↔ z.1 = inversionTemperature a b R (volume G z) ∧
      z.2 = inversionPressure a b (volume G z) := by
  let V := volume G z
  let P : Field := fun x => VanDerWaals.pressure a b R x.1 x.2
  have hv : V ≠ 0 := (M.excludedVolume_pos.trans hV).ne'
  have hd : V - b ≠ 0 := (sub_pos.mpr hV).ne'
  have hP : DifferentiableAt ℝ P (z.1, V) := by
    dsimp only [P, VanDerWaals.pressure]
    fun_prop (disch := first | exact hd | exact pow_ne_zero 2 hv)
  have hpt : firstPartial P (z.1, V) = R / (V - b) := by
    rw [firstPartial_eq_deriv _ _ hP]
    simpa only [P, VanDerWaals.pressure, mul_one, id_eq] using
      ((((hasDerivAt_id z.1).const_mul R).div_const (V - b)).sub_const (a / V ^ 2)).deriv
  have hpv : secondPartial P (z.1, V) = 2 * a / V ^ 3 - R * z.1 / (V - b) ^ 2 := by
    rw [secondPartial_eq_deriv _ _ hP]
    exact (VanDerWaals.pressure_hasDerivAt M.excludedVolume_pos hV).deriv
  have hnv : firstPartial P (z.1, V) ≠ 0 := hpt ▸ div_ne_zero M.gasConstant_pos.ne' hd
  have hslice : ContinuousAt (fun t => volume G (t, z.2)) z.1 := by
    exact (partial_regular hG (0, 1)).continuousAt.comp
      (f := fun t => (t, z.2)) (continuousAt_id.prodMk continuousAt_const)
  have hbranch : (fun t => P (t, volume G (t, z.2))) =ᶠ[𝓝 z.1] fun _ => z.2 := by
    filter_upwards [heos, hslice.eventually (lt_mem_nhds hV)] with t he hvol
    change R * t / (volume G (t, z.2) - b) - a / volume G (t, z.2) ^ 2 = z.2
    rw [← he, mul_div_cancel_right₀ _ (sub_pos.mpr hvol).ne']
    ring
  rw [inversion_iff_pressure_partials hG hc (P := P) hP hnv hbranch]
  change z.1 * firstPartial P (z.1, V) + V * secondPartial P (z.1, V) = 0 ↔ _
  rw [hpt, hpv]
  have ht : z.1 * (R / (V - b)) + V * (2 * a / V ^ 3 - R * z.1 / (V - b) ^ 2) = 0 ↔
      z.1 = inversionTemperature a b R V := by
    unfold inversionTemperature
    field_simp [hv, hd, M.excludedVolume_pos.ne', M.gasConstant_pos.ne']
    constructor <;> intro he <;> linear_combination -he
  rw [ht]
  refine ⟨fun h => ⟨h, ?_⟩, And.left⟩
  have hp : VanDerWaals.pressure a b R z.1 V = z.2 := hbranch.self_of_nhds
  rw [← hp, h]
  change R * inversionTemperature a b R V / (V - b) - a / V ^ 2 = inversionPressure a b V
  unfold inversionTemperature inversionPressure
  field_simp [hv, hd, M.excludedVolume_pos.ne', M.gasConstant_pos.ne']
  ring

/-- The peak is unique; completing the square in reciprocal volume gives the bound. -/
theorem inversionPressure_maximum {a b R V : ℝ} (M : VanDerWaals.ModelAssumptions a b R)
    (hV : b < V) :
    inversionPressure a b V ≤ a / (3 * b ^ 2) ∧
    (inversionPressure a b V = a / (3 * b ^ 2) ↔ V = 3 * b) := by
  have hv := (M.excludedVolume_pos.trans hV).ne'
  have ha : 0 < a / (3 * b ^ 2) := div_pos M.attraction_pos (by positivity [M.excludedVolume_pos])
  have gap : a / (3 * b ^ 2) - inversionPressure a b V =
      a / (3 * b ^ 2) * ((V - 3 * b) / V) ^ 2 := by
    unfold inversionPressure
    field_simp [hv, M.excludedVolume_pos.ne']
    ring
  refine ⟨sub_nonneg.mp (gap ▸ mul_nonneg ha.le (sq_nonneg _)), ?_⟩
  rw [← sub_eq_zero, ← neg_eq_zero, neg_sub, gap]
  simp [ha.ne', hv, div_eq_zero_iff, sub_eq_zero]

/-- Peak pressure and temperature expressed in the critical constants of the same EOS. -/
theorem inversionPeak_critical_ratios {a b R Tc Vc : ℝ}
    (M : VanDerWaals.ModelAssumptions a b R) (hc : VanDerWaals.IsCritical a b R Tc Vc) :
    inversionPressure a b (3 * b) = 9 * VanDerWaals.pressure a b R Tc Vc ∧
    inversionTemperature a b R (3 * b) = 8 * a / (9 * R * b) ∧
    inversionTemperature a b R (3 * b) = 3 * Tc := by
  rw [VanDerWaals.critical_pressure M hc, ((VanDerWaals.isCritical_iff M).1 hc).1]
  unfold inversionPressure inversionTemperature
  constructor
  · field_simp [M.excludedVolume_pos.ne']
    ring
  · constructor <;> field_simp [M.excludedVolume_pos.ne', M.gasConstant_pos.ne'] <;> ring

/-- The upper inversion temperature is approached on the dilute branch as volume diverges. -/
theorem inversionTemperature_dilute_limit (a b R : ℝ) :
    Tendsto (inversionTemperature a b R) atTop (𝓝 (2 * a / (R * b))) ∧
    Tendsto (inversionPressure a b) atTop (𝓝 0) := by
  have hv : Tendsto (fun V : ℝ => b / V) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  constructor
  · change Tendsto (fun V : ℝ => (2 * a / (R * b)) * (1 - b / V) ^ 2) _ _
    simpa using
      (tendsto_const_nhds (x := 2 * a / (R * b))).mul
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hv).pow 2)
  · have he : (fun V => inversionPressure a b V) =
        fun V => (a / b ^ 2) * (2 * (b / V) - 3 * (b / V) ^ 2) := by
      funext V
      unfold inversionPressure
      ring
    rw [show inversionPressure a b = _ from he]
    simpa using (tendsto_const_nhds (x := a / b ^ 2)).mul
      ((hv.const_mul 2).sub ((hv.pow 2).const_mul 3))

theorem inversionTemperature_lt_dilute_limit {a b R V : ℝ}
    (M : VanDerWaals.ModelAssumptions a b R) (hV : b < V) :
    inversionTemperature a b R V < 2 * a / (R * b) := by
  have hv := M.excludedVolume_pos.trans hV
  have hx := div_pos M.excludedVolume_pos hv
  have hy : b / V < 1 := (div_lt_one hv).2 hV
  have hk := div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) M.attraction_pos)
    (mul_pos M.gasConstant_pos M.excludedVolume_pos)
  apply mul_lt_of_lt_one_right hk
  nlinarith [mul_pos hx (show 0 < 2 - b / V by linarith)]

end

end ChemPaperLib.Thermodynamics.JouleThomson
