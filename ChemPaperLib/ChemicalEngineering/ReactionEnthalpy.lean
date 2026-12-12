import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import ChemPaperLib.Thermodynamics.LegendreStability

/-!
# Hess law and Kirchhoff law for reaction enthalpies

The molar enthalpy of a species is taken as a state function of temperature defined by a
reversible heating path: its value at `T` is the reference enthalpy at `T0` plus the heat
capacity integrated from `T0` to `T`. This is the integrated form of the first law statement
`dH/dT = Cp(T)`, so the fundamental theorem of calculus supplies the derivative law rather
than assuming it.

From that single definition the module derives:

* the differential Kirchhoff law: the reaction enthalpy has derivative equal to the
  stoichiometric heat-capacity difference `Delta Cp`;
* the integral Kirchhoff law: the enthalpy difference between two temperatures is the
  integral of `Delta Cp` over the interval;
* affinity in `T` when `Delta Cp` is constant, and strict monotonicity (or anti-monotonicity)
  of the reaction enthalpy on a temperature window when `Delta Cp` is of one sign there;
* Hess's law: the reaction enthalpy is linear in the stoichiometric coefficients, so it is
  additive over any sequence of reactions whose coefficients sum to the overall reaction,
  and a closed sequence of reactions has vanishing total enthalpy;
* the exothermic trend: with positive `Delta Cp` on a window an exothermic reaction becomes
  less exothermic as temperature rises across it, and the heat released per unit conversion
  decreases across it.

Scope: standard-state enthalpies with temperature-independent phase, so no latent heat and no
pressure contribution enters; Hess's law is stated at a common temperature. The single-phase
requirement is carried by hypotheses that are local to the temperature range being used: every
sign condition is imposed on a closed temperature window `[T1, T2]`, and the window-monotonicity
and integral Kirchhoff laws require the heat capacities continuous only on a local interval
covering the heating path, not on the whole real line; only the pointwise differential law is
stated with global continuity. A
system whose heat-capacity difference changes sign outside the window - for instance
`Delta Cp(T) = T - 300` used on `[310, 320]`, which vanishes at the reference temperature
`T = 300` - therefore satisfies the hypotheses of the local statements.

-/

namespace ChemPaperLib.ChemicalEngineering.ReactionEnthalpy

noncomputable section

open MeasureTheory Filter
open scoped Topology

variable {ι : Type*} [Fintype ι]

variable {κ : Type*} [Fintype κ]

/-- Molar enthalpy of a species at temperature `T`, obtained by integrating its molar heat
capacity along a reversible heating path from the reference temperature `T0`, where it has
value `H0`. This encodes the state-function property `dH/dT = Cp(T)` in integrated form. -/
def molarEnthalpy (Cp : ℝ → ℝ) (T0 H0 T : ℝ) : ℝ :=
  H0 + ∫ t in T0..T, Cp t

/-- Stoichiometric heat-capacity difference of a reaction, `sum_i nu_i Cp_i(T)`. -/
def deltaCp (Cp : ι → ℝ → ℝ) (nu : ι → ℝ) (T : ℝ) : ℝ :=
  ∑ i, nu i * Cp i T

/-- Reference reaction enthalpy, the stoichiometric combination of the species reference
enthalpies at the common reference temperature. -/
def referenceEnthalpy (H0 nu : ι → ℝ) : ℝ :=
  ∑ i, nu i * H0 i

/-- Reaction enthalpy at temperature `T`: the stoichiometric combination of the molar
enthalpies of all species evaluated at the same temperature. -/
def reactionEnthalpy (Cp : ι → ℝ → ℝ) (T0 : ℝ) (H0 : ι → ℝ) (nu : ι → ℝ) (T : ℝ) : ℝ :=
  ∑ i, nu i * molarEnthalpy (Cp i) T0 (H0 i) T

/-- Heat released per unit conversion, the negative of the reaction enthalpy at `T`. -/
def heatPerConversion (Cp : ι → ℝ → ℝ) (T0 : ℝ) (H0 : ι → ℝ) (nu : ι → ℝ) (T : ℝ) : ℝ :=
  -reactionEnthalpy Cp T0 H0 nu T

private theorem intervalIntegrable_deltaCp (Cp : ι → ℝ → ℝ) (nu : ι → ℝ) {a b : ℝ}
    (hcont : ∀ i, ContinuousOn (Cp i) (Set.uIcc a b)) :
    IntervalIntegrable (deltaCp Cp nu) volume a b := by
  have h := IntervalIntegrable.sum (μ := volume) (s := Finset.univ)
    (f := fun i t => nu i * Cp i t) fun i _ =>
    ((hcont i).intervalIntegrable).const_mul (nu i)
  have hfun : (∑ i, fun t => nu i * Cp i t) = fun t => ∑ i, nu i * Cp i t := by
    ext t
    simp [Finset.sum_apply]
  have h' : IntervalIntegrable (fun t => ∑ i, nu i * Cp i t) volume a b := by
    simpa [hfun] using h
  exact h'

private theorem continuousOn_deltaCp {Cp : ι → ℝ → ℝ} {nu : ι → ℝ} {s : Set ℝ}
    (hcont : ∀ i, ContinuousOn (Cp i) s) : ContinuousOn (deltaCp Cp nu) s := by
  have h := continuousOn_finsetSum (Finset.univ) (t := s)
    (f := fun i (T : ℝ) => nu i * Cp i T) fun i _ => (hcont i).const_mul (nu i)
  have h' : ContinuousOn (fun T => ∑ i, nu i * Cp i T) s := by
    simpa only [Finset.sum_apply] using h
  exact h'

/-- The molar enthalpy has derivative equal to the molar heat capacity: the integrated form of
`dH/dT = Cp(T)` differentiated back, by the fundamental theorem of calculus. -/
theorem molarEnthalpy_hasDerivAt {Cp : ℝ → ℝ} (hcont : Continuous Cp) (T0 H0 T : ℝ) :
    HasDerivAt (fun S => molarEnthalpy Cp T0 H0 S) (Cp T) T := by
  have h := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable T0 T)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 T)) hcont.continuousAt
  simpa [molarEnthalpy] using h.const_add H0

/-- A local form of `molarEnthalpy_hasDerivAt`: continuity of the heat capacity on an open set
containing the heating path from `T0` to `T` and the temperature `T` itself is enough, which is
what the reaction model on a temperature window supplies. -/
private theorem molarEnthalpy_hasDerivAt_of_isOpen {Cp : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (T0 H0 T : ℝ) (hT : T ∈ s) (hpath : Set.uIcc T0 T ⊆ s) (hcont : ContinuousOn Cp s) :
    HasDerivAt (fun S => molarEnthalpy Cp T0 H0 S) (Cp T) T := by
  have h := intervalIntegral.integral_hasDerivAt_right (hcont.mono hpath).intervalIntegrable
    (ContinuousOn.stronglyMeasurableAtFilter hs hcont T hT) (hcont.continuousAt (hs.mem_nhds hT))
  simpa [molarEnthalpy] using h.const_add H0

/-- Reaction enthalpy as the reference enthalpy plus the integral of the stoichiometric
heat-capacity difference: summing the species enthalpies and exchanging sum and integral. The
heat capacities need be continuous only on the heating path from `T0` to `T`. -/
theorem reactionEnthalpy_eq_reference_add_integral (Cp : ι → ℝ → ℝ) (T0 : ℝ)
    (H0 : ι → ℝ) (nu : ι → ℝ) (T : ℝ)
    (hcont : ∀ i, ContinuousOn (Cp i) (Set.uIcc T0 T)) :
    reactionEnthalpy Cp T0 H0 nu T =
      referenceEnthalpy H0 nu + ∫ t in T0..T, deltaCp Cp nu t := by
  have hint : ∀ i, IntervalIntegrable (Cp i) volume T0 T := fun i => (hcont i).intervalIntegrable
  have hterm : ∀ i, nu i * ∫ t in T0..T, Cp i t = ∫ t in T0..T, nu i * Cp i t :=
    fun i => (intervalIntegral.integral_const_mul (nu i) (Cp i)).symm
  simp only [reactionEnthalpy, molarEnthalpy, referenceEnthalpy, deltaCp]
  calc
    ∑ i, nu i * (H0 i + ∫ t in T0..T, Cp i t)
        = ∑ i, (nu i * H0 i + nu i * ∫ t in T0..T, Cp i t) :=
          Finset.sum_congr rfl fun i _ => mul_add (nu i) (H0 i) _
    _ = (∑ i, nu i * H0 i) + ∑ i, nu i * ∫ t in T0..T, Cp i t :=
          Finset.sum_add_distrib
    _ = (∑ i, nu i * H0 i) + ∫ t in T0..T, ∑ i, nu i * Cp i t := by
          congr 1
          have hsum : (∑ i, nu i * ∫ t in T0..T, Cp i t) =
              ∑ i, ∫ t in T0..T, nu i * Cp i t :=
            Finset.sum_congr rfl fun i _ => hterm i
          rw [hsum, ← intervalIntegral.integral_finsetSum fun i _ =>
            (hint i).const_mul (nu i)]

/-- The differential Kirchhoff law: the reaction enthalpy is differentiable in temperature
with derivative the stoichiometric heat-capacity difference. -/
theorem reactionEnthalpy_hasDerivAt (Cp : ι → ℝ → ℝ) (T0 : ℝ) (H0 : ι → ℝ) (nu : ι → ℝ)
    (hcont : ∀ i, Continuous (Cp i)) (T : ℝ) :
    HasDerivAt (fun S => reactionEnthalpy Cp T0 H0 nu S) (deltaCp Cp nu T) T := by
  have h : HasDerivAt (fun S => ∑ i, nu i * molarEnthalpy (Cp i) T0 (H0 i) S)
      (∑ i, nu i * Cp i T) T :=
    HasDerivAt.fun_sum fun i _ =>
      (molarEnthalpy_hasDerivAt (hcont i) T0 (H0 i) T).const_mul (nu i)
  simpa [reactionEnthalpy, deltaCp] using h

/-- A local form of the differential Kirchhoff law on a temperature window: it suffices that the
heat capacities are continuous on an open set containing the heating path and the evaluation
temperature. -/
private theorem reactionEnthalpy_hasDerivAt_of_isOpen (Cp : ι → ℝ → ℝ) (T0 : ℝ)
    (H0 : ι → ℝ) (nu : ι → ℝ) {s : Set ℝ} (hs : IsOpen s) (T : ℝ) (hT : T ∈ s)
    (hpath : Set.uIcc T0 T ⊆ s) (hcont : ∀ i, ContinuousOn (Cp i) s) :
    HasDerivAt (fun S => reactionEnthalpy Cp T0 H0 nu S) (deltaCp Cp nu T) T := by
  have h : HasDerivAt (fun S => ∑ i, nu i * molarEnthalpy (Cp i) T0 (H0 i) S)
      (∑ i, nu i * Cp i T) T :=
    HasDerivAt.fun_sum fun i _ =>
      (molarEnthalpy_hasDerivAt_of_isOpen hs T0 (H0 i) T hT hpath (hcont i)).const_mul (nu i)
  simpa [reactionEnthalpy, deltaCp] using h

/-- Derivative form of the Kirchhoff law: `d(Delta H_r)/dT = Delta Cp`. -/
theorem deriv_reactionEnthalpy (Cp : ι → ℝ → ℝ) (T0 : ℝ) (H0 : ι → ℝ) (nu : ι → ℝ)
    (hcont : ∀ i, Continuous (Cp i)) (T : ℝ) :
    deriv (fun S => reactionEnthalpy Cp T0 H0 nu S) T = deltaCp Cp nu T :=
  (reactionEnthalpy_hasDerivAt Cp T0 H0 nu hcont T).deriv

/-- The integral Kirchhoff law: the change of reaction enthalpy between two temperatures is
the integral of the stoichiometric heat-capacity difference over the interval. This holds in
either direction, whether `T2` lies above or below `T1`. The heat capacities need be continuous
only on the smallest closed interval spanning the reference temperature `T0` and the two
endpoints `T1` and `T2`. -/
theorem reactionEnthalpy_sub_eq_integral (Cp : ι → ℝ → ℝ) (T0 : ℝ) (H0 : ι → ℝ)
    (nu : ι → ℝ) (T1 T2 : ℝ)
    (hcont : ∀ i, ContinuousOn (Cp i)
      (Set.Icc (min T0 (min T1 T2)) (max T0 (max T1 T2)))) :
    reactionEnthalpy Cp T0 H0 nu T2 - reactionEnthalpy Cp T0 H0 nu T1 =
      ∫ t in T1..T2, deltaCp Cp nu t := by
  have hT0 : T0 ∈ Set.Icc (min T0 (min T1 T2)) (max T0 (max T1 T2)) :=
    ⟨min_le_left _ _, le_max_left _ _⟩
  have hT1 : T1 ∈ Set.Icc (min T0 (min T1 T2)) (max T0 (max T1 T2)) :=
    ⟨(min_le_right _ _).trans (min_le_left _ _),
      (le_max_left _ _).trans (le_max_right _ _)⟩
  have hT2 : T2 ∈ Set.Icc (min T0 (min T1 T2)) (max T0 (max T1 T2)) :=
    ⟨(min_le_right _ _).trans (min_le_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have h2 : Set.uIcc T0 T2 ⊆ Set.Icc (min T0 (min T1 T2)) (max T0 (max T1 T2)) :=
    Set.uIcc_subset_Icc hT0 hT2
  have h1 : Set.uIcc T0 T1 ⊆ Set.Icc (min T0 (min T1 T2)) (max T0 (max T1 T2)) :=
    Set.uIcc_subset_Icc hT0 hT1
  have h12' : Set.uIcc T1 T2 ⊆ Set.Icc (min T0 (min T1 T2)) (max T0 (max T1 T2)) :=
    Set.uIcc_subset_Icc hT1 hT2
  rw [reactionEnthalpy_eq_reference_add_integral Cp T0 H0 nu T2 (fun i => (hcont i).mono h2),
    reactionEnthalpy_eq_reference_add_integral Cp T0 H0 nu T1 (fun i => (hcont i).mono h1)]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_deltaCp Cp nu fun i => (hcont i).mono h1)
    (intervalIntegrable_deltaCp Cp nu fun i => (hcont i).mono h12')
  linarith

/-- For a constant stoichiometric heat-capacity difference the reaction enthalpy is affine in
temperature, with slope the constant value of `Delta Cp`. Both the constancy and the continuity
of the heat capacities are required only on the heating path from `T0` to `T`. -/
theorem reactionEnthalpy_const_deltaCp_affine (Cp : ι → ℝ → ℝ) (T0 : ℝ) (H0 : ι → ℝ)
    (nu : ι → ℝ) (d T : ℝ) (hcont : ∀ i, ContinuousOn (Cp i) (Set.uIcc T0 T))
    (hconst : ∀ t ∈ Set.uIcc T0 T, deltaCp Cp nu t = d) :
    reactionEnthalpy Cp T0 H0 nu T = reactionEnthalpy Cp T0 H0 nu T0 + d * (T - T0) := by
  rw [reactionEnthalpy_eq_reference_add_integral Cp T0 H0 nu T hcont,
    reactionEnthalpy_eq_reference_add_integral Cp T0 H0 nu T0
      (fun i => (hcont i).mono (Set.uIcc_subset_uIcc Set.left_mem_uIcc Set.left_mem_uIcc))]
  rw [intervalIntegral.integral_congr (g := fun _ => d) fun t ht => hconst t ht]
  simp only [intervalIntegral.integral_same, add_zero, intervalIntegral.integral_const,
    smul_eq_mul]
  ring

/-- A reaction whose heat-capacity difference is positive throughout the temperature window
`[T1, T2]` has strictly increasing reaction enthalpy on that window: an exothermic reaction
becomes less exothermic as temperature rises across it. Only values of the heat capacities on
the range from the reference temperature to the window enter. -/
theorem reactionEnthalpy_strictMono (Cp : ι → ℝ → ℝ) (T0 : ℝ) (H0 : ι → ℝ) (nu : ι → ℝ)
    (T1 T2 : ℝ) (hcont : ∀ i, ContinuousOn (Cp i) (Set.Icc (min T0 T1) (max T0 T2)))
    (hpos : ∀ T ∈ Set.Icc T1 T2, 0 < deltaCp Cp nu T) :
    StrictMonoOn (fun S => reactionEnthalpy Cp T0 H0 nu S) (Set.Icc T1 T2) := by
  intro a ha b hb hab
  have hp : Set.Icc (min T0 (min a b)) (max T0 (max a b)) ⊆ Set.Icc (min T0 T1) (max T0 T2) :=
    Set.Icc_subset_Icc
      (le_min (min_le_left T0 T1)
        (le_min ((min_le_right T0 T1).trans ha.1) ((min_le_right T0 T1).trans hb.1)))
      (max_le (le_max_left T0 T2)
        (max_le (ha.2.trans (le_max_right T0 T2)) (hb.2.trans (le_max_right T0 T2))))
  have habt : Set.Icc a b ⊆ Set.Icc (min T0 T1) (max T0 T2) :=
    Set.Icc_subset_Icc ((min_le_right T0 T1).trans ha.1)
      (hb.2.trans (le_max_right T0 T2))
  have hdiff : reactionEnthalpy Cp T0 H0 nu b - reactionEnthalpy Cp T0 H0 nu a =
      0 + ∫ t in a..b, deltaCp Cp nu t := by
    rw [zero_add]
    exact reactionEnthalpy_sub_eq_integral Cp T0 H0 nu a b
      (fun i => (hcont i).mono hp)
  have hposint : 0 < ∫ t in a..b, deltaCp Cp nu t :=
    intervalIntegral.integral_pos hab
      (continuousOn_deltaCp fun i => (hcont i).mono habt)
      (fun x hx => (hpos x ⟨le_trans ha.1 hx.1.le, le_trans hx.2 hb.2⟩).le)
      ⟨a, Set.left_mem_Icc.mpr hab.le, hpos a ha⟩
  linarith

/-- A reaction whose heat-capacity difference is negative throughout the temperature window
`[T1, T2]` has strictly decreasing reaction enthalpy on that window: it becomes more exothermic
as temperature rises across it. -/
theorem reactionEnthalpy_strictAnti (Cp : ι → ℝ → ℝ) (T0 : ℝ) (H0 : ι → ℝ) (nu : ι → ℝ)
    (T1 T2 : ℝ) (hcont : ∀ i, ContinuousOn (Cp i) (Set.Icc (min T0 T1) (max T0 T2)))
    (hneg : ∀ T ∈ Set.Icc T1 T2, deltaCp Cp nu T < 0) :
    StrictAntiOn (fun S => reactionEnthalpy Cp T0 H0 nu S) (Set.Icc T1 T2) := by
  intro a ha b hb hab
  have hp : Set.Icc (min T0 (min a b)) (max T0 (max a b)) ⊆ Set.Icc (min T0 T1) (max T0 T2) :=
    Set.Icc_subset_Icc
      (le_min (min_le_left T0 T1)
        (le_min ((min_le_right T0 T1).trans ha.1) ((min_le_right T0 T1).trans hb.1)))
      (max_le (le_max_left T0 T2)
        (max_le (ha.2.trans (le_max_right T0 T2)) (hb.2.trans (le_max_right T0 T2))))
  have habt : Set.Icc a b ⊆ Set.Icc (min T0 T1) (max T0 T2) :=
    Set.Icc_subset_Icc ((min_le_right T0 T1).trans ha.1)
      (hb.2.trans (le_max_right T0 T2))
  have hdiff : reactionEnthalpy Cp T0 H0 nu b - reactionEnthalpy Cp T0 H0 nu a =
      0 + ∫ t in a..b, deltaCp Cp nu t := by
    rw [zero_add]
    exact reactionEnthalpy_sub_eq_integral Cp T0 H0 nu a b
      (fun i => (hcont i).mono hp)
  have hnegint : ∫ t in a..b, deltaCp Cp nu t < 0 := by
    have h := intervalIntegral.integral_pos hab
      (continuousOn_deltaCp fun i => (hcont i).mono habt).neg
      (fun x hx => (neg_pos.mpr (hneg x ⟨le_trans ha.1 hx.1.le, le_trans hx.2 hb.2⟩)).le)
      ⟨a, Set.left_mem_Icc.mpr hab.le, neg_pos.mpr (hneg a ha)⟩
    simp only [Pi.neg_apply, intervalIntegral.integral_neg] at h
    linarith
  linarith

/-- Hess's law, additive form: the reaction enthalpy at a common temperature is additive in
the stoichiometric coefficient vectors. -/
theorem hess_add (Cp : ι → ℝ → ℝ) (T0 : ℝ) (H0 : ι → ℝ) (nu mu : ι → ℝ) (T : ℝ) :
    reactionEnthalpy Cp T0 H0 (fun i => nu i + mu i) T =
      reactionEnthalpy Cp T0 H0 nu T + reactionEnthalpy Cp T0 H0 mu T := by
  simp only [reactionEnthalpy]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Hess's law, scaling form: scaling the stoichiometric coefficient vector scales the
reaction enthalpy by the same factor. -/
theorem hess_smul (Cp : ι → ℝ → ℝ) (T0 : ℝ) (H0 : ι → ℝ) (nu : ι → ℝ) (c : ℝ) (T : ℝ) :
    reactionEnthalpy Cp T0 H0 (fun i => c * nu i) T =
      c * reactionEnthalpy Cp T0 H0 nu T := by
  simp only [reactionEnthalpy, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Hess's law for a sequence of reactions: if the coefficients of a family of reactions are
combined with weights `a` to give the overall coefficients, then the overall reaction enthalpy
is the same weighted combination of the individual reaction enthalpies. -/
theorem hess_sum (Cp : ι → ℝ → ℝ) (T0 : ℝ) (H0 : ι → ℝ) (w : κ → ι → ℝ) (a : κ → ℝ)
    (T : ℝ) :
    reactionEnthalpy Cp T0 H0 (fun i => ∑ k, a k * w k i) T =
      ∑ k, a k * reactionEnthalpy Cp T0 H0 (w k) T := by
  simp only [reactionEnthalpy]
  calc
    ∑ i, (∑ k, a k * w k i) * molarEnthalpy (Cp i) T0 (H0 i) T
        = ∑ i, ∑ k, (a k * w k i) * molarEnthalpy (Cp i) T0 (H0 i) T := by
          exact Finset.sum_congr rfl fun i _ => Finset.sum_mul ..
    _ = ∑ k, ∑ i, (a k * w k i) * molarEnthalpy (Cp i) T0 (H0 i) T :=
          Finset.sum_comm
    _ = ∑ k, a k * ∑ i, w k i * molarEnthalpy (Cp i) T0 (H0 i) T := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring

private theorem reactionEnthalpy_zero (Cp : ι → ℝ → ℝ) (T0 : ℝ) (H0 : ι → ℝ) (T : ℝ) :
    reactionEnthalpy Cp T0 H0 (fun _ => 0) T = 0 := by
  simp [reactionEnthalpy]

/-- Hess's law, path-independence form: a closed sequence of reactions whose stoichiometric
coefficients sum to zero has vanishing combined reaction enthalpy, so the enthalpy change
between two states does not depend on the sequence of reactions connecting them. -/
theorem hess_cycle_zero (Cp : ι → ℝ → ℝ) (T0 : ℝ) (H0 : ι → ℝ) (w : κ → ι → ℝ)
    (a : κ → ℝ) (T : ℝ) (hzero : ∀ i, ∑ k, a k * w k i = 0) :
    ∑ k, a k * reactionEnthalpy Cp T0 H0 (w k) T = 0 := by
  rw [← hess_sum Cp T0 H0 w a T]
  rw [show (fun i => ∑ k, a k * w k i) = fun _ => 0 from funext hzero]
  exact reactionEnthalpy_zero Cp T0 H0 T

/-- Reversing a reaction changes the sign of its enthalpy: the reverse path in a Hess chain
carries the opposite enthalpy change. -/
theorem reactionEnthalpy_neg (Cp : ι → ℝ → ℝ) (T0 : ℝ) (H0 : ι → ℝ) (nu : ι → ℝ) (T : ℝ) :
    reactionEnthalpy Cp T0 H0 (fun i => -nu i) T = -reactionEnthalpy Cp T0 H0 nu T := by
  simp only [reactionEnthalpy, neg_mul, Finset.sum_neg_distrib]

/-- With positive heat-capacity difference throughout the window `[T1, T2]`, an exothermic
reaction that is still exothermic at the upper end of the window is strictly less exothermic
there: its enthalpy magnitude is smaller at `b` than at `a` for `a < b` in the window. -/
theorem exothermic_magnitude_strictAnti (Cp : ι → ℝ → ℝ) (T0 : ℝ) (H0 : ι → ℝ) (nu : ι → ℝ)
    (T1 T2 : ℝ) (hcont : ∀ i, ContinuousOn (Cp i) (Set.Icc (min T0 T1) (max T0 T2)))
    (hpos : ∀ T ∈ Set.Icc T1 T2, 0 < deltaCp Cp nu T) {a b : ℝ}
    (ha : a ∈ Set.Icc T1 T2) (hb : b ∈ Set.Icc T1 T2) (hab : a < b)
    (hexo : reactionEnthalpy Cp T0 H0 nu b ≤ 0) :
    |reactionEnthalpy Cp T0 H0 nu b| < |reactionEnthalpy Cp T0 H0 nu a| := by
  have hmono := reactionEnthalpy_strictMono Cp T0 H0 nu T1 T2 hcont hpos ha hb hab
  have hneg : reactionEnthalpy Cp T0 H0 nu a < 0 := lt_of_lt_of_le hmono hexo
  rw [abs_of_nonpos hexo, abs_of_neg hneg]
  exact neg_lt_neg_iff.mpr hmono

/-- The signed heat released per unit conversion, `-Delta H_r`, is strictly decreasing in
temperature across the window `[T1, T2]` when the heat-capacity difference is positive there.
The conclusion is the inequality for the signed quantity `-Delta H_r`; no claim is made about
the magnitude of the reaction enthalpy itself. -/
theorem heatPerConversion_strictAnti (Cp : ι → ℝ → ℝ) (T0 : ℝ) (H0 : ι → ℝ) (nu : ι → ℝ)
    (T1 T2 : ℝ) (hcont : ∀ i, ContinuousOn (Cp i) (Set.Icc (min T0 T1) (max T0 T2)))
    (hpos : ∀ T ∈ Set.Icc T1 T2, 0 < deltaCp Cp nu T) :
    StrictAntiOn (fun T => heatPerConversion Cp T0 H0 nu T) (Set.Icc T1 T2) := by
  intro a ha b hb hab
  have h := reactionEnthalpy_strictMono Cp T0 H0 nu T1 T2 hcont hpos ha hb hab
  show heatPerConversion Cp T0 H0 nu b < heatPerConversion Cp T0 H0 nu a
  simp only [heatPerConversion]
  exact neg_lt_neg_iff.mpr h

/-- Data and hypotheses of a standard-state reaction enthalpy calculation on the temperature
window `[T1, T2]`: species heat capacities, reference enthalpies and a stoichiometric
coefficient vector, continuity of the heat capacities on a temperature range covering the
reference temperature and the window, a positive heat-capacity difference on the window, and an
exothermic reaction reference at the upper end of the window.

The continuity hypothesis is local: it asks for an open interval that contains the reference
temperature and the whole window, with a margin on either side, so that the two-sided
temperature derivative at the ends of the window is available. No continuity on the whole real
line is required, and the sign condition `deltaCp_pos` is confined to `[T1, T2]`. -/
structure ModelAssumptions where
  n : ℕ
  nu : Fin n → ℝ
  Cp : Fin n → ℝ → ℝ
  T0 : ℝ
  H0 : Fin n → ℝ
  T1 : ℝ
  T2 : ℝ
  T1_lt_T2 : T1 < T2
  cp_continuous : ∃ δ : ℝ, 0 < δ ∧
    ∀ i, ContinuousOn (Cp i) (Set.Ioo (min T0 T1 - δ) (max T0 T2 + δ))
  deltaCp_pos : ∀ T ∈ Set.Icc T1 T2, 0 < deltaCp Cp nu T
  exothermic : reactionEnthalpy Cp T0 H0 nu T2 < 0

/-- The model assumptions on their own data give five statements: the heat-capacity difference
is positive at the lower end of the window; the reaction enthalpy has the stated temperature
derivative at the upper end (`d Delta H_r/dT = Delta Cp`, the differential Kirchhoff law); its
change across the window is the integral of `Delta Cp` (the integral Kirchhoff law); the
reaction enthalpy is strictly increasing across the window; and the exothermic reaction is
strictly less exothermic at the upper end than at the lower end.

Hess's law is not part of this bridge: path independence of the reaction enthalpy is supplied
independently by `hess_sum` and `hess_cycle_zero`. -/
theorem modelAssumptions_bridge (M : ModelAssumptions) :
    0 < deltaCp M.Cp M.nu M.T1 ∧
      HasDerivAt (fun S => reactionEnthalpy M.Cp M.T0 M.H0 M.nu S)
        (deltaCp M.Cp M.nu M.T2) M.T2 ∧
      reactionEnthalpy M.Cp M.T0 M.H0 M.nu M.T2 -
          reactionEnthalpy M.Cp M.T0 M.H0 M.nu M.T1 =
        ∫ t in M.T1..M.T2, deltaCp M.Cp M.nu t ∧
      reactionEnthalpy M.Cp M.T0 M.H0 M.nu M.T1 <
          reactionEnthalpy M.Cp M.T0 M.H0 M.nu M.T2 ∧
      |reactionEnthalpy M.Cp M.T0 M.H0 M.nu M.T2| <
        |reactionEnthalpy M.Cp M.T0 M.H0 M.nu M.T1| := by
  obtain ⟨δ, hδ, hcont⟩ := M.cp_continuous
  have hle : M.T1 ≤ M.T2 := M.T1_lt_T2.le
  have hT1 : M.T1 ∈ Set.Icc M.T1 M.T2 := ⟨le_rfl, hle⟩
  have hT2 : M.T2 ∈ Set.Icc M.T1 M.T2 := ⟨hle, le_rfl⟩
  have hhull : ∀ i, ContinuousOn (M.Cp i) (Set.Icc (min M.T0 M.T1) (max M.T0 M.T2)) :=
    fun i => (hcont i).mono fun x hx => ⟨by linarith [hx.1, hδ], by linarith [hx.2, hδ]⟩
  have hhull3 : ∀ i, ContinuousOn (M.Cp i)
      (Set.Icc (min M.T0 (min M.T1 M.T2)) (max M.T0 (max M.T1 M.T2))) := by
    rw [min_eq_left hle, max_eq_right hle]
    exact hhull
  have hT2mem : M.T2 ∈ Set.Ioo (min M.T0 M.T1 - δ) (max M.T0 M.T2 + δ) :=
    ⟨by linarith [(min_le_right M.T0 M.T1).trans hle],
      by linarith [le_max_right M.T0 M.T2, hδ]⟩
  have hpath : Set.uIcc M.T0 M.T2 ⊆ Set.Ioo (min M.T0 M.T1 - δ) (max M.T0 M.T2 + δ) :=
    (Set.uIcc_subset_Icc ⟨min_le_left M.T0 M.T1, le_max_left M.T0 M.T2⟩
      ⟨(min_le_right M.T0 M.T1).trans hle, le_max_right M.T0 M.T2⟩).trans
      (fun x hx => ⟨by linarith [hx.1, hδ], by linarith [hx.2, hδ]⟩)
  exact ⟨M.deltaCp_pos M.T1 hT1,
    reactionEnthalpy_hasDerivAt_of_isOpen M.Cp M.T0 M.H0 M.nu isOpen_Ioo M.T2 hT2mem hpath hcont,
    reactionEnthalpy_sub_eq_integral M.Cp M.T0 M.H0 M.nu M.T1 M.T2 hhull3,
    reactionEnthalpy_strictMono M.Cp M.T0 M.H0 M.nu M.T1 M.T2 hhull M.deltaCp_pos hT1 hT2
      M.T1_lt_T2,
    exothermic_magnitude_strictAnti M.Cp M.T0 M.H0 M.nu M.T1 M.T2 hhull M.deltaCp_pos hT1 hT2
      M.T1_lt_T2 M.exothermic.le⟩

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions := by
  refine ⟨{ n := 2, nu := ![-1, 1], Cp := fun i _ => ![1, 2] i
            T0 := 1, H0 := ![3, 1], T1 := 1, T2 := 2
            T1_lt_T2 := by norm_num
            cp_continuous := ⟨1, zero_lt_one, fun _ => continuousOn_const⟩
            deltaCp_pos := ?_, exothermic := ?_ }⟩
  · intro T _
    norm_num [deltaCp, Fin.sum_univ_two]
  · norm_num [reactionEnthalpy, molarEnthalpy, Fin.sum_univ_two]

end ChemPaperLib.ChemicalEngineering.ReactionEnthalpy
