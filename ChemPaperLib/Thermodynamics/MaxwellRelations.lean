import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Tactic.Ring

/-!
# Maxwell relations at fixed composition

The internal energy is given in entropy-volume coordinates. Temperature and pressure
are its signed first partials. The other three potentials are local Legendre transforms
on inverse branches of the corresponding equations of state. Each partial below
holds the other natural coordinate fixed.
-/

namespace ChemPaperLib.Thermodynamics.MaxwellRelations

open Filter Set
open scoped Topology

noncomputable section

abbrev State := ℝ × ℝ
abbrev Field := State → ℝ
abbrev Covector := State →L[ℝ] ℝ

def firstPartial (f : Field) (x : State) : ℝ := fderiv ℝ f x (1, 0)
def secondPartial (f : Field) (x : State) : ℝ := fderiv ℝ f x (0, 1)

/-- The coordinate one-form with coefficients a and b. -/
def oneForm (a b : ℝ) : Covector :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem form_apply (a b : ℝ) (v : State) :
    oneForm a b v = a * v.1 + b * v.2 := rfl

private theorem expand_covector (L : Covector) (v : State) :
    L v = L (1, 0) * v.1 + L (0, 1) * v.2 := by
  have h : v = v.1 • ((1, 0) : State) + v.2 • ((0, 1) : State) := by ext <;> simp
  calc
    L v = L (v.1 • ((1, 0) : State) + v.2 • ((0, 1) : State)) := congrArg L h
    _ = _ := by simp only [map_add, map_smul, smul_eq_mul, mul_comm]

theorem firstPartial_eq_deriv (f : Field) (x : State) (hf : DifferentiableAt ℝ f x) :
    firstPartial f x = deriv (fun s => f (s, x.2)) x.1 := by
  have h := (hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2)
  exact ((hf.hasFDerivAt.comp_hasDerivAt x.1 h).deriv).symm

theorem secondPartial_eq_deriv (f : Field) (x : State) (hf : DifferentiableAt ℝ f x) :
    secondPartial f x = deriv (fun v => f (x.1, v)) x.2 := by
  have h := (hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2)
  exact ((hf.hasFDerivAt.comp_hasDerivAt x.2 h).deriv).symm

/-- Schwarz symmetry in arbitrary directions, in any of the four natural charts. -/
theorem hessian_symmetric {f : Field} {x : State} (hf : ContDiffAt ℝ 2 f x) (v w : State) :
    fderiv ℝ (fderiv ℝ f) x v w = fderiv ℝ (fderiv ℝ f) x w v :=
  hf.isSymmSndFDerivAt (by simp) v w

theorem hessian_antisymmetricPart_zero {f : Field} {x : State}
    (hf : ContDiffAt ℝ 2 f x) (v w : State) :
    (fderiv ℝ (fderiv ℝ f) x v w - fderiv ℝ (fderiv ℝ f) x w v) / 2 = 0 := by
  rw [hessian_symmetric hf v w, sub_self, zero_div]

private theorem eval_fderiv {a : State → Covector} {x : State} (ha : DifferentiableAt ℝ a x)
    (v w : State) : fderiv ℝ (fun y => a y v) x w = fderiv ℝ a x w v := by
  exact congrArg (fun L : Covector => L w)
    ((((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt).comp x ha.hasFDerivAt).fderiv)

theorem mixedPartials_commute {f : Field} {x : State} (hf : ContDiffAt ℝ 2 f x) :
    secondPartial (firstPartial f) x = firstPartial (secondPartial f) x := by
  have hd := (hf.fderiv_right (m := 1) (by decide)).differentiableAt_one
  exact (eval_fderiv hd (1, 0) (0, 1)).trans
    ((hessian_symmetric hf _ _).trans (eval_fderiv hd (0, 1) (1, 0)).symm)

/-- A differentiable one-form on an open convex chart has a state function exactly
when its derivative is symmetric throughout that chart. -/
theorem stateFunction_iff_symmetric {D : Set State} (ho : IsOpen D) (hc : Convex ℝ D)
    {a : State → Covector} (ha : DifferentiableOn ℝ a D) :
    (∃ f : Field, ∀ x ∈ D, HasFDerivAt f (a x) x) ↔
      ∀ x ∈ D, ∀ v w : State, fderiv ℝ a x v w = fderiv ℝ a x w v := by
  constructor
  · rintro ⟨f, hf⟩ x hx
    exact second_derivative_symmetric_of_eventually (Filter.mem_of_superset (ho.mem_nhds hx) hf)
      ((ha.differentiableAt (ho.mem_nhds hx)).hasFDerivAt)
  · exact hc.exists_forall_hasFDerivAt_of_fderiv_symmetric ho ha

private theorem expand_bilinear (B : State →L[ℝ] Covector) (v w : State) :
    B v w = (B (1, 0) (1, 0) * v.1 + B (0, 1) (1, 0) * v.2) * w.1 +
      (B (1, 0) (0, 1) * v.1 + B (0, 1) (0, 1) * v.2) * w.2 := by
  rw [expand_covector (B v) w]
  congr 2 <;> exact expand_covector ((ContinuousLinearMap.apply ℝ ℝ _).comp B) v

/-- Coordinate form of the total differential criterion: d_y a = d_x b. -/
theorem stateFunction_iff_crossPartials {D : Set State} (ho : IsOpen D) (hc : Convex ℝ D)
    {a b : Field} (hd : DifferentiableOn ℝ (fun y => oneForm (a y) (b y)) D) :
    (∃ f : Field, ∀ x ∈ D, HasFDerivAt f (oneForm (a x) (b x)) x) ↔
      ∀ x ∈ D, secondPartial a x = firstPartial b x := by
  let A := fun y => oneForm (a y) (b y)
  have h₁ : (fun y => A y (1, 0)) = a := by funext y; simp [A, form_apply]
  have h₂ : (fun y => A y (0, 1)) = b := by funext y; simp [A, form_apply]
  have cross (x : State) (hx : x ∈ D) :
      secondPartial a x = fderiv ℝ A x (0, 1) (1, 0) ∧
      firstPartial b x = fderiv ℝ A x (1, 0) (0, 1) := by
    have h : DifferentiableAt ℝ A x := hd.differentiableAt (ho.mem_nhds hx)
    exact ⟨h₁ ▸ eval_fderiv h (1, 0) (0, 1), h₂ ▸ eval_fderiv h (0, 1) (1, 0)⟩
  rw [stateFunction_iff_symmetric ho hc hd]
  constructor
  · intro h x hx
    rw [(cross x hx).1, (cross x hx).2, h x hx]
  · intro h x hx v w
    have he := h x hx
    rw [(cross x hx).1, (cross x hx).2] at he
    change fderiv ℝ A x v w = fderiv ℝ A x w v
    rw [expand_bilinear _ v w, expand_bilinear _ w v, he]
    ring

abbrev temperature (U : Field) := firstPartial U
def pressure (U : Field) : Field := -secondPartial U

def tv (U : Field) (x : State) : State := (temperature U x, x.2)
def sp (U : Field) (x : State) : State := (x.1, pressure U x)
def tp (U : Field) (x : State) : State := (temperature U x, pressure U x)

def fromTV (s : Field) (z : State) : State := (s z, z.2)
def fromSP (v : Field) (z : State) : State := (z.1, v z)

/-- The local inverse branch through a specified physical state. -/
structure ChartAt (forward inverse : State → State) (x : State) : Prop where
  through : inverse (forward x) = x
  smooth : ContDiffAt ℝ 2 inverse (forward x)
  solves : (forward ∘ inverse) =ᶠ[𝓝 (forward x)] id

def helmholtz (U s : Field) (z : State) : ℝ := U (fromTV s z) - z.1 * s z
def enthalpy (U v : Field) (z : State) : ℝ := U (fromSP v z) + z.2 * v z
def gibbs (U : Field) (q : State → State) (z : State) : ℝ :=
  U (q z) - z.1 * (q z).1 + z.2 * (q z).2

theorem internalEnergy_differential {U : Field} {x : State} (hU : DifferentiableAt ℝ U x) :
    HasFDerivAt U (oneForm (temperature U x) (-pressure U x)) x := by
  have h : fderiv ℝ U x = oneForm (temperature U x) (-pressure U x) := by
    apply ContinuousLinearMap.ext
    intro w
    simpa [form_apply, temperature, firstPartial, pressure, secondPartial] using
      expand_covector (fderiv ℝ U x) w
  exact h ▸ hU.hasFDerivAt

private abbrev dFst := ContinuousLinearMap.fst ℝ ℝ ℝ
private abbrev dSnd := ContinuousLinearMap.snd ℝ ℝ ℝ

theorem helmholtz_differential {U s : Field} {z : State}
    (hU : DifferentiableAt ℝ U (fromTV s z)) (hs : DifferentiableAt ℝ s z)
    (ht : temperature U (fromTV s z) = z.1) :
    HasFDerivAt (helmholtz U s) (oneForm (-s z) (-pressure U (fromTV s z))) z := by
  have hq := hs.hasFDerivAt.prodMk (dSnd.hasFDerivAt (x := z))
  have h := ((internalEnergy_differential hU).comp z hq).sub
    ((dFst.hasFDerivAt (x := z)).mul hs.hasFDerivAt)
  convert h using 1 <;> first | rfl | apply ContinuousLinearMap.ext
  intro w
  simp [form_apply, ht, dFst, dSnd]
  ring

theorem enthalpy_differential {U v : Field} {z : State}
    (hU : DifferentiableAt ℝ U (fromSP v z)) (hv : DifferentiableAt ℝ v z)
    (hp : pressure U (fromSP v z) = z.2) :
    HasFDerivAt (enthalpy U v) (oneForm (temperature U (fromSP v z)) (v z)) z := by
  have hq := (dFst.hasFDerivAt (x := z)).prodMk hv.hasFDerivAt
  have h := ((internalEnergy_differential hU).comp z hq).add
    ((dSnd.hasFDerivAt (x := z)).mul hv.hasFDerivAt)
  convert h using 1 <;> first | rfl | apply ContinuousLinearMap.ext
  intro w
  simp [form_apply, hp, dFst, dSnd]

theorem gibbs_differential {U : Field} {q : State → State} {z : State}
    (hU : DifferentiableAt ℝ U (q z)) (hq : DifferentiableAt ℝ q z)
    (ht : temperature U (q z) = z.1) (hp : pressure U (q z) = z.2) :
    HasFDerivAt (gibbs U q) (oneForm (-(q z).1) (q z).2) z := by
  have h := (((internalEnergy_differential hU).comp z hq.hasFDerivAt).sub
    ((dFst.hasFDerivAt (x := z)).mul hq.hasFDerivAt.fst)).add
    ((dSnd.hasFDerivAt (x := z)).mul hq.hasFDerivAt.snd)
  convert h using 1 <;> first | rfl | apply ContinuousLinearMap.ext
  intro w
  simp [form_apply, ht, hp, dFst, dSnd]
  ring

private theorem chart_regularity {U : Field} {forward q : State → State} {x : State}
    (hU : ContDiffAt ℝ 2 U x) (c : ChartAt forward q x) :
    ContDiffAt ℝ 2 (U ∘ q) (forward x) ∧
      ∀ᶠ y in 𝓝 (forward x), DifferentiableAt ℝ U (q y) ∧ DifferentiableAt ℝ q y := by
  have hu : ContDiffAt ℝ 2 U (q (forward x)) := c.through.symm ▸ hU
  refine ⟨hu.comp _ c.smooth, ?_⟩
  filter_upwards [c.smooth.continuousAt.tendsto.eventually (hu.eventually (by decide)),
    c.smooth.eventually (by decide)] with y hy hq
  exact ⟨hy.differentiableAt (by decide), hq.differentiableAt (by decide)⟩

private theorem closed_coefficients {f a b : Field} {x : State} (hf : ContDiffAt ℝ 2 f x)
    (hd : ∀ᶠ y in 𝓝 x, HasFDerivAt f (oneForm (a y) (b y)) y) :
    secondPartial a x = firstPartial b x := by
  have h₁ : firstPartial f =ᶠ[𝓝 x] a := by
    filter_upwards [hd] with y hy
    simp [firstPartial, hy.fderiv, form_apply]
  have h₂ : secondPartial f =ᶠ[𝓝 x] b := by
    filter_upwards [hd] with y hy
    simp [secondPartial, hy.fderiv, form_apply]
  change fderiv ℝ a x (0, 1) = fderiv ℝ b x (1, 0)
  rw [← h₁.fderiv_eq, ← h₂.fderiv_eq]
  exact mixedPartials_commute hf

private theorem firstPartial_neg (f : Field) (x : State) :
    firstPartial (-f) x = -firstPartial f x := by simp [firstPartial, fderiv_neg]

private theorem secondPartial_neg (f : Field) (x : State) :
    secondPartial (-f) x = -secondPartial f x := by simp [secondPartial, fderiv_neg]

/-- In (S,V), the volume derivative of T equals minus the entropy derivative of p. -/
theorem maxwell_internalEnergy {U : Field} {x : State} (hU : ContDiffAt ℝ 2 U x) :
    secondPartial (temperature U) x = -firstPartial (pressure U) x := by
  simpa [temperature, pressure, firstPartial_neg] using mixedPartials_commute hU

/-- In (T,V), the volume derivative of S equals the temperature derivative of p. -/
theorem maxwell_helmholtz {U s : Field} {x : State} (hU : ContDiffAt ℝ 2 U x)
    (c : ChartAt (tv U) (fromTV s) x) :
    secondPartial s (tv U x) = firstPartial (pressure U ∘ fromTV s) (tv U x) := by
  obtain ⟨hcomp, hd⟩ := chart_regularity hU c
  have hs : ContDiffAt ℝ 2 s (tv U x) := c.smooth.fst
  have hf : ContDiffAt ℝ 2 (helmholtz U s) (tv U x) :=
    hcomp.sub (contDiffAt_fst.mul hs)
  have he := closed_coefficients (a := -s) (b := -(pressure U ∘ fromTV s)) hf (by
    filter_upwards [hd, c.solves] with z hz he
    exact helmholtz_differential hz.1 hz.2.fst (congrArg Prod.fst he))
  simpa only [firstPartial_neg, secondPartial_neg, neg_inj] using he

/-- In (S,p), the pressure derivative of T equals the entropy derivative of V. -/
theorem maxwell_enthalpy {U v : Field} {x : State} (hU : ContDiffAt ℝ 2 U x)
    (c : ChartAt (sp U) (fromSP v) x) :
    secondPartial (temperature U ∘ fromSP v) (sp U x) = firstPartial v (sp U x) := by
  obtain ⟨hcomp, hd⟩ := chart_regularity hU c
  have hv : ContDiffAt ℝ 2 v (sp U x) := c.smooth.snd
  have hh : ContDiffAt ℝ 2 (enthalpy U v) (sp U x) :=
    hcomp.add (contDiffAt_snd.mul hv)
  apply closed_coefficients hh
  filter_upwards [hd, c.solves] with z hz he
  exact enthalpy_differential hz.1 hz.2.snd (congrArg Prod.snd he)

/-- In (T,p), the pressure derivative of S equals minus the temperature derivative of V. -/
theorem maxwell_gibbs {U : Field} {q : State → State} {x : State} (hU : ContDiffAt ℝ 2 U x)
    (c : ChartAt (tp U) q x) :
    secondPartial (fun z => (q z).1) (tp U x) = -firstPartial (fun z => (q z).2) (tp U x) := by
  obtain ⟨hcomp, hd⟩ := chart_regularity hU c
  have hg : ContDiffAt ℝ 2 (gibbs U q) (tp U x) :=
    (hcomp.sub (contDiffAt_fst.mul c.smooth.fst)).add (contDiffAt_snd.mul c.smooth.snd)
  have he := closed_coefficients (a := -(fun z => (q z).1)) (b := fun z => (q z).2) hg (by
    filter_upwards [hd, c.solves] with z hz he
    exact gibbs_differential hz.1 hz.2 (congrArg Prod.fst he) (congrArg Prod.snd he))
  rw [secondPartial_neg] at he
  simpa using congrArg Neg.neg he

/-- Three local inverse branches refer to the same physical state in the energy chart. -/
structure ModelAssumptions (U s v : Field) (q : State → State) (x : State) : Prop where
  energySmooth : ContDiffAt ℝ 2 U x
  temperatureVolume : ChartAt (tv U) (fromTV s) x
  entropyPressure : ChartAt (sp U) (fromSP v) x
  temperaturePressure : ChartAt (tp U) q x

/-- A quadratic energy makes all three thermodynamic coordinate maps the identity. -/
theorem modelAssumptions_nonempty :
    Nonempty (ModelAssumptions (fun x => (x.1 ^ 2 - x.2 ^ 2) / 2)
      Prod.fst Prod.snd id (1, 1)) := by
  let U : Field := fun x => (x.1 ^ 2 - x.2 ^ 2) / 2
  have hs (x : State) : DifferentiableAt ℝ U x := by unfold U; fun_prop
  have ht (x : State) : temperature U x = x.1 := by
    rw [temperature, firstPartial_eq_deriv U x (hs x)]
    have h := ((((hasDerivAt_id x.1).pow 2).sub_const (x.2 ^ 2)).div_const 2).deriv
    convert h using 1 <;> simp [U, id, Pi.pow_apply]
  have hp (x : State) : pressure U x = x.2 := by
    change -secondPartial U x = x.2
    rw [secondPartial_eq_deriv U x (hs x)]
    have h := ((((hasDerivAt_id x.2).pow 2).const_sub (x.1 ^ 2)).div_const 2).deriv
    change -deriv (fun v : ℝ => (x.1 ^ 2 - v ^ 2) / 2) x.2 = x.2
    apply neg_eq_iff_eq_neg.mpr
    convert h using 1 <;> simp [id, Pi.pow_apply]
    ring
  have chart : ChartAt id id ((1, 1) : State) := ⟨rfl, contDiffAt_id, .rfl⟩
  change Nonempty (ModelAssumptions U _ _ _ _)
  refine ⟨⟨by unfold U; fun_prop, ?_, ?_, ?_⟩⟩
  · rw [show tv U = id by funext x; simp [tv, ht]]
    exact chart
  · rw [show sp U = id by funext x; simp [sp, hp]]
    exact chart
  · rw [show tp U = id by funext x; simp [tp, ht, hp]]
    exact chart

/-- All four response identities at the same state, in their own natural coordinates. -/
theorem modelAssumptions_bridge {U s v : Field} {q : State → State} {x : State}
    (m : ModelAssumptions U s v q x) :
    secondPartial (temperature U) x = -firstPartial (pressure U) x ∧
    secondPartial s (tv U x) = firstPartial (pressure U ∘ fromTV s) (tv U x) ∧
    secondPartial (temperature U ∘ fromSP v) (sp U x) = firstPartial v (sp U x) ∧
    secondPartial (fun z => (q z).1) (tp U x) = -firstPartial (fun z => (q z).2) (tp U x) :=
  ⟨maxwell_internalEnergy m.energySmooth, maxwell_helmholtz m.energySmooth m.temperatureVolume,
    maxwell_enthalpy m.energySmooth m.entropyPressure,
    maxwell_gibbs m.energySmooth m.temperaturePressure⟩

end

end ChemPaperLib.Thermodynamics.MaxwellRelations
