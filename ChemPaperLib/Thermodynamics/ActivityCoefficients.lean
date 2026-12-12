import ChemPaperLib.Thermodynamics.IdealSolutionMixing
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Activities, activity coefficients and Henry's law in non-ideal mixtures

Prausnitz, Lichtenthaler and de Azevedo, Molecular Thermodynamics of Fluid-Phase
Equilibria, 3rd ed. (1999), Ch. 3. Temperature and pressure are fixed; rt denotes
the product R * T. Fugacities and their reference values use the same units.
-/

namespace ChemPaperLib.Thermodynamics.ActivityCoefficients

open Set Filter MeasureTheory
open scoped Topology
open ChemPaperLib.Thermodynamics.IdealSolutionMixing (moleFraction)

noncomputable section

def activity (f fRef : ℝ) : ℝ := f / fRef

def activityCoefficient (f fRef x : ℝ) : ℝ := f / (fRef * x)

/-- Integrate the isothermal fugacity differential from the standard state. -/
theorem chemicalPotential_activity {mu : ℝ → ℝ} {rt f fRef : ℝ}
    (hd : ∀ p : ℝ, 0 < p → HasDerivAt mu (rt / p) p) (hf : 0 < f) (hr : 0 < fRef) :
    mu f = mu fRef + rt * Real.log (activity f fRef) := by
  let primitive := fun p : ℝ => mu fRef + rt * (Real.log p - Real.log fRef)
  have hp (p : ℝ) (h : 0 < p) : HasDerivAt primitive (rt / p) p := by
    simpa [primitive, div_eq_mul_inv] using
      (((Real.hasDerivAt_log h.ne').sub_const (Real.log fRef)).const_mul rt).const_add (mu fRef)
  have heq : (Ioi (0 : ℝ)).EqOn mu primitive := isOpen_Ioi.eqOn_of_deriv_eq
    (convex_Ioi _).isPreconnected (fun p h => (hd p h).differentiableAt.differentiableWithinAt)
    (fun p h => (hp p h).differentiableAt.differentiableWithinAt)
    (fun p h => (hd p h).deriv.trans (hp p h).deriv.symm) hr (by simp [primitive])
  simpa [primitive, activity, Real.log_div hf.ne' hr.ne'] using heq hf

theorem activity_factorization {f fRef x : ℝ} (hx : 0 < x) :
    activity f fRef = activityCoefficient f fRef x * x := by
  simp [activity, activityCoefficient, div_mul_eq_div_div, hx.ne']

/-- Subtract the ideal solution potential at the same mole fraction. -/
theorem excessChemicalPotential_log {mu : ℝ → ℝ} {rt f fRef x : ℝ}
    (hd : ∀ p : ℝ, 0 < p → HasDerivAt mu (rt / p) p)
    (hf : 0 < f) (hr : 0 < fRef) (hx : 0 < x) :
    mu f - (mu fRef + rt * Real.log x) = rt * Real.log (activityCoefficient f fRef x) := by
  rw [chemicalPotential_activity hd hf hr, activity_factorization hx,
    Real.log_mul (show activityCoefficient f fRef x ≠ 0 from (div_pos hf (mul_pos hr hx)).ne') hx.ne']
  ring

theorem idealChemicalPotential_limit {α : Type*} {l : Filter α} {mu : ℝ → ℝ}
    {rt fRef x : ℝ} {f : α → ℝ} (hd : ∀ p : ℝ, 0 < p → HasDerivAt mu (rt / p) p)
    (hr : 0 < fRef) (hx : 0 < x) (hf : ∀ᶠ t in l, 0 < f t)
    (hgamma : Tendsto (fun t => activityCoefficient (f t) fRef x) l (𝓝 1)) :
    Tendsto (fun t => mu (f t)) l (𝓝 (mu fRef + rt * Real.log x)) := by
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hgamma
  have hlim := (tendsto_const_nhds (x := mu fRef + rt * Real.log x)).add
    ((tendsto_const_nhds (x := rt)).mul hlog)
  apply (by simpa [Function.comp_def] using hlim :
    Tendsto (fun t => mu fRef + rt * Real.log x + rt * Real.log (activityCoefficient (f t) fRef x))
      l (𝓝 (mu fRef + rt * Real.log x))).congr'
  exact hf.mono fun t ht => by linarith [excessChemicalPotential_log hd ht hr hx]

/-- The Henry reference is the dilute limit of f/x. Compare both normalizations
on the same fugacity path, then change reference at any composition. -/
theorem henry_standardState_conversion {f : ℝ → ℝ} {fRef H gammaInf : ℝ}
    (hr : 0 < fRef) (hinf : 0 < gammaInf)
    (hH : Tendsto (fun x => f x / x) (𝓝[>] 0) (𝓝 H))
    (hgamma : Tendsto (fun x => activityCoefficient (f x) fRef x) (𝓝[>] 0) (𝓝 gammaInf)) :
    H = fRef * gammaInf ∧
      (∀ fMix x, activityCoefficient fMix H x = activityCoefficient fMix fRef x / gammaInf) ∧
      Tendsto (fun x => activityCoefficient (f x) H x) (𝓝[>] 0) (𝓝 1) := by
  have h := (tendsto_const_nhds (x := fRef)).mul hgamma
  have heq : H = fRef * gammaInf := tendsto_nhds_unique hH
    (h.congr fun x => by
      change fRef * (f x / (fRef * x)) = f x / x
      by_cases hx : x = 0
      · simp [hx]
      · field_simp [hr.ne', hx])
  have hconvert (fMix x : ℝ) : activityCoefficient fMix H x =
      activityCoefficient fMix fRef x / gammaInf := by
    simp [activityCoefficient, heq, div_eq_mul_inv, mul_comm, mul_left_comm]
  refine ⟨heq, hconvert, ?_⟩
  simpa only [hconvert, div_self hinf.ne'] using hgamma.div_const gammaInf

abbrev Amounts (k : ℕ) := Fin k → ℝ

/-- The excess partial molar potential is the amount derivative with all other
amounts fixed. -/
def partialExcess {k : ℕ} (G : Amounts k → ℝ) (n : Amounts k) (i : Fin k) : ℝ :=
  fderiv ℝ G n (Pi.single i 1)

structure ModelAssumptions {k : ℕ} (G : Amounts k → ℝ) (D : Set (Amounts k)) (rt : ℝ) : Prop where
  open_domain : IsOpen D
  homogeneous : ∀ n ∈ D, ∀ c : ℝ, 0 < c → G (c • n) = c * G n
  differentiable : DifferentiableOn ℝ G D
  thermal_pos : 0 < rt

theorem modelAssumptions_nonempty :
    Nonempty (ModelAssumptions (fun _ : Amounts 2 => 0) univ 1) :=
  ⟨⟨isOpen_univ, fun _ _ _ _ => (mul_zero _).symm, differentiableOn_const 0, one_pos⟩⟩

variable {k : ℕ} {G : Amounts k → ℝ} {D : Set (Amounts k)} {rt : ℝ}

private lemma expandPartial (n v : Amounts k) :
    fderiv ℝ G n v = ∑ i, v i * partialExcess G n i := by
  have hv : v = ∑ i, v i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    fderiv ℝ G n v = fderiv ℝ G n (∑ i, v i • Pi.single i (1 : ℝ)) := congrArg _ hv
    _ = _ := by simp [partialExcess]

/-- Differentiate positive scalings at scale one and expand the radial derivative. -/
theorem excessGibbs_euler (M : ModelAssumptions G D rt) {n : Amounts k} (hn : n ∈ D) :
    G n = ∑ i, n i * partialExcess G n i := by
  have hray : HasDerivAt (fun c : ℝ => c • n) n 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const n
  have hpath := ((M.differentiable n hn).differentiableAt (M.open_domain.mem_nhds hn)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 1 hray (one_smul ℝ n).symm
  have heq : (fun c : ℝ => c * G n) =ᶠ[𝓝 1] G ∘ (fun c : ℝ => c • n) :=
    (eventually_gt_nhds zero_lt_one).mono fun c hc => (M.homogeneous n hn c hc).symm
  have h := ((hasDerivAt_id (1 : ℝ)).mul_const (G n)).unique (hpath.congr_of_eventuallyEq heq)
  exact (by simpa using h : G n = fderiv ℝ G n n).trans (expandPartial n n)

/-- Identify the measured fugacity coefficient from the partial molar energy. -/
theorem logCoefficient_partial {mu : ℝ → ℝ} {f fRef x : ℝ} {n : Amounts k} {i : Fin k}
    (hrt : 0 < rt) (hd : ∀ p : ℝ, 0 < p → HasDerivAt mu (rt / p) p)
    (hf : 0 < f) (hr : 0 < fRef) (hx : 0 < x)
    (hpartial : partialExcess G n i = mu f - (mu fRef + rt * Real.log x)) :
    Real.log (activityCoefficient f fRef x) = partialExcess G n i / rt := by
  rw [hpartial, excessChemicalPotential_log hd hf hr hx]
  field_simp

/-- A candidate model represents positive fugacity data. Its excess partial
potential agrees with the measured chemical potential minus its ideal value. -/
def FitsExcess (G : Amounts k → ℝ) (rt : ℝ) (gamma : Amounts k → Fin k → ℝ)
    (n : Amounts k) : Prop :=
  ∀ i, ∃ (mu : ℝ → ℝ) (f fRef : ℝ), 0 < f ∧ 0 < fRef ∧ 0 < moleFraction n i ∧
    (∀ p : ℝ, 0 < p → HasDerivAt mu (rt / p) p) ∧
    gamma n i = activityCoefficient f fRef (moleFraction n i) ∧
    partialExcess G n i = mu f - (mu fRef + rt * Real.log (moleFraction n i))

private lemma fittedLog {n : Amounts k} {gamma : Amounts k → Fin k → ℝ}
    (hrt : 0 < rt) (hfit : FitsExcess G rt gamma n) (i : Fin k) :
    Real.log (gamma n i) = partialExcess G n i / rt := by
  obtain ⟨mu, f, fRef, hf, hr, hx, hd, hc, hp⟩ := hfit i
  rw [hc]
  exact logCoefficient_partial hrt hd hf hr hx hp

private lemma weightedExcess (M : ModelAssumptions G D rt) {n : Amounts k}
    {gamma : Amounts k → Fin k → ℝ} (hfit : FitsExcess G rt gamma n) (v : Amounts k) :
    fderiv ℝ G n v = rt * ∑ i, v i * Real.log (gamma n i) := by
  rw [expandPartial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [fittedLog M.thermal_pos hfit i]
  field_simp [M.thermal_pos.ne']

theorem molarExcessGibbs (M : ModelAssumptions G D rt) {n : Amounts k} (hn : n ∈ D)
    {gamma : Amounts k → Fin k → ℝ} (hfit : FitsExcess G rt gamma n) :
    (G n / ∑ j, n j) / rt = ∑ i, moleFraction n i * Real.log (gamma n i) := by
  rw [excessGibbs_euler M hn]
  simp only [moleFraction, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [fittedLog M.thermal_pos hfit i]
  ring

theorem idealExcessGibbs_limit {α : Type*} {l : Filter α} {energies : α → Amounts k → ℝ}
    {gamma : α → Amounts k → Fin k → ℝ} {n : Amounts k} (hn : n ∈ D)
    (hM : ∀ t, ModelAssumptions (energies t) D rt)
    (hfit : ∀ t, FitsExcess (energies t) rt (gamma t) n)
    (hlim : ∀ i, Tendsto (fun t => gamma t n i) l (𝓝 1)) :
    Tendsto (fun t => energies t n) l (𝓝 0) := by
  have hi (i : Fin k) : Tendsto (fun t => n i * (rt * Real.log (gamma t n i))) l (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_const_nhds (x := n i)).mul
      ((tendsto_const_nhds (x := rt)).mul ((Real.continuousAt_log one_ne_zero).tendsto.comp (hlim i)))
  have hs := tendsto_finsetSum Finset.univ fun i _ => hi i
  apply (by simpa using hs : Tendsto (fun t => ∑ i, n i * (rt * Real.log (gamma t n i))) l (𝓝 0)).congr
  intro t
  rw [excessGibbs_euler (hM t) hn]
  apply Finset.sum_congr rfl
  intro i _
  rw [fittedLog (hM t).thermal_pos (hfit t) i]
  field_simp [(hM t).thermal_pos.ne']

/-- Differentiate Euler's sum along a composition path and cancel dG against
the amount increments. The remaining coefficient increments obey Gibbs-Duhem. -/
theorem gibbsDuhem (M : ModelAssumptions G D rt) {gamma : Amounts k → Fin k → ℝ}
    (hfit : ∀ n ∈ D, FitsExcess G rt gamma n) {n : ℝ → Amounts k} {t : ℝ}
    {v dlog : Amounts k} (ht : n t ∈ D) (hn : HasDerivAt n v t)
    (hd : ∀ i, HasDerivAt (fun s => Real.log (gamma (n s) i)) (dlog i) t) :
    ∑ i, moleFraction (n t) i * dlog i = 0 := by
  have hlocal : ∀ᶠ s in 𝓝 t, n s ∈ D := hn.continuousAt (M.open_domain.mem_nhds ht)
  have heq : G ∘ n =ᶠ[𝓝 t] fun s => rt * ∑ i, n s i * Real.log (gamma (n s) i) :=
    hlocal.mono fun s hs => (excessGibbs_euler M hs).trans <|
      (expandPartial (n s) (n s)).symm.trans (weightedExcess M (hfit _ hs) _)
  have heuler := ((HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
    ((hasDerivAt_pi.mp hn) i).mul (hd i)).const_mul rt).congr_of_eventuallyEq heq
  have hchain := ((M.differentiable _ ht).differentiableAt (M.open_domain.mem_nhds ht)).hasFDerivAt
    |>.comp_hasDerivAt t hn
  have he := hchain.unique heuler
  rw [weightedExcess M (hfit _ ht), Finset.sum_add_distrib] at he
  have hz : ∑ i, n t i * dlog i = 0 := by
    have hc := mul_left_cancel₀ M.thermal_pos.ne' he
    simpa using hc.symm
  simp only [moleFraction, div_mul_eq_mul_div, ← Finset.sum_div, hz, zero_div]

/-- At unit total amount, differentiation of the molar Euler sum leaves the
log ratio after the composition-weighted increments cancel. -/
theorem binary_excess_derivative {g c₁ c₂ : ℝ → ℝ} {x d₁ d₂ : ℝ}
    (hEuler : g =ᶠ[𝓝 x] fun y => y * Real.log (c₁ y) + (1 - y) * Real.log (c₂ y))
    (h₁ : HasDerivAt (fun y => Real.log (c₁ y)) d₁ x)
    (h₂ : HasDerivAt (fun y => Real.log (c₂ y)) d₂ x)
    (hGD : x * d₁ + (1 - x) * d₂ = 0) (hp₁ : 0 < c₁ x) (hp₂ : 0 < c₂ x) :
    HasDerivAt g (Real.log (c₁ x / c₂ x)) x := by
  have h := (((hasDerivAt_id x).mul h₁).add
    (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).mul h₂)).congr_of_eventuallyEq hEuler
  convert h using 1
  rw [Real.log_div hp₁.ne' hp₂.ne']
  dsimp
  linarith

/-- The reduced molar excess energy is continuous up to both pure states.
Only interior data enter the derivative, so pure-state coefficients are unnecessary. -/
theorem binary_area_test {g c₁ c₂ : ℝ → ℝ}
    (hc : ContinuousOn g (Icc 0 1)) (h₀ : g 0 = 0) (h₁ : g 1 = 0)
    (he : ∀ x ∈ Ioo (0 : ℝ) 1, g x = x * Real.log (c₁ x) + (1 - x) * Real.log (c₂ x))
    (hd : ∀ x ∈ Ioo (0 : ℝ) 1, ∃ d₁ d₂, HasDerivAt (fun y => Real.log (c₁ y)) d₁ x ∧
      HasDerivAt (fun y => Real.log (c₂ y)) d₂ x ∧ x * d₁ + (1 - x) * d₂ = 0)
    (hp : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < c₁ x ∧ 0 < c₂ x)
    (hi : IntervalIntegrable (fun x => Real.log (c₁ x / c₂ x)) volume 0 1) :
    ∫ x in (0 : ℝ)..1, Real.log (c₁ x / c₂ x) = 0 := by
  apply (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc ?_ hi).trans
    (by rw [h₁, h₀, sub_zero])
  intro x hx
  obtain ⟨d₁, d₂, hd₁, hd₂, hGD⟩ := hd x hx
  exact binary_excess_derivative (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) fun y hy => he y hy)
    hd₁ hd₂ hGD (hp x hx).1 (hp x hx).2

/-- Extensive G^E/(RT), obtained by multiplying A*x1*x2 by total amount. -/
def margulesEnergy (A u v : ℝ) : ℝ := (u + v) * (A * (u / (u + v)) * (v / (u + v)))

/-- Coefficients from the two partial molar derivatives, evaluated at unit total amount. -/
def margulesGammaOne (A x : ℝ) : ℝ :=
  Real.exp (deriv (fun u => margulesEnergy A u (1 - x)) x)

def margulesGammaTwo (A x : ℝ) : ℝ :=
  Real.exp (deriv (fun v => margulesEnergy A x v) (1 - x))

theorem margules_logCoefficients (A x : ℝ) :
    margulesEnergy A x (1 - x) = A * x * (1 - x) ∧
    Real.log (margulesGammaOne A x) = A * (1 - x)^2 ∧
    Real.log (margulesGammaTwo A x) = A * x^2 := by
  have hs : x + (1 - x) = 1 := by ring
  have hn : x + (1 - x) ≠ 0 := by rw [hs]; norm_num
  have hr (u v : ℝ) : margulesEnergy A u v = A * u * v / (u + v) := by
    by_cases h : u + v = 0
    · simp [margulesEnergy, h]
    · unfold margulesEnergy
      field_simp
  have hfirst := ((((hasDerivAt_id x).const_mul A).mul_const (1 - x)).fun_div
    ((hasDerivAt_id x).add_const (1 - x)) hn).deriv
  have hsecond := (((hasDerivAt_id (1 - x)).const_mul (A * x)).fun_div
    ((hasDerivAt_id (1 - x)).const_add x) hn).deriv
  refine ⟨by simp [margulesEnergy, hs], ?_, ?_⟩
  · simp only [margulesGammaOne, Real.log_exp, hr]
    exact hfirst.trans (by dsimp; rw [hs]; ring)
  · simp only [margulesGammaTwo, Real.log_exp, hr]
    exact hsecond.trans (by dsimp; rw [hs]; ring)

theorem margules_gibbsDuhem (A x : ℝ) :
    x * deriv (fun y => Real.log (margulesGammaOne A y)) x +
      (1 - x) * deriv (fun y => Real.log (margulesGammaTwo A y)) x = 0 := by
  have h₁ := (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow 2).const_mul A
  have h₂ := ((hasDerivAt_id x).pow 2).const_mul A
  simp only [(margules_logCoefficients A _).2.1, (margules_logCoefficients A _).2.2]
  simp only [Pi.pow_apply, Pi.sub_apply, id_eq] at h₁ h₂
  rw [h₁.deriv, h₂.deriv]
  dsimp
  ring

theorem margules_infiniteDilution (A : ℝ) :
    Tendsto (margulesGammaOne A) (𝓝[>] 0) (𝓝 (Real.exp A)) := by
  have he (x : ℝ) : margulesGammaOne A x = Real.exp (A * (1 - x)^2) := by
    rw [← (margules_logCoefficients A x).2.1, Real.exp_log (show 0 < margulesGammaOne A x from Real.exp_pos _)]
  have hc : Continuous (fun x : ℝ => Real.exp (A * (1 - x)^2)) := by fun_prop
  rw [funext he]
  simpa using (hc.continuousAt (x := 0)).continuousWithinAt.tendsto (s := Ioi (0 : ℝ))

/-- The model supplies both the extensive energy and its normalized molar value. -/
theorem modelAssumptions_bridge (M : ModelAssumptions G D rt) {n : Amounts k} (hn : n ∈ D)
    {gamma : Amounts k → Fin k → ℝ} (hfit : FitsExcess G rt gamma n) :
    G n = ∑ i, n i * partialExcess G n i ∧
    G n / (∑ i, n i) / rt = ∑ i, moleFraction n i * Real.log (gamma n i) ∧
    (∀ i, partialExcess G n i = rt * Real.log (gamma n i)) := by
  refine ⟨excessGibbs_euler M hn, molarExcessGibbs M hn hfit, fun i => ?_⟩
  rw [fittedLog M.thermal_pos hfit i]
  field_simp [M.thermal_pos.ne']

end
end ChemPaperLib.Thermodynamics.ActivityCoefficients
