import ChemPaperLib.Thermodynamics.ChemicalEquilibrium

/-!
# Van 't Hoff equation and the temperature response of equilibrium

CAT-THERMO-010. Reference: Atkins and de Paula, *Physical Chemistry*, 10th ed., Ch. 6.

## ModelAssumptions

The gas constant and absolute temperatures are positive. Along a temperature interval
at fixed pressure, product and reactant standard states satisfy the local Gibbs
equations of state in `GibbsHelmholtz.GibbsAt`. The equilibrium constant is
`ChemicalEquilibrium.vanTHoffConstant`, formed from the difference of their Gibbs energies.

The heat-capacity formula assumes an affine reaction enthalpy only between the two
temperatures. The plot intercept uses the standard entropy difference at the reference
temperature. For the extent comparison, the initial inventory and mixed-sign
stoichiometry are fixed, activities are ideal mole fractions at the reference pressure,
and the stoichiometric standard chemical potentials reproduce the same Gibbs difference.
-/

namespace ChemPaperLib.Thermodynamics.VanTHoffEquation

open ChemicalEquilibrium GibbsHelmholtz MaxwellRelations Set

noncomputable section

/-- Fixed-pressure standard-state paths on an interval of positive temperatures. -/
structure ModelAssumptions (Up Ur : Field) (qp qr : State → State) (R P : ℝ)
    (D : Set ℝ) : Prop where
  gas_pos : 0 < R
  interval : Convex ℝ D
  temp_pos : ∀ t ∈ D, 0 < t
  products : ∀ t ∈ D, GibbsAt Up qp (t, P)
  reactants : ∀ t ∈ D, GibbsAt Ur qr (t, P)

variable {Up Ur : Field} {qp qr : State → State} {R P : ℝ} {D : Set ℝ}
variable (m : ModelAssumptions Up Ur qp qr R P D)
include m

local notation "K" => vanTHoffConstant Up Ur qp qr R P
local notation "H" => fun t : ℝ => enthalpyTP Up qp (t, P) - enthalpyTP Ur qr (t, P)
local notation "G" => fun t : ℝ => gibbs Up qp (t, P) - gibbs Ur qr (t, P)

/-- Differential van 't Hoff law in the temperature and inverse-temperature coordinates. -/
theorem logK_derivatives {T : ℝ} (hT : T ∈ D) :
    HasDerivAt (fun t => Real.log (K t)) (H T / (R * T ^ 2)) T ∧
    HasDerivAt (fun b => Real.log (K b⁻¹)) (-(H T) / R) T⁻¹ := by
  have h := vanTHoff (m.products T hT) (m.reactants T hT) (m.temp_pos T hT).ne' m.gas_pos.ne'
  refine ⟨h, ?_⟩
  have hd : HasDerivAt (fun t => Real.log (K t)) (H T / (R * T ^ 2)) (T⁻¹)⁻¹ := by
    simpa only [inv_inv] using h
  convert hd.comp T⁻¹ (hasDerivAt_inv (inv_ne_zero (m.temp_pos T hT).ne')) using 1
  · rfl
  · simp [inv_pow]
    field_simp [(m.temp_pos T hT).ne']
    ring

/-- For constant reaction enthalpy the inverse-temperature slope is constant. -/
theorem logK_derivatives_const {h T : ℝ} (hc : ∀ t ∈ D, H t = h) (hT : T ∈ D) :
    HasDerivAt (fun t => Real.log (K t)) (h / (R * T ^ 2)) T ∧
    HasDerivAt (fun b => Real.log (K b⁻¹)) (-h / R) T⁻¹ := by
  simpa only [← hc T hT] using logK_derivatives m hT

private theorem deriv_K {t : ℝ} (ht : t ∈ D) :
    HasDerivAt K (K t * (H t / (R * t ^ 2))) t := by
  have hk (u : ℝ) : 0 < K u := equilibriumConstant_pos _ _ _
  simpa only [Real.exp_log (hk _), Function.comp_def] using (logK_derivatives m ht).1.exp

/-- On an endothermic interval the equilibrium constant strictly increases. -/
theorem endothermic_strictMono (h : ∀ t ∈ D, 0 < H t) : StrictMonoOn K D := by
  apply strictMonoOn_of_deriv_pos m.interval (fun t ht => (deriv_K m ht).continuousAt.continuousWithinAt)
  intro t ht
  have ht' := interior_subset ht
  rw [(deriv_K m ht').deriv]
  exact mul_pos (equilibriumConstant_pos _ _ _) (div_pos (h t ht')
    (mul_pos m.gas_pos (sq_pos_of_pos (m.temp_pos t ht'))))

/-- On an exothermic interval the equilibrium constant strictly decreases. -/
theorem exothermic_strictAnti (h : ∀ t ∈ D, H t < 0) : StrictAntiOn K D := by
  apply strictAntiOn_of_deriv_neg m.interval (fun t ht => (deriv_K m ht).continuousAt.continuousWithinAt)
  intro t ht
  have ht' := interior_subset ht
  rw [(deriv_K m ht').deriv]
  exact mul_neg_of_pos_of_neg (equilibriumConstant_pos _ _ _) (div_neg_of_neg_of_pos (h t ht')
    (mul_pos m.gas_pos (sq_pos_of_pos (m.temp_pos t ht'))))

/-- Kirchhoff integration with constant reaction heat capacity C and reference temperature a. -/
theorem kirchhoff_integrated {a b C : ℝ} (ha : a ∈ D) (hb : b ∈ D)
    (hc : ∀ t ∈ uIcc a b, H t = H a + C * (t - a)) :
    Real.log (K b / K a) = -(H a - C * a) / R * (1 / b - 1 / a) +
      C / R * Real.log (b / a) := by
  let A := H a - C * a
  let slope := fun t : ℝ => (A + C * t) / (R * t ^ 2)
  let F := fun t : ℝ => -(A / R) * t⁻¹ + (C / R) * Real.log t
  have sub := m.interval.ordConnected.uIcc_subset ha hb
  have pos (t) (ht : t ∈ uIcc a b) := m.temp_pos t (sub ht)
  have cont : ContinuousOn slope (uIcc a b) :=
    (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).div
      (continuousOn_const.mul (continuousOn_id.pow 2)) (fun t ht =>
        mul_ne_zero m.gas_pos.ne' (pow_ne_zero 2 (pos t ht).ne'))
  have dlog (t) (ht : t ∈ uIcc a b) : HasDerivAt (fun u => Real.log (K u)) (slope t) t := by
    convert (logK_derivatives m (sub ht)).1 using 1
    change (H a - C * a + C * t) / (R * t ^ 2) = H t / (R * t ^ 2)
    rw [hc t ht]
    ring
  have dF (t) (ht : t ∈ uIcc a b) : HasDerivAt F (slope t) t := by
    have hn := (pos t ht).ne'
    convert ((hasDerivAt_inv hn).const_mul (-(A / R))).add
      ((Real.hasDerivAt_log hn).const_mul (C / R)) using 1
    dsimp [slope]
    field_simp [hn, m.gas_pos.ne']
  have hlog := intervalIntegral.integral_eq_sub_of_hasDerivAt dlog cont.intervalIntegrable
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt dF cont.intervalIntegrable
  have hk (t : ℝ) : 0 < K t := equilibriumConstant_pos _ _ _
  rw [Real.log_div (hk b).ne' (hk a).ne',
    ← hlog, hF, Real.log_div (m.temp_pos b hb).ne' (m.temp_pos a ha).ne']
  dsimp [F, A]
  ring

/-- Integrated van 't Hoff equation for either ordering of the endpoint temperatures. -/
theorem constant_enthalpy_integrated {a b h : ℝ} (ha : a ∈ D) (hb : b ∈ D)
    (hh : ∀ t ∈ uIcc a b, H t = h) :
    Real.log (K b / K a) = -h / R * (1 / b - 1 / a) := by
  have he := kirchhoff_integrated m (C := 0) ha hb (fun t ht => by
    rw [hh t ht, hh a left_mem_uIcc]; ring)
  simpa only [hh a left_mem_uIcc, zero_mul, sub_zero, zero_div, add_zero] using he

/-- A thermoneutral reaction has the same equilibrium constant throughout the interval. -/
theorem thermoneutral_constant (hh : ∀ t ∈ D, H t = 0) {a b : ℝ} (ha : a ∈ D) (hb : b ∈ D) :
    K b = K a := by
  have eqn := constant_enthalpy_integrated m ha hb
    (fun t ht => hh t (m.interval.ordConnected.uIcc_subset ha hb ht))
  have hk (t : ℝ) : 0 < K t := equilibriumConstant_pos _ _ _
  rw [Real.log_div (hk b).ne' (hk a).ne'] at eqn
  simp only [neg_zero, zero_div, zero_mul, sub_eq_zero] at eqn
  rw [← Real.exp_log (hk b), eqn, Real.exp_log (hk a)]

/-- The intercept in a plot against 1/T is the physical reaction entropy at a divided by R. -/
theorem constant_enthalpy_plot {a b h : ℝ} (ha : a ∈ D) (hb : b ∈ D)
    (hh : ∀ t ∈ uIcc a b, H t = h) :
    Real.log (K b) = -h / R * (1 / b) + ((qp (a, P)).1 - (qr (a, P)).1) / R := by
  have eqn := constant_enthalpy_integrated m ha hb hh
  have hk (t : ℝ) : 0 < K t := equilibriumConstant_pos _ _ _
  rw [Real.log_div (hk b).ne' (hk a).ne'] at eqn
  have ref : G a = h - a * ((qp (a, P)).1 - (qr (a, P)).1) := by
    rw [← hh a left_mem_uIcc]
    dsimp [gibbs, enthalpyTP]
    ring
  have base := log_equilibriumConstant (G a) R a
  change Real.log (K a) = -(G a) / (R * a) at base
  rw [ref] at base
  rw [show Real.log (K b) = -h / R * (1 / b - 1 / a) + Real.log (K a) by linarith, base]
  field_simp [m.gas_pos.ne', (m.temp_pos a ha).ne', (m.temp_pos b hb).ne']
  ring

variable {ι : Type*} [Fintype ι]

omit m in
/-- For a fixed ideal inventory the mass-action quotient strictly increases with extent.
The Gibbs energy with unit RT and zero standard potentials has derivative ln Q. -/
theorem extent_quotient_strictMono (n0 ν : ι → ℝ) {lo hi : ℝ}
    (hp : ∃ i, 0 < ν i) (hn : ∃ i, ν i < 0)
    (hm : ∀ x ∈ Ioo lo hi, ∀ i, 0 < moles n0 ν i x) :
    StrictMonoOn (fun x => reactionQuotient (moleFraction n0 ν x) ν) (Ioo lo hi) := by
  have logQ (x) (hx : x ∈ Ioo lo hi) :
      gibbsExtentDeriv n0 ν 0 1 1 x = Real.log (reactionQuotient (moleFraction n0 ν x) ν) := by
    have hxN : 0 < totalMoles n0 ν x := Finset.sum_pos' (fun i _ => (hm x hx i).le)
      ⟨hp.choose, Finset.mem_univ _, hm x hx _⟩
    have eqn := (extent_mass_action n0 ν 0 (R := 1) (T := 1) one_pos one_pos (hm x hx) hxN).1
    rw [(gibbs_first_deriv _ _ _ _ _ _ (hm x hx) hxN).deriv] at eqn
    simpa [standardReactionGibbs] using eqn
  intro x hx y hy hxy
  have hlt := extent_deriv_strictMonoOn n0 ν 0 (R := 1) (T := 1)
    one_pos one_pos hp hn hm hx hy hxy
  rw [logQ x hx, logQ y hy] at hlt
  apply lt_of_not_ge
  intro hle
  have hN : 0 < totalMoles n0 ν y := Finset.sum_pos' (fun i _ => (hm y hy i).le)
    ⟨hp.choose, Finset.mem_univ _, hm y hy _⟩
  exact hlt.not_ge (Real.log_le_log (reactionQuotient_pos _ ν (fun i => div_pos (hm y hy i) hN)) hle)

/-- Thermal Le Chatelier principle for a fixed ideal mixture. At every temperature
the selected extent is stationary, obeys mass action, and strictly minimizes Gibbs
energy against every other feasible extent. Heating moves this same equilibrium
forward on an endothermic interval and backward on an exothermic interval. -/
theorem thermal_equilibrium_extent (n0 ν : ι → ℝ) (mu : ℝ → ι → ℝ) {ref : ℝ}
    (hp : ∃ i, 0 < ν i) (hn : ∃ i, ν i < 0) (href : ∀ i, 0 < moles n0 ν i ref)
    (hG : ∀ t ∈ D, standardReactionGibbs ν (mu t) = G t) :
    ∃ star : D → ℝ,
      (∀ t : D, (∀ i, 0 < moles n0 ν i (star t)) ∧
        deriv (gibbsExtent n0 ν (mu t) R t) (star t) = 0 ∧
        reactionQuotient (moleFraction n0 ν (star t)) ν = K t ∧
        ∀ x, (∀ i, 0 < moles n0 ν i x) → x ≠ star t →
          gibbsExtent n0 ν (mu t) R t (star t) < gibbsExtent n0 ν (mu t) R t x) ∧
      ((∀ t ∈ D, 0 < H t) → StrictMono star) ∧
      ((∀ t ∈ D, H t < 0) → StrictAnti star) := by
  choose star feas stat unique using fun t : D =>
    equilibrium_exists_unique n0 ν (mu t) m.gas_pos (m.temp_pos t t.property) hp hn href
  have mass (t : D) : reactionQuotient (moleFraction n0 ν (star t)) ν = K t := by
    have hN : 0 < totalMoles n0 ν (star t) := Finset.sum_pos' (fun i _ => (feas t i).le)
      ⟨hp.choose, Finset.mem_univ _, feas t _⟩
    have eqn := (extent_mass_action n0 ν (mu t) m.gas_pos (m.temp_pos t t.property)
      (feas t) hN).2.1.mp (stat t)
    rwa [hG t t.property] at eqn
  obtain ⟨lo, hi, _, interval, _, _⟩ := feasible_extent_interval n0 ν href hp hn
  have qmono := extent_quotient_strictMono n0 ν hp hn (fun x hx => (interval x).mp hx)
  have ord (t u : D) : K t < K u ↔ star t < star u := by
    rw [← mass t, ← mass u]
    exact qmono.lt_iff_lt ((interval _).mpr (feas t)) ((interval _).mpr (feas u))
  exact ⟨star, fun t => ⟨feas t, stat t, mass t, fun x hx => (unique t x hx).2⟩,
    fun h t u htu => (ord t u).mp (endothermic_strictMono m h t.property u.property htu),
    fun h t u htu => (ord u t).mp (exothermic_strictAnti m h t.property u.property htu)⟩

omit m

/-! ### Worked isomerizations at unit gas constant and reference pressure -/

private def exampleEnergy (h : ℝ) : Field := fun x => (x.1 ^ 2 + (2 - x.2) ^ 2) / 2 + h

private def exampleChart : State → State := fun z => (z.1, 2 - z.2)

private theorem exampleGibbsAt (h t : ℝ) : GibbsAt (exampleEnergy h) exampleChart (t, 1) := by
  have he (x : State) : DifferentiableAt ℝ (exampleEnergy h) x := by unfold exampleEnergy; fun_prop
  refine ⟨he _, by unfold exampleChart; fun_prop, ?_, ?_⟩
  · rw [temperature, firstPartial_eq_deriv _ _ (he _)]
    have hd := (((((hasDerivAt_id t).pow 2).add_const
      ((2 - (exampleChart (t, 1)).2) ^ 2)).div_const 2).add_const h).deriv
    convert hd using 1 <;> simp [exampleEnergy, exampleChart, id, Pi.pow_apply]
  · change -secondPartial (exampleEnergy h) (exampleChart (t, 1)) = 1
    rw [secondPartial_eq_deriv _ _ (he _)]
    have hd := ((((((hasDerivAt_id ((exampleChart (t, 1)).2)).const_sub 2).pow 2).const_add
      (t ^ 2)).div_const 2).add_const h).deriv
    have eqn : deriv (fun v : ℝ => exampleEnergy h ((exampleChart (t, 1)).1, v))
        (exampleChart (t, 1)).2 = -1 := by
      convert hd using 1 <;> norm_num [exampleEnergy, exampleChart, id, Pi.pow_apply]
    linarith

/-- Closed-form equilibrium extent for one mole of A isomerizing to B, with
standard Gibbs and enthalpy differences h and zero standard entropy difference. -/
def isomerizationExtent (h t : ℝ) : ℝ :=
  equilibriumConstant h 1 t / (1 + equilibriumConstant h 1 t)

private theorem isomerization_response (h : ℝ) :
    (∀ t : Ioi (0 : ℝ), deriv (gibbsExtent ison0 isoStoich ![0, h] 1 t)
      (isomerizationExtent h t) = 0) ∧
    (0 < h → StrictMonoOn (isomerizationExtent h) (Ioi 0)) ∧
    (h < 0 → StrictAntiOn (isomerizationExtent h) (Ioi 0)) := by
  have model : ModelAssumptions (exampleEnergy h) (exampleEnergy 0) exampleChart exampleChart
      1 1 (Ioi 0) :=
    ⟨one_pos, convex_Ioi _, fun _ ht => ht, fun t _ => exampleGibbsAt h t,
      fun t _ => exampleGibbsAt 0 t⟩
  have g (t : ℝ) : gibbs (exampleEnergy h) exampleChart (t, 1) -
      gibbs (exampleEnergy 0) exampleChart (t, 1) = h := by
    dsimp [gibbs, exampleEnergy]; ring
  have ent (t : ℝ) : enthalpyTP (exampleEnergy h) exampleChart (t, 1) -
      enthalpyTP (exampleEnergy 0) exampleChart (t, 1) = h := by
    dsimp [enthalpyTP, exampleEnergy]; ring
  obtain ⟨star, eqm, endo, exo⟩ := thermal_equilibrium_extent model ison0 isoStoich
    (fun _ => ![0, h]) (ref := 1/2) ⟨1, by norm_num [isoStoich]⟩ ⟨0, by norm_num [isoStoich]⟩
    (by intro i; fin_cases i <;> norm_num [moles, ison0, isoStoich])
    (fun t _ => by simpa [standardReactionGibbs, Fin.sum_univ_two, isoStoich] using (g t).symm)
  have closed (t : Ioi (0 : ℝ)) : star t = isomerizationExtent h t := by
    have mass := (eqm t).2.2.1
    have feasible := (eqm t).1 0
    have hA : 0 < 1 - star t := by simpa [moles, ison0, isoStoich, sub_eq_add_neg] using feasible
    have total : totalMoles ison0 isoStoich (star t) = 1 := by
      simp [totalMoles, Fin.sum_univ_two, moles, ison0, isoStoich]
    have quotient : reactionQuotient (moleFraction ison0 isoStoich (star t)) isoStoich =
        star t / (1 - star t) := by
      simp only [reactionQuotient, Fin.prod_univ_two, moleFraction, total, div_one]
      norm_num [moles, ison0, isoStoich, Real.rpow_neg_one, sub_eq_add_neg, div_eq_mul_inv, mul_comm]
    rw [quotient, vanTHoffConstant, g] at mass
    have eqn := (div_eq_iff hA.ne').mp mass
    apply (eq_div_iff (show 1 + equilibriumConstant h 1 t ≠ 0 by
      have := equilibriumConstant_pos h 1 t
      positivity)).mpr
    linear_combination eqn
  refine ⟨fun t => closed t ▸ (eqm t).2.1, ?_, ?_⟩
  · intro hp a ha b hb hab
    rw [← closed ⟨a, ha⟩, ← closed ⟨b, hb⟩]
    exact endo (fun t _ => hp.trans_eq (ent t).symm) (show (⟨a, ha⟩ : Ioi (0 : ℝ)) < ⟨b, hb⟩ from hab)
  · intro hn a ha b hb hab
    rw [← closed ⟨a, ha⟩, ← closed ⟨b, hb⟩]
    exact exo (fun t _ => (ent t).trans_lt hn) (show (⟨a, ha⟩ : Ioi (0 : ℝ)) < ⟨b, hb⟩ from hab)

/-- With unit positive reaction enthalpy, the stationary B fraction increases on T > 0. -/
theorem endothermic_isomerization :
    (∀ t : Ioi (0 : ℝ), deriv (gibbsExtent ison0 isoStoich ![0, 1] 1 t)
      (isomerizationExtent 1 t) = 0) ∧ StrictMonoOn (isomerizationExtent 1) (Ioi 0) :=
  ⟨(isomerization_response 1).1, (isomerization_response 1).2.1 one_pos⟩

/-- With unit negative reaction enthalpy, the stationary B fraction decreases on T > 0. -/
theorem exothermic_isomerization :
    (∀ t : Ioi (0 : ℝ), deriv (gibbsExtent ison0 isoStoich ![0, -1] 1 t)
      (isomerizationExtent (-1) t) = 0) ∧ StrictAntiOn (isomerizationExtent (-1)) (Ioi 0) :=
  ⟨(isomerization_response (-1)).1, (isomerization_response (-1)).2.2 (by norm_num)⟩

/-- Unconditional realizability witness for `ModelAssumptions` on the positive temperature ray. -/
theorem modelAssumptions_nonempty :
    ∃ (Up Ur : Field) (qp qr : State → State) (R P : ℝ) (D : Set ℝ),
      Nonempty (ModelAssumptions Up Ur qp qr R P D) :=
  ⟨exampleEnergy 0, exampleEnergy 0, exampleChart, exampleChart, 1, 1, Ioi 0,
    ⟨⟨one_pos, convex_Ioi _, fun _ ht => ht, fun t _ => exampleGibbsAt 0 t,
      fun t _ => exampleGibbsAt 0 t⟩⟩⟩

end

end ChemPaperLib.Thermodynamics.VanTHoffEquation
