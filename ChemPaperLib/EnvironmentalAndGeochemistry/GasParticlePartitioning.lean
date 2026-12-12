import ChemPaperLib.ChemicalEngineering.HenryLaw

/-!
# Absorptive gas–particle partitioning

## ModelAssumptions

One nonreacting trace solute equilibrates between an ideal gas and a homogeneous organic
liquid at fixed temperature. Both concentrations count moles of solute per volume of air.
Converting both to solute mass multiplies them by the same molar mass. TSP is the mass of
all suspended particles per volume of air. The absorbing organic mass per volume of air
is therefore `f * tsp`, and its mean molar mass is `M`. Surface adsorption is excluded.

The liquid activity is `gamma * x` relative to the pure subcooled liquid. Equilibrium at
unit activity fixes the standard-state pressure at `pL`. Sensitivities vary one parameter
at a time. The logarithmic slope uses numerical pressures and coefficients in fixed units.

Reference: J. F. Pankow, *An absorption model of gas/particle partitioning of organic
compounds in the atmosphere*, Atmospheric Environment 28 (1994), 185–188.
-/

namespace ChemPaperLib.EnvironmentalAndGeochemistry.GasParticlePartitioning

open ChemPaperLib.ChemicalEngineering.HenryLaw Filter Set Topology
noncomputable section

/-- Observations and phase balances for one equilibrium state. -/
structure ModelAssumptions where
  R : ℝ
  T : ℝ
  pRef : ℝ
  gas : ℝ
  liq : ℝ
  p : ℝ
  pL : ℝ
  gamma : ℝ
  x : ℝ
  f : ℝ
  tsp : ℝ
  M : ℝ
  cg : ℝ
  cp : ℝ
  R_pos : 0 < R
  T_pos : 0 < T
  pRef_pos : 0 < pRef
  p_pos : 0 < p
  pL_pos : 0 < pL
  gamma_pos : 0 < gamma
  x_range : x ∈ Ioc 0 1
  f_range : f ∈ Ioc 0 1
  tsp_pos : 0 < tsp
  M_pos : 0 < M
  pure_liquid : Equilibrium R T pRef gas liq pL 1
  equilibrium : Equilibrium R T pRef gas liq p (gamma * x)
  ideal_gas : cg = p / (R * T)
  particle_balance : cp = x * (f * tsp / M)

/-- Particle-associated solute per unit particle mass, divided by its gas concentration. -/
def partitionCoefficient (cp tsp cg : ℝ) : ℝ := (cp / tsp) / cg

/-- Pankow coefficient in volume per unit particle mass (m³/kg in SI). -/
def pankowCoefficient (R T f M gamma pL : ℝ) : ℝ := R * T * f / (M * gamma * pL)

/-- The effective Henry constant in the mole-fraction convention is `gamma * pL`. -/
theorem modified_raoult (m : ModelAssumptions) : m.p = m.x * m.gamma * m.pL := by
  have hpure := pressure_eq_henry_mul_activity m.R_pos m.T_pos m.pRef_pos m.pL_pos
    zero_lt_one m.pure_liquid
  rw [mul_one] at hpure
  rw [pressure_eq_henry_mul_activity m.R_pos m.T_pos m.pRef_pos m.p_pos
    (mul_pos m.gamma_pos m.x_range.1) m.equilibrium, ← hpure]
  ring

theorem partitionCoefficient_eq_pankow (m : ModelAssumptions) :
    partitionCoefficient m.cp m.tsp m.cg = pankowCoefficient m.R m.T m.f m.M m.gamma m.pL := by
  rw [partitionCoefficient, pankowCoefficient, m.ideal_gas, m.particle_balance, modified_raoult]
  field_simp [m.x_range.1.ne', m.tsp_pos.ne', m.M_pos.ne', m.gamma_pos.ne', m.pL_pos.ne',
    m.R_pos.ne', m.T_pos.ne']

theorem partitionCoefficient_eq_density_form (m : ModelAssumptions) {rho Vm : ℝ}
    (hm : m.M = rho * Vm) :
    partitionCoefficient m.cp m.tsp m.cg = m.R * m.T * m.f / (rho * Vm * m.gamma * m.pL) := by
  rw [partitionCoefficient_eq_pankow, pankowCoefficient, hm]

/-- The density proportionality has prefactor R T / Vm at fixed temperature and molar volume. -/
theorem partitionCoefficient_density_proportionality (m : ModelAssumptions) {rho Vm : ℝ}
    (hm : m.M = rho * Vm) :
    partitionCoefficient m.cp m.tsp m.cg = (m.R * m.T / Vm) * (m.f / (rho * m.gamma * m.pL)) := by
  rw [partitionCoefficient_eq_density_form m hm]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Fraction of the total solute associated with particles, as a function of Kp and TSP. -/
def boundFraction (K tsp : ℝ) : ℝ := K * tsp / (1 + K * tsp)

variable {K tsp cg cp total R T f M gamma pL : ℝ}

theorem fraction_of_mass_balance (hg : 0 < cg)
    (hTotal : total = cg + cp) (hPart : cp = K * tsp * cg) :
    cp / total = boundFraction K tsp := by
  rw [hTotal, hPart, ← one_add_mul, mul_div_mul_right _ _ hg.ne', boundFraction]

/-- Combine the measured phase inventories with conservation in a single equilibrium state. -/
theorem equilibrium_boundFraction (m : ModelAssumptions) (hTotal : total = m.cg + m.cp) :
    m.cp / total = boundFraction (pankowCoefficient m.R m.T m.f m.M m.gamma m.pL) m.tsp := by
  have hg : 0 < m.cg := m.ideal_gas ▸ div_pos m.p_pos (mul_pos m.R_pos m.T_pos)
  apply fraction_of_mass_balance hg hTotal
  rw [← partitionCoefficient_eq_pankow m, partitionCoefficient]
  field_simp [hg.ne', m.tsp_pos.ne']

theorem boundFraction_mem_Ioo (hK : 0 < K) (hs : 0 < tsp) : boundFraction K tsp ∈ Ioo 0 1 := by
  unfold boundFraction
  exact ⟨by positivity, (div_lt_one (by positivity)).2 (lt_one_add _)⟩

theorem boundFraction_half_iff (hK : 0 < K) (hs : 0 < tsp) :
    boundFraction K tsp = 1 / 2 ↔ K * tsp = 1 := by
  rw [boundFraction, div_eq_div_iff (by positivity) (by norm_num)]
  constructor <;> intro h <;> linarith

private theorem fraction_swap (a b : ℝ) : boundFraction a b = boundFraction b a := by
  simp only [boundFraction, mul_comm a b]

theorem boundFraction_hasDerivAt_tsp (hK : 0 < K) (hs : 0 < tsp) :
    HasDerivAt (boundFraction K) (K / (1 + K * tsp) ^ 2) tsp ∧ 0 < K / (1 + K * tsp) ^ 2 := by
  refine ⟨?_, by positivity⟩
  have h := (hasDerivAt_id tsp).const_mul K
  apply (h.div (h.const_add 1) (by change 1 + K * tsp ≠ 0; positivity)).congr_deriv
  dsimp
  ring

theorem boundFraction_hasDerivAt_coefficient (hK : 0 < K) (hs : 0 < tsp) :
    HasDerivAt (fun k => boundFraction k tsp) (tsp / (1 + tsp * K) ^ 2) K ∧
      0 < tsp / (1 + tsp * K) ^ 2 := by
  rw [show (fun k => boundFraction k tsp) = boundFraction tsp from funext fun k => fraction_swap k tsp]
  exact boundFraction_hasDerivAt_tsp hs hK

private theorem increasing_of_positive_slope {g : ℝ → ℝ}
    (h : ∀ x, 0 < x → ∃ d, HasDerivAt g d x ∧ 0 < d) : StrictMonoOn g (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro x hx
    obtain ⟨_, hd, _⟩ := h x hx
    exact hd.continuousAt.continuousWithinAt
  · intro x hx
    obtain ⟨_, hd, hpos⟩ := h x (interior_subset hx)
    rwa [hd.deriv]

theorem boundFraction_strictMonoOn_tsp (hK : 0 < K) : StrictMonoOn (boundFraction K) (Ioi 0) :=
  increasing_of_positive_slope fun _ hs => ⟨_, boundFraction_hasDerivAt_tsp hK hs⟩

theorem boundFraction_strictMonoOn_coefficient (hs : 0 < tsp) :
    StrictMonoOn (fun k => boundFraction k tsp) (Ioi 0) :=
  increasing_of_positive_slope fun _ hK => ⟨_, boundFraction_hasDerivAt_coefficient hK hs⟩

private theorem fraction_continuousAt_zero (K : ℝ) : ContinuousAt (boundFraction K) 0 := by
  unfold boundFraction
  fun_prop (disch := norm_num)

theorem boundFraction_tendsto_tsp_zero (K : ℝ) : Tendsto (boundFraction K) (𝓝[>] 0) (𝓝 0) := by
  simpa [boundFraction] using (fraction_continuousAt_zero K).tendsto.mono_left nhdsWithin_le_nhds

theorem boundFraction_tendsto_tsp_atTop (hK : 0 < K) : Tendsto (boundFraction K) atTop (𝓝 1) := by
  have hd : Tendsto (fun s : ℝ => 1 + K * s) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hK)
  have h := (tendsto_inv_atTop_zero.comp hd).const_sub 1
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  change 1 - (1 + K * s)⁻¹ = K * s / (1 + K * s)
  field_simp [show 1 + K * s ≠ 0 by positivity]
  ring

/-- Substitute the equilibrium coefficient into the mass-balance fraction. -/
def particleFraction (R T f M gamma pL tsp : ℝ) : ℝ :=
  boundFraction (pankowCoefficient R T f M gamma pL) tsp

/-- Isolate either factor of the pressure-form Henry constant as the variable denominator. -/
private theorem fraction_as_inverse (R T f M g q tsp : ℝ) :
    particleFraction R T f M g q tsp = boundFraction tsp ((R * T * f / (M * g)) / q) := by
  rw [particleFraction, fraction_swap, pankowCoefficient, div_div]

private theorem fraction_gamma_swap (R T f M g q tsp : ℝ) :
    particleFraction R T f M g q tsp = particleFraction R T f M q g tsp := by
  simp only [particleFraction, pankowCoefficient, mul_right_comm M g q]

private theorem inverse_fraction_slope {a s q : ℝ} (ha : 0 < a) (hs : 0 < s) (hq : 0 < q) :
    HasDerivAt (fun u => boundFraction s (a / u))
      (s / (1 + s * (a / q)) ^ 2 * (-(a / q ^ 2))) q ∧
      s / (1 + s * (a / q)) ^ 2 * (-(a / q ^ 2)) < 0 := by
  have hi : HasDerivAt (fun u : ℝ => a / u) (-(a / q ^ 2)) q := by
    simpa [neg_div] using (hasDerivAt_const q a).fun_div (hasDerivAt_id q) hq.ne'
  obtain ⟨hd, hpos⟩ := boundFraction_hasDerivAt_tsp hs (div_pos ha hq)
  exact ⟨hd.comp q hi, mul_neg_of_pos_of_neg hpos (neg_lt_zero.mpr (by positivity))⟩

theorem particleFraction_hasDerivAt_pressure (hR : 0 < R) (hT : 0 < T) (hf : 0 < f)
    (hM : 0 < M) (hg : 0 < gamma) (hp : 0 < pL) (hs : 0 < tsp) :
    let a := R * T * f / (M * gamma)
    let d := tsp / (1 + tsp * (a / pL)) ^ 2 * (-(a / pL ^ 2))
    HasDerivAt (fun p => particleFraction R T f M gamma p tsp) d pL ∧ d < 0 := by
  simp only [fraction_as_inverse]
  exact inverse_fraction_slope (by positivity) hs hp

theorem particleFraction_hasDerivAt_gamma (hR : 0 < R) (hT : 0 < T) (hf : 0 < f)
    (hM : 0 < M) (hg : 0 < gamma) (hp : 0 < pL) (hs : 0 < tsp) :
    let a := R * T * f / (M * pL)
    let d := tsp / (1 + tsp * (a / gamma)) ^ 2 * (-(a / gamma ^ 2))
    HasDerivAt (fun g => particleFraction R T f M g pL tsp) d gamma ∧ d < 0 := by
  simpa only [fraction_gamma_swap R T f M pL] using
    particleFraction_hasDerivAt_pressure (R := R) (T := T) (f := f) (M := M)
      (gamma := pL) (pL := gamma) (tsp := tsp) hR hT hf hM hp hg hs

private theorem decreasing_of_negative_slope {g : ℝ → ℝ}
    (h : ∀ x, 0 < x → ∃ d, HasDerivAt g d x ∧ d < 0) : StrictAntiOn g (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · intro x hx
    obtain ⟨_, hd, _⟩ := h x hx
    exact hd.continuousAt.continuousWithinAt
  · intro x hx
    obtain ⟨_, hd, hneg⟩ := h x (interior_subset hx)
    rwa [hd.deriv]

theorem particleFraction_strictAntiOn_pressure (hR : 0 < R) (hT : 0 < T) (hf : 0 < f)
    (hM : 0 < M) (hg : 0 < gamma) (hs : 0 < tsp) :
    StrictAntiOn (fun p => particleFraction R T f M gamma p tsp) (Ioi 0) :=
  decreasing_of_negative_slope fun _ h => ⟨_, particleFraction_hasDerivAt_pressure hR hT hf hM hg h hs⟩

theorem particleFraction_strictAntiOn_gamma (hR : 0 < R) (hT : 0 < T) (hf : 0 < f)
    (hM : 0 < M) (hp : 0 < pL) (hs : 0 < tsp) :
    StrictAntiOn (fun g => particleFraction R T f M g pL tsp) (Ioi 0) :=
  decreasing_of_negative_slope fun _ h => ⟨_, particleFraction_hasDerivAt_gamma hR hT hf hM h hp hs⟩

theorem particleFraction_strictMonoOn_organicFraction (hR : 0 < R) (hT : 0 < T) (hM : 0 < M)
    (hg : 0 < gamma) (hp : 0 < pL) (hs : 0 < tsp) :
    StrictMonoOn (fun u => particleFraction R T u M gamma pL tsp) (Ioi 0) := by
  intro a (ha : 0 < a) b (hb : 0 < b) hab
  apply boundFraction_strictMonoOn_coefficient hs
  · change 0 < R * T * a / (M * gamma * pL)
    positivity
  · change 0 < R * T * b / (M * gamma * pL)
    positivity
  · exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hab (mul_pos hR hT)) (by positivity)

theorem particleFraction_tendsto_pressure_zero (hR : 0 < R) (hT : 0 < T) (hf : 0 < f)
    (hM : 0 < M) (hg : 0 < gamma) (hs : 0 < tsp) :
    Tendsto (fun p => particleFraction R T f M gamma p tsp) (𝓝[>] 0) (𝓝 1) := by
  simp only [fraction_as_inverse]
  apply (boundFraction_tendsto_tsp_atTop hs).comp
  change Tendsto (fun p : ℝ => R * T * f / (M * gamma) / p) (𝓝[>] 0) atTop
  simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop
    (show 0 < R * T * f / (M * gamma) by positivity)

theorem particleFraction_tendsto_pressure_atTop :
    Tendsto (fun p => particleFraction R T f M gamma p tsp) atTop (𝓝 0) := by
  simp only [fraction_as_inverse]
  have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (R * T * f / (M * gamma))
  have hi : Tendsto (fun p : ℝ => R * T * f / (M * gamma) / p) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using h
  simpa [Function.comp_def, boundFraction] using (fraction_continuousAt_zero tsp).tendsto.comp hi

/-- In log-pressure coordinates u = log(pL), fixed positive prefactors give slope −1. -/
theorem log_pankowCoefficient_hasDerivAt (hR : 0 < R) (hT : 0 < T) (hf : 0 < f)
    (hM : 0 < M) (hg : 0 < gamma) (u : ℝ) :
    HasDerivAt (fun v => Real.log (pankowCoefficient R T f M gamma (Real.exp v))) (-1) u := by
  have hnum : R * T * f ≠ 0 := by positivity
  have hden : M * gamma ≠ 0 := by positivity
  simp only [pankowCoefficient, Real.log_div hnum (mul_ne_zero hden (Real.exp_pos _).ne'),
    Real.log_mul hden (Real.exp_pos _).ne', Real.log_exp]
  simpa using ((hasDerivAt_id u).const_add (Real.log (M * gamma))).const_sub (Real.log (R * T * f))

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions := by
  refine ⟨{
    R := 1, T := 1, pRef := 1, gas := 0, liq := 0
    p := 1 / 2, pL := 1, gamma := 1, x := 1 / 2, f := 1 / 2
    tsp := 1, M := 1, cg := 1 / 2, cp := 1 / 4
    R_pos := zero_lt_one, T_pos := zero_lt_one, pRef_pos := zero_lt_one
    p_pos := by norm_num
    pL_pos := zero_lt_one, gamma_pos := zero_lt_one
    x_range := ⟨by norm_num, by norm_num⟩
    f_range := ⟨by norm_num, by norm_num⟩
    tsp_pos := zero_lt_one, M_pos := zero_lt_one
    pure_liquid := by simp [Equilibrium]
    equilibrium := by simp [Equilibrium]
    ideal_gas := by norm_num
    particle_balance := by norm_num
  }⟩

end ChemPaperLib.EnvironmentalAndGeochemistry.GasParticlePartitioning
