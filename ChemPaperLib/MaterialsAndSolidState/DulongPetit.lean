import ChemPaperLib.Foundations.Units
import ChemPaperLib.StatisticalMechanics.Equipartition
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Order.Field

/-!
# The Dulong-Petit law and its classical limit

Classical equipartition assigns mean energy `k_B T / 2` to every quadratic term of
the phase-space Hamiltonian. A three-dimensional harmonic oscillator carries three
kinetic and three potential quadratic terms, so one oscillator has mean energy
`3 k_B T` and a mole of independent oscillators has mean molar energy
`3 N_A k_B T`. Differentiating with respect to temperature gives the Dulong-Petit
molar heat capacity `3 N_A k_B = 3 R`, independent of temperature
(`oscillatorEnergy_eq`, `classicalMolarEnergy_gasConstant`,
`dulongPetit_molar_heat_capacity`). The Gaussian phase-space integrals behind
equipartition are `gaussZ` and `gaussMoment2` from the equipartition module;
neither `3 N_A k_B` nor `3 R` is assumed here, both are derived.

The quantum mode is built from its canonical partition function, not from the
heat-capacity factor. The partition function of one mode of characteristic
temperature `theta` is the geometric series `sum_n exp (-(n + 1/2) theta / T)`,
whose closed value is `modePartition (theta / T)`; `modePartition_eq_tsum`
identifies the two. Differentiating the logarithm of the partition function with
respect to `theta / T` gives the mean energy
`kB * theta * (1/2 + 1 / (exp (theta / T) - 1))` (`modeMeanEnergy`), and
`modeMeanEnergy_eq_neg_deriv_log_partition` records that identity. The heat
capacity is then the temperature derivative of the mean energy, derived in
`hasDerivAt_modeMeanEnergy` and written in closed form as `modeHeatCapacity`. The
Einstein factor `x ^ 2 * exp x / (exp x - 1) ^ 2` is the dimensionless form of
that derivative; it is strictly below one at every finite temperature
(`einsteinFactor_lt_one`), tends to one as the temperature grows and to zero as
the temperature vanishes.

The Einstein crystal, a mole of three-dimensional oscillators at a common
characteristic temperature, therefore stays strictly below `3 R` at every finite
temperature (`molarEinstein_lt_dulongPetit`), approaches `3 R` as the temperature
grows without bound (`molarEinstein_tendsto_dulongPetit`) and tends to zero as
the temperature tends to zero (`molarEinstein_tendsto_zero`).

The Debye crystal replaces the common frequency by the density
`debyeDensity n thetaD theta = 9 n theta ^ 2 / thetaD ^ 3` of three acoustic
branches on `[0, thetaD]`, normalised so that its integral is `3 n`; with
`n = N_A` the normalised total is `3 N_A`. The Debye molar heat capacity
`debyeMolarHeatCapacity` weights that density by the single-mode heat capacity.
The weighted integral lies strictly below `3 R` at every positive temperature
(`debyeMolarHeatCapacity_lt_dulongPetit`), tends to `3 R` as the temperature grows
without bound (`debyeMolarHeatCapacity_tendsto_dulongPetit`) and tends to zero as
the temperature tends to zero (`debyeMolarHeatCapacity_tendsto_zero`); the last
two limits are instances of dominated convergence with control function
`debyeDensity N_A thetaD theta * k_B`.

A finite phonon spectrum with three branches, modelled as three separate
characteristic temperatures, also stays below `3 R`, approaches `3 R` at high
temperature and tends to zero at low temperature
(`molarPhonon_lt_dulongPetit`, `molarPhonon_tendsto_dulongPetit`,
`molarPhonon_tendsto_zero`).

That measured heat capacities fall below `3 R` at low temperature is experimental
background, not a consequence of the classical model; the classical law is an
upper bound that is approached only well above the characteristic temperature.
The formal development covers independent harmonic oscillators at a common
temperature and the Debye acoustic spectrum. It excludes anharmonicity,
electronic contributions and the detailed quantum freezing of individual modes,
which enters only through the limiting behaviour proved above. The bridge theorem
`modelAssumptions_bridge` relates the fields of `ModelAssumptions` to the
classical energy, its derivative and the quantum upper bound.
-/

namespace ChemPaperLib.MaterialsAndSolidState.DulongPetit

noncomputable section

open Filter

open scoped Topology

open MeasureTheory

open ChemPaperLib.Foundations.Units (avogadroConstant avogadroConstant_pos boltzmannConstant
  boltzmannConstant_pos gasConstant gasConstant_value_eq)

/-- Number of quadratic phase-space terms of a classical three-dimensional oscillator:
three kinetic terms and three potential terms. -/
def oscillatorDegrees : ℕ := 6

/-- Mean energy of one classical three-dimensional harmonic oscillator with Boltzmann
constant `kB` at temperature `T`, from the six quadratic phase-space terms. -/
def classicalOscillatorEnergy (kB T : ℝ) : ℝ :=
  ChemPaperLib.StatisticalMechanics.Equipartition.dofSumEnergy kB T oscillatorDegrees
    (fun _ => 1)

/-- Mean energy of `n` independent classical oscillators at temperature `T`. -/
def classicalEnergy (n kB T : ℝ) : ℝ := n * classicalOscillatorEnergy kB T

/-- Mean molar energy of a classical harmonic crystal: one mole of oscillators. -/
def classicalMolarEnergy (kB T : ℝ) : ℝ := classicalEnergy avogadroConstant.value kB T

/-- Canonical partition function of one quantum harmonic mode of characteristic
temperature `theta` at temperature `T`, written in the dimensionless variable
`x = theta / T`. It is the sum of the geometric series `sum_n exp (-(n + 1/2) x)` for
`x > 0`. -/
def modePartition (x : ℝ) : ℝ := Real.exp (-(x / 2)) / (1 - Real.exp (-x))

/-- Mean energy of one quantum harmonic mode, obtained by differentiating the logarithm
of `modePartition` with respect to `x = theta / T`. -/
def modeMeanEnergy (kB theta T : ℝ) : ℝ :=
  kB * theta * (1 / 2 + (Real.exp (theta / T) - 1)⁻¹)

/-- Einstein heat-capacity factor `x ^ 2 * exp x / (exp x - 1) ^ 2` of one mode with
`x = theta / T`. -/
def einsteinFactor (x : ℝ) : ℝ := x ^ 2 * Real.exp x / (Real.exp x - 1) ^ 2

/-- Heat capacity of one quantum harmonic mode with characteristic temperature `theta`:
the temperature derivative of `modeMeanEnergy`. -/
def modeHeatCapacity (kB theta T : ℝ) : ℝ :=
  kB * (theta / T) ^ 2 * Real.exp (theta / T) / (Real.exp (theta / T) - 1) ^ 2

/-- Heat capacity of `n` quantum harmonic modes with a common characteristic temperature. -/
def einsteinHeatCapacity (n kB theta T : ℝ) : ℝ := n * modeHeatCapacity kB theta T

/-- Molar Einstein heat capacity of a crystal with three modes per atom. -/
def molarEinsteinHeatCapacity (kB theta T : ℝ) : ℝ :=
  einsteinHeatCapacity (3 * avogadroConstant.value) kB theta T

/-- Molar heat capacity of a finite phonon spectrum: three branches, each carrying one
mole of modes with its own characteristic temperature. -/
def molarPhononHeatCapacity (kB : ℝ) (theta : Fin 3 → ℝ) (T : ℝ) : ℝ :=
  ∑ i, avogadroConstant.value * modeHeatCapacity kB (theta i) T

/-- Debye density of states of three acoustic branches of `n` modes each, as a function of
the mode temperature `theta` on `[0, thetaD]`. It integrates to `3 n`. -/
def debyeDensity (n thetaD theta : ℝ) : ℝ := 9 * n * theta ^ 2 / thetaD ^ 3

/-- Debye molar heat capacity: the Debye density on `[0, thetaD]` weighted by the
single-mode heat capacity, with `n = N_A` so that the density integrates to `3 N_A`. -/
def debyeMolarHeatCapacity (kB thetaD T : ℝ) : ℝ :=
  ∫ theta in (0 : ℝ)..thetaD,
    debyeDensity avogadroConstant.value thetaD theta * modeHeatCapacity kB theta T

/-- A crystal of `atoms` independent three-dimensional harmonic oscillators with
Boltzmann constant `kB`, a characteristic temperature `theta` for the quantum
correction, and a working temperature `T`. -/
structure ModelAssumptions where
  /-- Number of atoms in the sample. -/
  atoms : ℝ
  atoms_pos : 0 < atoms
  /-- Boltzmann constant. -/
  kB : ℝ
  kB_pos : 0 < kB
  /-- Characteristic (Einstein) temperature of the vibrational modes. -/
  theta : ℝ
  theta_pos : 0 < theta
  /-- Absolute temperature. -/
  T : ℝ
  T_pos : 0 < T

/-! ## The classical value from the phase-space integral -/

private theorem oscillatorEnergy_eq {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T) :
    classicalOscillatorEnergy kB T = 3 * kB * T := by
  have h := ChemPaperLib.StatisticalMechanics.Equipartition.equipartition_dofSum
    (n := oscillatorDegrees) (fun _ => (1 : ℝ)) hk hT (fun _ => zero_lt_one)
  unfold classicalOscillatorEnergy oscillatorDegrees at *
  rw [h, show ((6 : ℕ) : ℝ) = 6 by norm_num]
  ring

private theorem classicalMolarEnergy_eq {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T) :
    classicalMolarEnergy kB T = 3 * avogadroConstant.value * kB * T := by
  unfold classicalMolarEnergy classicalEnergy
  rw [oscillatorEnergy_eq hk hT]
  ring

theorem classicalMolarEnergy_gasConstant {T : ℝ} (hT : 0 < T) :
    classicalMolarEnergy boltzmannConstant.value T = 3 * gasConstant.value * T := by
  rw [classicalMolarEnergy_eq boltzmannConstant_pos hT, gasConstant_value_eq]
  ring

/-- The Dulong-Petit law: the molar heat capacity of a classical harmonic crystal is
`3 N_A k_B = 3 R`, obtained by differentiating the molar energy in temperature. -/
theorem dulongPetit_molar_heat_capacity {T : ℝ} (hT : 0 < T) :
    HasDerivAt (fun s => classicalMolarEnergy boltzmannConstant.value s)
      (3 * gasConstant.value) T := by
  have hlin : HasDerivAt (fun s : ℝ => 3 * gasConstant.value * s)
      (3 * gasConstant.value) T := by
    simpa using HasDerivAt.const_mul (3 * gasConstant.value) (hasDerivAt_id T)
  refine HasDerivAt.congr_of_eventuallyEq hlin ?_
  filter_upwards [lt_mem_nhds hT] with s hs
  rw [classicalMolarEnergy_gasConstant hs]

private theorem classical_heat_capacity_independent_of_temperature {T₁ T₂ : ℝ}
    (h₁ : 0 < T₁) (h₂ : 0 < T₂) :
    HasDerivAt (fun s => classicalMolarEnergy boltzmannConstant.value s)
        (3 * gasConstant.value) T₁ ∧
      HasDerivAt (fun s => classicalMolarEnergy boltzmannConstant.value s)
        (3 * gasConstant.value) T₂ :=
  ⟨dulongPetit_molar_heat_capacity h₁, dulongPetit_molar_heat_capacity h₂⟩

/-! ## The quantum mode from its partition function -/

/-- The canonical partition function of one mode is the sum of its geometric series. -/
private theorem modePartition_hasSum {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ => Real.exp (-(((n : ℝ) + 1 / 2) * x))) (modePartition x) := by
  have hlt : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hnorm : ‖Real.exp (-x)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hlt
  have hgeo : HasSum (fun n : ℕ => (Real.exp (-x)) ^ n) (1 - Real.exp (-x))⁻¹ :=
    hasSum_geometric_of_norm_lt_one hnorm
  have hmul := hgeo.mul_left (Real.exp (-(x / 2)))
  have hfun : (fun n : ℕ => Real.exp (-(x / 2)) * (Real.exp (-x)) ^ n) =
      fun n : ℕ => Real.exp (-(((n : ℝ) + 1 / 2) * x)) := by
    funext n
    rw [show -(((n : ℝ) + 1 / 2) * x) = -(x / 2) + (n : ℝ) * -x by ring]
    rw [Real.exp_add, Real.exp_nat_mul]
  rw [hfun] at hmul
  rwa [modePartition, div_eq_mul_inv]

/-- The partition function of one mode equals the geometric series
`sum_n exp (-(n + 1/2) theta / T)` at `x = theta / T`. -/
theorem modePartition_eq_tsum {x : ℝ} (hx : 0 < x) :
    modePartition x = ∑' n : ℕ, Real.exp (-(((n : ℝ) + 1 / 2) * x)) :=
  (modePartition_hasSum hx).tsum_eq.symm

/-- Differentiating the logarithm of the partition function in `x = theta / T` gives
`-(1/2) - 1 / (exp x - 1)`, so the mean energy is minus `kB * theta` times that
derivative. -/
private theorem hasDerivAt_log_modePartition {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => Real.log (modePartition y)) (-(1 / 2) - (Real.exp x - 1)⁻¹) x := by
  have hlogeq : (fun y : ℝ => Real.log (modePartition y)) =ᶠ[𝓝 x]
      fun y : ℝ => Real.log (Real.exp (-(y / 2))) - Real.log (1 - Real.exp (-y)) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    have hy1 : Real.exp (-y) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hpos : 0 < 1 - Real.exp (-y) := by linarith
    rw [modePartition, Real.log_div (Real.exp_ne_zero _) hpos.ne', Real.log_exp]
  have h1 : HasDerivAt (fun y : ℝ => Real.log (Real.exp (-(y / 2)))) (-(1 / 2)) x := by
    have hfun : (fun y : ℝ => Real.log (Real.exp (-(y / 2)))) = fun y : ℝ => -(1 / 2) * y := by
      funext y
      rw [Real.log_exp]
      ring
    rw [hfun]
    have h := HasDerivAt.const_mul (-(1 / 2)) (hasDerivAt_id x)
    convert h using 1
    · ext y; simp
    · ring
  have h2 : HasDerivAt (fun y : ℝ => Real.log (1 - Real.exp (-y))) ((Real.exp x - 1)⁻¹) x := by
    have hinner : HasDerivAt (fun y : ℝ => Real.exp y - 1) (Real.exp x) x :=
      (Real.hasDerivAt_exp x).sub_const 1
    have hne : Real.exp x - 1 ≠ 0 := by
      have h1 : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
      linarith
    have hlog1 := hinner.log hne
    have hlog2 : HasDerivAt (fun y : ℝ => Real.log (Real.exp y - 1) - y)
        (Real.exp x / (Real.exp x - 1) - 1) x := hlog1.sub (hasDerivAt_id x)
    have hderiv : Real.exp x / (Real.exp x - 1) - 1 = (Real.exp x - 1)⁻¹ := by
      field_simp
      ring
    rw [hderiv] at hlog2
    have hfun : (fun y : ℝ => Real.log (1 - Real.exp (-y))) =ᶠ[𝓝 x]
        fun y : ℝ => Real.log (Real.exp y - 1) - y := by
      filter_upwards [lt_mem_nhds hx] with y hy
      have hepos : 0 < Real.exp y := Real.exp_pos y
      have h1pos : 0 < Real.exp y - 1 := by
        have h1 : 1 < Real.exp y := Real.one_lt_exp_iff.mpr hy
        linarith
      have hquot : 1 - Real.exp (-y) = (Real.exp y - 1) / Real.exp y := by
        rw [Real.exp_neg]
        field_simp
      rw [hquot, Real.log_div h1pos.ne' hepos.ne', Real.log_exp]
    exact hlog2.congr_of_eventuallyEq hfun
  have hsub := h1.sub h2
  exact hsub.congr_of_eventuallyEq hlogeq

/-- The mean energy of a mode is minus `kB * theta` times the derivative of the logarithm
of its partition function: the energy is read off from the partition function, not
postulated. -/
theorem modeMeanEnergy_eq_neg_deriv_log_partition {kB theta T : ℝ} (hθ : 0 < theta)
    (hT : 0 < T) :
    modeMeanEnergy kB theta T =
      -(kB * theta) * deriv (fun x : ℝ => Real.log (modePartition x)) (theta / T) := by
  have hx : 0 < theta / T := div_pos hθ hT
  rw [(hasDerivAt_log_modePartition hx).deriv]
  unfold modeMeanEnergy
  have he : Real.exp (theta / T) - 1 ≠ 0 := by
    have h1 : 1 < Real.exp (theta / T) := Real.one_lt_exp_iff.mpr hx
    linarith
  field_simp
  ring

/-- The heat capacity of a mode is the temperature derivative of its mean energy; the
closed form follows from differentiating the partition-function logarithm. -/
theorem hasDerivAt_modeMeanEnergy {kB theta T : ℝ} (hθ : 0 < theta) (hT : 0 < T) :
    HasDerivAt (fun s : ℝ => modeMeanEnergy kB theta s) (modeHeatCapacity kB theta T) T := by
  have hx : 0 < theta / T := div_pos hθ hT
  have hne : Real.exp (theta / T) - 1 ≠ 0 := by
    have h1 : 1 < Real.exp (theta / T) := Real.one_lt_exp_iff.mpr hx
    linarith
  have houter : HasDerivAt (fun y : ℝ => kB * theta * (1 / 2 + (Real.exp y - 1)⁻¹))
      (kB * theta * (-(Real.exp (theta / T)) / (Real.exp (theta / T) - 1) ^ 2)) (theta / T) := by
    have hinner : HasDerivAt (fun y : ℝ => Real.exp y - 1) (Real.exp (theta / T)) (theta / T) :=
      (Real.hasDerivAt_exp (theta / T)).sub_const 1
    have hinv := (hinner.inv hne).const_add (1 / 2)
    have hmul := hinv.const_mul (kB * theta)
    convert hmul using 1
  have hg : HasDerivAt (fun s : ℝ => theta / s) (-theta / T ^ 2) T := by
    have hinv : HasDerivAt (fun s : ℝ => s⁻¹) (-(T ^ 2)⁻¹) T :=
      hasDerivAt_inv (ne_of_gt hT)
    have hmul := hinv.const_mul theta
    convert hmul using 1
    · ext s; simp [div_eq_mul_inv]
    · field_simp
  have hcomp := houter.comp T hg
  have hderiv : modeHeatCapacity kB theta T =
      (kB * theta * (-(Real.exp (theta / T)) / (Real.exp (theta / T) - 1) ^ 2)) *
        (-theta / T ^ 2) := by
    unfold modeHeatCapacity
    field_simp
  rw [hderiv]
  convert hcomp using 1
  ext s; simp [modeMeanEnergy, Function.comp]

private theorem modeHeatCapacity_eq_einsteinFactor (kB theta T : ℝ) :
    modeHeatCapacity kB theta T = kB * einsteinFactor (theta / T) := by
  unfold modeHeatCapacity einsteinFactor
  ring

/-! ## The Einstein factor and its limits -/

private theorem einsteinFactor_pos {x : ℝ} (hx : 0 < x) : 0 < einsteinFactor x := by
  have hexp : 1 < Real.exp x := Real.one_lt_exp_iff.2 hx
  have hden : 0 < Real.exp x - 1 := by linarith
  unfold einsteinFactor
  exact div_pos (mul_pos (by positivity) (Real.exp_pos x)) (by positivity)

/-- The Einstein factor is strictly smaller than one at every positive argument: the
quantum heat capacity of a mode never reaches its classical value at finite
temperature. -/
theorem einsteinFactor_lt_one {x : ℝ} (hx : 0 < x) : einsteinFactor x < 1 := by
  have hu : 0 < Real.exp (x / 2) := Real.exp_pos _
  have hsinh : x / 2 < Real.sinh (x / 2) := Real.self_lt_sinh_iff.2 (by linarith)
  have htwo : 2 * Real.sinh (x / 2) = Real.exp (x / 2) - Real.exp (-(x / 2)) := by
    rw [Real.sinh_eq]
    ring
  have hneg : Real.exp (-(x / 2)) * Real.exp (x / 2) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    simp
  have hsq : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by
    rw [← Real.exp_add]
    ring_nf
  have hprod : x * Real.exp (x / 2) < Real.exp x - 1 := by
    nlinarith [htwo, hsinh, hneg, hsq]
  have hpx : 0 < x * Real.exp (x / 2) := mul_pos hx hu
  have hden2 : 0 < Real.exp x - 1 := by
    have : 1 < Real.exp x := Real.one_lt_exp_iff.2 hx
    linarith
  have hsqlt : (x * Real.exp (x / 2)) ^ 2 < (Real.exp x - 1) ^ 2 :=
    pow_lt_pow_left₀ hprod hpx.le (by norm_num)
  have hnum : (x * Real.exp (x / 2)) ^ 2 = x ^ 2 * Real.exp x := by
    nlinarith [hsq]
  have hden : 0 < (Real.exp x - 1) ^ 2 := by positivity
  unfold einsteinFactor
  rw [div_lt_one hden, ← hnum]
  exact hsqlt

/-- As `x` tends to zero from above the Einstein factor tends to one. -/
private theorem einsteinFactor_tendsto_zero :
    Tendsto einsteinFactor (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hd : HasDerivAt (fun x : ℝ => Real.exp x) 1 0 := by
    simpa using Real.hasDerivAt_exp (x := (0 : ℝ))
  have hslope : Tendsto (fun x : ℝ => (Real.exp x - 1) / x) (𝓝[≠] (0 : ℝ)) (𝓝 1) :=
    Tendsto.congr (fun y => by rw [slope_def_module]; simp [div_eq_mul_inv, mul_comm])
      hd.tendsto_slope
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono _ (fun x hx => ne_of_gt hx)
  have h : Tendsto (fun x : ℝ => (Real.exp x - 1) / x) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    hslope.mono_left hle
  have hinv : Tendsto (fun x : ℝ => ((Real.exp x - 1) / x)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using Tendsto.inv₀ h one_ne_zero
  have hsq : Tendsto (fun x : ℝ => ((Real.exp x - 1) / x)⁻¹ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using Tendsto.pow hinv 2
  have hexp : Tendsto (fun x : ℝ => Real.exp x) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using (Real.continuous_exp.tendsto 0).mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun x : ℝ => ((Real.exp x - 1) / x)⁻¹ ^ 2 * Real.exp x)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using Tendsto.mul hsq hexp
  refine Tendsto.congr' ?_ hprod
  filter_upwards [self_mem_nhdsWithin] with x hx
  have he : Real.exp x - 1 ≠ 0 := by
    have : 1 < Real.exp x := Real.one_lt_exp_iff.2 hx
    linarith
  unfold einsteinFactor
  field_simp

/-- Rewriting of the Einstein factor with a numerator that decays and a factor that
tends to one as `x` grows. -/
private theorem einsteinFactor_alt {x : ℝ} (hx : 0 < x) :
    einsteinFactor x = x ^ 2 * Real.exp (-x) * ((1 - Real.exp (-x))⁻¹) ^ 2 := by
  have hexp : Real.exp x = (Real.exp (-x))⁻¹ := by
    rw [Real.exp_neg, inv_inv]
  have hne1 : (1 : ℝ) - Real.exp (-x) ≠ 0 := by
    intro h
    have h1 : Real.exp (-x) = 1 := by linarith
    have h2 : -x = 0 := Real.exp_injective (by rw [h1]; simp)
    linarith
  have hu : Real.exp (-x) ≠ 0 := (Real.exp_pos _).ne'
  unfold einsteinFactor
  rw [hexp]
  field_simp

/-- As `x` tends to infinity the Einstein factor tends to zero. -/
private theorem einsteinFactor_tendsto_atTop_zero : Tendsto einsteinFactor atTop (𝓝 0) := by
  have hnum : Tendsto (fun x : ℝ => x ^ 2 * Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have hz : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have hbase : Tendsto (fun x : ℝ => 1 - Real.exp (-x)) atTop (𝓝 1) := by
    simpa using Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ))) hz
  have hinv : Tendsto (fun x : ℝ => (1 - Real.exp (-x))⁻¹) atTop (𝓝 1) := by
    simpa using Tendsto.inv₀ hbase one_ne_zero
  have hsq : Tendsto (fun x : ℝ => ((1 - Real.exp (-x))⁻¹) ^ 2) atTop (𝓝 1) := by
    simpa using Tendsto.pow hinv 2
  have hprod : Tendsto (fun x : ℝ => x ^ 2 * Real.exp (-x) * ((1 - Real.exp (-x))⁻¹) ^ 2)
      atTop (𝓝 0) := by
    simpa using Tendsto.mul hnum hsq
  refine Tendsto.congr' ?_ hprod
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (einsteinFactor_alt hx).symm

private theorem modeHeatCapacity_pos {kB theta T : ℝ} (hk : 0 < kB) (hθ : 0 < theta)
    (hT : 0 < T) : 0 < modeHeatCapacity kB theta T := by
  rw [modeHeatCapacity_eq_einsteinFactor]
  exact mul_pos hk (einsteinFactor_pos (div_pos hθ hT))

private theorem modeHeatCapacity_lt_classical {kB theta T : ℝ} (hk : 0 < kB) (hθ : 0 < theta)
    (hT : 0 < T) : modeHeatCapacity kB theta T < kB := by
  rw [modeHeatCapacity_eq_einsteinFactor]
  exact mul_lt_of_lt_one_right hk (einsteinFactor_lt_one (div_pos hθ hT))

private theorem modeHeatCapacity_zero (kB T : ℝ) : modeHeatCapacity kB 0 T = 0 := by
  simp [modeHeatCapacity]

private theorem tendsto_modeHeatCapacity {kB theta : ℝ} (hθ : 0 < theta) :
    Tendsto (fun T : ℝ => modeHeatCapacity kB theta T) atTop (𝓝 kB) := by
  have hratio : Tendsto (fun T : ℝ => theta / T) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa [div_eq_mul_inv] using Tendsto.const_mul theta tendsto_inv_atTop_zero
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT using div_pos hθ hT
  have hcomp : Tendsto (fun T : ℝ => einsteinFactor (theta / T)) atTop (𝓝 1) :=
    einsteinFactor_tendsto_zero.comp hratio
  have h := Tendsto.const_mul kB hcomp
  simpa [modeHeatCapacity_eq_einsteinFactor, mul_one] using h

private theorem tendsto_modeHeatCapacity_zero {kB theta : ℝ} (hθ : 0 < theta) :
    Tendsto (fun T : ℝ => modeHeatCapacity kB theta T) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hratio : Tendsto (fun T : ℝ => theta / T) (𝓝[>] (0 : ℝ)) atTop := by
    have h := Tendsto.const_mul_atTop (f := fun T : ℝ => T⁻¹) hθ tendsto_inv_nhdsGT_zero
    simpa [div_eq_mul_inv] using h
  have hcomp : Tendsto (fun T : ℝ => einsteinFactor (theta / T)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    einsteinFactor_tendsto_atTop_zero.comp hratio
  have h := Tendsto.const_mul kB hcomp
  simpa [modeHeatCapacity_eq_einsteinFactor, mul_zero] using h

/-! ## The Einstein crystal -/

/-- The Einstein heat capacity of a mole of three-dimensional oscillators stays strictly
below the Dulong-Petit value `3 R` at every finite temperature. -/
theorem molarEinstein_lt_dulongPetit {theta T : ℝ} (hθ : 0 < theta) (hT : 0 < T) :
    molarEinsteinHeatCapacity boltzmannConstant.value theta T < 3 * gasConstant.value := by
  have h := modeHeatCapacity_lt_classical boltzmannConstant_pos hθ hT
  have hpos : 0 < 3 * avogadroConstant.value := by
    have := avogadroConstant_pos
    linarith
  have hmul := mul_lt_mul_of_pos_left h hpos
  unfold molarEinsteinHeatCapacity einsteinHeatCapacity
  rw [gasConstant_value_eq]
  nlinarith [hmul]

/-- The Einstein heat capacity of a mole of oscillators tends to `3 R` as the temperature
grows without bound: the classical value is the high-temperature limit. -/
theorem molarEinstein_tendsto_dulongPetit (theta : ℝ) (hθ : 0 < theta) :
    Tendsto (fun T => molarEinsteinHeatCapacity boltzmannConstant.value theta T)
      atTop (𝓝 (3 * gasConstant.value)) := by
  have h := Tendsto.const_mul (3 * avogadroConstant.value)
    (tendsto_modeHeatCapacity (kB := boltzmannConstant.value) hθ)
  have hlim : (3 * avogadroConstant.value) * boltzmannConstant.value = 3 * gasConstant.value := by
    rw [gasConstant_value_eq]
    ring
  rw [hlim] at h
  simpa [molarEinsteinHeatCapacity, einsteinHeatCapacity] using h

/-- The Einstein heat capacity vanishes as the temperature tends to zero from above: the
quantum modes freeze out and the classical law fails. -/
theorem molarEinstein_tendsto_zero (theta : ℝ) (hθ : 0 < theta) :
    Tendsto (fun T => molarEinsteinHeatCapacity boltzmannConstant.value theta T)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := Tendsto.const_mul (3 * avogadroConstant.value)
    (tendsto_modeHeatCapacity_zero (kB := boltzmannConstant.value) hθ)
  simpa [molarEinsteinHeatCapacity, einsteinHeatCapacity, mul_zero] using h

/-! ## A finite three-branch phonon spectrum -/

/-- A finite phonon spectrum with three branches stays strictly below the Dulong-Petit
value at every finite temperature: each branch contributes less than its classical
share `N_A k_B`. -/
theorem molarPhonon_lt_dulongPetit {theta : Fin 3 → ℝ} (hθ : ∀ i, 0 < theta i) {T : ℝ}
    (hT : 0 < T) :
    molarPhononHeatCapacity boltzmannConstant.value theta T < 3 * gasConstant.value := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      avogadroConstant.value * modeHeatCapacity boltzmannConstant.value (theta i) T <
        avogadroConstant.value * boltzmannConstant.value := fun i _ =>
    mul_lt_mul_of_pos_left
      (modeHeatCapacity_lt_classical boltzmannConstant_pos (hθ i) hT) avogadroConstant_pos
  have hsum := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin 3)) hterm
  have hval : (∑ _i : Fin 3, avogadroConstant.value * boltzmannConstant.value) =
      3 * gasConstant.value := by
    rw [gasConstant_value_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num
  unfold molarPhononHeatCapacity
  calc ∑ i, avogadroConstant.value * modeHeatCapacity boltzmannConstant.value (theta i) T
      < ∑ _i : Fin 3, avogadroConstant.value * boltzmannConstant.value := hsum
    _ = 3 * gasConstant.value := hval

/-- A finite phonon spectrum with three branches has the Dulong-Petit value as its
high-temperature limit, so both the Einstein and the Debye picture share the classical
limit `3 R`. -/
theorem molarPhonon_tendsto_dulongPetit {theta : Fin 3 → ℝ} (hθ : ∀ i, 0 < theta i) :
    Tendsto (fun T => molarPhononHeatCapacity boltzmannConstant.value theta T)
      atTop (𝓝 (3 * gasConstant.value)) := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      Tendsto (fun T => avogadroConstant.value * modeHeatCapacity boltzmannConstant.value
        (theta i) T) atTop (𝓝 (avogadroConstant.value * boltzmannConstant.value)) :=
    fun i _ => Tendsto.const_mul avogadroConstant.value
      (tendsto_modeHeatCapacity (kB := boltzmannConstant.value) (hθ i))
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) hterm
  have hval : (∑ _i ∈ (Finset.univ : Finset (Fin 3)),
      avogadroConstant.value * boltzmannConstant.value) = 3 * gasConstant.value := by
    rw [gasConstant_value_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num
  rw [hval] at hsum
  simpa [molarPhononHeatCapacity] using hsum

/-- A finite phonon spectrum with three branches vanishes as the temperature tends to zero
from above, so the low-temperature freezing is a property of the spectrum and not of the
Einstein approximation alone. -/
theorem molarPhonon_tendsto_zero {theta : Fin 3 → ℝ} (hθ : ∀ i, 0 < theta i) :
    Tendsto (fun T => molarPhononHeatCapacity boltzmannConstant.value theta T)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      Tendsto (fun T => avogadroConstant.value * modeHeatCapacity boltzmannConstant.value
        (theta i) T) (𝓝[>] (0 : ℝ)) (𝓝 (avogadroConstant.value * 0)) :=
    fun i _ => Tendsto.const_mul avogadroConstant.value
      (tendsto_modeHeatCapacity_zero (kB := boltzmannConstant.value) (hθ i))
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) hterm
  simpa [molarPhononHeatCapacity, mul_zero] using hsum

/-! ## The Debye spectrum -/

private theorem debyeDensity_nonneg {n thetaD theta : ℝ} (hn : 0 ≤ n) (hD : 0 < thetaD) :
    0 ≤ debyeDensity n thetaD theta := by
  unfold debyeDensity
  have hnum : 0 ≤ 9 * n * theta ^ 2 := by positivity
  have hden : 0 < thetaD ^ 3 := by positivity
  exact div_nonneg hnum hden.le

private theorem continuous_debyeDensity (n thetaD : ℝ) :
    Continuous (fun theta => debyeDensity n thetaD theta) := by
  unfold debyeDensity
  fun_prop

/-- The Debye density integrates to `3 n` over `[0, thetaD]`. -/
private theorem debyeDensity_integral {n thetaD : ℝ} (hD : 0 < thetaD) :
    (∫ theta in (0 : ℝ)..thetaD, debyeDensity n thetaD theta) = 3 * n := by
  have hpow : (∫ theta in (0 : ℝ)..thetaD, theta ^ 2) = thetaD ^ 3 / 3 := by
    rw [integral_pow]
    norm_num
  have hconst : (∫ theta in (0 : ℝ)..thetaD, debyeDensity n thetaD theta) =
      (9 * n / thetaD ^ 3) * ∫ theta in (0 : ℝ)..thetaD, theta ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext theta
    unfold debyeDensity
    ring
  rw [hconst, hpow]
  have hDne : thetaD ≠ 0 := ne_of_gt hD
  field_simp
  ring

private theorem measurable_modeHeatCapacity (kB T : ℝ) :
    Measurable (fun theta => modeHeatCapacity kB theta T) := by
  unfold modeHeatCapacity
  measurability

private theorem measurable_debyeIntegrand (kB thetaD T : ℝ) :
    Measurable (fun theta =>
      debyeDensity avogadroConstant.value thetaD theta * modeHeatCapacity kB theta T) :=
  (continuous_debyeDensity _ _).measurable.mul (measurable_modeHeatCapacity kB T)

private theorem continuousAt_modeHeatCapacity {kB T : ℝ} (hT : 0 < T) {theta0 : ℝ}
    (h0 : 0 < theta0) : ContinuousAt (fun theta => modeHeatCapacity kB theta T) theta0 := by
  unfold modeHeatCapacity
  have hden : Real.exp (theta0 / T) - 1 ≠ 0 := by
    have h1 : 1 < Real.exp (theta0 / T) := Real.one_lt_exp_iff.mpr (div_pos h0 hT)
    linarith
  have hratio : ContinuousAt (fun theta : ℝ => theta / T) theta0 := by fun_prop
  have hexp : ContinuousAt (fun theta : ℝ => Real.exp (theta / T)) theta0 :=
    Real.continuous_exp.continuousAt.comp hratio
  have hdencont : ContinuousAt (fun theta : ℝ => Real.exp (theta / T) - 1) theta0 :=
    hexp.sub continuousAt_const
  have hinv : ContinuousAt (fun theta : ℝ => (Real.exp (theta / T) - 1)⁻¹) theta0 :=
    hdencont.inv₀ hden
  have hpow : ContinuousAt (fun theta : ℝ => (theta / T) ^ 2) theta0 := hratio.pow 2
  have hden2 : ContinuousAt (fun theta : ℝ => (Real.exp (theta / T) - 1) ^ 2) theta0 :=
    hdencont.pow 2
  exact (((continuousAt_const.mul hpow).mul hexp).div hden2 (by positivity))

private theorem continuousWithinAt_debyeIntegrand_zero {kB thetaD T : ℝ} (hk : 0 < kB)
    (hD : 0 < thetaD) (hT : 0 < T) :
    ContinuousWithinAt
      (fun theta => debyeDensity avogadroConstant.value thetaD theta * modeHeatCapacity kB theta T)
      (Set.Icc 0 thetaD) 0 := by
  rw [ContinuousWithinAt]
  have hval : debyeDensity avogadroConstant.value thetaD 0 * modeHeatCapacity kB 0 T = 0 := by
    simp [debyeDensity, modeHeatCapacity]
  rw [hval, tendsto_zero_iff_norm_tendsto_zero]
  have hboundlim : Tendsto (fun theta =>
      debyeDensity avogadroConstant.value thetaD theta * kB) (𝓝[Set.Icc 0 thetaD] 0) (𝓝 0) := by
    have hc : Tendsto (fun theta => debyeDensity avogadroConstant.value thetaD theta * kB)
        (𝓝 0) (𝓝 (debyeDensity avogadroConstant.value thetaD 0 * kB)) :=
      ((continuous_debyeDensity _ _).continuousAt.mul continuousAt_const).tendsto
    have hzero : debyeDensity avogadroConstant.value thetaD 0 * kB = 0 := by
      simp [debyeDensity]
    rw [hzero] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hboundlim
  filter_upwards [self_mem_nhdsWithin] with theta htheta
  rcases eq_or_lt_of_le htheta.1 with h0 | hpos
  · subst h0
    simp [debyeDensity, modeHeatCapacity]
  · have hClt := modeHeatCapacity_lt_classical hk hpos hT
    have hCpos := modeHeatCapacity_pos hk hpos hT
    have hg : 0 ≤ debyeDensity avogadroConstant.value thetaD theta :=
      debyeDensity_nonneg avogadroConstant_pos.le hD
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hg hCpos.le)]
    exact mul_le_mul_of_nonneg_left hClt.le hg

private theorem continuousOn_debyeIntegrand {kB thetaD T : ℝ} (hk : 0 < kB) (hD : 0 < thetaD)
    (hT : 0 < T) :
    ContinuousOn
      (fun theta => debyeDensity avogadroConstant.value thetaD theta * modeHeatCapacity kB theta T)
      (Set.Icc 0 thetaD) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with h0 | hx0
  · subst h0
    exact continuousWithinAt_debyeIntegrand_zero hk hD hT
  · exact ((continuous_debyeDensity _ _).continuousAt.mul
      (continuousAt_modeHeatCapacity hT hx0)).continuousWithinAt

/-- The Debye molar heat capacity is strictly below the Dulong-Petit value `3 R` at every
positive temperature: the weighted integral of the strictly sub-classical mode heat
capacity cannot reach its classical value. -/
theorem debyeMolarHeatCapacity_lt_dulongPetit {thetaD T : ℝ} (hD : 0 < thetaD) (hT : 0 < T) :
    debyeMolarHeatCapacity boltzmannConstant.value thetaD T < 3 * gasConstant.value := by
  have hk := boltzmannConstant_pos
  have hbound : ContinuousOn (fun theta =>
      debyeDensity avogadroConstant.value thetaD theta * boltzmannConstant.value)
      (Set.Icc 0 thetaD) :=
    ((continuous_debyeDensity _ _).mul continuous_const).continuousOn
  have hR : (∫ theta in (0 : ℝ)..thetaD,
      debyeDensity avogadroConstant.value thetaD theta * boltzmannConstant.value) =
      3 * gasConstant.value := by
    rw [intervalIntegral.integral_mul_const, debyeDensity_integral hD, gasConstant_value_eq]
    ring
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hD
    (continuousOn_debyeIntegrand hk hD hT) hbound (f := fun theta =>
      debyeDensity avogadroConstant.value thetaD theta * modeHeatCapacity
        boltzmannConstant.value theta T)
    (g := fun theta => debyeDensity avogadroConstant.value thetaD theta * boltzmannConstant.value)
    (fun theta htheta => mul_le_mul_of_nonneg_left
      (modeHeatCapacity_lt_classical hk htheta.1 hT).le
      (debyeDensity_nonneg avogadroConstant_pos.le hD))
    ⟨thetaD / 2, ⟨by linarith, by linarith⟩, by
      have hg : 0 < debyeDensity avogadroConstant.value thetaD (thetaD / 2) := by
        unfold debyeDensity
        have hNA := avogadroConstant_pos
        have hnum : 0 < 9 * avogadroConstant.value * (thetaD / 2) ^ 2 := by positivity
        exact div_pos hnum (by positivity)
      exact mul_lt_mul_of_pos_left
        (modeHeatCapacity_lt_classical hk (by linarith) hT) hg⟩
  rw [hR] at hlt
  simpa [debyeMolarHeatCapacity] using hlt

/-- The Debye molar heat capacity tends to `3 R` at high temperature: dominated convergence
with control function `debyeDensity N_A thetaD theta * k_B`. -/
theorem debyeMolarHeatCapacity_tendsto_dulongPetit {thetaD : ℝ} (hD : 0 < thetaD) :
    Tendsto (fun T => debyeMolarHeatCapacity boltzmannConstant.value thetaD T)
      atTop (𝓝 (3 * gasConstant.value)) := by
  have hk := boltzmannConstant_pos
  have hR : (∫ theta in (0 : ℝ)..thetaD,
      debyeDensity avogadroConstant.value thetaD theta * boltzmannConstant.value) =
      3 * gasConstant.value := by
    rw [intervalIntegral.integral_mul_const, debyeDensity_integral hD, gasConstant_value_eq]
    ring
  have hlim := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := (0 : ℝ)) (b := thetaD) (l := atTop)
    (f := fun theta => debyeDensity avogadroConstant.value thetaD theta * boltzmannConstant.value)
    (bound := fun theta =>
      debyeDensity avogadroConstant.value thetaD theta * boltzmannConstant.value)
    (F := fun T theta =>
      debyeDensity avogadroConstant.value thetaD theta * modeHeatCapacity
        boltzmannConstant.value theta T)
    (Eventually.of_forall fun T => (measurable_debyeIntegrand _ _ T).aestronglyMeasurable.restrict)
    (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      exact Eventually.of_forall fun theta htheta => by
        have hθ : 0 < theta := (Set.uIoc_of_le hD.le ▸ htheta).1
        have hClt := modeHeatCapacity_lt_classical hk hθ hT
        have hCpos := modeHeatCapacity_pos hk hθ hT
        have hg : 0 ≤ debyeDensity avogadroConstant.value thetaD theta :=
          debyeDensity_nonneg avogadroConstant_pos.le hD
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hg hCpos.le)]
        exact mul_le_mul_of_nonneg_left hClt.le hg)
    (((continuous_debyeDensity _ _).mul continuous_const).intervalIntegrable _ _)
    (by
      exact Eventually.of_forall fun theta htheta => by
        have hθ : 0 < theta := (Set.uIoc_of_le hD.le ▸ htheta).1
        simpa using (tendsto_modeHeatCapacity (kB := boltzmannConstant.value) hθ).const_mul
          (debyeDensity avogadroConstant.value thetaD theta))
  rw [hR] at hlim
  simpa [debyeMolarHeatCapacity] using hlim

/-- The Debye molar heat capacity tends to zero as the temperature tends to zero from above:
dominated convergence with the same control function as the high-temperature limit. -/
theorem debyeMolarHeatCapacity_tendsto_zero {thetaD : ℝ} (hD : 0 < thetaD) :
    Tendsto (fun T => debyeMolarHeatCapacity boltzmannConstant.value thetaD T)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hk := boltzmannConstant_pos
  have hlim := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := (0 : ℝ)) (b := thetaD) (l := 𝓝[>] (0 : ℝ))
    (f := fun _ => (0 : ℝ))
    (bound := fun theta =>
      debyeDensity avogadroConstant.value thetaD theta * boltzmannConstant.value)
    (F := fun T theta =>
      debyeDensity avogadroConstant.value thetaD theta * modeHeatCapacity
        boltzmannConstant.value theta T)
    (Eventually.of_forall fun T => (measurable_debyeIntegrand _ _ T).aestronglyMeasurable.restrict)
    (by
      filter_upwards [self_mem_nhdsWithin] with T hT
      exact Eventually.of_forall fun theta htheta => by
        have hθ : 0 < theta := (Set.uIoc_of_le hD.le ▸ htheta).1
        have hClt := modeHeatCapacity_lt_classical hk hθ hT
        have hCpos := modeHeatCapacity_pos hk hθ hT
        have hg : 0 ≤ debyeDensity avogadroConstant.value thetaD theta :=
          debyeDensity_nonneg avogadroConstant_pos.le hD
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hg hCpos.le)]
        exact mul_le_mul_of_nonneg_left hClt.le hg)
    (((continuous_debyeDensity _ _).mul continuous_const).intervalIntegrable _ _)
    (by
      exact Eventually.of_forall fun theta htheta => by
        have hθ : 0 < theta := (Set.uIoc_of_le hD.le ▸ htheta).1
        simpa using (tendsto_modeHeatCapacity_zero (kB := boltzmannConstant.value) hθ).const_mul
          (debyeDensity avogadroConstant.value thetaD theta))
  simpa [debyeMolarHeatCapacity] using hlim

/-! ## The model assumptions -/

/-- The assumptions are satisfiable: one atom, unit constants, unit temperature. -/
private def sampleModel : ModelAssumptions where
  atoms := 1
  atoms_pos := one_pos
  kB := 1
  kB_pos := one_pos
  theta := 1
  theta_pos := one_pos
  T := 1
  T_pos := one_pos

/-- The model assumptions jointly give the classical energy `3 N k_B T` of the sample, its
strict positivity, its temperature derivative `3 N k_B`, the quantum heat capacity below
the classical value `3 N_A k_B`, and a positive Einstein factor at the working
temperature. Every field of the structure is consumed. -/
theorem modelAssumptions_bridge (M : ModelAssumptions) :
    classicalEnergy M.atoms M.kB M.T = 3 * M.atoms * M.kB * M.T ∧
      0 < classicalEnergy M.atoms M.kB M.T ∧
      HasDerivAt (fun s : ℝ => classicalEnergy M.atoms M.kB s) (3 * M.atoms * M.kB) M.T ∧
      molarEinsteinHeatCapacity M.kB M.theta M.T < 3 * avogadroConstant.value * M.kB ∧
      0 < einsteinFactor (M.theta / M.T) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold classicalEnergy
    rw [oscillatorEnergy_eq M.kB_pos M.T_pos]
    ring
  · unfold classicalEnergy
    rw [oscillatorEnergy_eq M.kB_pos M.T_pos]
    have := M.atoms_pos
    have := M.kB_pos
    have := M.T_pos
    positivity
  · have hlin : HasDerivAt (fun s : ℝ => 3 * M.atoms * M.kB * s)
        (3 * M.atoms * M.kB) M.T := by
      simpa using HasDerivAt.const_mul (3 * M.atoms * M.kB) (hasDerivAt_id M.T)
    refine HasDerivAt.congr_of_eventuallyEq hlin ?_
    filter_upwards [lt_mem_nhds M.T_pos] with s hs
    unfold classicalEnergy
    rw [oscillatorEnergy_eq M.kB_pos hs]
    ring
  · have h := modeHeatCapacity_lt_classical M.kB_pos M.theta_pos M.T_pos
    have hpos : 0 < 3 * avogadroConstant.value := by
      have := avogadroConstant_pos
      linarith
    have hmul := mul_lt_mul_of_pos_left h hpos
    unfold molarEinsteinHeatCapacity einsteinHeatCapacity
    nlinarith [hmul]
  · exact einsteinFactor_pos (div_pos M.theta_pos M.T_pos)

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨sampleModel⟩

end ChemPaperLib.MaterialsAndSolidState.DulongPetit
