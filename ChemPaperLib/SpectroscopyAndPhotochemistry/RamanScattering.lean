import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecificLimits.Normed
import ChemPaperLib.SpectroscopyAndPhotochemistry.VibrationalNormalModes

/-!
# Raman scattering, Stokes-anti-Stokes ratio and polarizability selection rule

We treat a single harmonic normal coordinate in the nonresonant Placzek approximation.
Polarizabilities and dipoles are components in a fixed polarization channel. Intensities
are in common units with the squared transition prefactor divided out for an active mode.
The frequency-corrected line strengths and radiated powers are distinguished explicitly.

## ModelAssumptions

The thermal model has positive ℏ, mode frequency and Boltzmann constant. Thermal
theorems require positive absolute temperature. The radiated-power ratio also requires
an incident frequency above the vibrational frequency so the Stokes photon has positive energy.

Reference: D. A. Long, *The Raman Effect: A Unified Treatment of the Theory of Raman
Scattering by Molecules* (2002), Ch. 3–4; catalog entry CAT-SPEC-010.
-/

namespace ChemPaperLib.SpectroscopyAndPhotochemistry.RamanScattering

noncomputable section

open Real Filter VibrationalNormalModes
open scoped Topology Matrix

def levelEnergy (ℏ ω : ℝ) (v : ℕ) : ℝ := ℏ * ω * (v + 1 / 2)

def EnergyConserved (ℏ ω laser scattered : ℝ) (initial final : ℕ) : Prop :=
  ℏ * laser + levelEnergy ℏ ω initial = ℏ * scattered + levelEnergy ℏ ω final

private theorem frequency_iff {ℏ ω laser scattered : ℝ} (hh : 0 < ℏ) (i f : ℕ) :
    EnergyConserved ℏ ω laser scattered i f ↔ scattered = laser + ω * ((i : ℝ) - f) := by
  unfold EnergyConserved levelEnergy
  constructor
  · intro h
    apply mul_left_cancel₀ hh.ne'
    linear_combination -h
  · intro h
    rw [h]
    ring

theorem stokes_frequency {ℏ ω laser scattered : ℝ} (hh : 0 < ℏ) (v : ℕ) :
    EnergyConserved ℏ ω laser scattered v (v + 1) ↔ scattered = laser - ω := by
  rw [frequency_iff hh]
  push_cast
  ring_nf

theorem antiStokes_frequency {ℏ ω laser scattered : ℝ} (hh : 0 < ℏ) (v : ℕ) :
    EnergyConserved ℏ ω laser scattered (v + 1) v ↔ scattered = laser + ω := by
  rw [frequency_iff hh]
  push_cast
  ring_nf

theorem rayleigh_frequency {ℏ ω laser scattered : ℝ} (hh : 0 < ℏ) (v : ℕ) :
    EnergyConserved ℏ ω laser scattered v v ↔ scattered = laser := by simp [frequency_iff hh]

/-- Either member of the adjacent-level pair gives the same absolute angular-frequency shift. -/
theorem raman_shift {ℏ ω laser scattered : ℝ} (hh : 0 < ℏ) (hω : 0 ≤ ω) {v : ℕ}
    (h : EnergyConserved ℏ ω laser scattered v (v + 1) ∨
      EnergyConserved ℏ ω laser scattered (v + 1) v) : |scattered - laser| = ω := by
  rcases h with hs | ha
  · rw [(stokes_frequency hh v).mp hs, sub_sub_cancel_left, abs_neg, abs_of_nonneg hω]
  · rw [(antiStokes_frequency hh v).mp ha, add_sub_cancel_left, abs_of_nonneg hω]

/-- The lasers may be different and either transition may be on either branch. -/
theorem shift_independent_of_laser {ℏ ω l₁ l₂ s₁ s₂ : ℝ} (hh : 0 < ℏ) (hω : 0 ≤ ω)
    {v w : ℕ}
    (h₁ : EnergyConserved ℏ ω l₁ s₁ v (v + 1) ∨ EnergyConserved ℏ ω l₁ s₁ (v + 1) v)
    (h₂ : EnergyConserved ℏ ω l₂ s₂ w (w + 1) ∨ EnergyConserved ℏ ω l₂ s₂ (w + 1) w) :
    |s₁ - l₁| = |s₂ - l₂| := (raman_shift hh hω h₁).trans (raman_shift hh hω h₂).symm

def wavenumber (c ω : ℝ) : ℝ := ω / (2 * π * c)

theorem stokes_wavenumber_shift {ℏ ω laser scattered : ℝ} (hh : 0 < ℏ) (c : ℝ) {v : ℕ}
    (h : EnergyConserved ℏ ω laser scattered v (v + 1)) :
    wavenumber c laser - wavenumber c scattered = wavenumber c ω := by
  rw [(stokes_frequency hh v).mp h]
  unfold wavenumber
  ring

/-- For a mass-normalized eigenmode the measured squared shift equals the force
quadratic form evaluated on its actual displacement vector. -/
theorem normal_mode_shift_sq {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℝ}
    (hm : ∀ i, 0 < m i) {F : Matrix ι ι ℝ} (hF : F.PosSemidef) (k : ι)
    {ℏ laser scattered : ℝ} (hh : 0 < ℏ) {v : ℕ}
    (h : EnergyConserved ℏ (√(normalEigenvalue m hF.isHermitian k)) laser scattered v (v + 1) ∨
      EnergyConserved ℏ (√(normalEigenvalue m hF.isHermitian k)) laser scattered (v + 1) v) :
    |scattered - laser| ^ 2 =
      normalBasis hm hF.isHermitian k ⬝ᵥ (F *ᵥ normalBasis hm hF.isHermitian k) := by
  have hk := generalized_eigenvalue_nonneg hm hF ((normalBasis hm hF.isHermitian).ne_zero k)
    (normalBasis_generalized hm hF.isHermitian k)
  simp [raman_shift hh (sqrt_nonneg _) h, sq_sqrt hk, normalBasis_force_orthogonal]

/-- First Taylor polynomial of a scalar polarizability component in a normal coordinate. -/
def placzek (α : ℝ → ℝ) (Q : ℝ) : ℝ := α 0 + deriv α 0 * Q

/-- The discarded polarizability remainder is of smaller order than the displacement. -/
theorem placzek_remainder (α : ℝ → ℝ) (hα : DifferentiableAt ℝ α 0) :
    (fun Q => α Q - placzek α Q) =o[𝓝 0] (fun Q : ℝ => Q) := by
  simpa [placzek, sub_add_eq_sub_sub, mul_comm] using hα.hasDerivAt.isLittleO

theorem induced_dipole_sidebands (α : ℝ → ℝ) (Q₀ E₀ laser ω t : ℝ) :
    placzek α (Q₀ * cos (ω * t)) * (E₀ * cos (laser * t)) =
      α 0 * E₀ * cos (laser * t) + (1 / 2) * deriv α 0 * Q₀ * E₀ *
        (cos ((laser - ω) * t) + cos ((laser + ω) * t)) := by
  rw [sub_mul, add_mul, ← two_mul_cos_mul_cos]
  unfold placzek
  ring

/-- Both classical sidebands have this coefficient when the field and vibration are present. -/
theorem sideband_nonzero_iff (α : ℝ → ℝ) {Q₀ E₀ : ℝ} (hQ : Q₀ ≠ 0) (hE : E₀ ≠ 0) :
    (1 / 2 : ℝ) * deriv α 0 * Q₀ * E₀ ≠ 0 ↔ deriv α 0 ≠ 0 := by
  simp [hQ, hE]

/-- Number-state components in the orthonormal oscillator basis. -/
def ket (v j : ℕ) : ℝ := if j = v then 1 else 0

/-- Component j of Q|v⟩ from the creation and annihilation actions.
The zero-point displacement q is positive (in unit modal mass, q = √(ℏ/(2ω))). -/
def coordinateElement (q : ℝ) (j v : ℕ) : ℝ :=
  q * (√((v : ℝ) + 1) * ket (v + 1) j + √(v : ℝ) * ket (v - 1) j)

def polarizabilityElement (α : ℝ → ℝ) (q : ℝ) (j v : ℕ) : ℝ :=
  α 0 * ket v j + deriv α 0 * coordinateElement q j v

theorem adjacent_coordinate_elements (q : ℝ) (v : ℕ) :
    coordinateElement q (v + 1) v = q * √((v : ℝ) + 1) ∧
    coordinateElement q v (v + 1) = q * √((v : ℝ) + 1) := by
  simp [coordinateElement, ket, show v + 1 ≠ v - 1 by omega, show v ≠ v + 1 + 1 by omega]

theorem adjacent_polarizability_elements (α : ℝ → ℝ) (q : ℝ) (v : ℕ) :
    polarizabilityElement α q (v + 1) v = deriv α 0 * coordinateElement q (v + 1) v ∧
    polarizabilityElement α q v (v + 1) = deriv α 0 * coordinateElement q v (v + 1) := by
  simp [polarizabilityElement, ket]

theorem raman_active_iff (α : ℝ → ℝ) {q : ℝ} (hq : 0 < q) (v : ℕ) :
    (polarizabilityElement α q (v + 1) v ≠ 0 ↔ deriv α 0 ≠ 0) ∧
    (polarizabilityElement α q v (v + 1) ≠ 0 ↔ deriv α 0 ≠ 0) := by
  obtain ⟨hu, hd⟩ := adjacent_polarizability_elements α q v
  obtain ⟨hQ, hQ'⟩ := adjacent_coordinate_elements q v
  have h : q * √((v : ℝ) + 1) ≠ 0 := by positivity
  simp [hu, hd, hQ, hQ', h]

/-- The common squared optical amplitude supplies the v+1 line-strength weight. -/
theorem adjacent_line_strength (α : ℝ → ℝ) (q : ℝ) (v : ℕ) :
    polarizabilityElement α q (v + 1) v ^ 2 = (deriv α 0 * q) ^ 2 * (v + 1) ∧
    polarizabilityElement α q v (v + 1) ^ 2 = (deriv α 0 * q) ^ 2 * (v + 1) := by
  obtain ⟨hu, hd⟩ := adjacent_polarizability_elements α q v
  obtain ⟨hQ, hQ'⟩ := adjacent_coordinate_elements q v
  simp [hu, hd, hQ, hQ', mul_pow, sq_sqrt (by positivity : 0 ≤ (v : ℝ) + 1), mul_assoc]

/-- Inversion acts on a gerade and an ungerade coordinate by (g,u) ↦ (g,-u).
An even polarizability forbids Raman transitions along u. An odd dipole vanishes
along the entire g axis, so its IR derivative along g vanishes too. -/
theorem centrosymmetric_mutual_exclusion (α μ : ℝ → ℝ → ℝ)
    (hα : ∀ g u, α g (-u) = α g u) (hμ : ∀ g u, μ g (-u) = -μ g u) (q : ℝ) (v : ℕ) :
    deriv (α 0) 0 = 0 ∧ polarizabilityElement (α 0) q (v + 1) v = 0 ∧
      polarizabilityElement (α 0) q v (v + 1) = 0 ∧ deriv (fun g => μ g 0) 0 = 0 := by
  have he : (fun u => α 0 (-u)) = α 0 := funext (hα 0)
  have ha := deriv_comp_neg (α 0) (0 : ℝ)
  rw [he, neg_zero] at ha
  have hzero : deriv (α 0) 0 = 0 := by linarith
  have hm : (fun g => μ g 0) = fun _ => 0 := by
    funext g
    have h := hμ g 0
    rw [neg_zero] at h
    linarith
  obtain ⟨hu, hd⟩ := adjacent_polarizability_elements (α 0) q v
  simp [hzero, hu, hd, hm]

/-- Thermal parameters of a positive-frequency harmonic normal mode. -/
structure ModelAssumptions where
  ℏ : ℝ
  ω : ℝ
  kB : ℝ
  hbar_pos : 0 < ℏ
  frequency_pos : 0 < ω
  boltzmann_pos : 0 < kB

variable (M : ModelAssumptions)

def thermalFactor (T : ℝ) : ℝ := exp (-(M.ℏ * M.ω) / (M.kB * T))

/-- Gibbs population relative to the ground-state energy, with harmonic normalization. -/
def population (T : ℝ) (v : ℕ) : ℝ :=
  (1 - thermalFactor M T) *
    exp (-(levelEnergy M.ℏ M.ω v - levelEnergy M.ℏ M.ω 0) / (M.kB * T))

theorem population_geometric (T : ℝ) (v : ℕ) :
    population M T v = (1 - thermalFactor M T) * thermalFactor M T ^ v := by
  unfold population thermalFactor
  rw [← exp_nat_mul]
  congr 2
  simp only [levelEnergy, Nat.cast_zero, zero_add]
  ring

private theorem factor_lt_one {T : ℝ} (hT : 0 < T) : thermalFactor M T < 1 :=
  exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos M.hbar_pos M.frequency_pos))
    (mul_pos M.boltzmann_pos hT))

private theorem factor_norm {T : ℝ} (hT : 0 < T) : ‖thermalFactor M T‖ < 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (show 0 < thermalFactor M T from exp_pos _)]
  exact factor_lt_one M hT

theorem population_normalized {T : ℝ} (hT : 0 < T) : ∑' v, population M T v = 1 := by
  simp_rw [population_geometric]
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (factor_norm M hT)]
  exact mul_inv_cancel₀ (sub_pos.mpr (factor_lt_one M hT)).ne'

private theorem population_pos {T : ℝ} (hT : 0 < T) (v : ℕ) : 0 < population M T v :=
  mul_pos (sub_pos.mpr (factor_lt_one M hT)) (exp_pos _)

private theorem population_succ (T : ℝ) (v : ℕ) :
    population M T (v + 1) = thermalFactor M T * population M T v := by
  rw [population_geometric, population_geometric, pow_succ]
  ring

theorem adjacent_population_ratio {T : ℝ} (hT : 0 < T) (v : ℕ) :
    population M T (v + 1) / population M T v = exp (-(M.ℏ * M.ω) / (M.kB * T)) := by
  rw [population_succ, mul_div_cancel_right₀ _ (population_pos M hT v).ne']
  rfl

/-- Integrated Stokes line strength in units of the common squared amplitude. -/
def stokesIntensity (T : ℝ) : ℝ := ∑' v : ℕ, ((v : ℝ) + 1) * population M T v

/-- The same oscillator pair is populated at its upper level for anti-Stokes scattering. -/
def antiStokesIntensity (T : ℝ) : ℝ := ∑' v : ℕ, ((v : ℝ) + 1) * population M T (v + 1)

private theorem stokes_summable {T : ℝ} (hT : 0 < T) :
    Summable (fun v : ℕ => ((v : ℝ) + 1) * population M T v) := by
  have hn := factor_norm M hT
  have hs := ((hasSum_coe_mul_geometric_of_norm_lt_one hn).summable.add
    (summable_geometric_of_norm_lt_one hn)).mul_left (1 - thermalFactor M T)
  apply hs.congr
  intro v
  rw [population_geometric]
  ring

theorem stokes_intensity_pos {T : ℝ} (hT : 0 < T) : 0 < stokesIntensity M T := by
  apply (stokes_summable M hT).tsum_pos (fun v => mul_nonneg (by positivity) (population_pos M hT v).le) 0
  simpa using population_pos M hT 0

private theorem antiStokes_eq_factor_mul (T : ℝ) :
    antiStokesIntensity M T = thermalFactor M T * stokesIntensity M T := by
  unfold antiStokesIntensity stokesIntensity
  rw [← tsum_mul_left]
  apply tsum_congr
  intro v
  rw [population_succ]
  ring

/-- KT2 for the full thermal sums over all initial levels. -/
theorem intensity_ratio {T : ℝ} (hT : 0 < T) :
    antiStokesIntensity M T / stokesIntensity M T = exp (-(M.ℏ * M.ω) / (M.kB * T)) := by
  rw [antiStokes_eq_factor_mul, mul_div_cancel_right₀ _ (stokes_intensity_pos M hT).ne']
  rfl

/-- The intensity ratio also follows directly for the population-weighted squared
matrix elements, with the common prefactor retained in both sums. -/
theorem matrix_element_intensity_ratio (α : ℝ → ℝ) {q T : ℝ} (hq : 0 < q)
    (hα : deriv α 0 ≠ 0) (hT : 0 < T) :
    (∑' v : ℕ, polarizabilityElement α q v (v + 1) ^ 2 * population M T (v + 1)) /
      (∑' v : ℕ, polarizabilityElement α q (v + 1) v ^ 2 * population M T v) =
      exp (-(M.ℏ * M.ω) / (M.kB * T)) := by
  simp_rw [(adjacent_line_strength α q _).2, (adjacent_line_strength α q _).1, mul_assoc,
    tsum_mul_left]
  exact (mul_div_mul_left _ _ (pow_ne_zero 2 (mul_ne_zero hα hq.ne'))).trans (intensity_ratio M hT)

theorem antiStokes_lt_stokes {T : ℝ} (hT : 0 < T) : antiStokesIntensity M T < stokesIntensity M T := by
  rw [antiStokes_eq_factor_mul]
  exact mul_lt_of_lt_one_left (stokes_intensity_pos M hT) (factor_lt_one M hT)

/-- Radiated dipole power carries the fourth power of the emitted frequency. -/
def radiatedIntensity (scattered strength : ℝ) : ℝ := scattered ^ 4 * strength

theorem radiated_intensity_ratio {T laser s a : ℝ} (hT : 0 < T) (hl : M.ω < laser) {v : ℕ}
    (hs : EnergyConserved M.ℏ M.ω laser s v (v + 1))
    (ha : EnergyConserved M.ℏ M.ω laser a (v + 1) v) :
    radiatedIntensity a (antiStokesIntensity M T) / radiatedIntensity s (stokesIntensity M T) =
      ((laser + M.ω) / (laser - M.ω)) ^ 4 * exp (-(M.ℏ * M.ω) / (M.kB * T)) := by
  rw [(stokes_frequency M.hbar_pos v).mp hs, (antiStokes_frequency M.hbar_pos v).mp ha,
    ← intensity_ratio M hT, radiatedIntensity, radiatedIntensity, div_pow]
  field_simp [(sub_pos.mpr hl).ne', (stokes_intensity_pos M hT).ne']

theorem intensity_ratio_strictMonoOn :
    StrictMonoOn (fun T => antiStokesIntensity M T / stokesIntensity M T) (Set.Ioi 0) := by
  intro T hT U hU hTU
  dsimp only
  rw [intensity_ratio M hT, intensity_ratio M hU, exp_lt_exp, neg_div, neg_div, neg_lt_neg_iff]
  exact div_lt_div_of_pos_left (mul_pos M.hbar_pos M.frequency_pos) (mul_pos M.boltzmann_pos hT)
    (mul_lt_mul_of_pos_left hTU M.boltzmann_pos)

theorem intensity_ratio_tendsto_zero :
    Tendsto (fun T => antiStokesIntensity M T / stokesIntensity M T) (𝓝[>] 0) (𝓝 0) := by
  have hθ := div_pos (mul_pos M.hbar_pos M.frequency_pos) M.boltzmann_pos
  have h := Real.tendsto_exp_atBot.comp
    (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (neg_lt_zero.mpr hθ))
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
  rw [intensity_ratio M hT]
  dsimp
  congr 1
  rw [div_mul_eq_div_div]
  ring

theorem intensity_ratio_tendsto_one :
    Tendsto (fun T => antiStokesIntensity M T / stokesIntensity M T) atTop (𝓝 1) := by
  have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (-(M.ℏ * M.ω) / M.kB)
  have he := (Real.continuous_exp.tendsto _).comp h
  rw [mul_zero, exp_zero] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [intensity_ratio M hT]
  dsimp
  congr 1
  rw [div_mul_eq_div_div]
  ring

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨1, 1, 1, one_pos, one_pos, one_pos⟩⟩

end ChemPaperLib.SpectroscopyAndPhotochemistry.RamanScattering
