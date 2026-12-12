import ChemPaperLib.PolymerAndSoftMatter.StokesEinstein
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic

/-!
# Sedimentation equilibrium of a dilute colloidal suspension

At sedimentation-diffusion equilibrium the downward drift flux of the particles balances the
upward diffusive flux. The drift mobility and the diffusion coefficient are those of the
Stokes sphere already formalised in `ChemPaperLib.PolymerAndSoftMatter.StokesEinstein`; the
Einstein relation `D = mobility * k_B T` turns the zero-flux condition into the profile ODE
`n' = -(Δm g / k_B T) n`, whose scale height is `H = k_B T / (Δm g)`.

The buoyant mass is `Δm = (ρ_p - ρ_f) V`, so `Δm g z / k_B T` is dimensionless and the
chemical potential is `μ = μ₀ + k_B T log(n / n_ref) + Δm g z`. On a discrete height
lattice, the free energy `Σ (k_B T n_i log(n_i / n_ref) + Δm g z_i n_i)` is minimised at
fixed total particle number by the exponential profile, and the Gibbs inequality
`u log(u/v) - u + v ≥ 0` makes the minimum unique. Particle interactions, polydispersity
and convective instability are excluded.
-/

namespace ChemPaperLib.PolymerAndSoftMatter.SedimentationEquilibrium

open Finset

noncomputable section

/-- Sedimentation data for a dilute suspension of Stokes spheres in a uniform field. -/
structure ModelAssumptions where
  n0 : ℝ
  n0_pos : 0 < n0
  kT : ℝ
  kT_pos : 0 < kT
  dm : ℝ
  dm_pos : 0 < dm
  g : ℝ
  g_pos : 0 < g
  eta : ℝ
  eta_pos : 0 < eta
  a : ℝ
  a_pos : 0 < a
  kappa : ℝ
  kappa_pos : 0 < kappa

/-- Number density at height `z` for sedimentation-diffusion equilibrium. -/
noncomputable def profile (n0 kT dm g z : ℝ) : ℝ := n0 * Real.exp (-(dm * g * z) / kT)

/-- Sedimentation scale height `k_B T / (Δm g)`. -/
noncomputable def scaleHeight (kT dm g : ℝ) : ℝ := kT / (dm * g)

/-- Chemical potential relative to a reference concentration, with the buoyant potential. -/
noncomputable def chemicalPotential (mu0 kT dm g nref z n : ℝ) : ℝ :=
  mu0 + kT * Real.log (n / nref) + dm * g * z

/-- Drift-diffusion flux: diffusive plus sedimentation contribution. -/
noncomputable def flux (D mu_mob dm g n dndz : ℝ) : ℝ :=
  -D * dndz - mu_mob * dm * g * n

/-- Mechanical mobility of the Stokes sphere. -/
noncomputable def stokesMobility (eta a : ℝ) : ℝ := StokesEinstein.mobility eta a

/-- Diffusion coefficient of the Stokes sphere, with `k_B` absorbed into `kT`. -/
noncomputable def stokesDiffusion (kT eta a kappa : ℝ) : ℝ :=
  StokesEinstein.diffusionCoefficient 1 kT eta a kappa

theorem profile_pos {n0 kT dm g z : ℝ} (hn : 0 < n0) :
    0 < profile n0 kT dm g z := by
  unfold profile
  positivity

theorem profile_mono_n0 {n0 n0' kT dm g z : ℝ} (h : n0 ≤ n0') :
    profile n0 kT dm g z ≤ profile n0' kT dm g z := by
  unfold profile
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

theorem profile_zero (n0 kT dm g : ℝ) : profile n0 kT dm g 0 = n0 := by
  simp [profile]

theorem profile_ratio (n0 kT dm g z₁ z₂ : ℝ) (hn : n0 ≠ 0) :
    profile n0 kT dm g z₂ / profile n0 kT dm g z₁ =
      Real.exp (-(dm * g * (z₂ - z₁)) / kT) := by
  unfold profile
  rw [mul_div_mul_left _ _ hn, ← Real.exp_sub]
  congr 1
  ring

theorem scaleHeight_pos {kT dm g : ℝ} (hkT : 0 < kT) (hdm : 0 < dm) (hg : 0 < g) :
    0 < scaleHeight kT dm g := by
  unfold scaleHeight
  positivity

theorem profile_at_scaleHeight (n0 kT dm g : ℝ) (hdm : 0 < dm) (hg : 0 < g) (hkT : 0 < kT) :
    profile n0 kT dm g (scaleHeight kT dm g) = n0 * Real.exp (-1) := by
  unfold profile scaleHeight
  have h : -(dm * g * (kT / (dm * g))) / kT = -1 := by
    field_simp
  rw [h]

theorem scaleHeight_strictAnti_mass {kT g : ℝ} (hkT : 0 < kT) (hg : 0 < g) :
    StrictAntiOn (fun dm => scaleHeight kT dm g) (Set.Ioi 0) := by
  intro m hm n _ hmn
  unfold scaleHeight
  have hm' : 0 < m := hm
  have h1 : m * g < n * g := by nlinarith
  exact div_lt_div_of_pos_left hkT (mul_pos hm' hg) h1

theorem scaleHeight_strictMono_temp {dm g : ℝ} (hdm : 0 < dm) (hg : 0 < g) :
    StrictMono (fun kT => scaleHeight kT dm g) := by
  intro a b hab
  unfold scaleHeight
  have h : 0 < dm * g := mul_pos hdm hg
  exact div_lt_div_of_pos_right hab h

theorem profile_uniform_of_neutral (n0 kT g z : ℝ) : profile n0 kT 0 g z = n0 := by
  unfold profile
  simp

theorem profile_hasDerivAt (n0 kT dm g z : ℝ) :
    HasDerivAt (profile n0 kT dm g) (-(dm * g / kT) * profile n0 kT dm g z) z := by
  have hlin : HasDerivAt (fun s : ℝ => -(dm * g * s) / kT) (-(dm * g) / kT) z := by
    have h1 : HasDerivAt (fun s : ℝ => dm * g * s) (dm * g) z := by
      have := (hasDerivAt_id z).const_mul (dm * g)
      simpa only [id_eq, mul_one] using this
    exact h1.neg.div_const kT
  have := hlin.exp.const_mul n0
  refine this.congr_deriv ?_
  unfold profile
  ring

theorem profile_zero_flux (n0 kT dm g z : ℝ) :
    deriv (profile n0 kT dm g) z + (dm * g / kT) * profile n0 kT dm g z = 0 := by
  rw [(profile_hasDerivAt n0 kT dm g z).deriv]
  ring

theorem chemicalPotential_const (mu0 n0 kT dm g nref z : ℝ) (hn : 0 < n0) (hnref : 0 < nref)
    (hkT : 0 < kT) :
    chemicalPotential mu0 kT dm g nref z (profile n0 kT dm g z) =
      mu0 + kT * Real.log (n0 / nref) := by
  unfold chemicalPotential profile
  rw [Real.log_div (mul_pos hn (Real.exp_pos _)).ne' hnref.ne',
    Real.log_mul hn.ne' (Real.exp_pos _).ne', Real.log_exp]
  field_simp
  rw [Real.log_div hn.ne' hnref.ne']
  ring

theorem profile_decay {n0 kT dm g z₁ z₂ : ℝ} (hn : 0 < n0) (hdm : 0 < dm) (hg : 0 < g)
    (hkT : 0 < kT) (hz : z₁ < z₂) : profile n0 kT dm g z₂ < profile n0 kT dm g z₁ := by
  unfold profile
  refine mul_lt_mul_of_pos_left ?_ hn
  refine Real.exp_lt_exp.mpr ?_
  rw [div_lt_div_iff_of_pos_right hkT, neg_lt_neg_iff]
  exact mul_lt_mul_of_pos_left hz (mul_pos hdm hg)

theorem half_height (n0 kT dm g : ℝ) (hdm : 0 < dm) (hg : 0 < g) (hkT : 0 < kT) :
    profile n0 kT dm g (scaleHeight kT dm g * Real.log 2) = n0 / 2 := by
  unfold profile scaleHeight
  have hcomp : -(dm * g * (kT / (dm * g) * Real.log 2)) / kT = -Real.log 2 := by
    field_simp
  rw [hcomp, Real.exp_neg, Real.exp_log (by norm_num)]
  ring

/-- Inserting the Einstein relation into the drift-diffusion flux shows that zero flux is
equivalent to the exponential profile ODE with scale height `kT / (dm g)`. -/
theorem driftDiffusion_zero_flux {kT dm g eta a kappa n dndz : ℝ} (hkT : 0 < kT)
    (hkappa : 0 < kappa) (heta : 0 < eta) (ha : 0 < a) :
    flux (stokesDiffusion kT eta a kappa) (stokesMobility eta a) dm g n dndz = 0 ↔
      dndz = -(dm * g / kT) * n := by
  have hein := StokesEinstein.einstein_relation (k := 1) (T := kT) (eta := eta) (a := a)
    (kappa := kappa) hkappa
  have hmob : stokesMobility eta a ≠ 0 := by
    unfold stokesMobility
    exact (StokesEinstein.mobility_pos heta ha).ne'
  unfold flux stokesDiffusion
  rw [hein]
  have hne : StokesEinstein.mobility eta a ≠ 0 := by
    simpa [stokesMobility] using hmob
  constructor
  · intro h
    have h1 : kT * dndz + dm * g * n = 0 := by
      have h2 : StokesEinstein.mobility eta a * (kT * dndz + dm * g * n) = 0 := by
        have hh := h
        simp only [stokesMobility] at hh
        linear_combination -hh
      exact (mul_eq_zero.mp h2).resolve_left hne
    field_simp
    linarith [h1]
  · intro h
    rw [h]
    field_simp [hne]
    simp only [stokesMobility]
    ring

/-- Discrete free energy on a height lattice. -/
noncomputable def freeEnergy (ι : Type*) [Fintype ι] (kT dm g nref : ℝ) (z n : ι → ℝ) : ℝ :=
  ∑ i, (kT * n i * Real.log (n i / nref) + dm * g * z i * n i)

/-- Discrete equilibrium profile with amplitude `C`. -/
noncomputable def eqProfile (ι : Type*) [Fintype ι] (C kT dm g : ℝ) (z : ι → ℝ) : ι → ℝ :=
  fun i => C * Real.exp (-(dm * g * z i) / kT)

theorem eqProfile_pos {ι : Type*} [Fintype ι] {C kT dm g : ℝ} {z : ι → ℝ} (hC : 0 < C)
    (i : ι) : 0 < eqProfile ι C kT dm g z i := by
  unfold eqProfile
  positivity

theorem log_eqProfile {ι : Type*} [Fintype ι] {C kT dm g : ℝ} {z : ι → ℝ} (hC : 0 < C)
    (i : ι) :
    Real.log (eqProfile ι C kT dm g z i) = Real.log C - dm * g * z i / kT := by
  unfold eqProfile
  rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- Pointwise decomposition of the free-energy difference. -/
theorem freeEnergy_term_sub {ι : Type*} [Fintype ι] {kT dm g nref C : ℝ} {z n : ι → ℝ}
    (hkT : 0 < kT) (hnref : 0 < nref) (hC : 0 < C) (hn : ∀ i, 0 < n i) (i : ι) :
    kT * n i * Real.log (n i / nref) + dm * g * z i * n i -
        (kT * eqProfile ι C kT dm g z i * Real.log (eqProfile ι C kT dm g z i / nref) +
          dm * g * z i * eqProfile ι C kT dm g z i) =
      kT * (n i * Real.log (n i / eqProfile ι C kT dm g z i)) +
        kT * (Real.log C - Real.log nref) *
          (n i - eqProfile ι C kT dm g z i) := by
  have he : 0 < eqProfile ι C kT dm g z i := eqProfile_pos hC i
  have hlog := log_eqProfile (C := C) (kT := kT) (dm := dm) (g := g) (z := z) hC i
  have hloge : Real.log (eqProfile ι C kT dm g z i / nref) =
      Real.log C - dm * g * z i / kT - Real.log nref := by
    rw [Real.log_div he.ne' hnref.ne', hlog]
  have hlogn : Real.log (n i / nref) = Real.log (n i) - Real.log nref :=
    Real.log_div (hn i).ne' hnref.ne'
  have hlogq : Real.log (n i / eqProfile ι C kT dm g z i) =
      Real.log (n i) - (Real.log C - dm * g * z i / kT) := by
    rw [Real.log_div (hn i).ne' he.ne', hlog]
  rw [hloge, hlogn, hlogq]
  field_simp
  ring

/-- The free-energy difference equals the thermal energy times the sum of Gibbs terms,
up to a term that vanishes at fixed total particle number. -/
theorem freeEnergy_diff {ι : Type*} [Fintype ι] {kT dm g nref C : ℝ} {z n : ι → ℝ}
    (hkT : 0 < kT) (hnref : 0 < nref) (hC : 0 < C) (hn : ∀ i, 0 < n i) :
    freeEnergy ι kT dm g nref z n - freeEnergy ι kT dm g nref z (eqProfile ι C kT dm g z) =
      kT * (∑ i, n i * Real.log (n i / eqProfile ι C kT dm g z i)) +
        kT * (Real.log C - Real.log nref) *
          ((∑ i, n i) - ∑ i, eqProfile ι C kT dm g z i) := by
  unfold freeEnergy
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun i _ => freeEnergy_term_sub hkT hnref hC hn i]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib]

/-- At fixed total particle number the free-energy difference is the thermal energy times
the sum of Gibbs terms. -/
theorem freeEnergy_sub_gibbs {ι : Type*} [Fintype ι] {kT dm g nref C : ℝ} {z n : ι → ℝ}
    (hkT : 0 < kT) (hnref : 0 < nref) (hC : 0 < C) (hn : ∀ i, 0 < n i)
    (hsum : ∑ i, n i = ∑ i, eqProfile ι C kT dm g z i) :
    freeEnergy ι kT dm g nref z n - freeEnergy ι kT dm g nref z (eqProfile ι C kT dm g z) =
      kT * ∑ i, (n i * Real.log (n i / eqProfile ι C kT dm g z i) - n i +
        eqProfile ι C kT dm g z i) := by
  rw [freeEnergy_diff hkT hnref hC hn, hsum]
  simp only [sub_self, mul_zero, add_zero]
  congr 1
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum]
  ring

/-- Gibbs inequality for positive `u` and `v`. -/
theorem gibbs_nonneg {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    0 ≤ u * Real.log (u / v) - u + v := by
  have h := Real.log_le_sub_one_of_pos (div_pos hv hu)
  have hinv : Real.log (u / v) = -Real.log (v / u) := by
    rw [← Real.log_inv, inv_div]
  rw [hinv]
  have hmul : u * Real.log (v / u) ≤ u * (v / u - 1) := mul_le_mul_of_nonneg_left h hu.le
  have hsimp : u * (v / u - 1) = v - u := by
    field_simp
  rw [hsimp] at hmul
  linarith

/-- Equality in the Gibbs inequality holds exactly when the two arguments agree. -/
theorem gibbs_eq_iff {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    u * Real.log (u / v) - u + v = 0 ↔ u = v := by
  constructor
  · intro h
    by_contra hne
    have hvne : v / u ≠ 1 := by
      intro hvu
      have : v = u := by
        field_simp at hvu
        linarith
      exact hne this.symm
    have hlt := Real.log_lt_sub_one_of_pos (div_pos hv hu) hvne
    have hinv : Real.log (u / v) = -Real.log (v / u) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv] at h
    have hmul : u * Real.log (v / u) < u * (v / u - 1) :=
      mul_lt_mul_of_pos_left hlt hu
    have hsimp : u * (v / u - 1) = v - u := by
      field_simp
    rw [hsimp] at hmul
    linarith
  · rintro rfl
    simp [div_self hv.ne']

/-- The exponential profile minimises the discrete free energy at fixed total particle
number. -/
theorem freeEnergy_ge {ι : Type*} [Fintype ι] {kT dm g nref C : ℝ} {z n : ι → ℝ}
    (hkT : 0 < kT) (hnref : 0 < nref) (hC : 0 < C) (hn : ∀ i, 0 < n i)
    (hsum : ∑ i, n i = ∑ i, eqProfile ι C kT dm g z i) :
    freeEnergy ι kT dm g nref z (eqProfile ι C kT dm g z) ≤
      freeEnergy ι kT dm g nref z n := by
  have hdiff := freeEnergy_sub_gibbs hkT hnref hC hn hsum
  have hnn : 0 ≤ ∑ i, (n i * Real.log (n i / eqProfile ι C kT dm g z i) - n i +
      eqProfile ι C kT dm g z i) :=
    Finset.sum_nonneg fun i _ => gibbs_nonneg (hn i) (eqProfile_pos hC i)
  nlinarith [hdiff, hnn, hkT]

/-- The minimiser is unique: equality of free energies forces equality of the profiles. -/
theorem freeEnergy_eq_iff {ι : Type*} [Fintype ι] {kT dm g nref C : ℝ} {z n : ι → ℝ}
    (hkT : 0 < kT) (hnref : 0 < nref) (hC : 0 < C) (hn : ∀ i, 0 < n i)
    (hsum : ∑ i, n i = ∑ i, eqProfile ι C kT dm g z i) :
    freeEnergy ι kT dm g nref z n = freeEnergy ι kT dm g nref z (eqProfile ι C kT dm g z) ↔
      n = eqProfile ι C kT dm g z := by
  constructor
  · intro heq
    have hdiff := freeEnergy_sub_gibbs hkT hnref hC hn hsum
    have hzero : ∑ i, (n i * Real.log (n i / eqProfile ι C kT dm g z i) - n i +
        eqProfile ι C kT dm g z i) = 0 := by
      nlinarith [hdiff, heq, hkT]
    funext i
    have hnonneg : ∀ j ∈ (Finset.univ : Finset ι),
        0 ≤ n j * Real.log (n j / eqProfile ι C kT dm g z j) - n j +
          eqProfile ι C kT dm g z j :=
      fun j _ => gibbs_nonneg (hn j) (eqProfile_pos hC j)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero i (Finset.mem_univ i)
    exact (gibbs_eq_iff (hn i) (eqProfile_pos hC i)).mp hi
  · intro h
    rw [h]

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    0 < profile M.n0 M.kT M.dm M.g 0 ∧
      0 < scaleHeight M.kT M.dm M.g ∧
      chemicalPotential 0 M.kT M.dm M.g 1 0 (profile M.n0 M.kT M.dm M.g 0) =
        M.kT * Real.log M.n0 ∧
      (flux (stokesDiffusion M.kT M.eta M.a M.kappa) (stokesMobility M.eta M.a) M.dm M.g
          (profile M.n0 M.kT M.dm M.g 0) (deriv (profile M.n0 M.kT M.dm M.g) 0) = 0 ↔
        deriv (profile M.n0 M.kT M.dm M.g) 0 = -(M.dm * M.g / M.kT) *
          profile M.n0 M.kT M.dm M.g 0) := by
  refine ⟨profile_pos M.n0_pos, scaleHeight_pos M.kT_pos M.dm_pos M.g_pos, ?_,
    driftDiffusion_zero_flux M.kT_pos M.kappa_pos M.eta_pos M.a_pos⟩
  rw [profile_zero]
  have h := chemicalPotential_const 0 M.n0 M.kT M.dm M.g 1 0 M.n0_pos zero_lt_one M.kT_pos
  rw [profile_zero] at h
  simpa using h

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨{
    n0 := 1
    n0_pos := zero_lt_one
    kT := 1
    kT_pos := zero_lt_one
    dm := 1
    dm_pos := zero_lt_one
    g := 1
    g_pos := zero_lt_one
    eta := 1
    eta_pos := zero_lt_one
    a := 1
    a_pos := zero_lt_one
    kappa := 1
    kappa_pos := zero_lt_one }⟩

end ChemPaperLib.PolymerAndSoftMatter.SedimentationEquilibrium
