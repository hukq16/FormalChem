import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Electrochemical potential, Galvani potential differences and Donnan equilibrium

For a species `i` carrying charge number `z_i` in an electrostatic potential `phi`, the
electrochemical potential is `muTilde_i = mu_i + z_i F phi`. At local equilibrium inside a
single conducting phase this quantity is uniform, so its gradient vanishes and the chemical
potential gradient is exactly balanced by the electric force, `grad mu = - z_i F grad phi =
z_i F E` where `E = - grad phi` is the electric field. Across an interface between two
phases, equality of the electrochemical potentials of one ionic species determines the Galvani
potential difference `phi_2 - phi_1 = (mu_1 - mu_2) / (z F)`.

For ideal solutions the chemical potential is `mu = mu0 + R T log a`. Taking the same
standard chemical potential on both sides of the interface and imposing equilibrium yields
the Donnan distribution law `a_2 / a_1 = exp (z F (phi_1 - phi_2) / (R T))`. Adding one
constant to the electrostatic potential of every phase shifts no electrochemical potential
difference and no equilibrium composition, so only measurable potential differences carry
physical content.

The model assumes local equilibrium with a well-defined electrostatic potential per phase
and treats ideal or non-ideal chemical potentials as given. Space charge in the interfacial
region and the structure of the double layer are excluded; the gauge statement concerns
measurable differences only.
-/

namespace ChemPaperLib.Electrochemistry.ElectrochemicalPotential

noncomputable section

/-- Electrochemical potential `muTilde = mu + z F phi` of one species at one position. -/
def electrochem (mu z F phi : ℝ) : ℝ := mu + z * F * phi

/-- Electrochemical potential as a function of position, from a chemical potential field
`mu` and an electrostatic potential field `phi`. -/
def electrochemFun (mu phi : ℝ → ℝ) (z F : ℝ) (p : ℝ) : ℝ := mu p + z * F * phi p

/-- Galvani potential difference implied by equilibrium of one ionic species:
`(mu_1 - mu_2) / (z F)`. -/
def galvaniDrop (mu1 mu2 z F : ℝ) : ℝ := (mu1 - mu2) / (z * F)

/-- Donnan activity ratio `a_2 / a_1` across an interface at electrostatic potentials
`phi_1` and `phi_2`. -/
def donnanRatio (z F R T phi1 phi2 : ℝ) : ℝ :=
  Real.exp (z * F * (phi1 - phi2) / (R * T))

/-- Activity in phase two produced by Donnan equilibrium from the activity `a1` in phase
one. -/
def donnanConcentration (a1 z F R T phi1 phi2 : ℝ) : ℝ :=
  a1 * donnanRatio z F R T phi1 phi2

/-- Data of a two-phase electrochemical equilibrium problem: chemical potentials of one
species in either phase, its charge number, Faraday's constant, the two electrostatic
potentials, the thermal parameters `R T`, the two activities, a common gauge shift of the
electrostatic potential, and the interphase equilibrium condition at the common standard
chemical potential. -/
structure ModelAssumptions where
  mu1 : ℝ
  mu2 : ℝ
  z : ℝ
  z_ne : z ≠ 0
  F : ℝ
  F_pos : 0 < F
  phi1 : ℝ
  phi2 : ℝ
  R : ℝ
  R_pos : 0 < R
  T : ℝ
  T_pos : 0 < T
  a1 : ℝ
  a1_pos : 0 < a1
  a2 : ℝ
  a2_pos : 0 < a2
  gauge : ℝ
  /-- Equilibrium of the species across the interface at a common standard chemical
  potential `mu0`: the ideal-solution electrochemical potentials `mu0 + R T log a + z F phi`
  agree in the two phases, which cancels `mu0` and leaves
  `z F phi_1 + R T log a_1 = z F phi_2 + R T log a_2`. -/
  phase_eq : z * F * phi1 + R * T * Real.log a1 = z * F * phi2 + R * T * Real.log a2

/-- Shifting the electrostatic potential of a phase by one constant adds `z F` times that
constant to the electrochemical potential of every species in it. -/
theorem electrochem_shift_phi (mu z F phi c : ℝ) :
    electrochem mu z F (phi + c) = electrochem mu z F phi + z * F * c := by
  unfold electrochem
  ring

/-- A difference of electrochemical potentials taken between two phases with distinct
chemical potentials `mu_1` and `mu_2` is unchanged when both potentials are shifted by a
common constant, because the shift enters both terms equally. -/
theorem electrochem_difference_shift_invariant (mu1 mu2 z F phi1 phi2 c : ℝ) :
    electrochem mu2 z F (phi2 + c) - electrochem mu1 z F (phi1 + c) =
      electrochem mu2 z F phi2 - electrochem mu1 z F phi1 := by
  unfold electrochem
  ring

/-- The Galvani potential difference is antisymmetric under exchange of the two phases. -/
theorem galvaniDrop_antisymm (mu1 mu2 z F : ℝ) :
    galvaniDrop mu1 mu2 z F = - galvaniDrop mu2 mu1 z F := by
  unfold galvaniDrop
  ring

/-- Galvani potential differences are additive across three phases. -/
theorem galvaniDrop_add (mu1 mu2 mu3 z F : ℝ) :
    galvaniDrop mu1 mu3 z F = galvaniDrop mu1 mu2 z F + galvaniDrop mu2 mu3 z F := by
  unfold galvaniDrop
  by_cases h : z * F = 0
  · simp [h]
  · field_simp
    ring

/-- The potential difference that equilibrates one species is unique: any number whose
product with `z F` equals `mu1 - mu2` is the Galvani potential difference. -/
theorem galvaniDrop_unique {mu1 mu2 z F d : ℝ} (hzF : z * F ≠ 0)
    (h : z * F * d = mu1 - mu2) : d = galvaniDrop mu1 mu2 z F := by
  unfold galvaniDrop
  rw [eq_div_iff hzF]
  nlinarith [h]

/-- Equality of electrochemical potentials across an interface gives the Galvani potential
difference `phi2 - phi1 = (mu1 - mu2) / (z F)` for a single ionic species. -/
theorem equilibrium_galvani {mu1 mu2 z F phi1 phi2 : ℝ} (hzF : z * F ≠ 0)
    (h : electrochem mu1 z F phi1 = electrochem mu2 z F phi2) :
    phi2 - phi1 = galvaniDrop mu1 mu2 z F := by
  unfold electrochem at h
  unfold galvaniDrop
  rw [eq_div_iff hzF]
  nlinarith [h]

/-- Conversely, the potential difference `(mu1 - mu2) / (z F)` equilibrates the species, so
the pair of conditions is equivalent whenever `z F` is nonzero. -/
theorem electrochem_eq_iff_galvani {mu1 mu2 z F phi1 phi2 : ℝ} (hzF : z * F ≠ 0) :
    electrochem mu1 z F phi1 = electrochem mu2 z F phi2 ↔
      phi2 - phi1 = galvaniDrop mu1 mu2 z F := by
  constructor
  · exact equilibrium_galvani hzF
  · intro h
    unfold galvaniDrop at h
    rw [eq_div_iff hzF] at h
    unfold electrochem
    nlinarith [h]

/-- At equilibrium the electrochemical potential of a mobile species is uniform within a
conducting phase: if its position derivative vanishes everywhere, its value at any two
points of the phase coincides. -/
theorem uniform_of_zero_gradient {mu phi : ℝ → ℝ} (hmu : Differentiable ℝ mu)
    (hphi : Differentiable ℝ phi) (z F : ℝ)
    (hflat : ∀ x, deriv (electrochemFun mu phi z F) x = 0) (x y : ℝ) :
    electrochemFun mu phi z F y = electrochemFun mu phi z F x := by
  have hdiff : Differentiable ℝ (electrochemFun mu phi z F) := by
    intro x
    unfold electrochemFun
    exact (hmu x).add ((hphi x).const_mul (z * F))
  exact is_const_of_deriv_eq_zero hdiff hflat y x

/-- Uniform electrochemical potential at two positions is equivalent to the chemical
potential difference being exactly compensated by `- z F` times the potential difference. -/
theorem uniform_iff_chemical_compensation (mu phi : ℝ → ℝ) (z F p q : ℝ) :
    electrochemFun mu phi z F q = electrochemFun mu phi z F p ↔
      mu q - mu p = -(z * F * (phi q - phi p)) := by
  unfold electrochemFun
  constructor
  · intro h
    nlinarith [h]
  · intro h
    nlinarith [h]

/-- If the electrostatic potential takes the same value at two positions, uniformity of the
electrochemical potential reduces to uniformity of the chemical potential. -/
theorem uniform_at_constant_phi {mu phi : ℝ → ℝ} {z F p q : ℝ} (hphi : phi p = phi q)
    (h : electrochemFun mu phi z F p = electrochemFun mu phi z F q) : mu p = mu q := by
  unfold electrochemFun at h
  rw [hphi] at h
  linarith

/-- Differentiating the electrochemical potential along a coordinate gives
`mu' + z F phi'`. -/
theorem electrochemFun_hasDerivAt {mu phi : ℝ → ℝ} {mu' phi' p : ℝ}
    (hmu : HasDerivAt mu mu' p) (hphi : HasDerivAt phi phi' p) (z F : ℝ) :
    HasDerivAt (electrochemFun mu phi z F) (mu' + z * F * phi') p := by
  unfold electrochemFun
  exact hmu.add (hphi.const_mul (z * F))

/-- A stationary electrochemical potential balances the chemical and electric driving
forces: `mu' + z F phi' = 0`. -/
theorem equilibrium_gradient_balance {mu phi : ℝ → ℝ} {mu' phi' p : ℝ}
    (hmu : HasDerivAt mu mu' p) (hphi : HasDerivAt phi phi' p) (z F : ℝ)
    (hstat : HasDerivAt (electrochemFun mu phi z F) 0 p) :
    mu' + z * F * phi' = 0 :=
  (electrochemFun_hasDerivAt hmu hphi z F).unique hstat

/-- For an ideal solution the equilibrium condition `z F phi1 + R T log a1 =
z F phi2 + R T log a2` between two phases with a common standard chemical potential gives
the Donnan logarithmic distribution law. -/
theorem donnan_log_ratio {z F R T a1 a2 phi1 phi2 : ℝ} (hR : 0 < R) (hT : 0 < T)
    (ha1 : 0 < a1) (ha2 : 0 < a2)
    (hEq : z * F * phi1 + R * T * Real.log a1 = z * F * phi2 + R * T * Real.log a2) :
    Real.log (a2 / a1) = z * F * (phi1 - phi2) / (R * T) := by
  have hRT : R * T ≠ 0 := ne_of_gt (mul_pos hR hT)
  rw [Real.log_div ha2.ne' ha1.ne', eq_div_iff hRT]
  nlinarith [hEq]

/-- Donnan equilibrium fixes the activity in the second phase: `a2` equals `a1` times the
exponential activity ratio. -/
theorem donnan_equilibrium_composition {z F R T a1 a2 phi1 phi2 : ℝ} (hR : 0 < R)
    (hT : 0 < T) (ha1 : 0 < a1) (ha2 : 0 < a2)
    (hEq : z * F * phi1 + R * T * Real.log a1 = z * F * phi2 + R * T * Real.log a2) :
    a2 = donnanConcentration a1 z F R T phi1 phi2 := by
  have hlog := donnan_log_ratio hR hT ha1 ha2 hEq
  have hexp : a2 / a1 = donnanRatio z F R T phi1 phi2 := by
    have h := congrArg Real.exp hlog
    rw [Real.exp_log (div_pos ha2 ha1)] at h
    simpa [donnanRatio] using h
  unfold donnanConcentration
  have h2 : a1 * (a2 / a1) = a2 := by
    field_simp [ne_of_gt ha1]
  calc a2 = a1 * (a2 / a1) := h2.symm
    _ = a1 * donnanRatio z F R T phi1 phi2 := by rw [hexp]

/-- Adding a common constant to the electrostatic potential of both phases leaves the Donnan
activity ratio, hence every equilibrium composition, unchanged. -/
theorem donnanRatio_shift_invariant (z F R T phi1 phi2 c : ℝ) :
    donnanRatio z F R T (phi1 + c) (phi2 + c) = donnanRatio z F R T phi1 phi2 := by
  unfold donnanRatio
  rw [show phi1 + c - (phi2 + c) = phi1 - phi2 by ring]

/-- Bridge from the model assumptions: the Donnan activity in phase two is positive, the
interphase equilibrium condition at the common standard chemical potential fixes the actual
activity `a_2` to the Donnan composition, the activity split is reciprocal, the logarithmic
distribution law holds, the Galvani difference is antisymmetric, and the electrochemical
potential shift is the gauge term. -/
theorem modelAssumptions_bridge (M : ModelAssumptions) :
    0 < donnanConcentration M.a1 M.z M.F M.R M.T M.phi1 M.phi2 ∧
      M.a2 = donnanConcentration M.a1 M.z M.F M.R M.T M.phi1 M.phi2 ∧
      M.a2 / M.a1 * (M.a1 / M.a2) = 1 ∧
      Real.log (donnanRatio M.z M.F M.R M.T M.phi1 M.phi2) =
        M.z * M.F * (M.phi1 - M.phi2) / (M.R * M.T) ∧
      galvaniDrop M.mu1 M.mu2 M.z M.F + galvaniDrop M.mu2 M.mu1 M.z M.F = 0 ∧
      donnanRatio M.z M.F M.R M.T (M.phi1 + M.gauge) (M.phi2 + M.gauge) =
        donnanRatio M.z M.F M.R M.T M.phi1 M.phi2 ∧
      electrochem M.mu1 M.z M.F (M.phi1 + M.gauge) =
        electrochem M.mu1 M.z M.F M.phi1 + M.z * M.F * M.gauge ∧
      M.z * M.F ≠ 0 := by
  have hzF : M.z * M.F ≠ 0 := mul_ne_zero M.z_ne M.F_pos.ne'
  refine ⟨?_, donnan_equilibrium_composition M.R_pos M.T_pos M.a1_pos M.a2_pos M.phase_eq,
    ?_, ?_, ?_, ?_, ?_, hzF⟩
  · unfold donnanConcentration donnanRatio
    exact mul_pos M.a1_pos (Real.exp_pos _)
  · field_simp [M.a1_pos.ne', M.a2_pos.ne']
  · unfold donnanRatio
    rw [Real.log_exp]
  · rw [galvaniDrop_antisymm]
    ring
  · exact donnanRatio_shift_invariant M.z M.F M.R M.T M.phi1 M.phi2 M.gauge
  · exact electrochem_shift_phi M.mu1 M.z M.F M.phi1 M.gauge

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions := by
  exact ⟨{
    mu1 := 0
    mu2 := Real.log 2
    z := 1
    F := 1
    phi1 := Real.log 2
    phi2 := 0
    R := 1
    T := 1
    a1 := 1
    a2 := 2
    gauge := 0
    z_ne := one_ne_zero
    F_pos := one_pos
    R_pos := one_pos
    T_pos := one_pos
    a1_pos := one_pos
    a2_pos := by norm_num
    phase_eq := by simp }⟩

end

end ChemPaperLib.Electrochemistry.ElectrochemicalPotential
