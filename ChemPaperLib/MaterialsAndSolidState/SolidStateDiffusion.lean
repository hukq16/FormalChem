import ChemPaperLib.MaterialsAndSolidState.DulongPetit
import ChemPaperLib.ChemicalEngineering.FickDiffusion
import ChemPaperLib.Kinetics.ArrheniusLaw
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Fick's laws and diffusivity in solids

Callister and Rethwisch, *Materials Science and Engineering: An Introduction*,
9th ed. (Wiley, 2014), Ch. 5. Catalog entry CAT-MAT-004.

## ModelAssumptions

The concentration is a continuum field with an isotropic scalar diffusivity prescribed
independently of concentration. Fick's flux and source-free local mass conservation
describe transport. In Cartesian coordinates the gradient consists of the spatial
Fréchet derivative evaluated on unit coordinate vectors. The divergence takes the
trace of the flux derivatives. The product rule thus applies in any finite dimension,
including three. The Gaussian solution is on the whole line at positive times.
The steady slab has positive thickness and diffusivity and prescribed face values.
Arrhenius diffusion assumes a fixed prefactor, activation energy and gas constant.
-/

namespace ChemPaperLib.MaterialsAndSolidState.SolidStateDiffusion

noncomputable section

open Set MeasureTheory Filter
open scoped Topology
open scoped BigOperators

/-- In all concentration fields the first argument is time. -/
abbrev Concentration (X : Type*) := ℝ → X → ℝ

/-- Fick's signed flux at a fixed time in one dimension. -/
def flux1D (D c : ℝ → ℝ) (x : ℝ) := -(D x * deriv c x)

/-- Source-free conservation at one space-time point of a line. -/
def Conserves1D (c : Concentration ℝ) (J : ℝ → ℝ) (t x : ℝ) : Prop :=
  HasDerivAt (fun s => c s x) (-deriv J x) t

/-- In one dimension conservation gives the divergence form of the second law
and the product rule gives its expanded form. -/
theorem fick_second_law_1D {D : ℝ → ℝ} {c : Concentration ℝ} {t x : ℝ}
    (hD : DifferentiableAt ℝ D x) (hg : DifferentiableAt ℝ (deriv (c t)) x)
    (h : Conserves1D c (flux1D D (c t)) t x) :
    deriv (fun s => c s x) t = deriv (fun y => D y * deriv (c t) y) x ∧
    deriv (fun s => c s x) t = deriv D x * deriv (c t) x + D x * deriv (deriv (c t)) x := by
  have ht := h.deriv
  change deriv (fun s => c s x) t = -deriv (fun y => -(D y * deriv (c t) y)) x at ht
  rw [deriv.fun_neg, neg_neg] at ht
  exact ⟨ht, ht.trans (hD.hasDerivAt.fun_mul hg.hasDerivAt).deriv⟩

/-- A spatially uniform diffusivity leaves only the second spatial derivative. -/
theorem heat_equation_1D {D t x : ℝ} {c : Concentration ℝ}
    (hg : DifferentiableAt ℝ (deriv (c t)) x)
    (h : Conserves1D c (flux1D (fun _ => D) (c t)) t x) :
    deriv (fun s => c s x) t = D * deriv (deriv (c t)) x := by
  simpa using (fick_second_law_1D (D := fun _ => D) (differentiableAt_const D) hg h).2

abbrev Space (n : ℕ) := Fin n → ℝ

/-- Cartesian derivatives from the Fréchet derivative on coordinate vectors. -/
def gradient {n : ℕ} (f : Space n → ℝ) (x : Space n) (i : Fin n) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- Sum of the diagonal entries of the spatial derivative of a vector field. -/
def divergence {n : ℕ} (v : Space n → Space n) (x : Space n) : ℝ :=
  ∑ i, gradient (fun y => v y i) x i

def laplacian {n : ℕ} (f : Space n → ℝ) := divergence (gradient f)

/-- Isotropic Fick flux for a spatial concentration slice. -/
def flux {n : ℕ} (D c : Space n → ℝ) (x : Space n) (i : Fin n) : ℝ :=
  -(D x * gradient c x i)

/-- Source-free local mass conservation at a space-time point. -/
def Conserves {n : ℕ} (c : Concentration (Space n)) (J : Space n → Space n)
    (t : ℝ) (x : Space n) : Prop :=
  HasDerivAt (fun s => c s x) (-divergence J x) t

/-- Regularity of the spatial fields and mass conservation for the Fick flux. -/
structure ModelAssumptions {n : ℕ} (D : Space n → ℝ) (c : Concentration (Space n))
    (t : ℝ) (x : Space n) : Prop where
  concentration_diff : Differentiable ℝ (c t)
  diffusivity_diff : DifferentiableAt ℝ D x
  gradient_diff : ∀ i, DifferentiableAt ℝ (fun y => gradient (c t) y i) x
  conservation : Conserves c (flux D (c t)) t x

/-- Conservation and the Fick flux yield the divergence form in Cartesian space. -/
theorem fick_second_law {n : ℕ} {D : Space n → ℝ} {c : Concentration (Space n)}
    {t : ℝ} {x : Space n} (h : Conserves c (flux D (c t)) t x) :
    deriv (fun s => c s x) t = divergence (fun y i => D y * gradient (c t) y i) x := by
  simpa [divergence, flux, gradient, fderiv_fun_neg, Finset.sum_neg_distrib] using h.deriv

/-- The derivative of a product in each coordinate contributes a gradient term
and a diagonal second-derivative term. -/
theorem divergence_diffusivity_gradient {n : ℕ} {D f : Space n → ℝ} {x : Space n}
    (hD : DifferentiableAt ℝ D x) (hg : ∀ i, DifferentiableAt ℝ (fun y => gradient f y i) x) :
    divergence (fun y i => D y * gradient f y i) x =
      (∑ i, gradient D x i * gradient f x i) + D x * laplacian f x := by
  unfold laplacian divergence
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change fderiv ℝ (fun y => D y * gradient f y i) x (Pi.single i 1) = _
  rw [fderiv_fun_mul hD (hg i)]
  simp [gradient, mul_comm, add_comm]

/-- The expanded variable-diffusivity PDE in any finite dimension. -/
theorem modelAssumptions_bridge {n : ℕ} {D : Space n → ℝ} {c : Concentration (Space n)}
    {t : ℝ} {x : Space n} (h : ModelAssumptions D c t x) :
    deriv (fun s => c s x) t =
      (∑ i, gradient D x i * gradient (c t) x i) + D x * laplacian (c t) x :=
  (fick_second_law h.conservation).trans
    (divergence_diffusivity_gradient h.diffusivity_diff h.gradient_diff)

/-- Constant diffusivity gives the heat equation, in particular on `Fin 3 → ℝ`. -/
theorem heat_equation {n : ℕ} {D t : ℝ} {c : Concentration (Space n)} {x : Space n}
    (h : ModelAssumptions (fun _ => D) c t x) :
    deriv (fun s => c s x) t = D * laplacian (c t) x := by
  simpa [gradient, fderiv_fun_const] using modelAssumptions_bridge h

/-! ## Gaussian spreading on the line -/

private def gaussianAtScale (M a x : ℝ) :=
  M / Real.sqrt (Real.pi * a) * Real.exp (-(x ^ 2) / a)

/-- The whole-line Gaussian with mass `M` and squared length scale `4 D t`. -/
def gaussian (M D t x : ℝ) := gaussianAtScale M (4 * D * t) x

private theorem gaussian_space_derivative (M a x : ℝ) :
    HasDerivAt (gaussianAtScale M a) (gaussianAtScale M a x * (-2 * x / a)) x := by
  apply (((((hasDerivAt_id x).pow 2).neg.div_const a).exp).const_mul
    (M / Real.sqrt (Real.pi * a))).congr_deriv
  simp [gaussianAtScale]
  ring

private theorem gaussian_space_second (M a x : ℝ) :
    deriv (deriv (gaussianAtScale M a)) x =
      gaussianAtScale M a x * ((-2 * x / a) ^ 2 - 2 / a) := by
  have hg : deriv (gaussianAtScale M a) = fun y => gaussianAtScale M a y * (-2 * y / a) :=
    funext fun y => (gaussian_space_derivative M a y).deriv
  rw [hg]
  apply HasDerivAt.deriv
  apply ((gaussian_space_derivative M a x).fun_mul
    (((hasDerivAt_id x).const_mul (-2)).div_const a)).congr_deriv
  dsimp
  ring

private theorem gaussian_scale_derivative (M x : ℝ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun s => gaussianAtScale M s x)
      (gaussianAtScale M a x * (x ^ 2 / a ^ 2 - 1 / (2 * a))) a := by
  have hp := mul_pos Real.pi_pos ha
  have hs := (Real.sqrt_pos.2 hp).ne'
  have hroot := ((hasDerivAt_id a).const_mul Real.pi).sqrt hp.ne'
  have hfront := (hasDerivAt_const a M).fun_div hroot hs
  have hexp := ((hasDerivAt_const a (-(x ^ 2))).fun_div (hasDerivAt_id a) ha.ne').exp
  apply (hfront.fun_mul hexp).congr_deriv
  dsimp [gaussianAtScale]
  field_simp [hs, ha.ne']
  linear_combination (norm := ring_nf)
    M * a * (Real.sq_sqrt hp.le)

theorem gaussian_heat_equation (M : ℝ) {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => gaussian M D s x) (D * deriv (deriv (gaussian M D t)) x) t := by
  have ha : 0 < 4 * D * t := by positivity
  apply ((gaussian_scale_derivative M x ha).comp t ((hasDerivAt_id t).const_mul (4 * D))).congr_deriv
  change _ = D * deriv (deriv (gaussianAtScale M (4 * D * t))) x
  rw [gaussian_space_second]
  field_simp
  ring

/-- The Gaussian partition integral normalizes the solute mass at every positive time. -/
theorem gaussian_mass (M : ℝ) {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    (∫ x : ℝ, gaussian M D t x) = M := by
  let a := 4 * D * t
  have ha : 0 < a := by dsimp [a]; positivity
  have hw (x : ℝ) : Real.exp (-(x ^ 2) / a) =
      ChemPaperLib.StatisticalMechanics.Equipartition.boltzWeight a⁻¹ x := by
    unfold ChemPaperLib.StatisticalMechanics.Equipartition.boltzWeight
    congr 1
    ring
  change (∫ x : ℝ, M / Real.sqrt (Real.pi * a) * Real.exp (-(x ^ 2) / a)) = M
  simp_rw [hw]
  rw [integral_const_mul]
  change M / _ * ChemPaperLib.StatisticalMechanics.Equipartition.gaussZ a⁻¹ = M
  rw [ChemPaperLib.StatisticalMechanics.Equipartition.gaussZ_eq (inv_pos.mpr ha), div_inv_eq_mul]
  exact div_mul_cancel₀ _ (Real.sqrt_pos.2 (mul_pos Real.pi_pos ha)).ne'

/-! ## Steady slab -/

open ChemPaperLib.ChemicalEngineering.FickDiffusion (affineConcentration slabFlux)

/-- The affine interpolant realizes the two boundary values and has zero curvature. -/
theorem affine_slab_solution {L : ℝ} (hL : 0 < L) (a b : ℝ) :
    ContDiffOn ℝ 2 (affineConcentration L a b) (Icc 0 L) ∧
    affineConcentration L a b 0 = a ∧ affineConcentration L a b L = b ∧
    ∀ x, deriv (deriv (affineConcentration L a b)) x = 0 := by
  have hg (x : ℝ) : HasDerivAt (affineConcentration L a b) ((b - a) / L) x := by
    exact (((hasDerivAt_id x).const_mul ((b - a) / L)).const_add a).congr_deriv (mul_one _)
  refine ⟨by unfold affineConcentration; fun_prop, by simp [affineConcentration],
    by simp [affineConcentration, hL.ne'], ?_⟩
  rw [show deriv (affineConcentration L a b) = fun _ => (b - a) / L from funext fun x => (hg x).deriv]
  simp

/-- At steady state the heat equation forces zero curvature in the interior.
The mean value theorem fixes the profile and the flux up to both faces, where
the spatial derivative is taken from inside the slab. -/
theorem steady_slab_unique {D L a b : ℝ} {c : ℝ → ℝ} (hD : 0 < D) (hL : 0 < L)
    (h₀ : c 0 = a) (hLval : c L = b) (hc : ContDiffOn ℝ 2 c (Icc 0 L))
    (hsteady : ∀ x ∈ Ioo 0 L, D * deriv (deriv c) x = 0) :
    ∀ x ∈ Icc 0 L, c x = affineConcentration L a b x ∧
      -(D * derivWithin c (Icc 0 L) x) = D * (a - b) / L := by
  let g := derivWithin c (Icc 0 L)
  have hg : ContDiffOn ℝ 1 g (Icc 0 L) := hc.derivWithin (uniqueDiffOn_Icc hL) (by norm_num)
  have hint {x : ℝ} (hx : x ∈ Ioo 0 L) : g x = deriv c x :=
    derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
  apply ChemPaperLib.ChemicalEngineering.FickDiffusion.modelAssumptions_bridge
    (J := fun x => -(D * g x))
  refine ⟨hD, hL, h₀, hLval, hc.continuousOn, (continuousOn_const.mul hg.continuousOn).neg, ?_, ?_⟩
  · intro x hx
    exact ⟨_, ((hc.differentiableOn two_ne_zero).differentiableAt
      (Icc_mem_nhds hx.1 hx.2)).hasDerivAt, by rw [hint hx, neg_mul]⟩
  · intro x hx
    have heq : g =ᶠ[𝓝 x] deriv c := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using hint hy
    have hd := ((hg.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hx.1 hx.2)).hasDerivAt
    simpa only [heq.deriv_eq, hsteady x hx, neg_zero] using (hd.const_mul D).fun_neg

/-! ## Activated diffusion -/

/-- The diffusivity has the Arrhenius form with prefactor `D₀` and molar barrier `Q`. -/
abbrev diffusivity := ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius

theorem diffusivity_hasDerivAt {D₀ Q R T : ℝ} (h₀ : 0 < D₀) (hR : 0 < R) (hT : 0 < T) :
    HasDerivAt (diffusivity D₀ Q R) (diffusivity D₀ Q R T * (Q / (R * T ^ 2))) T :=
  ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_hasDerivAt h₀ hR hT

theorem diffusivity_deriv_pos {D₀ Q R T : ℝ} (h₀ : 0 < D₀) (hQ : 0 < Q)
    (hR : 0 < R) (hT : 0 < T) : 0 < deriv (diffusivity D₀ Q R) T :=
  ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_deriv_pos h₀ hQ hR hT

theorem diffusivity_strictMonoOn {D₀ Q R : ℝ} (h₀ : 0 < D₀) (hQ : 0 < Q) (hR : 0 < R) :
    StrictMonoOn (diffusivity D₀ Q R) (Ioi 0) :=
  ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_strictMonoOn_of_pos h₀ hQ hR

theorem log_diffusivity_affine {D₀ : ℝ} (h₀ : 0 < D₀) (Q R T : ℝ) :
    Real.log (diffusivity D₀ Q R T) = Real.log D₀ - (Q / R) * (1 / T) := by
  rw [ChemPaperLib.Kinetics.ArrheniusLaw.log_arrhenius h₀]
  ring

/-- The classical molar energy of the solid is `3 R T`, allowing the same
activation exponent to be expressed in terms of that thermal energy. -/
theorem diffusivity_classical_molar_energy (D₀ Q : ℝ) {T : ℝ} (hT : 0 < T) :
    diffusivity D₀ Q ChemPaperLib.Foundations.Units.gasConstant.value T =
      D₀ * Real.exp (-(3 * Q /
        ChemPaperLib.MaterialsAndSolidState.DulongPetit.classicalMolarEnergy
          ChemPaperLib.Foundations.Units.boltzmannConstant.value T)) := by
  rw [ChemPaperLib.MaterialsAndSolidState.DulongPetit.classicalMolarEnergy_gasConstant hT]
  unfold diffusivity ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius
  congr 3
  ring

/-- At a fixed negative concentration gradient, temperature strictly increases
the component of the Fick flux along the positive spatial axis. -/
theorem flux_strictMonoOn_temperature {D₀ Q R x : ℝ} {c : ℝ → ℝ}
    (h₀ : 0 < D₀) (hQ : 0 < Q) (hR : 0 < R) (hg : deriv c x < 0) :
    StrictMonoOn (fun T => flux1D (fun _ => diffusivity D₀ Q R T) c x) (Ioi 0) := by
  intro s hs t ht hst
  exact neg_lt_neg (mul_lt_mul_of_neg_right (diffusivity_strictMonoOn h₀ hQ hR hs ht hst) hg)

/-- A fixed positive concentration drop across a slab gives increasing signed flux. -/
theorem slabFlux_strictMonoOn_temperature {D₀ Q R L a b : ℝ} (h₀ : 0 < D₀)
    (hQ : 0 < Q) (hR : 0 < R) (hL : 0 < L) (hdrop : b < a) :
    StrictMonoOn (fun T => slabFlux (diffusivity D₀ Q R T) L (a - b)) (Ioi 0) :=
  fun _ hx _ hy hxy => ChemPaperLib.ChemicalEngineering.FickDiffusion.slabFlux_strictMono_diffusivity
    hL (sub_pos.mpr hdrop) (diffusivity_strictMonoOn h₀ hQ hR hx hy hxy)

end

theorem modelAssumptions_nonempty : ModelAssumptions (n := 1) (fun _ => 1)
    (fun _ _ => 1) 0 0 := by
  refine ⟨differentiable_const _, differentiableAt_const _, ?_, ?_⟩
  · intro i
    simp [gradient]
  · simpa [Conserves, divergence, flux, gradient] using (hasDerivAt_const (0 : ℝ) (1 : ℝ))

end ChemPaperLib.MaterialsAndSolidState.SolidStateDiffusion
