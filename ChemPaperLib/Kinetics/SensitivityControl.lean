import Mathlib
import ChemPaperLib.Kinetics.RelaxationStability

/-!
# Metabolic control at a stable steady state

Each reaction has one independently variable enzyme multiplier. Metabolites are
represented in independent coordinates, so the stability hypothesis concerns the
reduced production Jacobian. Strict differentiability of the specific rates at
the reference state suffices to construct a local steady-state branch.

Reference: R. Heinrich and S. Schuster, *The Regulation of Cellular Systems*
(1996), Chapter 3.
-/

noncomputable section

namespace ChemPaperLib.Kinetics.SensitivityControl

open Filter Topology Matrix ChemPaperLib.Dynamics

variable {ι μ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
  [Fintype ν] [DecidableEq ν]

/-- A matrix acting on concentration or flux perturbations. -/
abbrev action (A : Matrix μ ι ℝ) := A.toLin'.toContinuousLinearMap

omit [Fintype μ] [DecidableEq μ] in
private theorem action_mul (A : Matrix μ ι ℝ) (B : Matrix ι ν ℝ) :
    action (A * B) = (action A).comp (action B) := by
  apply ContinuousLinearMap.ext
  intro x
  exact (mulVec_mulVec x A B).symm

/-- Reaction rates at enzyme levels `e` and metabolite concentrations `s`. -/
def rates (φ : (μ → ℝ) → ι → ℝ) (e : ι → ℝ) (s : μ → ℝ) : ι → ℝ :=
  fun i => e i * φ s i

/-- The stability and regularity hypotheses refer only to the reference point.
The rate derivative is given in the same independent metabolite coordinates as
the stoichiometric matrix. -/
structure ModelAssumptions (ι μ : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype μ] [DecidableEq μ] where
  N : Matrix μ ι ℝ
  e : ι → ℝ
  s : μ → ℝ
  φ : (μ → ℝ) → ι → ℝ
  dφ : Matrix ι μ ℝ
  enzyme_pos : ∀ i, 0 < e i
  concentration_pos : ∀ m, 0 < s m
  flux_ne : ∀ i, rates φ e s i ≠ 0
  specificRate_deriv : HasStrictFDerivAt φ (action dφ) s
  steady : N *ᵥ rates φ e s = 0
  stable : LocallyAsymptoticallyStableWithin Set.univ
    (N * (diagonal e * dφ)).mulVec 0

variable (M : ModelAssumptions ι μ)

abbrev substrateDerivative := diagonal M.e * M.dφ
abbrev enzymeDerivative := diagonal (M.φ M.s)
abbrev jacobian := M.N * substrateDerivative M
abbrev referenceFlux := rates M.φ M.e M.s

/-- Stability excludes zero from the complex spectrum, hence the real reduced
Jacobian has nonzero determinant. -/
theorem jacobian_det_ne_zero : (jacobian M).det ≠ 0 := by
  have hs := (RelaxationStability.linearized_stability_iff _).mp M.stable
  have hz : (0 : ℂ) ∉ spectrum ℂ (LinearSystems.complexify (jacobian M)) :=
    fun h => (lt_irrefl 0) (hs 0 h)
  have hu := ((LinearSystems.complexify (jacobian M)).isUnit_iff_isUnit_det.mp
    ((spectrum.zero_notMem_iff ℂ).mp hz)).ne_zero
  intro h
  apply hu
  rw [show (LinearSystems.complexify (jacobian M)).det = Complex.ofRealHom (jacobian M).det
    from (Complex.ofRealHom.map_det _).symm, h, map_zero]

/-- Joint derivative in the enzyme and substrate coordinates, respectively. -/
abbrev rateDifferential :=
  (action (enzymeDerivative M)).coprod (action (substrateDerivative M))

theorem rates_strictDeriv :
    HasStrictFDerivAt (fun p : (ι → ℝ) × (μ → ℝ) => rates M.φ p.1 p.2)
      (rateDifferential M) (M.e, M.s) := by
  apply hasStrictFDerivAt_pi''
  intro i
  have ha := (hasStrictFDerivAt_apply (𝕜 := ℝ) i M.e).comp (M.e, M.s)
    (hasStrictFDerivAt_fst (𝕜 := ℝ) (p := (M.e, M.s)))
  have hb := ((hasStrictFDerivAt_apply (𝕜 := ℝ) i (M.φ M.s)).comp M.s
    M.specificRate_deriv).comp (M.e, M.s) (hasStrictFDerivAt_snd (𝕜 := ℝ) (p := (M.e, M.s)))
  apply (ha.mul hb).congr_fderiv
  apply ContinuousLinearMap.ext
  intro x
  change M.e i * (M.dφ *ᵥ x.2) i + M.φ M.s i * x.1 i =
    (diagonal (M.φ M.s) *ᵥ x.1) i + ((diagonal M.e * M.dφ) *ᵥ x.2) i
  rw [← mulVec_mulVec, mulVec_diagonal, mulVec_diagonal, add_comm]

private abbrev production (p : (ι → ℝ) × (μ → ℝ)) := M.N *ᵥ rates M.φ p.1 p.2

private theorem production_strictDeriv :
    HasStrictFDerivAt (production M) ((action M.N).comp (rateDifferential M)) (M.e, M.s) :=
  (action M.N).hasStrictFDerivAt.comp _ (rates_strictDeriv M)

private theorem partial_substrate :
    ((action M.N).comp (rateDifferential M)).comp (.inr ℝ (ι → ℝ) (μ → ℝ)) =
      action (jacobian M) := by
  ext1 x
  change M.N *ᵥ (_ *ᵥ 0 + substrateDerivative M *ᵥ x) = _
  simp [mulVec_mulVec]

private theorem partial_invertible :
    (((action M.N).comp (rateDifferential M)).comp (.inr ℝ (ι → ℝ) (μ → ℝ))).IsInvertible := by
  rw [partial_substrate]
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := action (jacobian M)⁻¹)
  · rw [← action_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (jacobian_det_ne_zero M))]
    ext1 x
    exact one_mulVec x
  · rw [← action_mul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (jacobian_det_ne_zero M))]
    ext1 x
    exact one_mulVec x

/-- The locally unique branch of steady-state concentrations through the reference. -/
def concentration := (production_strictDeriv M).implicitFunctionOfProdDomain (partial_invertible M)

/-- Steady-state reaction fluxes on the implicit branch. -/
def flux (e : ι → ℝ) := rates M.φ e (concentration M e)

private theorem branch_iff :
    ∀ᶠ p in 𝓝 (M.e, M.s), production M p = 0 ↔ concentration M p.1 = p.2 := by
  simpa only [concentration, show production M (M.e, M.s) = 0 from M.steady] using
    (production_strictDeriv M).eventually_apply_eq_iff_implicitFunctionOfProdDomain
      (partial_invertible M)

theorem concentration_reference : concentration M M.e = M.s :=
  (branch_iff M).self_of_nhds.mp M.steady

private theorem concentration_diff : DifferentiableAt ℝ (concentration M) M.e :=
  ((production_strictDeriv M).hasStrictFDerivAt_implicitFunctionOfProdDomain
    (partial_invertible M)).hasFDerivAt.differentiableAt

/-- Matrices of actual Fréchet derivatives along the steady-state branch. -/
def concentrationSensitivity := LinearMap.toMatrix' (fderiv ℝ (concentration M) M.e).toLinearMap

def fluxSensitivity := LinearMap.toMatrix' (fderiv ℝ (flux M) M.e).toLinearMap

private theorem concentration_deriv :
    HasFDerivAt (concentration M) (action (concentrationSensitivity M)) M.e := by
  apply (concentration_diff M).hasFDerivAt.congr_fderiv
  ext1 x
  exact (LinearMap.toMatrix'_mulVec _ _).symm

private theorem flux_deriv :
    HasFDerivAt (flux M)
      (action (enzymeDerivative M + substrateDerivative M * concentrationSensitivity M)) M.e := by
  have h := (rates_strictDeriv M).hasFDerivAt
  rw [← concentration_reference M] at h
  apply (h.comp M.e ((hasFDerivAt_id M.e).prodMk (concentration_deriv M))).congr_fderiv
  ext1 x
  change _ *ᵥ x + _ *ᵥ (_ *ᵥ x) = (_ + _ * _) *ᵥ x
  rw [add_mulVec, mulVec_mulVec]

theorem flux_chain_rule : fluxSensitivity M =
    enzymeDerivative M + substrateDerivative M * concentrationSensitivity M := by
  unfold fluxSensitivity
  rw [(flux_deriv M).fderiv]
  exact LinearMap.toMatrix'_toLin' _

/-- The implicitly defined flux satisfies stoichiometric balance locally. -/
theorem steady_flux_balance : (fun x => M.N *ᵥ flux M x) =ᶠ[𝓝 M.e] fun _ => 0 := by
  have he := (production_strictDeriv M).eventually_apply_implicitFunctionOfProdDomain
    (partial_invertible M)
  filter_upwards [he] with x hx
  exact hx.trans M.steady

private theorem balance_derivative : M.N * (enzymeDerivative M +
    substrateDerivative M * concentrationSensitivity M) = 0 := by
  have hd := (action M.N).hasFDerivAt.comp M.e (flux_deriv M)
  have h0 := hd.unique ((hasFDerivAt_const (0 : μ → ℝ) M.e).congr_of_eventuallyEq (steady_flux_balance M))
  rw [← action_mul] at h0
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [zero_mulVec]
  exact DFunLike.congr_fun h0 _

/-- Implicit differentiation of the steady-state balance in reduced coordinates. -/
theorem concentration_sensitivity_identity : concentrationSensitivity M =
    -(jacobian M)⁻¹ * M.N * enzymeDerivative M := by
  have hb := balance_derivative M
  rw [Matrix.mul_add, ← Matrix.mul_assoc, add_eq_zero_iff_neg_eq] at hb
  have h := congrArg (fun A => (jacobian M)⁻¹ * A) hb
  rw [show M.N * substrateDerivative M = jacobian M from rfl,
    nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr (jacobian_det_ne_zero M))] at h
  simpa [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc] using h.symm

/-- The flux response is the direct enzyme response projected onto balanced fluxes. -/
theorem flux_sensitivity_identity : fluxSensitivity M =
    (1 - substrateDerivative M * (jacobian M)⁻¹ * M.N) * enzymeDerivative M := by
  rw [flux_chain_rule, concentration_sensitivity_identity]
  rw [Matrix.sub_mul, Matrix.one_mul]
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg]

/-- Normalized partial derivatives at the reference state. The substrate
elasticity holds all enzymes fixed and control coefficients follow the branch. -/
def elasticity (i : ι) (m : μ) := M.s m / referenceFlux M i * substrateDerivative M i m

def concentrationControl (r : μ) (i : ι) :=
  M.e i / M.s r * concentrationSensitivity M r i

def fluxControl (k i : ι) := M.e i / referenceFlux M k * fluxSensitivity M k i

private theorem flux_deriv_matrix :
    HasFDerivAt (flux M) (action (fluxSensitivity M)) M.e := by
  rw [flux_chain_rule]
  exact flux_deriv M

omit [DecidableEq μ] in
private theorem normalized_derivative {f : (ι → ℝ) → μ → ℝ} {A : Matrix μ ι ℝ}
    {x : ι → ℝ} (hf : HasFDerivAt f (action A) x) (k : μ) (i : ι) (y : ℝ) :
    HasDerivAt (fun t : ℝ => f (x + t • Pi.single i (x i)) k / y) (x i / y * A k i) 0 := by
  let u : ι → ℝ := Pi.single i (x i)
  have hp : HasDerivAt (fun t : ℝ => x + t • u) u 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x)
  have hd := hf.comp_hasDerivAt_of_eq 0 hp (by simp)
  apply ((hasDerivAt_pi.mp hd k).div_const y).congr_deriv
  change ((A *ᵥ Pi.single i (x i)) k) / y = _
  simp [Matrix.col_apply]
  ring

/-- Varying enzyme `i` by a relative increment `t`, the derivative of flux
relative to its reference value is the flux control coefficient. -/
theorem fluxControl_normalized_derivative (k i : ι) :
    HasDerivAt (fun t : ℝ =>
      flux M (M.e + t • Pi.single i (M.e i)) k / referenceFlux M k) (fluxControl M k i) 0 :=
  normalized_derivative (flux_deriv_matrix M) k i _

theorem concentrationControl_normalized_derivative (r : μ) (i : ι) :
    HasDerivAt (fun t : ℝ =>
      concentration M (M.e + t • Pi.single i (M.e i)) r / M.s r) (concentrationControl M r i) 0 :=
  normalized_derivative (concentration_deriv M) r i _

/-- Elasticity measures a relative substrate perturbation with the enzymes held fixed. -/
theorem elasticity_normalized_derivative (i : ι) (m : μ) :
    HasDerivAt (fun t : ℝ =>
      rates M.φ M.e (M.s + t • Pi.single m (M.s m)) i / referenceFlux M i) (elasticity M i m) 0 := by
  apply normalized_derivative (A := substrateDerivative M)
  have hp := (hasFDerivAt_const M.e M.s (𝕜 := ℝ)).prodMk (hasFDerivAt_id M.s)
  apply ((rates_strictDeriv M).hasFDerivAt.comp M.s hp).congr_fderiv
  ext1 x
  change enzymeDerivative M *ᵥ (0 : ι → ℝ) + substrateDerivative M *ᵥ x = substrateDerivative M *ᵥ x
  rw [mulVec_zero, zero_add]

private theorem rate_scale (t : ℝ) : rates M.φ (t • M.e) M.s = t • referenceFlux M := by
  ext i
  exact mul_assoc _ _ _

/-- A common enzyme multiplier preserves the local concentrations and multiplies
every flux by the same factor. Locality selects the reference equilibrium branch. -/
theorem branch_scaling :
    ∀ᶠ t : ℝ in 𝓝 1, concentration M (t • M.e) = M.s ∧
      flux M (t • M.e) = t • referenceFlux M := by
  have hp : ContinuousAt (fun t : ℝ => (t • M.e, M.s)) 1 := by fun_prop
  have h := hp.tendsto.eventually (by simpa only [one_smul] using branch_iff M)
  filter_upwards [h] with t ht
  have hb : production M (t • M.e, M.s) = 0 := by
    change M.N *ᵥ rates M.φ (t • M.e) M.s = 0
    rw [rate_scale, mulVec_smul, M.steady, smul_zero]
  have hs := ht.mp hb
  exact ⟨hs, by change rates M.φ _ _ = _; rw [hs, rate_scale]⟩

private theorem euler_identities :
    concentrationSensitivity M *ᵥ M.e = 0 ∧ fluxSensitivity M *ᵥ M.e = referenceFlux M := by
  have hp : HasDerivAt (fun t : ℝ => t • M.e) M.e 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const M.e
  have hs := (concentration_deriv M).comp_hasDerivAt_of_eq 1 hp (by simp)
  have hj := (flux_deriv_matrix M).comp_hasDerivAt_of_eq 1 hp (by simp)
  constructor
  · exact hs.unique ((hasDerivAt_const 1 M.s).congr_of_eventuallyEq
      ((branch_scaling M).mono fun _ h => h.1))
  · have hj' : HasDerivAt (fun t : ℝ => t • referenceFlux M) (referenceFlux M) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const (referenceFlux M)
    exact hj.unique (hj'.congr_of_eventuallyEq ((branch_scaling M).mono fun _ h => h.2))

omit [DecidableEq ι] in
private theorem normalized_sum (a v : ι → ℝ) (b : ℝ) :
    (∑ i, v i / b * a i) = (a ⬝ᵥ v) / b := by
  rw [dotProduct, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem flux_control_summation (k : ι) : ∑ i, fluxControl M k i = 1 := by
  unfold fluxControl
  rw [normalized_sum, show (fluxSensitivity M k ⬝ᵥ M.e) = referenceFlux M k from
    congrFun (euler_identities M).2 k, div_self (M.flux_ne k)]

theorem concentration_control_summation (r : μ) : ∑ i, concentrationControl M r i = 0 := by
  unfold concentrationControl
  rw [normalized_sum, show (concentrationSensitivity M r ⬝ᵥ M.e) = 0 from
    congrFun (euler_identities M).1 r, zero_div]

/-- For a serial pathway with unit stoichiometry the adjacent balances identify
one common flux. The control coefficients of this throughput sum to one. -/
theorem unbranched_flux_summation {n : ℕ} (P : ModelAssumptions (Fin (n+1)) (Fin n))
    (hN : ∀ v m, (P.N *ᵥ v) m = v m.castSucc - v m.succ) (k : Fin (n+1)) :
    referenceFlux P k = referenceFlux P 0 ∧
    ∑ i, P.e i / referenceFlux P 0 * fluxSensitivity P k i = 1 := by
  have hall (j : Fin (n+1)) : referenceFlux P j = referenceFlux P 0 := by
    induction j using Fin.induction with
    | zero => rfl
    | succ m ih =>
      have he := congrFun P.steady m
      rw [hN] at he
      exact (sub_eq_zero.mp he).symm.trans ih
  exact ⟨hall k, by rw [← hall k]; exact flux_control_summation P k⟩

omit [Fintype ν] [DecidableEq ν] in
/-- In the product with an elasticity, normalization cancels the direct
enzyme derivative, leaving a substrate derivative column. -/
private theorem connectivity_product (K : Matrix ν ι ℝ) (z : ℝ) (r : ν) (m : μ) :
    (∑ i, (M.e i / z * (K * enzymeDerivative M) r i) * elasticity M i m) =
      M.s m / z * (K * substrateDerivative M) r m := by
  rw [Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [elasticity, Matrix.mul_diagonal]
  have h := M.flux_ne i
  change M.e i * M.φ M.s i ≠ 0 at h
  change _ * (M.s m / (M.e i * M.φ M.s i) * _) = _
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  by_cases hz : z = 0
  · simp [hz]
  · field_simp [hz, (M.enzyme_pos i).ne', (mul_ne_zero_iff.mp h).2]

theorem flux_control_connectivity (k : ι) (m : μ) :
    ∑ i, fluxControl M k i * elasticity M i m = 0 := by
  unfold fluxControl
  rw [flux_sensitivity_identity, connectivity_product, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_assoc (substrateDerivative M * _),
    show M.N * substrateDerivative M = jacobian M from rfl,
    nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr (jacobian_det_ne_zero M)),
    sub_self]
  simp

theorem concentration_control_connectivity (r m : μ) :
    ∑ i, concentrationControl M r i * elasticity M i m = -(if r = m then 1 else 0 : ℝ) := by
  unfold concentrationControl
  rw [concentration_sensitivity_identity, connectivity_product, Matrix.mul_assoc,
    show M.N * substrateDerivative M = jacobian M from rfl, Matrix.neg_mul,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (jacobian_det_ne_zero M))]
  by_cases h : r = m <;> simp [h, (M.concentration_pos m).ne']

namespace TwoEnzyme

/-- A buffered substrate feeds a reversible first step. The second step drains
the intermediate irreversibly. Both enzyme levels can vary independently. -/
structure Parameters where
  k₁ : ℝ
  kr : ℝ
  k₂ : ℝ
  x₀ : ℝ
  e₁ : ℝ
  e₂ : ℝ
  k₁_pos : 0 < k₁
  kr_pos : 0 < kr
  k₂_pos : 0 < k₂
  x₀_pos : 0 < x₀
  e₁_pos : 0 < e₁
  e₂_pos : 0 < e₂

variable (p : Parameters)

/-- First-order loss rates of the intermediate through the two reactions. -/
def reverseLoss := p.e₁ * p.kr
def drainLoss := p.e₂ * p.k₂
def totalLoss := reverseLoss p + drainLoss p

def equilibrium := p.e₁ * (p.k₁ * p.x₀) / totalLoss p
def throughput := drainLoss p * equilibrium p

private theorem total_pos : 0 < totalLoss p :=
  add_pos (mul_pos p.e₁_pos p.kr_pos) (mul_pos p.e₂_pos p.k₂_pos)

private theorem equilibrium_pos : 0 < equilibrium p :=
  div_pos (mul_pos p.e₁_pos (mul_pos p.k₁_pos p.x₀_pos)) (total_pos p)

private theorem throughput_pos : 0 < throughput p :=
  mul_pos (mul_pos p.e₂_pos p.k₂_pos) (equilibrium_pos p)

/-- The two mass-action rates balance at precisely the displayed concentration. -/
theorem equilibrium_iff (s : ℝ) :
    p.e₁ * (p.k₁ * p.x₀ - p.kr * s) = p.e₂ * (p.k₂ * s) ↔ s = equilibrium p := by
  rw [equilibrium, eq_div_iff (total_pos p).ne']
  unfold totalLoss reverseLoss drainLoss
  constructor <;> intro h <;> linarith only [h]

def stoichiometry : Matrix (Fin 1) (Fin 2) ℝ := !![1, -1]
def slopes : Matrix (Fin 2) (Fin 1) ℝ := !![-p.kr; p.k₂]
def levels : Fin 2 → ℝ := ![p.e₁, p.e₂]
def specificRates (s : Fin 1 → ℝ) : Fin 2 → ℝ :=
  ![p.k₁ * p.x₀ - p.kr * s 0, p.k₂ * s 0]

private theorem specificRates_deriv (s : Fin 1 → ℝ) :
    HasStrictFDerivAt (specificRates p) (action (slopes p)) s := by
  have h := (action (slopes p)).hasStrictFDerivAt (x := s)
  have hf : specificRates p = fun x => ![p.k₁ * p.x₀, 0] + action (slopes p) x := by
    funext x i
    fin_cases i <;> simp [specificRates, slopes, action, Matrix.toLin'_apply,
      dotProduct, sub_eq_add_neg]
  rw [hf]
  exact h.const_add _

/-- The reduced Jacobian has the single eigenvalue minus the total loss rate. -/
theorem stable : LocallyAsymptoticallyStableWithin Set.univ
    (stoichiometry * (diagonal (levels p) * slopes p)).mulVec 0 := by
  apply (RelaxationStability.linearized_stability_iff _).mpr
  intro z hz
  let A := stoichiometry * (diagonal (levels p) * slopes p)
  have ha : A 0 0 = -totalLoss p := by
    unfold A
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_mul, Matrix.diagonal_mul]
    simp [stoichiometry, levels, slopes, totalLoss, reverseLoss, drainLoss]
    ring
  change z ∈ spectrum ℂ (LinearSystems.complexify A) at hz
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    not_not, Matrix.det_fin_one] at hz
  change (algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ) z) 0 0 - (A 0 0 : ℂ) = 0 at hz
  rw [Matrix.algebraMap_eq_diagonal, diagonal_apply_eq, ha] at hz
  have he := congrArg Complex.re (sub_eq_zero.mp hz)
  simpa using he.trans_lt (by simpa using neg_lt_zero.mpr (total_pos p))

private theorem reference_rates (i : Fin 2) :
    rates (specificRates p) (levels p) ![equilibrium p] i = throughput p := by
  have he := (equilibrium_iff p _).mpr rfl
  fin_cases i
  · change p.e₁ * (p.k₁ * p.x₀ - p.kr * equilibrium p) = _
    rw [he]
    exact (mul_assoc _ _ _).symm
  · exact (mul_assoc _ _ _).symm

/-- The mass-action example as a stable network in independent coordinates. -/
def model : ModelAssumptions (Fin 2) (Fin 1) where
  N := stoichiometry
  e := levels p
  s := ![equilibrium p]
  φ := specificRates p
  dφ := slopes p
  enzyme_pos i := by fin_cases i; exact p.e₁_pos; exact p.e₂_pos
  concentration_pos i := by fin_cases i; exact equilibrium_pos p
  flux_ne i := (reference_rates p i) ▸ (throughput_pos p).ne'
  specificRate_deriv := specificRates_deriv p _
  steady := by
    ext i
    fin_cases i
    simp [stoichiometry, Matrix.mulVec, dotProduct, Fin.sum_univ_two, reference_rates]
  stable := stable p

theorem steady_state : concentration (model p) (levels p) 0 = equilibrium p ∧
    ∀ k, flux (model p) (levels p) k = throughput p := by
  have hs := concentration_reference (model p)
  refine ⟨congrFun hs 0, fun k => ?_⟩
  change rates (specificRates p) (levels p) (concentration (model p) (model p).e) k = _
  rw [hs]
  exact reference_rates p k

/-- With kinetics held fixed, both enzyme coordinates may vary on the same branch.
Solving the scalar balance gives its concentration and its common flux. -/
theorem local_closed_forms :
    ∀ᶠ e in 𝓝 (levels p),
      let s := e 0 * (p.k₁ * p.x₀) / (e 0 * p.kr + e 1 * p.k₂)
      concentration (model p) e 0 = s ∧ ∀ k, flux (model p) e k = e 1 * (p.k₂ * s) := by
  have hpos : ∀ᶠ e in 𝓝 (levels p), 0 < e 0 * p.kr + e 1 * p.k₂ := by
    have hc : ContinuousAt (fun e : Fin 2 → ℝ => e 0 * p.kr + e 1 * p.k₂) (levels p) := by
      fun_prop
    exact Filter.Tendsto.eventually_const_lt (total_pos p) hc.tendsto
  filter_upwards [steady_flux_balance (model p), hpos] with e h he
  let x := concentration (model p) e 0
  have hb : e 0 * (p.k₁ * p.x₀ - p.kr * x) = e 1 * (p.k₂ * x) := by
    have h0 := congrFun h 0
    change (stoichiometry *ᵥ flux (model p) e) 0 = 0 at h0
    change flux (model p) e 0 = flux (model p) e 1
    apply sub_eq_zero.mp
    simpa [stoichiometry, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg] using h0
  have hx : x = e 0 * (p.k₁ * p.x₀) / (e 0 * p.kr + e 1 * p.k₂) := by
    apply (eq_div_iff he.ne').mpr
    linarith only [hb]
  refine ⟨hx, fun k => ?_⟩
  rw [← hx]
  fin_cases k
  · exact hb
  · rfl

theorem elasticities : elasticity (model p) 0 0 = -reverseLoss p / drainLoss p ∧
    elasticity (model p) 1 0 = 1 := by
  have hd := (mul_pos p.e₂_pos p.k₂_pos).ne'
  have hs := (equilibrium_pos p).ne'
  have h (i : Fin 2) : referenceFlux (model p) i = throughput p := reference_rates p i
  constructor <;> unfold elasticity <;> rw [h, substrateDerivative, Matrix.diagonal_mul]
  · change equilibrium p / (p.e₂ * p.k₂ * equilibrium p) * (p.e₁ * -p.kr) =
      -(p.e₁ * p.kr) / (p.e₂ * p.k₂)
    field_simp [hd, hs, p.e₂_pos.ne', p.k₂_pos.ne']
  · change equilibrium p / (p.e₂ * p.k₂ * equilibrium p) * (p.e₂ * p.k₂) = 1
    field_simp [hd, hs, p.e₂_pos.ne', p.k₂_pos.ne']

/-- The four control identities for throughput measured at the drain and
concentration measured at the single intermediate. -/
theorem control_identities :
    let M := model p
    fluxControl M 1 0 + fluxControl M 1 1 = 1 ∧
    concentrationControl M 0 0 + concentrationControl M 0 1 = 0 ∧
    fluxControl M 1 0 * elasticity M 0 0 + fluxControl M 1 1 * elasticity M 1 0 = 0 ∧
    concentrationControl M 0 0 * elasticity M 0 0 +
      concentrationControl M 0 1 * elasticity M 1 0 = -1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Fin.sum_univ_two] using flux_control_summation (model p) 1
  · simpa [Fin.sum_univ_two] using concentration_control_summation (model p) 0
  · simpa [Fin.sum_univ_two] using flux_control_connectivity (model p) 1 0
  · simpa [Fin.sum_univ_two] using concentration_control_connectivity (model p) 0 0

/-- Closed forms for the four normalized enzyme derivatives. -/
theorem controls :
    let M := model p
    fluxControl M 1 0 = drainLoss p / totalLoss p ∧
    fluxControl M 1 1 = reverseLoss p / totalLoss p ∧
    concentrationControl M 0 0 = drainLoss p / totalLoss p ∧
    concentrationControl M 0 1 = -drainLoss p / totalLoss p := by
  obtain ⟨hj, hs, hjε, hsε⟩ := control_identities p
  rw [(elasticities p).1, (elasticities p).2, mul_one] at hjε hsε
  have hb : drainLoss p ≠ 0 := (mul_pos p.e₂_pos p.k₂_pos).ne'
  field_simp [hb] at hjε hsε
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply (eq_div_iff (total_pos p).ne').mpr <;> unfold totalLoss
  · linear_combination drainLoss p * hj - hjε
  · linear_combination reverseLoss p * hj + hjε
  · linear_combination drainLoss p * hs - hsε
  · linear_combination reverseLoss p * hs + hsε

end TwoEnzyme

end ChemPaperLib.Kinetics.SensitivityControl

end

namespace ChemPaperLib.Kinetics.SensitivityControl

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions (Fin 2) (Fin 1)) :=
  ⟨TwoEnzyme.model ⟨1, 1, 1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos, one_pos, one_pos⟩⟩

end ChemPaperLib.Kinetics.SensitivityControl
