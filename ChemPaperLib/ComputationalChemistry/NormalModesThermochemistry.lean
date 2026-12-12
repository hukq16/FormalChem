import ChemPaperLib.StatisticalMechanics.BoltzmannGibbs
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Normal modes and harmonic thermochemistry

Cartesian force constants are the quadratic coefficients at a stationary
geometry. Rigid translations and rotations have zero restoring force there.
The positive-curvature hypothesis is used only to obtain positive frequencies
and convergent oscillator traces. Energies use units with hbar = k_B = 1.
Translation, free rigid rotation and electronic energy act on separate state
labels; the translational and rotational spectra can be infinite.
-/

noncomputable section

namespace ChemPaperLib.ComputationalChemistry.NormalModesThermochemistry

open Matrix Module
open scoped BigOperators RealInnerProductSpace

abbrev Vec := Fin 3 → ℝ
abbrev Cart (N : ℕ) := EuclideanSpace ℝ (Fin N × Fin 3)

variable {N : ℕ}

/-- Three sites with nonparallel bond vectors. -/
def Nonlinear (r : Fin N → Vec) : Prop :=
  ∃ i j k, crossProduct (r j - r i) (r k - r i) ≠ 0

/-- Componentwise change of coordinates, constant on each atom. -/
def scaleAtoms (s : Fin N → ℝ) : Cart N →ₗ[ℝ] Cart N where
  toFun x := WithLp.toLp 2 fun p => s p.1 * x p
  map_add' x y := by ext p; exact mul_add ..
  map_smul' c x := by ext p; exact mul_left_comm _ _ _

/-- Infinitesimal translation plus angular velocity crossed with position. -/
def rigidMotion (r : Fin N → Vec) : Vec × Vec →ₗ[ℝ] Cart N where
  toFun u := WithLp.toLp 2 fun p => (u.1 + crossProduct u.2 (r p.1)) p.2
  map_add' u v := by
    ext p
    change ((u.1 + v.1) + crossProduct (u.2 + v.2) (r p.1)) p.2 = _
    simp [map_add, LinearMap.add_apply, Pi.add_apply, add_add_add_comm]
  map_smul' c u := by
    ext p
    change (c • u.1 + crossProduct (c • u.2) (r p.1)) p.2 = _
    simp [LinearMap.smul_apply, mul_add]

/-- The rigid displacements in mass-weighted Cartesian coordinates. -/
def weightedRigid (m : Fin N → ℝ) (r : Fin N → Vec) :=
  (scaleAtoms (fun i => Real.sqrt (m i))).comp (rigidMotion r)

def internalSpace (m : Fin N → ℝ) (r : Fin N → Vec) :=
  (LinearMap.range (weightedRigid m r))ᗮ

private theorem parallel_to {u v : Vec} (hu : u ≠ 0) (h : crossProduct u v = 0) :
    ∃ c : ℝ, c • u = v := by
  by_contra! hn
  exact (crossProduct_ne_zero_iff_linearIndependent.mpr
    ((LinearIndependent.pair_iff' hu).mpr hn)) h

theorem weightedRigid_injective {m : Fin N → ℝ} {r : Fin N → Vec}
    (hm : ∀ i, 0 < m i) (hr : Nonlinear r) : Function.Injective (weightedRigid m r) := by
  apply (LinearMap.ker_eq_bot.mp ?_)
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨t, w⟩ h
  obtain ⟨i, j, k, hijk⟩ := hr
  have rest (a : Fin N) : t + crossProduct w (r a) = 0 := by
    funext b
    have hz := congrArg (fun x : Cart N => x (a, b)) h
    change Real.sqrt (m a) * _ = 0 at hz
    exact (mul_eq_zero.mp hz).resolve_left (Real.sqrt_pos.2 (hm a)).ne'
  have bond (a : Fin N) : crossProduct w (r a - r i) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact add_left_cancel ((rest a).trans (rest i).symm)
  have hw : w = 0 := by
    by_contra hn
    obtain ⟨a, ha⟩ := parallel_to hn (bond j)
    obtain ⟨b, hb⟩ := parallel_to hn (bond k)
    apply hijk
    simp [← ha, ← hb, LinearMap.smul_apply]
  subst w
  simpa using rest i

theorem rigid_rank_six {m : Fin N → ℝ} {r : Fin N → Vec}
    (hm : ∀ i, 0 < m i) (hr : Nonlinear r) :
    finrank ℝ (LinearMap.range (weightedRigid m r)) = 6 := by
  rw [LinearMap.finrank_range_of_inj (weightedRigid_injective hm hr), Module.finrank_prod]
  simp

theorem normal_mode_count {m : Fin N → ℝ} {r : Fin N → Vec}
    (hm : ∀ i, 0 < m i) (hr : Nonlinear r) :
    finrank ℝ (internalSpace m r) = 3 * N - 6 := by
  have h := (LinearMap.range (weightedRigid m r)).finrank_add_finrank_orthogonal
  rw [rigid_rank_six hm hr, finrank_euclideanSpace, Fintype.card_prod] at h
  simp only [Fintype.card_fin] at h
  unfold internalSpace
  omega

/-- Congruence of the Cartesian force matrix by the inverse square root of mass. -/
def weightedHessian (m : Fin N → ℝ) (K : Cart N →ₗ[ℝ] Cart N) :=
  let S := scaleAtoms (fun i => (Real.sqrt (m i))⁻¹)
  S.comp (K.comp S)

private theorem scale_symmetric (s : Fin N → ℝ) : (scaleAtoms s).IsSymmetric := by
  intro x y
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  apply Finset.sum_congr rfl
  intro p _
  change _ * (s _ * _) = (s _ * _) * _
  ring

theorem weightedHessian_symmetric (m : Fin N → ℝ) {K : Cart N →ₗ[ℝ] Cart N}
    (hK : K.IsSymmetric) : (weightedHessian m K).IsSymmetric := by
  intro x y
  unfold weightedHessian
  simp only [LinearMap.comp_apply]
  rw [scale_symmetric, hK, scale_symmetric]

/-- At a minimum, vanishing directional curvature implies zero restoring force.
Apply positivity to the pencil v + t y and look at its discriminant. -/
private theorem kernel_of_flat {K : Cart N →ₗ[ℝ] Cart N} (hs : K.IsSymmetric)
    (hmin : ∀ x, 0 ≤ inner ℝ (K x) x) {v : Cart N} (hv : inner ℝ (K v) v = 0) : K v = 0 := by
  let y := K v
  have hcross : inner ℝ (K y) v = inner ℝ (K v) y := (hs y v).trans (real_inner_comm _ _)
  have pencil (t : ℝ) : 0 ≤ inner ℝ (K y) y * (t * t) + (2 * inner ℝ (K v) y) * t + 0 := by
    have hp := hmin (v + t • y)
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hv, hcross] at hp
    linarith
  have hd := discrim_le_zero pencil
  unfold discrim at hd
  have hn : inner ℝ (K v) y = 0 := by nlinarith [sq_nonneg (inner ℝ (K v) y)]
  exact inner_self_eq_zero.mp hn

theorem weightedHessian_rigid_zero {m : Fin N → ℝ} {r : Fin N → Vec}
    {K : Cart N →ₗ[ℝ] Cart N} (hm : ∀ i, 0 < m i)
    (hzero : ∀ u, K (rigidMotion r u) = 0) (u : Vec × Vec) :
    weightedHessian m K (weightedRigid m r u) = 0 := by
  have he : scaleAtoms (fun i => (Real.sqrt (m i))⁻¹) (weightedRigid m r u) = rigidMotion r u := by
    ext p
    change (Real.sqrt (m p.1))⁻¹ * (Real.sqrt (m p.1) * _) = _
    rw [inv_mul_cancel_left₀ (Real.sqrt_pos.2 (hm _)).ne']
  simp [weightedHessian, he, hzero]

/-- The modes form an orthonormal basis; the eigen-equations hold in the full space. -/
theorem normal_mode_basis {m : Fin N → ℝ} {r : Fin N → Vec} {K : Cart N →ₗ[ℝ] Cart N}
    (hm : ∀ i, 0 < m i) (hr : Nonlinear r) (hs : K.IsSymmetric)
    (hz : ∀ u, K (rigidMotion r u) = 0) :
    ∃ (b : OrthonormalBasis (Fin (3 * N - 6)) ℝ (internalSpace m r)) (lam : Fin (3 * N - 6) → ℝ),
      ∀ i, weightedHessian m K (b i) = lam i • (b i : Cart N) := by
  let H := weightedHessian m K
  have hH := weightedHessian_symmetric m hs
  have hinv (x : Cart N) (_hx : x ∈ internalSpace m r) : H x ∈ internalSpace m r := by
    apply (Submodule.mem_orthogonal _ _).mpr
    rintro _ ⟨u, rfl⟩
    rw [← hH, weightedHessian_rigid_zero hm hz, inner_zero_left]
  have hS := hH.restrict_invariant hinv
  have hd := normal_mode_count hm hr
  exact ⟨hS.eigenvectorBasis hd, hS.eigenvalues hd,
    fun i => congrArg Subtype.val (hS.apply_eigenvectorBasis hd i)⟩

/-- Creation and annihilation on coefficients in the occupation basis. -/
def create (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => Real.sqrt (n + 1) * v n

def annihilate (v : ℕ → ℝ) (n : ℕ) := Real.sqrt (n + 1) * v (n + 1)

/-- Symmetrized oscillator Hamiltonian on coefficient sequences. -/
def oscillatorHamiltonian (w : ℝ) (v : ℕ → ℝ) (n : ℕ) :=
  w / 2 * (create (annihilate v) n + annihilate (create v) n)

theorem oscillator_diagonal (w : ℝ) (v : ℕ → ℝ) (n : ℕ) :
    oscillatorHamiltonian w v n = w * (n + 1 / 2) * v n := by
  cases n with
  | zero => norm_num [oscillatorHamiltonian, create, annihilate, div_eq_mul_inv]
  | succ n =>
    simp only [oscillatorHamiltonian, create, annihilate, Nat.cast_succ, ← mul_assoc,
      Real.mul_self_sqrt (by positivity : 0 ≤ (n : ℝ) + 1),
      Real.mul_self_sqrt (by positivity : 0 ≤ (n : ℝ) + 1 + 1)]
    ring

def level (w : ℝ) (n : ℕ) := oscillatorHamiltonian w (Pi.single n 1) n

private theorem level_eq (w : ℝ) (n : ℕ) : level w n = w * (n + 1 / 2) := by
  simp [level, oscillator_diagonal]

variable {d : ℕ}

/-- Sum Hamiltonian of independent modes, evaluated on a joint occupation state. -/
def vibEnergy (w : Fin d → ℝ) (n : Fin d → ℕ) := ∑ i, level (w i) (n i)

theorem zero_point_isLeast (w : Fin d → ℝ) (hw : ∀ i, 0 ≤ w i) :
    IsLeast (Set.range (vibEnergy w)) ((∑ i, w i) / 2) := by
  have ground : vibEnergy w 0 = (∑ i, w i) / 2 := by
    simp [vibEnergy, level_eq, Finset.sum_mul, div_eq_mul_inv]
  refine ⟨⟨0, ground⟩, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [← ground]
  exact Finset.sum_le_sum fun i _ => by
    simp only [Pi.zero_apply, level_eq, Nat.cast_zero, zero_add]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg _)) (hw i)

def weight {A : Type*} (b : ℝ) (E : A → ℝ) (a : A) := Real.exp (-(b * E a))

def partition {A : Type*} (b : ℝ) (E : A → ℝ) := ∑' a, weight b E a

private theorem level_weight (b w : ℝ) (n : ℕ) :
    weight b (level w) n = Real.exp (-(b * w) / 2) * Real.exp (-(b * w)) ^ n := by
  rw [weight, level_eq, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

/-- Exact convergence condition, including the flat-mode boundary. -/
theorem oscillator_summable_iff (b w : ℝ) :
    Summable (weight b (level w)) ↔ 0 < b * w := by
  simp only [funext (level_weight b w), summable_mul_left_iff (Real.exp_pos _).ne',
    summable_geometric_iff_norm_lt_one, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Real.exp_lt_one_iff, neg_lt_zero]

theorem oscillator_hasSum {b w : ℝ} (hbw : 0 < b * w) :
    HasSum (weight b (level w)) (Real.exp (-(b * w) / 2) / (1 - Real.exp (-(b * w)))) := by
  rw [funext (level_weight b w), div_eq_mul_inv]
  exact (hasSum_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hbw))).mul_left _

private def pairEnergy {A B : Type*} (E : A → ℝ) (F : B → ℝ) (p : A × B) := E p.1 + F p.2

private theorem pair_hasSum {A B : Type*} {E : A → ℝ} {F : B → ℝ} {b x y : ℝ}
    (he : HasSum (weight b E) x) (hf : HasSum (weight b F) y) :
    HasSum (weight b (pairEnergy E F)) (x * y) := by
  have hp := he.mul hf (he.summable.mul_of_nonneg hf.summable
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le))
  convert hp using 1
  funext p
  simp [weight, pairEnergy, mul_add, Real.exp_add, mul_comm]

theorem vibrational_hasSum {b : ℝ} (hb : 0 < b) (w : Fin d → ℝ) (hw : ∀ i, 0 < w i) :
    HasSum (weight b (vibEnergy w)) (∏ i, partition b (level (w i))) := by
  induction d with
  | zero =>
    simpa [weight, vibEnergy] using (hasSum_fintype (weight b (vibEnergy w)))
  | succ d ih =>
    rw [Fin.prod_univ_succ]
    have h0 := ((oscillator_summable_iff b (w 0)).2 (mul_pos hb (hw 0))).hasSum
    have hp := pair_hasSum (E := level (w 0)) (F := vibEnergy (fun i : Fin d => w i.succ))
      h0 (ih (fun i => w i.succ) (fun i => hw i.succ))
    let e := Fin.consEquiv (fun _ : Fin (d + 1) => ℕ)
    apply e.hasSum_iff.mp
    have he (p : ℕ × (Fin d → ℕ)) : weight b (vibEnergy w) (e p) =
        weight b (pairEnergy (level (w 0)) (vibEnergy (fun i : Fin d => w i.succ))) p := by
      unfold weight vibEnergy pairEnergy
      rw [Fin.sum_univ_succ]
      rfl
    exact hp.congr_fun he

open ChemPaperLib.StatisticalMechanics

variable {T R A : Type*} [Fintype A]

/-- Energy of a molecular microstate in the ideal-gas RRHO approximation. -/
def molecularEnergy (t : T → ℝ) (r : R → ℝ) (w : Fin d → ℝ) (a : A → ℝ)
    (p : ((T × R) × (Fin d → ℕ)) × A) :=
  t p.1.1.1 + r p.1.1.2 + vibEnergy w p.1.2 + a p.2

theorem molecular_partition {b : ℝ} (hb : 0 < b) (t : T → ℝ) (r : R → ℝ)
    (w : Fin d → ℝ) (a : A → ℝ) (ht : Summable (weight b t)) (hr : Summable (weight b r))
    (hw : ∀ i, 0 < w i) :
    HasSum (weight b (molecularEnergy t r w a))
      (partition b t * partition b r * partition b (vibEnergy w) * BoltzmannGibbs.Z b a) := by
  have htr := pair_hasSum (E := t) (F := r) ht.hasSum hr.hasSum
  have hv := pair_hasSum (E := pairEnergy t r) (F := vibEnergy w) htr
    (vibrational_hasSum hb w hw).summable.hasSum
  exact pair_hasSum (E := pairEnergy (pairEnergy t r) (vibEnergy w)) (F := a) hv
    (hasSum_fintype (weight b a))

/-- Helmholtz energy as a function of temperature at fixed volume. -/
def helmholtz {I : Type*} (E : I → ℝ) (temp : ℝ) := -temp * Real.log (partition temp⁻¹ E)

def sectorFreeEnergies (t : T → ℝ) (r : R → ℝ) (w : Fin d → ℝ) (a : A → ℝ) :
    Fin 4 → ℝ → ℝ := ![helmholtz t, helmholtz r, helmholtz (vibEnergy w), helmholtz a]

private theorem partition_pos {I : Type*} [Nonempty I] {b : ℝ} {E : I → ℝ}
    (h : Summable (weight b E)) : 0 < partition b E :=
  h.tsum_pos (fun _ => (Real.exp_pos _).le) (Classical.arbitrary I) (Real.exp_pos _)

variable [Nonempty T] [Nonempty R] [Nonempty A]

theorem helmholtz_additive {temp : ℝ} (hp : 0 < temp) (t : T → ℝ) (r : R → ℝ)
    (w : Fin d → ℝ) (a : A → ℝ) (ht : Summable (weight temp⁻¹ t))
    (hr : Summable (weight temp⁻¹ r)) (hw : ∀ i, 0 < w i) :
    helmholtz (molecularEnergy t r w a) temp = ∑ i, sectorFreeEnergies t r w a i temp := by
  have hb := inv_pos.mpr hp
  have hv := partition_pos (vibrational_hasSum hb w hw).summable
  have he : partition temp⁻¹ a = BoltzmannGibbs.Z temp⁻¹ a := tsum_fintype _
  have hzt := partition_pos ht
  have hzr := partition_pos hr
  have hz := (molecular_partition hb t r w a ht hr hw).tsum_eq
  change partition temp⁻¹ (molecularEnergy t r w a) = _ at hz
  simp only [sectorFreeEnergies, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero, helmholtz]
  rw [hz, he, Real.log_mul (mul_pos (mul_pos hzt hzr) hv).ne' (BoltzmannGibbs.Z_pos _ a hb).ne',
    Real.log_mul (mul_pos hzt hzr).ne' hv.ne', Real.log_mul hzt.ne' hzr.ne']
  ring

/-- Entropy, internal energy and constant-volume heat capacity from Helmholtz energy. -/
def thermalCorrections (F : ℝ → ℝ) (temp : ℝ) : ℝ × ℝ × ℝ :=
  let U := fun x => F x - x * deriv F x
  (-deriv F temp, U temp, deriv U temp)

private theorem corrections_eq {F : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ F x) :
    thermalCorrections F x = (-deriv F x, F x - x * deriv F x, -x * deriv (deriv F) x) := by
  have hU : HasDerivAt (fun y => F y - y * deriv F y)
      (deriv F x - (1 * deriv F x + x * deriv (deriv F) x)) x :=
    hf.differentiableAt.hasDerivAt.sub ((hasDerivAt_id x).mul hf.deriv.differentiableAt.hasDerivAt)
  exact congrArg (fun c => (-deriv F x, F x - x * deriv F x, c)) (hU.congr_deriv (by ring)).deriv

open MeasureTheory ProbabilityTheory in
private theorem helmholtz_analytic {I : Type*} [Nonempty I] (E : I → ℝ)
    {temp : ℝ} (h : ∀ᶠ b in nhds temp⁻¹, Summable (weight b E)) (ht : 0 < temp) :
    AnalyticAt ℝ (helmholtz E) temp := by
  let : MeasurableSpace I := ⊤
  have : Countable I := Set.countable_univ_iff.mp (by
    simpa [Function.support, weight, Real.exp_ne_zero] using h.self_of_nhds.countable_support)
  let X := fun i => -E i
  have hint (b : ℝ) (hb : Summable (weight b E)) : Integrable (fun i => Real.exp (b * X i)) Measure.count := by
    apply integrable_count_iff.mpr
    simp only [X, mul_neg, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hb
  have hset : temp⁻¹ ∈ interior (integrableExpSet X Measure.count) :=
    mem_interior_iff_mem_nhds.mpr (h.mono hint)
  have hmgf (b : ℝ) (hb : Summable (weight b E)) : mgf X Measure.count b = partition b E := by
    rw [mgf, integral_countable (hint b hb)]
    simp [X, partition, weight, measureReal_def]
  have ha : AnalyticAt ℝ (fun b => partition b E) temp⁻¹ :=
    (analyticAt_mgf hset).congr (h.mono hmgf)
  exact analyticAt_id.neg.mul ((ha.log (partition_pos h.self_of_nhds)).comp
    (analyticAt_inv ht.ne'))

theorem thermalCorrections_additive {temp : ℝ} (hp : 0 < temp) (t : T → ℝ) (r : R → ℝ)
    (w : Fin d → ℝ) (a : A → ℝ) (ht : ∀ᶠ b in nhds temp⁻¹, Summable (weight b t))
    (hr : ∀ᶠ b in nhds temp⁻¹, Summable (weight b r)) (hw : ∀ i, 0 < w i) :
    thermalCorrections (helmholtz (molecularEnergy t r w a)) temp =
      ∑ i, thermalCorrections (sectorFreeEnergies t r w a i) temp := by
  let F := helmholtz (molecularEnergy t r w a)
  let f := sectorFreeEnergies t r w a
  have hb := inv_pos.mpr hp
  have ha (i : Fin 4) : AnalyticAt ℝ (f i) temp := by
    fin_cases i
    · exact helmholtz_analytic t ht hp
    · exact helmholtz_analytic r hr hp
    · exact helmholtz_analytic (vibEnergy w) ((lt_mem_nhds hb).mono fun _ h =>
        (vibrational_hasSum h w hw).summable) hp
    · exact helmholtz_analytic a (Filter.Eventually.of_forall fun _ => (hasSum_fintype _).summable) hp
  have h : F =ᶠ[nhds temp] (fun x => ∑ i, f i x) := by
    filter_upwards [lt_mem_nhds hp, (continuousAt_inv₀ hp.ne').tendsto.eventually (ht.and hr)]
      with x hx hs
    exact helmholtz_additive hx t r w a hs.1 hs.2 hw
  have hall : ∀ᶠ x in nhds temp, ∀ i, AnalyticAt ℝ (f i) x :=
    Filter.eventually_all.mpr fun i => (ha i).eventually_analyticAt
  have hd : deriv F =ᶠ[nhds temp] (fun x => ∑ i, deriv (f i) x) := by
    filter_upwards [h.deriv, hall] with x hx hax
    exact hx.trans (deriv_fun_sum fun i _ => (hax i).differentiableAt)
  have hdd := hd.deriv_eq.trans (deriv_fun_sum fun i _ => (ha i).deriv.differentiableAt)
  change thermalCorrections F temp = ∑ i, thermalCorrections (f i) temp
  have hF : AnalyticAt ℝ F temp := helmholtz_analytic _ (by
    filter_upwards [lt_mem_nhds hb, ht, hr] with b hbp hbt hbr
    exact (molecular_partition hbp t r w a hbt hbr hw).summable) hp
  rw [corrections_eq hF]
  simp_rw [fun i => corrections_eq (ha i)]
  rw [h.self_of_nhds, hd.self_of_nhds, hdd]
  simp only [← prod_mk_sum, Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

/-- Even a strict minimum can have a divergent harmonic trace in a flat direction. -/
theorem quartic_minimum_flat_mode (b : ℝ) :
    (∀ x : ℝ, x ≠ 0 → (0 : ℝ) ^ 4 < x ^ 4) ∧
    deriv (deriv (fun x : ℝ => x ^ 4)) 0 = 0 ∧ ¬ Summable (weight b (level 0)) := by
  refine ⟨fun x hx => by simpa using (show Even 4 by decide).pow_pos hx, ?_, ?_⟩
  · have hd : deriv (fun x : ℝ => x ^ 4) = fun x => 4 * x ^ 3 := by
      funext x
      norm_num [deriv_pow_field]
    rw [hd, deriv_const_mul_field, deriv_pow_field]
    norm_num
  · simp [oscillator_summable_iff]

/-- Cartesian force constants at a stable, nondegenerate internal minimum. -/
structure ModelAssumptions (m : Fin N → ℝ) (r : Fin N → Vec) (K : Cart N →ₗ[ℝ] Cart N)
    (b : ℝ) : Prop where
  masses : ∀ i, 0 < m i
  geometry : Nonlinear r
  symmetry : K.IsSymmetric
  minimum : ∀ x, 0 ≤ inner ℝ (K x) x
  rigid_curvature : ∀ u, inner ℝ (K (rigidMotion r u)) (rigidMotion r u) = 0
  internal_curvature : ∀ x ∈ internalSpace m r, x ≠ 0 → 0 < inner ℝ (weightedHessian m K x) x
  temperature : 0 < b

/-- Unit masses on a right triangle, with unit curvature on the internal space. -/
private theorem model_realized :
    ∃ (r : Fin 3 → Vec) (K : Cart 3 →ₗ[ℝ] Cart 3), ModelAssumptions (fun _ => 1) r K 1 := by
  let r : Fin 3 → Vec := ![0, ![1, 0, 0], ![0, 1, 0]]
  let V := internalSpace (fun _ => 1) r
  let K : Cart 3 →ₗ[ℝ] Cart 3 := V.starProjection.toLinearMap
  have scale_one (x : Cart 3) : scaleAtoms (fun _ => 1) x = x := by
    ext p
    exact one_mul _
  have rigid_one (u) : weightedRigid (fun _ => 1) r u = rigidMotion r u := by
    simpa only [weightedRigid, LinearMap.comp_apply, Real.sqrt_one] using scale_one (rigidMotion r u)
  have weighted_one (x) : weightedHessian (fun _ => 1) K x = K x := by
    simp only [weightedHessian, LinearMap.comp_apply, Real.sqrt_one, inv_one, scale_one]
  refine ⟨r, K, fun _ => one_pos, ⟨0, 1, 2, ?_⟩, V.starProjection_isSymmetric,
    V.re_inner_starProjection_nonneg, ?_, ?_, one_pos⟩
  · intro hzero
    have h := congrFun hzero 2
    norm_num [r, cross_apply] at h
  · intro u
    have hz : V.starProjection (rigidMotion r u) = 0 :=
      V.starProjection_apply_eq_zero_iff.mpr
        ((LinearMap.range (weightedRigid (fun _ => 1) r)).le_orthogonal_orthogonal ⟨u, rigid_one u⟩)
    change inner ℝ (V.starProjection _) _ = 0
    rw [hz, inner_zero_left]
  · intro x hx hn
    rw [weighted_one]
    change 0 < inner ℝ (V.starProjection x) x
    rw [V.starProjection_eq_self_iff.mpr hx]
    exact real_inner_self_pos.mpr hn

theorem modelAssumptions_bridge {m : Fin N → ℝ} {r : Fin N → Vec} {K : Cart N →ₗ[ℝ] Cart N}
    {b : ℝ} (h : ModelAssumptions m r K b) :
    ∃ (u : OrthonormalBasis (Fin (3 * N - 6)) ℝ (internalSpace m r)) (w : Fin (3 * N - 6) → ℝ),
      (∀ i, 0 < w i ∧ weightedHessian m K (u i) = w i ^ 2 • (u i : Cart N)) ∧
      IsLeast (Set.range (vibEnergy w)) ((∑ i, w i) / 2) ∧
      HasSum (weight b (vibEnergy w))
        (∏ i, Real.exp (-(b * w i) / 2) / (1 - Real.exp (-(b * w i)))) := by
  have hz (u) := kernel_of_flat h.symmetry h.minimum (h.rigid_curvature u)
  obtain ⟨u, lam, hu⟩ := normal_mode_basis h.masses h.geometry h.symmetry hz
  have hpos (i) : 0 < lam i := by
    have hn : (u i : Cart N) ≠ 0 := fun hz => u.toBasis.ne_zero i (Subtype.ext hz)
    have hc := h.internal_curvature (u i) (u i).property hn
    rw [hu, real_inner_smul_left] at hc
    exact pos_of_mul_pos_left hc real_inner_self_nonneg
  let w := fun i => Real.sqrt (lam i)
  have hw (i) : 0 < w i := Real.sqrt_pos.mpr (hpos i)
  refine ⟨u, w, fun i => ⟨hw i, ?_⟩, zero_point_isLeast w (fun i => (hw i).le), ?_⟩
  · simpa [w, Real.sq_sqrt (hpos i).le] using hu i
  · have he (i) : partition b (level (w i)) = Real.exp (-(b * w i) / 2) /
        (1 - Real.exp (-(b * w i))) := (oscillator_hasSum (mul_pos h.temperature (hw i))).tsum_eq
    simpa only [he] using vibrational_hasSum h.temperature w hw

end ChemPaperLib.ComputationalChemistry.NormalModesThermochemistry

end

namespace ChemPaperLib.ComputationalChemistry.NormalModesThermochemistry

theorem modelAssumptions_nonempty :
    ∃ (r : Fin 3 → Vec) (K : Cart 3 →ₗ[ℝ] Cart 3), Nonempty (ModelAssumptions (fun _ => 1) r K 1) := by
  obtain ⟨r, K, h⟩ := model_realized
  exact ⟨r, K, ⟨h⟩⟩

end ChemPaperLib.ComputationalChemistry.NormalModesThermochemistry
