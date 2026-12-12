import ChemPaperLib.StatisticalMechanics.MeanFieldMagnetization
import ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm

/-!
# Lattice gas, Langmuir isotherm and Ising correspondence

Reference: D. Chandler, *Introduction to Modern Statistical Mechanics* (1987), Ch. 3.

## ModelAssumptions

Each site is empty or contains one particle. The finite set of bonds lists each
undirected nearest-neighbour pair once, in increasing order of its site labels.
Each occupied pair contributes −ε and each particle contributes −μ. A regular
graph is needed only for the uniform field. Probabilities are grand canonical.
At zero attraction the finite partition sum factorizes. The pressure law uses
an ideal reservoir with positive pressure, positive reference pressure and β = 1/(kT).
The zero-pressure coverage is the continuous extension of the isotherm.

The pressure transition concerns the homogeneous Weiss approximation on a
regular lattice with positive coordination, attraction, temperature and Boltzmann
constant. Each spin interacts with the common mean of its neighbours. The
equilibrium minimizes the single-site Weiss free energy over physical
magnetizations in [−1,1].
At coexistence either minimizer may be selected. The pressure limits below
concern this variational model. The finite partition identity is exact.
-/

namespace ChemPaperLib.StatisticalMechanics.LatticeGas
noncomputable section
open Filter Set Topology Real
open scoped ContDiff
open BoltzmannGibbs
open MeanFieldMagnetization
open ChemPaperLib.SurfaceAndCatalysis

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- An undirected simple graph represented by its once-counted bonds. -/
structure Bonds (V : Type*) [LinearOrder V] where
  edges : Finset (V × V)
  ordered : ∀ e ∈ edges, e.1 < e.2

def occupation (b : Bool) : ℝ := if b then 1 else 0

def siteEquiv : Bool ≃ Fin 2 where
  toFun b := if b then 0 else 1
  invFun i := decide (i = 0)
  left_inv b := by cases b <;> decide
  right_inv i := by fin_cases i <;> decide

def configurationEquiv (V : Type*) : (V → Bool) ≃ (V → Fin 2) := (Equiv.refl V).arrowCongr siteEquiv

theorem spin_eq (b : Bool) : IsingChain.spin (siteEquiv b) = 2 * occupation b - 1 := by
  cases b <;> norm_num [IsingChain.spin, siteEquiv, occupation]

variable (G : Bonds V)

def degree (i : V) : ℕ :=
  ∑ e ∈ G.edges, ((if e.1 = i then 1 else 0) + (if e.2 = i then 1 else 0))

private theorem sum_endpoints (f : V → ℝ) :
    (∑ e ∈ G.edges, (f e.1 + f e.2)) = ∑ i, (degree G i : ℝ) * f i := by
  classical
  unfold degree
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp [add_mul, ite_mul, Finset.sum_add_distrib]

def gasEnergy (eps mu : ℝ) (n : V → Bool) : ℝ :=
  -eps * (∑ e ∈ G.edges, occupation (n e.1) * occupation (n e.2)) -
    mu * ∑ i, occupation (n i)

def isingEnergy (J : ℝ) (h : V → ℝ) (s : V → Fin 2) : ℝ :=
  -J * (∑ e ∈ G.edges, IsingChain.spin (s e.1) * IsingChain.spin (s e.2)) -
    ∑ i, h i * IsingChain.spin (s i)

def field (d eps mu : ℝ) := (mu + d * eps / 2) / 2

def energyOffset (eps mu : ℝ) : ℝ :=
  -eps * G.edges.card / 4 - mu * Fintype.card V / 2

theorem hamiltonian_correspondence (eps mu : ℝ) (n : V → Bool) :
    gasEnergy G eps mu n =
      isingEnergy G (eps/4) (fun i => field (degree G i) eps mu) (configurationEquiv V n) +
      energyOffset G eps mu := by
  let s := fun i => IsingChain.spin (configurationEquiv V n i)
  have hn (i) : occupation (n i) = (s i + 1) / 2 := by
    change occupation (n i) = (IsingChain.spin (siteEquiv (n i)) + 1) / 2
    rw [spin_eq]; ring
  have he (e : V × V) : occupation (n e.1) * occupation (n e.2) =
      (s e.1 * s e.2 + (s e.1 + s e.2) + 1) / 4 := by rw [hn, hn]; ring
  have hf (i) : field (degree G i) eps mu * s i =
      mu / 2 * s i + eps / 4 * ((degree G i : ℝ) * s i) := by unfold field; ring
  unfold gasEnergy isingEnergy energyOffset
  change _ = -(eps / 4) * (∑ e ∈ G.edges, s e.1 * s e.2) -
    (∑ i, field (degree G i) eps mu * s i) + _
  simp_rw [he, hn, hf]
  simp only [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_one, Finset.card_univ, ← Finset.mul_sum]
  rw [← sum_endpoints G s, Finset.sum_add_distrib]
  ring

theorem regular_hamiltonian {z : ℕ} (hz : ∀ i, degree G i = z) (eps mu : ℝ) (n : V → Bool) :
    gasEnergy G eps mu n = isingEnergy G (eps/4) (fun _ => field z eps mu)
      (configurationEquiv V n) + energyOffset G eps mu := by
  simpa only [hz] using hamiltonian_correspondence G eps mu n

private abbrev spinEnergy (eps mu : ℝ) :=
  isingEnergy G (eps/4) (fun i => field (degree G i) eps mu)

private theorem weight_eq (beta eps mu : ℝ) (n : V → Bool) :
    exp (-(beta * gasEnergy G eps mu n)) = exp (-(beta * energyOffset G eps mu)) *
      exp (-(beta * spinEnergy G eps mu (configurationEquiv V n))) := by
  rw [hamiltonian_correspondence, ← exp_add]; congr 1; unfold spinEnergy; ring

theorem partition_correspondence (beta eps mu : ℝ) :
    Z beta (gasEnergy G eps mu) = exp (-(beta * energyOffset G eps mu)) *
      Z beta (isingEnergy G (eps/4) (fun i => field (degree G i) eps mu)) := by
  classical
  simp only [Z, weight_eq, ← Finset.mul_sum]
  rw [(configurationEquiv V).sum_comp (fun s => exp (-(beta * spinEnergy G eps mu s)))]

theorem grandPotential_correspondence {beta : ℝ} (hb : 0 < beta) (eps mu : ℝ) :
    freeEnergy beta (gasEnergy G eps mu) =
      freeEnergy beta (isingEnergy G (eps/4) (fun i => field (degree G i) eps mu)) +
      energyOffset G eps mu := by
  unfold freeEnergy
  rw [partition_correspondence, Real.log_mul (exp_pos _).ne' (Z_pos _ _ hb).ne', log_exp]
  field_simp; ring

def coverageOfSpin (m : ℝ) := (1+m)/2

def siteCoverage (beta eps mu : ℝ) (i : V) : ℝ :=
  ∑ n, boltz beta (gasEnergy G eps mu) n * occupation (n i)

def siteMagnetization (beta J : ℝ) (h : V → ℝ) (i : V) : ℝ :=
  ∑ s, boltz beta (isingEnergy G J h) s * IsingChain.spin (s i)

theorem coverage_correspondence {beta : ℝ} (hb : 0 < beta) (eps mu : ℝ) (i : V) :
    siteCoverage G beta eps mu i =
      (1 + siteMagnetization G beta (eps/4) (fun j => field (degree G j) eps mu) i) / 2 ∧
    siteCoverage G beta eps mu i ∈ Icc 0 1 := by
  classical
  let w := boltz beta (gasEnergy G eps mu)
  have hw (n) : boltz beta (spinEnergy G eps mu) (configurationEquiv V n) = w n := by
    simp [w, boltz, partition_correspondence, weight_eq, spinEnergy, mul_div_mul_left _ _ (exp_ne_zero _)]
  have hm : siteMagnetization G beta (eps/4) (fun j => field (degree G j) eps mu) i =
      ∑ n, w n * (2 * occupation (n i) - 1) := by
    unfold siteMagnetization
    rw [← (configurationEquiv V).sum_comp]
    apply Finset.sum_congr rfl
    intro n _
    change boltz beta (spinEnergy G eps mu) (configurationEquiv V n) *
      IsingChain.spin (siteEquiv (n i)) = _
    rw [hw, spin_eq]
  have hs : ∑ n, w n = 1 := boltz_sum_one _ _ hb
  change (∑ n, w n * occupation (n i)) = _ ∧ (∑ n, w n * occupation (n i)) ∈ _
  constructor
  · rw [hm]
    simp_rw [mul_sub, mul_one, ← mul_left_comm (2 : ℝ), Finset.sum_sub_distrib, ← Finset.mul_sum, hs]
    ring
  · constructor
    · exact Finset.sum_nonneg fun n _ => mul_nonneg (boltz_pos _ _ hb n).le (by simp [occupation]; split <;> norm_num)
    · rw [← hs]
      apply Finset.sum_le_sum
      intro n _
      cases h : n i <;> simp [occupation, (boltz_pos _ _ hb n).le, w]

/-! ## Independent sites and the ideal reservoir -/

private def siteWeight (x : ℝ) (b : Bool) := exp (x * occupation b)

private theorem independent_weight (beta mu : ℝ) (n : V → Bool) :
    exp (-(beta * gasEnergy G 0 mu n)) = ∏ i, siteWeight (beta*mu) (n i) := by
  simp only [gasEnergy, neg_zero, zero_mul, zero_sub, mul_neg, neg_neg, siteWeight, ← exp_sum,
    ← Finset.mul_sum, mul_assoc]

theorem independent_partition (beta mu : ℝ) :
    Z beta (gasEnergy G 0 mu) = (1 + exp (beta*mu)) ^ Fintype.card V := by
  classical
  simp only [Z, independent_weight, ← Fintype.prod_sum]
  simp [siteWeight, occupation, add_comm]

theorem independent_coverage (beta mu : ℝ) (i : V) :
    siteCoverage G beta 0 mu i = exp (beta*mu) / (1 + exp (beta*mu)) := by
  classical
  let w := fun b => siteWeight (beta*mu) b / (1 + exp (beta*mu))
  have hd : 0 < 1 + exp (beta*mu) := by positivity
  have hw : ∑ b, w b = 1 := by
    rw [Fintype.sum_bool]
    simp [w, siteWeight, occupation]
    field_simp; ring
  have hprod (n : V → Bool) : boltz beta (gasEnergy G 0 mu) n = ∏ j, w (n j) := by
    simp [boltz, independent_weight, independent_partition, w, Finset.prod_div_distrib]
  let f (j : V) (b : Bool) := w b * (if j = i then occupation b else 1)
  have hf (n : V → Bool) : boltz beta (gasEnergy G 0 mu) n * occupation (n i) =
      ∏ j, f j (n j) := by
    simp only [f, Finset.prod_mul_distrib, Fintype.prod_ite_eq', hprod]
  unfold siteCoverage
  simp_rw [hf]
  rw [← Fintype.prod_sum, Finset.prod_eq_single i]
  · simp [f, w, siteWeight, occupation]
  · intro j _ hj
    simpa [f, hj] using hw
  · simp

def reservoirMu (beta mu0 p0 p : ℝ) := mu0 + (1/beta) * log (p/p0)

def meanCoverage (beta eps mu : ℝ) := (∑ i, siteCoverage G beta eps mu i) / Fintype.card V

def meanMagnetization (beta J : ℝ) (h : V → ℝ) :=
  (∑ i, siteMagnetization G beta J h i) / Fintype.card V

theorem mean_coverage_correspondence [Nonempty V] {beta : ℝ} (hb : 0 < beta) (eps mu : ℝ) :
    meanCoverage G beta eps mu = coverageOfSpin (meanMagnetization G beta (eps/4)
      (fun i => field (degree G i) eps mu)) ∧ meanCoverage G beta eps mu ∈ Icc 0 1 := by
  have hN : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have h := coverage_correspondence G hb eps mu
  unfold meanCoverage meanMagnetization coverageOfSpin
  constructor
  · simp only [fun i => (h i).1, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_one, Finset.card_univ]
    field_simp
  · refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (h i).2.1) hN.le, (div_le_one hN).2 ?_⟩
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => (h i).2.2)

theorem noninteracting_mean [Nonempty V] (beta mu : ℝ) :
    meanCoverage G beta 0 mu = exp (beta*mu)/(1+exp (beta*mu)) := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [meanCoverage, independent_coverage, nsmul_eq_mul, mul_div_cancel_left₀ _ hN]

theorem independent_langmuir {beta p0 p : ℝ} (hb : 0 < beta) (hp0 : 0 < p0)
    (hp : 0 < p) (mu0 : ℝ) (i : V) :
    siteCoverage G beta 0 (reservoirMu beta mu0 p0 p) i =
      LangmuirIsotherm.coverage (exp (beta*mu0)/p0) p := by
  have he : beta * reservoirMu beta mu0 p0 p = beta*mu0 + log (p/p0) := by
    unfold reservoirMu; field_simp
  rw [independent_coverage, he, exp_add, exp_log (div_pos hp hp0)]
  unfold LangmuirIsotherm.coverage
  ring_nf

theorem langmuir_pressure_law {p0 : ℝ} (hp0 : 0 < p0) (beta mu0 : ℝ) :
    let K := exp (beta*mu0)/p0
    0 < K ∧ StrictMonoOn (LangmuirIsotherm.coverage K) (Ioi 0) ∧
    StrictConcaveOn ℝ (Ioi 0) (LangmuirIsotherm.coverage K) ∧
    LangmuirIsotherm.coverage K 0 = 0 ∧ Tendsto (LangmuirIsotherm.coverage K) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (LangmuirIsotherm.coverage K) atTop (𝓝 1) := by
  dsimp only
  have hk := div_pos (exp_pos (beta*mu0)) hp0
  exact ⟨hk, LangmuirIsotherm.coverage_strictMonoOn hk,
    LangmuirIsotherm.coverage_strictConcaveOn hk, by simp [LangmuirIsotherm.coverage],
    LangmuirIsotherm.coverage_tendsto_zero hk, LangmuirIsotherm.coverage_tendsto_one hk⟩

/-! ## Homogeneous mean-field isotherm -/

/-- Physical parameters of homogeneous attractive Weiss theory and its ideal reservoir. -/
structure ModelAssumptions (z : ℕ) (eps k T p0 : ℝ) : Prop where
  coordination_pos : 0 < z
  attraction_pos : 0 < eps
  boltzmann_pos : 0 < k
  temperature_pos : 0 < T
  referencePressure_pos : 0 < p0

private theorem logistic_tanh (x : ℝ) :
    coverageOfSpin (tanh x) = 1 / (1 + exp (-(2*x))) := by
  rw [coverageOfSpin, tanh_eq, show -(2*x) = -x + -x by ring, exp_add, exp_neg]
  field_simp [exp_ne_zero, show exp x + (exp x)⁻¹ ≠ 0 by positivity,
    show 1 + (exp x)⁻¹ * (exp x)⁻¹ ≠ 0 by positivity]
  ring

theorem weiss_iff_frumkin (beta z eps mu m : ℝ) :
    SelfConsistent beta (z*eps/4) (field z eps mu) m ↔
      coverageOfSpin m = 1 / (1 + exp (-(beta * (mu + z*eps*coverageOfSpin m)))) := by
  have he : beta * (mu + z*eps*coverageOfSpin m) =
      2 * (beta * (z*eps/4*m + field z eps mu)) := by unfold coverageOfSpin field; ring
  rw [he, ← logistic_tanh]
  unfold SelfConsistent coverageOfSpin
  constructor <;> intro h <;> linarith

theorem frumkin_log_odds {beta z eps mu m : ℝ}
    (hm : SelfConsistent beta (z*eps/4) (field z eps mu) m) :
    log (coverageOfSpin m / (1-coverageOfSpin m)) =
      beta * (mu + z*eps*coverageOfSpin m) := by
  let x := beta * (mu + z*eps*coverageOfSpin m)
  have h : coverageOfSpin m = 1 / (1 + exp (-x)) :=
    (weiss_iff_frumkin ..).mp hm
  change _ = x
  have he : coverageOfSpin m / (1-coverageOfSpin m) = exp x := by
    rw [h, exp_neg]
    field_simp [exp_ne_zero, show 1 + (exp x)⁻¹ ≠ 0 by positivity]
    ring
  rw [he, log_exp]

/-- On the open physical interval the log-odds equation is reversible. -/
theorem frumkin_log_iff {beta z eps mu m : ℝ} (hq : coverageOfSpin m ∈ Ioo 0 1) :
    SelfConsistent beta (z*eps/4) (field z eps mu) m ↔
    log (coverageOfSpin m / (1-coverageOfSpin m)) = beta * (mu + z*eps*coverageOfSpin m) := by
  refine ⟨frumkin_log_odds, ?_⟩
  intro h
  apply (weiss_iff_frumkin ..).2
  rw [← h, exp_neg, exp_log (div_pos hq.1 (sub_pos.mpr hq.2))]
  field_simp [hq.1.ne', (sub_pos.mpr hq.2).ne']
  ring

def criticalTemp (z : ℕ) (eps k : ℝ) := curieTemperature (eps/4) z k

theorem critical_scale {z : ℕ} {eps k T p0 : ℝ} (M : ModelAssumptions z eps k T p0) :
    criticalTemp z eps k = z*eps/(4*k) ∧ (k * criticalTemp z eps k)⁻¹ * z * eps = 4 := by
  obtain ⟨hz, he, hk, _, _⟩ := M
  have hz' : (z : ℝ) ≠ 0 := by exact_mod_cast hz.ne'
  unfold criticalTemp curieTemperature
  constructor <;> field_simp

def coexistencePressure (beta z eps mu0 p0 : ℝ) := p0 * exp (-(beta * (mu0 + z*eps/2)))

theorem coexistence_field {beta p0 : ℝ} (hb : 0 < beta) (hp0 : 0 < p0) (z eps mu0 : ℝ) :
    let pc := coexistencePressure beta z eps mu0 p0
    reservoirMu beta mu0 p0 pc = -(z*eps/2) ∧ field z eps (reservoirMu beta mu0 p0 pc) = 0 := by
  have he : reservoirMu beta mu0 p0 (coexistencePressure beta z eps mu0 p0) = -(z*eps/2) := by
    simp [reservoirMu, coexistencePressure, mul_div_cancel_left₀ _ hp0.ne', log_exp]
    field_simp; ring
  exact ⟨he, by rw [he]; simp [field]⟩

private theorem smooth_tanh : ContDiff ℝ ∞ tanh := by
  simp_rw [funext tanh_eq_sinh_div_cosh]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x => (cosh_pos x).ne'

private theorem tanh_inc : StrictMono tanh :=
  strictMono_of_deriv_pos fun x => by
    rw [(hasDerivAt_tanh x).deriv]
    linarith [tanh_sq_lt_one x]

/-- Above criticality the internal-field coordinate u smoothly parametrizes
all applied fields through βh = u − βK tanh u. -/
private theorem hot_inverse {a : ℝ} (ha : 0 < a) (hc : a < 1) :
    ∃ e : ℝ ≃o ℝ, (∀ u, e u = u - a*tanh u) ∧ ContDiff ℝ ∞ (e.symm : ℝ → ℝ) := by
  let f (u : ℝ) := u - a*tanh u
  have hd (u) : HasDerivAt f (1 - a*(1-tanh u^2)) u :=
    (hasDerivAt_id u).sub ((hasDerivAt_tanh u).const_mul a)
  have hpos (u) : 0 < 1 - a*(1-tanh u^2) := by nlinarith [mul_nonneg ha.le (sq_nonneg (tanh u))]
  have hmono : StrictMono f := strictMono_of_deriv_pos fun u => (hd u).deriv ▸ hpos u
  have hsm : ContDiff ℝ ∞ f := contDiff_id.sub (contDiff_const.mul smooth_tanh)
  have hsur : Function.Surjective f := by
    intro b
    have H := intermediate_value_Icc (show b-a ≤ b+a by linarith) hsm.continuous.continuousOn
    have hb : b ∈ Icc (f (b-a)) (f (b+a)) := by
      unfold f
      constructor
      · nlinarith [mul_lt_mul_of_pos_left (neg_one_lt_tanh (b-a)) ha]
      · nlinarith [mul_lt_mul_of_pos_left (tanh_lt_one (b+a)) ha]
    obtain ⟨x, _, hx⟩ := H hb
    exact ⟨x, hx⟩
  let e := hmono.orderIsoOfSurjective f hsur
  exact ⟨e, fun _ => rfl, e.toHomeomorph.contDiff_symm_deriv (fun u => (hpos u).ne') hd hsm⟩

def pressureField (beta z eps mu0 p0 p : ℝ) := field z eps (reservoirMu beta mu0 p0 p)

private theorem pressure_inc {beta p0 : ℝ} (hb : 0 < beta) (hp0 : 0 < p0) (z eps mu0 : ℝ) :
    StrictMonoOn (pressureField beta z eps mu0 p0) (Ioi 0) := by
  intro x hx y _ hxy
  have hl := log_lt_log (div_pos hx hp0) (div_lt_div_of_pos_right hxy hp0)
  unfold pressureField field reservoirMu
  linarith [mul_lt_mul_of_pos_left hl (one_div_pos.mpr hb)]

private theorem smooth_pressure {p0 : ℝ} (hp0 : 0 < p0) (beta z eps mu0 : ℝ) :
    ContDiffOn ℝ ∞ (pressureField beta z eps mu0 p0) (Ioi 0) := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  change 0 < p at hp
  unfold pressureField field reservoirMu
  fun_prop (disch := positivity)

theorem high_temperature_isotherm {z : ℕ} {eps k T p0 : ℝ} (M : ModelAssumptions z eps k T p0)
    (hot : criticalTemp z eps k < T) (mu0 : ℝ) :
    let beta := (k*T)⁻¹
    ∃ theta : ℝ → ℝ, ContDiffOn ℝ ∞ theta (Ioi 0) ∧ StrictMonoOn theta (Ioi 0) ∧
      ∀ p, 0 < p → ∀ q, (q = 1 / (1 + exp (-(beta *
        (reservoirMu beta mu0 p0 p + z*eps*q))))) ↔ q = theta p := by
  let beta := (k*T)⁻¹
  let K := (z:ℝ)*eps/4
  let H := pressureField beta z eps mu0 p0
  have hb : 0 < beta := inv_pos.mpr (mul_pos M.boltzmann_pos M.temperature_pos)
  have hz : (0:ℝ) < z := by exact_mod_cast M.coordination_pos
  have hK : 0 < K := by dsimp [K]; exact div_pos (mul_pos hz M.attraction_pos) (by norm_num)
  have hc : beta*K < 1 := by
    rw [(critical_scale M).1, div_lt_iff₀ (mul_pos (by norm_num) M.boltzmann_pos)] at hot
    dsimp [beta,K]
    rw [inv_mul_eq_div, div_lt_one (mul_pos M.boltzmann_pos M.temperature_pos)]
    linarith
  obtain ⟨e, he, hs⟩ := hot_inverse (mul_pos hb hK) hc
  let u := fun p => e.symm (beta*H p)
  refine ⟨fun p => coverageOfSpin (tanh (u p)), ?_, ?_, ?_⟩
  · have hH := smooth_pressure M.referencePressure_pos beta (z:ℝ) eps mu0
    have hu : ContDiffOn ℝ ∞ u (Ioi 0) :=
      hs.comp_contDiffOn (contDiffOn_const.mul hH)
    exact (contDiffOn_const.add (smooth_tanh.comp_contDiffOn hu)).div_const 2
  · intro x hx y hy hxy
    have h := pressure_inc hb M.referencePressure_pos (z:ℝ) eps mu0 hx hy hxy
    have hu : u x < u y := e.symm.strictMono (mul_lt_mul_of_pos_left h hb)
    unfold coverageOfSpin
    linarith [tanh_inc hu]
  · intro p _ q
    let m := 2*q-1
    have hq : coverageOfSpin m = q := by unfold m coverageOfSpin; ring
    have hiff := weiss_iff_frumkin beta (z:ℝ) eps (reservoirMu beta mu0 p0 p) m
    rw [hq] at hiff
    change (q = 1 / (1 + exp (-(beta * (_ + _ * q))))) ↔ _
    rw [← hiff]
    have hu : u p - beta*K*tanh (u p) = beta*H p := by
      rw [← he]; exact e.apply_symm_apply _
    change (m = tanh (beta * (K*m + H p))) ↔ _
    constructor
    · intro hm
      have ha : e (beta*(K*m+H p)) = beta*H p := by rw [he, ← hm]; ring
      have heq : beta*(K*m+H p) = u p := e.injective (ha.trans (e.apply_symm_apply _).symm)
      rw [← hq, hm, heq]
    · intro hq'
      have hm : m = tanh (u p) := by dsimp [m]; rw [hq']; unfold coverageOfSpin; ring
      rw [hm, show beta*(K*tanh (u p)+H p) = u p by linarith [hu, mul_add beta (K*tanh (u p)) (H p)]]

/-- The physical order parameter lies in the closed spin interval. -/
def Equilibrium (beta K h m : ℝ) : Prop :=
  m ∈ Icc (-1) 1 ∧ IsMinOn (mfFreeEnergy beta K h) (Icc (-1) 1) m

private theorem energy_cont (beta K : ℝ) :
    Continuous (fun x : ℝ × ℝ => mfFreeEnergy beta K x.1 x.2) := by
  unfold mfFreeEnergy
  fun_prop (disch := intro x; positivity)

theorem equilibrium_exists (beta K h : ℝ) : ∃ m, Equilibrium beta K h m := by
  apply isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by norm_num))
  exact ((energy_cont beta K).comp (continuous_const.prodMk continuous_id)).continuousOn

/-- Outside the physical interval the Weiss energy slopes back towards it.
Thus each constrained equilibrium also minimizes over all real trial spins. -/
theorem equilibrium_global {beta K h m : ℝ} (hb : 0 < beta) (hK : 0 < K)
    (hm : Equilibrium beta K h m) (x : ℝ) : mfFreeEnergy beta K h m ≤ mfFreeEnergy beta K h x := by
  let F := mfFreeEnergy beta K h
  have hd := fun u => mfFreeEnergy_hasDerivAt beta K h u hb.ne'
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt
  rcases lt_or_ge x (-1) with hl | hl
  · have hanti : StrictAntiOn F (Iic (-1)) := by
      apply strictAntiOn_of_deriv_neg (convex_Iic _) hc.continuousOn
      intro u hu
      rw [interior_Iic] at hu
      change deriv (mfFreeEnergy beta K h) u < 0
      rw [(hd u).deriv]
      exact mul_neg_of_pos_of_neg hK (sub_neg.mpr (hu.trans (neg_one_lt_tanh _)))
    exact (isMinOn_iff.mp hm.2 _ ⟨le_rfl, by norm_num⟩).trans
      (hanti hl.le (mem_Iic.mpr le_rfl) hl).le
  rcases le_or_gt x 1 with hr | hr
  · exact isMinOn_iff.mp hm.2 x ⟨hl, hr⟩
  · have hmono : StrictMonoOn F (Ici 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici _) hc.continuousOn
      intro u hu
      rw [interior_Ici] at hu
      change 0 < deriv (mfFreeEnergy beta K h) u
      rw [(hd u).deriv]
      exact mul_pos hK (sub_pos.mpr ((tanh_lt_one _).trans hu))
    exact (isMinOn_iff.mp hm.2 _ ⟨by norm_num, le_rfl⟩).trans
      (hmono (mem_Ici.mpr le_rfl) hr.le hr).le

theorem equilibrium_selfConsistent {beta K h m : ℝ} (hb : 0 < beta) (hK : 0 < K)
    (hm : Equilibrium beta K h m) : SelfConsistent beta K h m := by
  apply (mfFreeEnergy_deriv_eq_zero_iff _ _ _ _ hb.ne' hK.ne').mp
  exact (show IsLocalMin (mfFreeEnergy beta K h) m from
    Eventually.of_forall (equilibrium_global hb hK hm)).deriv_eq_zero

/-- Reflection of the trial magnetization favours alignment with the field. -/
private theorem aligned {beta K h m : ℝ} (hb : 0 < beta) (hK : 0 < K)
    (hm : Equilibrium beta K h m) : 0 ≤ h*m := by
  by_contra! hn
  have hc : cosh (beta*(K*m+h)) < cosh (beta*(K*(-m)+h)) := by
    apply cosh_lt_cosh.mpr
    rw [abs_mul, abs_mul]
    apply mul_lt_mul_of_pos_left _ (abs_pos.mpr hb.ne')
    apply sq_lt_sq.mp
    nlinarith [mul_neg_of_pos_of_neg hK hn]
  have hlog := log_lt_log (show 0 < 2*cosh (beta*(K*m+h)) by positivity)
    (mul_lt_mul_of_pos_left hc (by norm_num : (0:ℝ)<2))
  have hle := equilibrium_global hb hK hm (-m)
  unfold mfFreeEnergy at hle
  nlinarith [mul_lt_mul_of_pos_left hlog (inv_pos.mpr hb)]

private theorem zero_field_limit {beta K t : ℝ} (hb : 0 < beta) (hK : 0 < K)
    (ht : t ∈ Ioo 0 1) (ha : beta*K = t⁻¹)
    {l : Filter ℝ} [IsCountablyGenerated l] {H m : ℝ → ℝ} (hH : Tendsto H l (𝓝 0))
    (hm : ∀ᶠ p in l, Equilibrium beta K (H p) (m p)) {a b target : ℝ}
    (hmem : ∀ᶠ p in l, m p ∈ Icc a b)
    (hsel : ∀ x ∈ Icc a b, x = -spontaneous t ∨ x = spontaneous t → x = target) :
    Tendsto m l (𝓝 target) := by
  apply isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt hmem
  intro x hx hcluster
  apply hsel x hx
  by_contra! hne
  obtain ⟨seq, hxlim, hp⟩ := hcluster.exists_seq_tendsto
  have hu := hH.comp hp
  have hc := energy_cont beta K
  have h1 := hc.continuousAt.tendsto.comp (hu.prodMk_nhds hxlim)
  have h2 := hc.continuousAt.tendsto.comp (hu.prodMk_nhds (tendsto_const_nhds (x := spontaneous t)))
  have hle : mfFreeEnergy beta K 0 x ≤ mfFreeEnergy beta K 0 (spontaneous t) :=
    le_of_tendsto_of_tendsto h1 h2 ((hp.eventually hm).mono fun _ h => equilibrium_global hb hK h _)
  exact (not_lt_of_ge hle) ((ordered_extrema hb hK ht ha).2.1 x hne.1 hne.2)

/-- Any equilibrium selection, including either tie choice at coexistence,
has the same two one-sided pressure limits. -/
theorem condensation_jump {z : ℕ} {eps k T p0 : ℝ} (M : ModelAssumptions z eps k T p0)
    (cold : T < criticalTemp z eps k) (mu0 : ℝ) :
    let beta := (k*T)⁻¹
    let K := (z:ℝ)*eps/4
    let pc := coexistencePressure beta z eps mu0 p0
    let star := spontaneous (T / criticalTemp z eps k)
    let lo := coverageOfSpin (-star)
    let hi := coverageOfSpin star
    0 < pc ∧ lo < 1/2 ∧ 1/2 < hi ∧ hi-lo = star ∧ 0 < star ∧
      ∀ m : ℝ → ℝ, (∀ p, 0 < p → Equilibrium beta K (pressureField beta z eps mu0 p0 p) (m p)) →
        Tendsto (fun p => coverageOfSpin (m p)) (𝓝[<] pc) (𝓝 lo) ∧
        Tendsto (fun p => coverageOfSpin (m p)) (𝓝[>] pc) (𝓝 hi) := by
  dsimp only
  let beta := (k*T)⁻¹
  let K := (z:ℝ)*eps/4
  let H := pressureField beta z eps mu0 p0
  let pc := coexistencePressure beta z eps mu0 p0
  let t := T / criticalTemp z eps k
  have hpc : 0 < pc := mul_pos M.referencePressure_pos (exp_pos _)
  have hb : 0 < beta := inv_pos.mpr (mul_pos M.boltzmann_pos M.temperature_pos)
  have hz : (0:ℝ) < z := by exact_mod_cast M.coordination_pos
  have hK : 0 < K := div_pos (mul_pos hz M.attraction_pos) (by norm_num)
  have hTc : 0 < criticalTemp z eps k := M.temperature_pos.trans cold
  have ht : t ∈ Ioo 0 1 := ⟨div_pos M.temperature_pos hTc, (div_lt_one hTc).mpr cold⟩
  have ha : beta*K = t⁻¹ := by
    unfold beta K t criticalTemp curieTemperature
    rw [inv_div]; ring
  have hs := (spontaneous_mem ht).1
  refine ⟨hpc, ?_, ?_, ?_, hs, ?_⟩
  · change (1 + -spontaneous t)/2 < 1/2
    linarith
  · change 1/2 < (1 + spontaneous t)/2
    linarith
  · unfold coverageOfSpin; ring
  intro m hm
  have h0 : H pc = 0 := (coexistence_field hb M.referencePressure_pos (z:ℝ) eps mu0).2
  have hlim : Tendsto H (𝓝 pc) (𝓝 0) := by
    rw [← h0]
    exact ((smooth_pressure M.referencePressure_pos beta (z:ℝ) eps mu0).continuousOn.continuousAt
      (Ioi_mem_nhds hpc)).tendsto
  have inc : StrictMonoOn H (Ioi 0) := pressure_inc hb M.referencePressure_pos _ _ _
  have hmin : ∀ᶠ p in 𝓝 pc, Equilibrium beta K (H p) (m p) := by
    filter_upwards [Ioi_mem_nhds hpc] with p hp using hm p hp
  have hc : Continuous coverageOfSpin := by unfold coverageOfSpin; fun_prop
  constructor
  · apply hc.continuousAt.tendsto.comp
    apply zero_field_limit hb hK ht ha (hlim.mono_left nhdsWithin_le_nhds)
      (hmin.filter_mono nhdsWithin_le_nhds) (a := -1) (b := 0)
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hpc)] with p hp hp0
      have hh : H p < 0 := (inc hp0 hpc hp).trans_eq h0
      exact ⟨(hm p hp0).1.1, le_of_not_gt fun hmpos =>
        (aligned hb hK (hm p hp0)).not_gt (mul_neg_of_neg_of_pos hh hmpos)⟩
    · intro x hx h
      rcases h with h | h
      · exact h
      · linarith [hx.2]
  · apply hc.continuousAt.tendsto.comp
    apply zero_field_limit hb hK ht ha (hlim.mono_left nhdsWithin_le_nhds)
      (hmin.filter_mono nhdsWithin_le_nhds) (a := 0) (b := 1)
    · filter_upwards [self_mem_nhdsWithin] with p hp
      have hh : 0 < H p := h0 ▸ inc hpc (hpc.trans hp) hp
      exact ⟨le_of_not_gt fun hmneg =>
        (aligned hb hK (hm p (hpc.trans hp))).not_gt (mul_neg_of_pos_of_neg hh hmneg), (hm p (hpc.trans hp)).1.2⟩
    · intro x hx h
      rcases h with h | h
      · linarith [hx.1]
      · exact h

/-- An equilibrium isotherm exists and is discontinuous at coexistence for T < Tc. -/
theorem discontinuous_equilibrium {z : ℕ} {eps k T p0 : ℝ} (M : ModelAssumptions z eps k T p0)
    (cold : T < criticalTemp z eps k) (mu0 : ℝ) :
    let beta := (k*T)⁻¹
    let pc := coexistencePressure beta z eps mu0 p0
    ∃ m : ℝ → ℝ, (∀ p, 0 < p → Equilibrium beta (z*eps/4)
      (pressureField beta z eps mu0 p0 p) (m p)) ∧
      ¬ ContinuousAt (fun p => coverageOfSpin (m p)) pc := by
  dsimp only
  let beta := (k*T)⁻¹
  let pc := coexistencePressure beta z eps mu0 p0
  let H := pressureField beta z eps mu0 p0
  choose m hm using fun p => equilibrium_exists beta ((z:ℝ)*eps/4) (H p)
  refine ⟨m, fun p _ => hm p, ?_⟩
  intro hcont
  obtain ⟨_, hlo, hhi, _, _, limits⟩ := condensation_jump M cold mu0
  obtain ⟨hl, hr⟩ := limits m fun p _ => hm p
  have hleft := tendsto_nhds_unique hl (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  have hright := tendsto_nhds_unique hr (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  linarith

/-! ## Worked examples -/

/-- Two adjacent sites with one bond. -/
def dimer : Bonds (Fin 2) where
  edges := {(0,1)}
  ordered := by simp

theorem dimer_partition (beta eps mu : ℝ) :
    Z beta (gasEnergy dimer eps mu) = 1 + 2*exp (beta*mu) + exp (beta*(eps+2*mu)) := by
  let e := (finTwoArrowEquiv Bool).symm
  unfold Z
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, gasEnergy, Fin.sum_univ_two]
  simp [e, finTwoArrowEquiv, dimer, occupation]
  ring_nf

theorem dimer_numeric :
    Z 1 (gasEnergy dimer (log 2) 0) = 5 ∧
    meanCoverage dimer 1 0 (log 3) = 3/4 ∧ criticalTemp 4 2 1 = 2 ∧
    0 < spontaneous ((1:ℝ)/2) := by
  rw [dimer_partition, noninteracting_mean]
  norm_num [criticalTemp, curieTemperature, Real.exp_log]
  exact (spontaneous_mem (show (1:ℝ)/2 ∈ Ioo 0 1 by constructor <;> norm_num)).1

/-- At z = 4, ε = 2 and k = T = 1, choosing μ° = −4 puts coexistence at unit pressure. -/
theorem unit_pressure_jump :
    ∃ m : ℝ → ℝ, (∀ p, 0 < p → Equilibrium 1 2 (pressureField 1 4 2 (-4) 1 p) (m p)) ∧
      ¬ ContinuousAt (fun p => coverageOfSpin (m p)) 1 := by
  have M : ModelAssumptions 4 2 1 1 1 := ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have h := discontinuous_equilibrium M (by norm_num [criticalTemp, curieTemperature]) (-4)
  norm_num [coexistencePressure] at h
  exact h

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions 4 2 1 1 1) := by
  refine ⟨⟨by decide, ?_, ?_, ?_, ?_⟩⟩ <;> norm_num

end ChemPaperLib.StatisticalMechanics.LatticeGas
