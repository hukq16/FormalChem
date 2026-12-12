import Mathlib
import ChemPaperLib.StatisticalMechanics.IsingChain

/-!
# Bragg–Williams / Weiss mean-field magnetization

Mean-field (Bragg–Williams) theory of the Ising ferromagnet on a lattice with
coordination number `z` and nearest-neighbour coupling `J`, following Pathria and
Beale, *Statistical Mechanics*, 3rd ed. (2011), Ch. 12.  The dimensionless argument of the
single-spin partition function is β (K m + h), with K = J q and β = 1 / (k T).
The log-cosh and spin-entropy free energies yield the same stationarity equation.

## ModelAssumptions

The lattice has positive integer coordination q, ferromagnetic exchange J > 0,
Boltzmann constant k > 0 and absolute temperature T > 0. The Weiss approximation
replaces the neighbours of each spin by their common magnetization m. The
zero-field phase boundary is Tc = J q / k. The ordered zero-field branch is
parametrized by the reduced temperature T / Tc, and the critical isotherm by
the reduced field h / (k Tc). Susceptibility is differentiated with respect
to the physical field h coupled to a spin of magnitude one.

For x > 0 the secant tanh(x) / x decreases strictly from one, giving uniqueness
of the positive ordered branch. The cubic limit (x - tanh x) / x³ → 1/3 fixes
the order-parameter and critical-isotherm amplitudes. Inverting the local
field–magnetization relation gives both susceptibility amplitudes.
-/

namespace ChemPaperLib.StatisticalMechanics.MeanFieldMagnetization

noncomputable section
open Set Filter Topology Real

/-! ## Hyperbolic-tangent calculus lemmas -/

/-- Derivative of `tanh`: `tanh' x = 1 - tanh² x`. -/
theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt tanh (1 - tanh x ^ 2) x := by
  have hc : cosh x ≠ 0 := (cosh_pos x).ne'
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc
  have hfun : tanh = fun y => sinh y / cosh y := funext tanh_eq_sinh_div_cosh
  rw [hfun]
  convert h using 1
  beta_reduce
  field_simp

/-- `tanh` is continuous. -/
theorem continuous_tanh : Continuous tanh := by
  have h : tanh = fun y => sinh y / cosh y := funext tanh_eq_sinh_div_cosh
  rw [h]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x => (cosh_pos x).ne'

/-- `tanh` is strictly positive on the positive reals. -/
theorem tanh_pos {x : ℝ} (hx : 0 < x) : 0 < tanh x := by
  rw [tanh_eq_sinh_div_cosh]
  exact div_pos (sinh_pos_iff.mpr hx) (cosh_pos x)

private def deficit (x : ℝ) := x - tanh x

private theorem deficit_inc : StrictMonoOn deficit (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0) (continuous_id.sub continuous_tanh).continuousOn
  intro x hx
  rw [interior_Ici] at hx
  have hd : HasDerivAt deficit (1 - (1 - tanh x ^ 2)) x := (hasDerivAt_id x).sub (hasDerivAt_tanh x)
  change 0 < deriv deficit x
  rw [hd.deriv, sub_sub_cancel]
  exact sq_pos_of_pos (tanh_pos hx)

/-- The elementary strict inequality driving the paramagnetic phase: `tanh x < x`
for every `x > 0`.  Equivalently `t ↦ t - tanh t` is strictly increasing on `[0, ∞)`
because its derivative is `tanh² t`. -/
theorem tanh_lt_self {x : ℝ} (hx : 0 < x) : tanh x < x := by
  have h := deficit_inc (mem_Ici.mpr le_rfl) hx.le hx
  simpa [deficit] using h

/-- Reflection of `tanh_lt_self`: `x < tanh x` for every `x < 0`. -/
theorem self_lt_tanh {x : ℝ} (hx : x < 0) : x < tanh x := by
  have h := tanh_lt_self (show 0 < -x by linarith)
  rw [tanh_neg] at h
  linarith

/-! ## Inverse-tangent (`artanh`) calculus -/

/-- Derivative of `artanh` on `(-1, 1)`: `artanh' x = 1 / (1 - x²)`.  Built from the
logarithmic form `artanh x = ½ (log (1 + x) - log (1 - x))`. -/
theorem hasDerivAt_artanh {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt artanh ((1 - x ^ 2)⁻¹) x := by
  obtain ⟨hx1, hx2⟩ := hx
  have h1 : (0 : ℝ) < 1 + x := by linarith
  have h2 : (0 : ℝ) < 1 - x := by linarith
  have hpos : (0 : ℝ) < 1 - x ^ 2 := by nlinarith [mul_pos h1 h2]
  have hlog1 : HasDerivAt (fun y => Real.log (1 + y)) ((1 + x)⁻¹) x := by
    simpa using ((hasDerivAt_id x).const_add 1).log h1.ne'
  have hlog2 : HasDerivAt (fun y => Real.log (1 - y)) (-(1 - x)⁻¹) x := by
    simpa [neg_div] using ((hasDerivAt_id x).const_sub 1).log h2.ne'
  have hderiv : HasDerivAt (fun y => 2⁻¹ * (Real.log (1 + y) - Real.log (1 - y)))
      (2⁻¹ * ((1 + x)⁻¹ - -(1 - x)⁻¹)) x := (hlog1.sub hlog2).const_mul 2⁻¹
  have hev : artanh =ᶠ[𝓝 x] fun y => 2⁻¹ * (Real.log (1 + y) - Real.log (1 - y)) := by
    filter_upwards [Ioo_mem_nhds hx1 hx2] with y hy
    rw [artanh_eq_half_log (Ioo_subset_Icc_self hy),
      Real.log_div (ne_of_gt (by linarith [hy.1] : (0 : ℝ) < 1 + y))
        (ne_of_gt (by linarith [hy.2] : (0 : ℝ) < 1 - y))]
    ring
  convert hderiv.congr_of_eventuallyEq hev using 1
  field_simp
  ring

/-! ## Mean-field free energies and the self-consistency equation -/

/-- The Weiss/Bragg–Williams self-consistency equation `m = tanh (β (K m + h))`,
with `K = z J` the exchange strength and `h` the external field. -/
def SelfConsistent (β K h m : ℝ) : Prop := m = tanh (β * (K * m + h))

/-- Single-site mean-field free energy per spin,
`f(m) = ½ K m² − β⁻¹ log (2 cosh (β (K m + h)))`. -/
def mfFreeEnergy (β K h m : ℝ) : ℝ :=
  K * m ^ 2 / 2 - β⁻¹ * Real.log (2 * cosh (β * (K * m + h)))

/-- Bragg–Williams free energy per spin in entropy form,
`f_BW(m) = −½ K m² − h m + β⁻¹ (((1+m)/2) log((1+m)/2) + ((1−m)/2) log((1−m)/2))`. -/
def bwFreeEnergy (β K h m : ℝ) : ℝ :=
  -(K * m ^ 2) / 2 - h * m
    + β⁻¹ * ((1 + m) / 2 * Real.log ((1 + m) / 2) + (1 - m) / 2 * Real.log ((1 - m) / 2))

/-- Derivative of the single-site mean-field free energy:
`f'(m) = K (m − tanh (β (K m + h)))`. -/
theorem mfFreeEnergy_hasDerivAt (β K h m : ℝ) (hβ : β ≠ 0) :
    HasDerivAt (mfFreeEnergy β K h) (K * (m - tanh (β * (K * m + h)))) m := by
  have hu : HasDerivAt (fun y => β * (K * y + h)) (β * K) m := by
    simpa using (((hasDerivAt_id m).const_mul K).add_const h).const_mul β
  have hcoshpos : (0 : ℝ) < 2 * cosh (β * (K * m + h)) := by
    have := cosh_pos (β * (K * m + h)); linarith
  have hlog : HasDerivAt (fun y => Real.log (2 * cosh (β * (K * y + h))))
      (2 * (sinh (β * (K * m + h)) * (β * K)) / (2 * cosh (β * (K * m + h)))) m :=
    (hu.cosh.const_mul 2).log hcoshpos.ne'
  have hfirst : HasDerivAt (fun y => K * y ^ 2 / 2) (K * (2 * m ^ (2 - 1) * 1) / 2) m :=
    (((hasDerivAt_id m).pow 2).const_mul K).div_const 2
  have hsum : HasDerivAt (mfFreeEnergy β K h)
      (K * (2 * m ^ (2 - 1) * 1) / 2 -
        β⁻¹ * (2 * (sinh (β * (K * m + h)) * (β * K)) / (2 * cosh (β * (K * m + h))))) m :=
    hfirst.sub (hlog.const_mul β⁻¹)
  convert hsum using 1
  rw [tanh_eq_sinh_div_cosh]
  field_simp
  ring

/-- The single-site mean-field free energy is stationary in the magnetization
exactly when the self-consistency equation holds (for `β ≠ 0`, `K ≠ 0`). -/
theorem mfFreeEnergy_deriv_eq_zero_iff (β K h m : ℝ) (hβ : β ≠ 0) (hK : K ≠ 0) :
    deriv (mfFreeEnergy β K h) m = 0 ↔ SelfConsistent β K h m := by
  rw [(mfFreeEnergy_hasDerivAt β K h m hβ).deriv, mul_eq_zero, sub_eq_zero]
  unfold SelfConsistent
  exact or_iff_right hK

/-- Derivative of the Bragg–Williams entropy-form free energy:
`f_BW'(m) = −K m − h + β⁻¹ artanh m`. -/
theorem bwFreeEnergy_hasDerivAt (β K h m : ℝ) (hm : m ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (bwFreeEnergy β K h) (-(K * m) - h + β⁻¹ * artanh m) m := by
  obtain ⟨hm1, hm2⟩ := hm
  have hppos : (0 : ℝ) < (1 + m) / 2 := by linarith
  have hqpos : (0 : ℝ) < (1 - m) / 2 := by linarith
  have hp1 : (1 : ℝ) + m ≠ 0 := ne_of_gt (by linarith)
  have hq1 : (1 : ℝ) - m ≠ 0 := by linarith
  have hartanh : artanh m = 2⁻¹ * (Real.log ((1 + m) / 2) - Real.log ((1 - m) / 2)) := by
    rw [Real.log_div hp1 two_ne_zero, Real.log_div hq1 two_ne_zero,
      artanh_eq_half_log (Ioo_subset_Icc_self ⟨hm1, hm2⟩), Real.log_div hp1 hq1]
    ring
  have hp : HasDerivAt (fun y => (1 + y) / 2) (2⁻¹ : ℝ) m := by
    simpa using ((hasDerivAt_id m).const_add 1).div_const 2
  have hq : HasDerivAt (fun y => (1 - y) / 2) (-(2⁻¹) : ℝ) m := by
    simpa [neg_div] using ((hasDerivAt_id m).const_sub 1).div_const 2
  have hlogp := hp.log hppos.ne'
  have hlogq := hq.log hqpos.ne'
  have hA := hp.mul hlogp
  have hB := hq.mul hlogq
  have h0 : HasDerivAt (fun y => -(K * y ^ 2) / 2) (-(K * (2 * m ^ (2 - 1) * 1)) / 2) m :=
    ((((hasDerivAt_id m).pow 2).const_mul K).neg).div_const 2
  have hhm : HasDerivAt (fun y => h * y) h m := by simpa using (hasDerivAt_id m).const_mul h
  have total := (h0.sub hhm).add ((hA.add hB).const_mul β⁻¹)
  convert total using 1
  · funext y
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, bwFreeEnergy]
  · rw [hartanh]
    field_simp
    ring

/-- The Bragg–Williams free energy is stationary exactly at a self-consistent
magnetization (for `m ∈ (-1, 1)`, `β ≠ 0`). -/
theorem bwFreeEnergy_deriv_eq_zero_iff (β K h m : ℝ) (hβ : β ≠ 0) (hm : m ∈ Ioo (-1 : ℝ) 1) :
    deriv (bwFreeEnergy β K h) m = 0 ↔ SelfConsistent β K h m := by
  rw [(bwFreeEnergy_hasDerivAt β K h m hm).deriv]
  unfold SelfConsistent
  constructor
  · intro hd
    have h2 : β⁻¹ * artanh m = K * m + h := by linarith
    have hart : artanh m = β * (K * m + h) := by
      have := congrArg (fun t => β * t) h2
      simpa [mul_inv_cancel_left₀ hβ] using this
    rw [← hart, tanh_artanh hm]
  · intro hm'
    have hart : artanh m = β * (K * m + h) := by
      nth_rewrite 1 [hm']
      rw [artanh_tanh]
    rw [hart, inv_mul_cancel_left₀ hβ]
    ring

/-! ## Connection with the upstream periodic Ising chain -/

open ChemPaperLib.StatisticalMechanics in
/-- Paramagnetic limit: with no exchange coupling (`K = 0`) the self-consistency
equation collapses to the single-spin magnetization `m = tanh (β h)`. -/
theorem selfConsistent_zero_coupling (β h m : ℝ) :
    SelfConsistent β 0 h m ↔ m = tanh (β * h) := by
  unfold SelfConsistent
  simp

open ChemPaperLib.StatisticalMechanics in
/-- With no exchange coupling the single-site mean-field free energy per spin equals
the `J = 0` free energy per site of the upstream periodic Ising chain, for every `m`. -/
theorem mfFreeEnergy_zero_coupling (β h m : ℝ) :
    mfFreeEnergy β 0 h m = IsingChain.freeEnergy β 0 h := by
  have hplus : IsingChain.plus β 0 h = 2 * cosh (β * h) := by
    simp only [IsingChain.plus, IsingChain.center, IsingChain.radius, mul_zero,
      Real.exp_zero, one_mul]
    rw [show Real.sinh (β * h) ^ 2 + 1 = Real.cosh (β * h) ^ 2 from (Real.cosh_sq (β * h)).symm,
      Real.sqrt_sq (Real.cosh_pos _).le]
    ring
  unfold mfFreeEnergy IsingChain.freeEnergy
  rw [hplus]
  simp

open ChemPaperLib.StatisticalMechanics.IsingChain in
/-- Weiss closure from the canonical mean of the two Ising spin states in the
effective field K m + h. The denominator is the upstream one-site partition sum. -/
theorem selfConsistent_iff_spin_average (β K h m : ℝ) :
    SelfConsistent β K h m ↔ m =
      (∑ i : Fin 2, spin i * exp (-β * bond 0 (K*m+h) i i)) / partition β 0 (K*m+h) 0 := by
  have hcard : Fintype.card (Sites 0) = 1 := by decide
  simp [SelfConsistent, tanh_eq, partition, energy, bond, spin, Fin.sum_univ_two,
    sub_eq_add_neg, hcard]
  ring_nf

/-! ## Critical temperature and the paramagnetic phase (`T ≥ T_c`) -/

/-- Mean-field critical temperature `T_c = z J = K`, in units with Boltzmann's
constant equal to one.  The dimensionless ratio `α = β K = T_c / T` controls the
bifurcation. -/
def criticalTemperature (K : ℝ) : ℝ := K

/-- With `β = 1 / T`, the control parameter `β K` is the temperature ratio `T_c / T`. -/
theorem beta_mul_coupling (T K : ℝ) : T⁻¹ * K = criticalTemperature K / T := by
  unfold criticalTemperature; rw [inv_mul_eq_div]

/-- Paramagnetic phase.  For `α = β K ≤ 1` (that is `T ≥ T_c`) the only
zero-field self-consistent magnetization is `m = 0`, because `tanh x < x` for
`x > 0`. -/
theorem subcritical_unique (β K m : ℝ) (hβ : 0 < β) (hK : 0 < K) (hα : β * K ≤ 1)
    (hsc : SelfConsistent β K 0 m) : m = 0 := by
  unfold SelfConsistent at hsc
  rw [add_zero, show β * (K * m) = β * K * m by ring] at hsc
  have hα0 : 0 < β * K := mul_pos hβ hK
  rcases lt_trichotomy m 0 with hm | hm | hm
  · exfalso
    have hlt : β * K * m < tanh (β * K * m) :=
      self_lt_tanh (mul_neg_of_pos_of_neg hα0 hm)
    rw [← hsc] at hlt
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - β * K by linarith) (show (0 : ℝ) ≤ -m by linarith)]
  · exact hm
  · exfalso
    have hlt : tanh (β * K * m) < β * K * m := tanh_lt_self (mul_pos hα0 hm)
    rw [← hsc] at hlt
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - β * K by linarith) hm.le]

/-- In the paramagnetic phase `α = β K ≤ 1` the single-site free energy has `m = 0`
as its strict global minimiser: it strictly decreases on `(-∞, 0]` and strictly
increases on `[0, ∞)`. -/
theorem subcritical_minimizer (β K m : ℝ) (hβ : 0 < β) (hK : 0 < K) (hα : β * K ≤ 1)
    (hm : m ≠ 0) : mfFreeEnergy β K 0 0 < mfFreeEnergy β K 0 m := by
  have hderiv : ∀ x : ℝ, HasDerivAt (mfFreeEnergy β K 0) (K * (x - tanh (β * K * x))) x := by
    intro x
    simpa [add_zero, mul_assoc] using mfFreeEnergy_hasDerivAt β K 0 x hβ.ne'
  have hdiff : Differentiable ℝ (mfFreeEnergy β K 0) := fun x => (hderiv x).differentiableAt
  have hpos : ∀ x : ℝ, 0 < x → 0 < K * (x - tanh (β * K * x)) := by
    intro x hx
    have ht : tanh (β * K * x) < x :=
      (tanh_lt_self (mul_pos (mul_pos hβ hK) hx)).trans_le
        (by nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - β * K by linarith) hx.le])
    exact mul_pos hK (sub_pos.mpr ht)
  have hneg : ∀ x : ℝ, x < 0 → K * (x - tanh (β * K * x)) < 0 := by
    intro x hx
    have ht : x < tanh (β * K * x) :=
      (show x ≤ β * K * x by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hα) hx.le]).trans_lt
        (self_lt_tanh (mul_neg_of_pos_of_neg (mul_pos hβ hK) hx))
    exact mul_neg_of_pos_of_neg hK (sub_neg.mpr ht)
  have hmono : StrictMonoOn (mfFreeEnergy β K 0) (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hdiff.continuous.continuousOn
      (fun x hx => by rw [(hderiv x).deriv]; exact hpos x (by simpa using hx))
  have hanti : StrictAntiOn (mfFreeEnergy β K 0) (Iic 0) :=
    strictAntiOn_of_deriv_neg (convex_Iic 0) hdiff.continuous.continuousOn
      (fun x hx => by rw [(hderiv x).deriv]; exact hneg x (by simpa using hx))
  rcases lt_or_gt_of_ne hm with hlt | hgt
  · exact hanti (mem_Iic.mpr hlt.le) (mem_Iic.mpr le_rfl) hlt
  · exact hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgt.le) hgt

/-! ## The positive ordered branch, parametrized by the reduced temperature -/

private def secant := dslope tanh 0

private theorem secant_zero : secant 0 = 1 := by
  simp [secant, (hasDerivAt_tanh 0).deriv]

private theorem secant_eq {x : ℝ} (hx : x ≠ 0) : secant x = tanh x / x := by
  simp [secant, dslope_of_ne _ hx, slope_def_field]

private theorem secant_cont : Continuous secant := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · exact continuousAt_dslope_same.mpr (hasDerivAt_tanh 0).differentiableAt
  · exact (continuousAt_dslope_of_ne hx).mpr continuous_tanh.continuousAt

private theorem tangent_gap {x : ℝ} (hx : 0 < x) :
    x * (1 - tanh x ^ 2) < tanh x := by
  let g (y : ℝ) := tanh y - y * (1 - tanh y ^ 2)
  have hd (y : ℝ) : HasDerivAt g (2 * y * tanh y * (1 - tanh y ^ 2)) y := by
    have h := hasDerivAt_tanh y
    apply (h.sub ((hasDerivAt_id y).mul ((h.pow 2).const_sub 1))).congr_deriv
    simp; ring
  have hinc : StrictMonoOn g (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
      (continuous_iff_continuousAt.mpr (fun y => (hd y).continuousAt)).continuousOn
    intro y hy
    rw [interior_Ici] at hy
    rw [(hd y).deriv]
    exact mul_pos (mul_pos (mul_pos (by norm_num) hy) (tanh_pos hy))
      (sub_pos.mpr (tanh_sq_lt_one y))
  have h := hinc (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) hx.le hx
  simpa [g] using h

private theorem secant_anti : StrictAntiOn secant (Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 0) secant_cont.continuousOn
  intro x hx
  rw [interior_Ici] at hx
  have he : secant =ᶠ[𝓝 x] fun y => tanh y / y :=
    (eventually_ne_nhds hx.ne').mono fun _ => secant_eq
  rw [he.deriv_eq]
  change deriv (fun y => tanh y / id y) x < 0
  rw [((hasDerivAt_tanh x).fun_div (hasDerivAt_id x) hx.ne').deriv]
  exact div_neg_of_neg_of_pos (by simpa [mul_comm] using sub_neg.mpr (tangent_gap hx))
    (sq_pos_of_pos hx)

private theorem root_exists {t : ℝ} (ht : t ∈ Ioo 0 1) :
    ∃ x, 0 < x ∧ secant x = t := by
  have hi : 0 < t⁻¹ := inv_pos.mpr ht.1
  have he : secant t⁻¹ ≤ t := by
    rw [secant_eq hi.ne', div_le_iff₀ hi, mul_inv_cancel₀ ht.1.ne']
    exact (tanh_lt_one _).le
  obtain ⟨x, hx, h⟩ := intermediate_value_Icc' hi.le secant_cont.continuousOn
    (show t ∈ Icc (secant t⁻¹) (secant 0) from ⟨he, secant_zero ▸ ht.2.le⟩)
  exact ⟨x, lt_of_le_of_ne hx.1 (by rintro rfl; rw [secant_zero] at h; linarith [ht.2]), h⟩

private def root (t : ℝ) := if ht : t ∈ Ioo 0 1 then (root_exists ht).choose else 0

private theorem root_spec {t : ℝ} (ht : t ∈ Ioo 0 1) :
    0 < root t ∧ secant (root t) = t := by
  simpa only [root, dite_eq_left ht] using (root_exists ht).choose_spec

/-- Positive spontaneous magnetization as a function of reduced temperature t = T / Tc. -/
def spontaneous (t : ℝ) := tanh (root t)

theorem spontaneous_mem {t : ℝ} (ht : t ∈ Ioo 0 1) : spontaneous t ∈ Ioo 0 1 :=
  ⟨tanh_pos (root_spec ht).1, tanh_lt_one _⟩

private theorem spontaneous_eq {t : ℝ} (ht : t ∈ Ioo 0 1) :
    spontaneous t = t * root t := by
  obtain ⟨hx, h⟩ := root_spec ht
  rw [secant_eq hx.ne'] at h
  exact (div_eq_iff hx.ne').mp h

private theorem positive_solution {t m : ℝ} (ht : t ∈ Ioo 0 1) (hm : 0 < m) :
    m = tanh (m / t) ↔ m = spontaneous t := by
  obtain ⟨hx, he⟩ := root_spec ht
  have hy := div_pos hm ht.1
  constructor
  · intro h
    have hs : secant (m / t) = t := by
      rw [secant_eq hy.ne', ← h]; field_simp
    have hh := secant_anti.injOn hy.le hx.le (hs.trans he.symm)
    rw [h, hh]; rfl
  · rintro rfl
    rw [spontaneous_eq ht, mul_div_cancel_left₀ _ ht.1.ne', ← spontaneous_eq ht]
    rfl

/-- Exact zero-field solution set below the Curie point. -/
theorem ordered_solutions {β K t : ℝ} (ht : t ∈ Ioo 0 1) (h : β * K = t⁻¹) (m : ℝ) :
    SelfConsistent β K 0 m ↔ m = -spontaneous t ∨ m = 0 ∨ m = spontaneous t := by
  simp only [SelfConsistent, add_zero, ← mul_assoc, h, inv_mul_eq_div]
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · have hneg := positive_solution ht (neg_pos.mpr hm)
    rw [neg_div, tanh_neg, neg_inj] at hneg
    have hp := (spontaneous_mem ht).1
    grind
  · simp
  · have hp := (spontaneous_mem ht).1
    have := positive_solution ht hm
    grind

private theorem below_one : ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Ioo 0 1 := by
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one' ℝ)), self_mem_nhdsWithin]
    with t h₁ h₂ using ⟨h₁, h₂⟩

private theorem root_tendsto : Tendsto root (𝓝[<] 1) (𝓝[>] 0) := by
  have ht := below_one
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨tendsto_order.mpr ⟨fun a ha => ht.mono fun t h => ha.trans (root_spec h).1, ?_⟩,
    ht.mono fun t h => (root_spec h).1⟩
  intro b hb
  have hb' : secant b < 1 := secant_zero ▸ secant_anti (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) hb.le hb
  filter_upwards [ht, nhdsWithin_le_nhds (Ioi_mem_nhds hb')] with t h hbt
  exact (secant_anti.lt_iff_gt hb.le (root_spec h).1.le).mp (by rwa [(root_spec h).2])

/-- Below the transition the free energy decreases from zero to the positive
minimum and increases thereafter. The negative half follows by reflection. -/
theorem ordered_monotonicity {β K t : ℝ} (hβ : 0 < β) (hK : 0 < K)
    (ht : t ∈ Ioo 0 1) (h : β * K = t⁻¹) :
    StrictAntiOn (mfFreeEnergy β K 0) (Icc 0 (spontaneous t)) ∧
    StrictMonoOn (mfFreeEnergy β K 0) (Ici (spontaneous t)) := by
  have hd (x : ℝ) : HasDerivAt (mfFreeEnergy β K 0) (K * (x - tanh (x / t))) x := by
    simpa only [add_zero, ← mul_assoc, h, inv_mul_eq_div] using mfFreeEnergy_hasDerivAt β K 0 x hβ.ne'
  have hc := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  obtain ⟨hr, he⟩ := root_spec ht
  constructor
  · apply strictAntiOn_of_deriv_neg (convex_Icc ..) hc.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    have hp := div_pos hx.1 ht.1
    have hl : x / t < root t := (div_lt_iff₀ ht.1).mpr (by linarith [hx.2, spontaneous_eq ht])
    have hs := secant_anti hp.le hr.le hl
    rw [he, secant_eq hp.ne', lt_div_iff₀ hp] at hs
    rw [(hd x).deriv]
    exact mul_neg_of_pos_of_neg hK (sub_neg.mpr (by simpa only [show t * (x / t) = x by field_simp [ht.1.ne']] using hs))
  · apply strictMonoOn_of_deriv_pos (convex_Ici _) hc.continuousOn
    intro x hx
    rw [interior_Ici] at hx
    have hp := div_pos ((spontaneous_mem ht).1.trans hx) ht.1
    have hl : root t < x / t := (lt_div_iff₀ ht.1).mpr (by simpa [spontaneous_eq ht, mul_comm] using hx)
    have hs := secant_anti hr.le hp.le hl
    rw [he, secant_eq hp.ne', div_lt_iff₀ hp] at hs
    rw [(hd x).deriv]
    exact mul_pos hK (sub_pos.mpr (by simpa only [show t * (x / t) = x by field_simp [ht.1.ne']] using hs))

private theorem energy_abs (β K x : ℝ) : mfFreeEnergy β K 0 |x| = mfFreeEnergy β K 0 x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · simp [mfFreeEnergy, abs_of_neg hx, mul_neg]

/-- The minima at opposite magnetizations have equal energy. Every other
magnetization has strictly higher energy, and zero is a strict local maximum. -/
theorem ordered_extrema {β K t : ℝ} (hβ : 0 < β) (hK : 0 < K)
    (ht : t ∈ Ioo 0 1) (h : β * K = t⁻¹) :
    let f := mfFreeEnergy β K 0
    f (-spontaneous t) = f (spontaneous t) ∧
    (∀ m, m ≠ -spontaneous t → m ≠ spontaneous t → f (spontaneous t) < f m) ∧
    (∀ᶠ m in 𝓝[≠] (0 : ℝ), f m < f 0) := by
  dsimp only
  obtain ⟨ha, hi⟩ := ordered_monotonicity hβ hK ht h
  have hp := (spontaneous_mem ht).1
  refine ⟨by rw [← energy_abs β K (-spontaneous t), abs_neg, abs_of_pos hp], ?_, ?_⟩
  · intro m hn hm
    rw [← energy_abs β K m]
    rcases lt_trichotomy |m| (spontaneous t) with hl | he | hr
    · exact ha ⟨abs_nonneg _, hl.le⟩ ⟨hp.le, le_rfl⟩ hl
    · rcases le_or_gt 0 m with h0 | h0
      · exact (hm ((abs_of_nonneg h0).symm.trans he)).elim
      · rw [abs_of_neg h0] at he; exact (hn (by linarith)).elim
    · exact hi (mem_Ici.mpr le_rfl) hr.le hr
  · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hp) hp),
      self_mem_nhdsWithin] with m hm hn
    rw [← energy_abs β K m]
    exact ha ⟨le_rfl, hp.le⟩ ⟨abs_nonneg _, (abs_lt.mpr hm).le⟩ (abs_pos.mpr hn)

/-! ## The cubic term and the order parameter -/

private theorem cubic_limit :
    Tendsto (fun x : ℝ => (x - tanh x) / x ^ 3) (𝓝[>] 0) (𝓝 (1 / 3)) := by
  apply HasDerivAt.lhopital_zero_right_on_Ico (b := 1) (by norm_num)
    (f' := fun x => tanh x ^ 2) (g' := fun x => 3 * x ^ 2)
  · intro x _
    apply ((hasDerivAt_id x).sub (hasDerivAt_tanh x)).congr_deriv
    ring
  · intro x _
    simpa using (hasDerivAt_pow 3 x)
  · exact (continuous_id.sub continuous_tanh).continuousOn
  · exact (continuous_id.pow 3).continuousOn
  · intro x hx
    exact (mul_pos (by norm_num) (sq_pos_of_pos hx.1)).ne'
  · simp
  · norm_num
  · have hl : Tendsto secant (𝓝[>] 0) (𝓝 1) := secant_zero ▸ secant_cont.continuousAt.continuousWithinAt
    have hh := (hl.pow 2).div_const 3
    apply (show Tendsto _ _ (𝓝 (1 / 3 : ℝ)) from by simpa using hh).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [secant_eq (ne_of_gt hx)]
    ring

private theorem spontaneous_squared_limit :
    Tendsto (fun t => spontaneous t ^ 2 / (1 - t)) (𝓝[<] 1) (𝓝 3) := by
  have h := ((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2).div
    (cubic_limit.comp root_tendsto) (by norm_num)
  apply (show Tendsto _ _ (𝓝 (3 : ℝ)) from by norm_num at h ⊢; exact h).congr'
  filter_upwards [below_one] with t ht
  have hr := (root_spec ht).1.ne'
  change t ^ 2 / ((root t - spontaneous t) / root t ^ 3) = _
  rw [spontaneous_eq ht]
  have hn := (sub_pos.mpr ht.2).ne'
  rw [show root t - t * root t = (1 - t) * root t by ring]
  field_simp

/-- The square-root law on the ordered side, including the amplitude sqrt(3). -/
theorem spontaneous_critical_limit :
    Tendsto (fun t => spontaneous t / Real.sqrt (1 - t)) (𝓝[<] 1) (𝓝 (Real.sqrt 3)) := by
  apply (Real.continuous_sqrt.continuousAt.tendsto.comp spontaneous_squared_limit).congr'
  filter_upwards [below_one] with t ht
  simp [Function.comp_apply, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (spontaneous_mem ht).1.le]

/-! ## Physical temperature and differential susceptibility -/

/-- Critical temperature in physical units for coupling J and coordination q. -/
def curieTemperature (J : ℝ) (q : ℕ) (k : ℝ) := J * q / k

private theorem reduced_from_left {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℝ => T / c) (𝓝[<] c) (𝓝[<] 1) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, (by filter_upwards [self_mem_nhdsWithin] with T hT using (div_lt_one hc).mpr hT)⟩
  simpa [hc.ne'] using ((continuous_id.div_const c).continuousAt (x := c)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Iio c))

theorem magnetization_temperature_limit {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T => spontaneous (T / c) / Real.sqrt (1 - T / c)) (𝓝[<] c)
      (𝓝 (Real.sqrt 3)) := spontaneous_critical_limit.comp (reduced_from_left hc)

/-- Differential susceptibility of the zero-field branch through m. -/
def susceptibility (k c T m : ℝ) := (1 - m ^ 2) / (k * (T - c * (1 - m ^ 2)))

/-- A solution for small fields through the specified zero-field magnetization,
with the indicated derivative in physical field units. -/
def ResponseBranch (k c T m chi : ℝ) : Prop :=
  ∃ M : ℝ → ℝ, M 0 = m ∧ (∀ᶠ h in 𝓝 0, SelfConsistent (k * T)⁻¹ (k * c) h (M h)) ∧
    HasDerivAt M chi 0

private theorem response_at {k c T x : ℝ} (hT : k * T ≠ 0)
    (he : k * T * x = k * c * tanh x) (hn : k * (T - c * (1 - tanh x ^ 2)) ≠ 0) :
    ResponseBranch k c T (tanh x) (susceptibility k c T (tanh x)) := by
  let F (y : ℝ) := k * T * y - k * c * tanh y
  let d := k * (T - c * (1 - tanh x ^ 2))
  have hs : HasStrictDerivAt tanh (1 - tanh x ^ 2) x := by
    apply ContDiffAt.hasStrictDerivAt (n := 1) _ (hasDerivAt_tanh x) one_ne_zero
    rw [show tanh = fun y => sinh y / cosh y from funext tanh_eq_sinh_div_cosh]
    exact Real.contDiff_sinh.contDiffAt.div Real.contDiff_cosh.contDiffAt (cosh_pos _).ne'
  have hf : HasStrictDerivAt F d x := by
    convert ((hasStrictDerivAt_id x).const_mul (k*T)).fun_sub (hs.const_mul (k*c)) using 1
    dsimp [d]; ring
  let G := hf.localInverse F d x hn
  have hz : F x = 0 := sub_eq_zero.mpr he
  have hg : G 0 = x := hz ▸ (hf.eventually_left_inverse hn).self_of_nhds
  have hr : ∀ᶠ h in 𝓝 0, F (G h) = h := hz ▸ hf.eventually_right_inverse hn
  have hd : HasDerivAt G d⁻¹ 0 := hz ▸ (hf.to_localInverse hn).hasDerivAt
  refine ⟨fun h => tanh (G h), by simp [hg], ?_, ?_⟩
  · filter_upwards [hr] with h hh
    apply congrArg tanh
    change k * T * G h - k * c * tanh (G h) = h at hh
    rw [inv_mul_eq_div, eq_div_iff hT]; linarith
  · simpa only [susceptibility, d, div_eq_mul_inv, Function.comp_def] using
      hs.hasDerivAt.comp_of_eq 0 hd hg.symm

/-- Curie–Weiss susceptibility above the transition is the field derivative
1 / (k (T - Tc)) of a self-consistent branch. -/
theorem susceptibility_above {k c T : ℝ} (hk : 0 < k) (hc : 0 < c) (hT : c < T) :
    ResponseBranch k c T 0 (1 / (k * (T - c))) := by
  have hd := response_at (x := 0) (c := c) (mul_pos hk (hc.trans hT)).ne' (by simp)
    (by simpa using (mul_pos hk (sub_pos.mpr hT)).ne')
  simpa [susceptibility] using hd

/-- On the ordered branch the derivative exists for every 0 < T < Tc. -/
theorem susceptibility_below {k c T : ℝ} (hk : 0 < k) (hc : 0 < c) (hT : T ∈ Ioo 0 c) :
    ResponseBranch k c T (spontaneous (T / c)) (susceptibility k c T (spontaneous (T / c))) := by
  have ht : T / c ∈ Ioo 0 1 := ⟨div_pos hT.1 hc, (div_lt_one hc).mpr hT.2⟩
  have hx := (root_spec ht).1
  have he := spontaneous_eq ht
  have hprod : c * spontaneous (T / c) = T * root (T / c) := by rw [he]; field_simp
  have hs := tangent_gap hx
  change root (T / c) * (1 - spontaneous (T / c) ^ 2) < spontaneous (T / c) at hs
  have hg := mul_lt_mul_of_pos_left hs hc
  rw [hprod] at hg
  have hgap : c * (1 - spontaneous (T / c) ^ 2) < T := by
    apply (mul_lt_mul_iff_of_pos_right hx).mp
    linarith only [hg]
  apply response_at (mul_pos hk hT.1).ne'
  · change _ = k * c * spontaneous _
    linear_combination -k * hprod
  · exact (mul_pos hk (sub_pos.mpr hgap)).ne'

/-- Low-temperature susceptibility amplitude in the physical temperature variable. -/
theorem susceptibility_amplitude_below {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    Tendsto (fun T => (c - T) * susceptibility k c T (spontaneous (T / c)))
      (𝓝[<] c) (𝓝 (1 / (2 * k))) := by
  have hm : Tendsto spontaneous (𝓝[<] 1) (𝓝 0) := by
    change Tendsto (fun t => tanh (root t)) _ _
    simpa [Function.comp_def] using
      continuous_tanh.continuousAt.tendsto.comp (root_tendsto.mono_right nhdsWithin_le_nhds)
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub (hm.pow 2)
  have hd := (spontaneous_squared_limit.sub_const 1).const_mul k
  have hh := h.div hd (by norm_num; linarith)
  have hl := hh.comp (reduced_from_left hc)
  apply (show Tendsto _ _ (𝓝 (1 / (2 * k))) from by convert hl using 2; ring).congr'
  filter_upwards [self_mem_nhdsWithin] with T hT
  change (1 - spontaneous (T / c) ^ 2) / (k * (spontaneous (T / c) ^ 2 / (1 - T / c) - 1)) = _
  have hn : 1 - T / c ≠ 0 := (sub_pos.mpr ((div_lt_one hc).mpr hT)).ne'
  unfold susceptibility
  have hct : c - T ≠ 0 := (sub_pos.mpr hT).ne'
  rw [show spontaneous (T/c)^2 / (1 - T/c) - 1 =
      (T - c * (1 - spontaneous (T/c)^2)) / (c - T) by field_simp; ring]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- At equal temperature offsets on the two sides, the ratio of the disordered
to ordered susceptibility tends to two. -/
theorem susceptibility_amplitude_ratio {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    Tendsto (fun T => susceptibility k c (2*c - T) 0 /
        susceptibility k c T (spontaneous (T/c))) (𝓝[<] c) (𝓝 2) := by
  have h := (tendsto_const_nhds (x := (1/k))).div (susceptibility_amplitude_below hk hc)
    (by positivity)
  apply (show Tendsto _ _ (𝓝 (2:ℝ)) from by convert h using 2; field_simp).congr'
  apply Eventually.of_forall
  intro T
  change (1/k) / ((c - T) * susceptibility k c T (spontaneous (T/c))) = _
  simp only [susceptibility, zero_pow (by decide : 2 ≠ 0), sub_zero, mul_one,
    show ∀ T : ℝ, 2*c - T - c = c - T by intro T; ring, div_eq_mul_inv, mul_inv_rev]
  ring

/-! ## The critical isotherm -/

private theorem critical_root_exists {u : ℝ} (hu : 0 < u) : ∃ x, 0 < x ∧ deficit x = u := by
  have he : u ≤ deficit (u + 1) := by unfold deficit; linarith [tanh_lt_one (u+1)]
  obtain ⟨x, hx, h⟩ := intermediate_value_Icc (by linarith : 0 ≤ u + 1)
    (f := deficit) (continuous_id.sub continuous_tanh).continuousOn
    (show u ∈ Icc (deficit 0) (deficit (u + 1)) from ⟨by simpa [deficit] using hu.le, he⟩)
  exact ⟨x, lt_of_le_of_ne hx.1 (by rintro rfl; simp [deficit] at h; linarith), h⟩

private def criticalRoot (u : ℝ) := if hu : 0 < u then (critical_root_exists hu).choose else 0

private theorem critical_root_spec {u : ℝ} (hu : 0 < u) :
    0 < criticalRoot u ∧ deficit (criticalRoot u) = u := by
  simpa only [criticalRoot, dite_eq_left hu] using (critical_root_exists hu).choose_spec

/-- Critical-isotherm magnetization at reduced field u = h / (k Tc), for u > 0. -/
def criticalMagnetization (u : ℝ) := tanh (criticalRoot u)

/-- The positive-field solution at criticality is unique, including among signed m. -/
theorem critical_isotherm_solution {u : ℝ} (hu : 0 < u) (m : ℝ) :
    m = tanh (m + u) ↔ m = criticalMagnetization u := by
  obtain ⟨hx, he⟩ := critical_root_spec hu
  constructor
  · intro hm
    have hd : deficit (m + u) = u := by unfold deficit; rw [← hm]; ring
    have hp : 0 ≤ m + u := by
      by_contra! hn
      have hh := self_lt_tanh hn
      rw [← hm] at hh; linarith
    have h := deficit_inc.injOn hp hx.le (hd.trans he.symm)
    rw [hm, h]; rfl
  · rintro rfl
    unfold deficit at he
    unfold criticalMagnetization
    rw [show tanh (criticalRoot u) + u = criticalRoot u by linarith]

private theorem critical_root_tendsto : Tendsto criticalRoot (𝓝[>] 0) (𝓝[>] 0) := by
  have hp : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < criticalRoot u :=
    (by filter_upwards [self_mem_nhdsWithin] with u hu using (critical_root_spec hu).1)
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨tendsto_order.mpr ⟨fun _ ha => hp.mono fun _ h => ha.trans h, ?_⟩, hp⟩
  intro b hb
  have hb' : 0 < deficit b := sub_pos.mpr (tanh_lt_self hb)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hb')] with u hu hub
  exact (deficit_inc.lt_iff_lt (critical_root_spec hu).1.le hb.le).mp
    (by rwa [(critical_root_spec hu).2])

private theorem critical_reduced_limit :
    Tendsto (fun u => criticalMagnetization u / u ^ (1/3 : ℝ)) (𝓝[>] 0)
      (𝓝 ((3 : ℝ) ^ (1/3 : ℝ))) := by
  have hratio := (cubic_limit.comp critical_root_tendsto).inv₀ (by norm_num)
  have hs : Tendsto (fun u => secant (criticalRoot u)) (𝓝[>] 0) (𝓝 1) :=
    secant_zero ▸ secant_cont.continuousAt.tendsto.comp
      (critical_root_tendsto.mono_right nhdsWithin_le_nhds)
  have hh := hs.mul (hratio.rpow_const (p := (1/3:ℝ)) (.inr (by norm_num)))
  apply (show Tendsto _ _ (𝓝 ((3:ℝ) ^ (1/3:ℝ))) from by simpa using hh).congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  obtain ⟨hx, he⟩ := critical_root_spec hu
  change secant (criticalRoot u) * (criticalRoot u ^ 3 / deficit (criticalRoot u)) ^ (3:ℝ)⁻¹ = _
  rw [he, Real.div_rpow (pow_nonneg hx.le _) (le_of_lt hu), one_div,
    show (3:ℝ)⁻¹ = ((3:ℕ):ℝ)⁻¹ by norm_num, Real.pow_rpow_inv_natCast hx.le (by decide : 3 ≠ 0)]
  rw [secant_eq hx.ne']
  unfold criticalMagnetization
  field_simp

/-- Critical isotherm in the physical external field, with amplitude 3^(1/3). -/
theorem critical_isotherm_limit {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    Tendsto (fun h => criticalMagnetization (h / (k*c)) / (h / (k*c)) ^ (1/3:ℝ))
      (𝓝[>] 0) (𝓝 ((3:ℝ) ^ (1/3:ℝ))) := by
  apply critical_reduced_limit.comp
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, (by filter_upwards [self_mem_nhdsWithin] with u hu using div_pos hu (mul_pos hk hc))⟩
  simpa using ((continuous_id.div_const (k*c)).continuousAt (x := 0)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))

/-! ## Lattice parameters and the phase boundary -/

/-- Ferromagnetic Ising lattice at strictly positive absolute temperature. -/
structure ModelAssumptions (J : ℝ) (q : ℕ) (k T : ℝ) : Prop where
  exchange_pos : 0 < J
  coordination_pos : 0 < q
  boltzmann_pos : 0 < k
  temperature_pos : 0 < T

private theorem admissible_temperatures {T : ℝ} (hT : 0 < T) : ModelAssumptions 1 1 1 T :=
  ⟨one_pos, Nat.zero_lt_one, one_pos, hT⟩

/-- Phases for positive exchange J, positive coordination q, and positive
Boltzmann constant k. The temperature scale is fixed by the exchange energy J q. -/
theorem lattice_phase_diagram {J k T : ℝ} {q : ℕ} (model : ModelAssumptions J q k T) :
    let c := curieTemperature J q k
    let t := T / c
    let β := (k * T)⁻¹
    let K := J * q
    (c ≤ T → ∀ m, (SelfConsistent β K 0 m ↔ m = 0) ∧
      (m ≠ 0 → mfFreeEnergy β K 0 0 < mfFreeEnergy β K 0 m)) ∧
    (T < c → spontaneous t ∈ Ioo 0 1 ∧
      (∀ m, SelfConsistent β K 0 m ↔ m = -spontaneous t ∨ m = 0 ∨ m = spontaneous t) ∧
      mfFreeEnergy β K 0 (-spontaneous t) = mfFreeEnergy β K 0 (spontaneous t) ∧
      (∀ m, m ≠ -spontaneous t → m ≠ spontaneous t →
        mfFreeEnergy β K 0 (spontaneous t) < mfFreeEnergy β K 0 m) ∧
      (∀ᶠ m in 𝓝[≠] (0:ℝ), mfFreeEnergy β K 0 m < mfFreeEnergy β K 0 0)) := by
  obtain ⟨hJ, hq, hk, hT⟩ := model
  dsimp only
  have hK : 0 < J * q := mul_pos hJ (by exact_mod_cast hq)
  have hc : 0 < curieTemperature J q k := div_pos hK hk
  have hb := inv_pos.mpr (mul_pos hk hT)
  have he : (k*T)⁻¹ * (J*q) = curieTemperature J q k / T := by
    unfold curieTemperature; ring
  constructor
  · intro h m
    have ha := he.trans_le ((div_le_one hT).mpr h)
    refine ⟨⟨subcritical_unique _ _ _ hb hK ha, ?_⟩, subcritical_minimizer _ _ _ hb hK ha⟩
    rintro rfl
    simp [SelfConsistent]
  · intro h
    have ht : T / curieTemperature J q k ∈ Ioo 0 1 := ⟨div_pos hT hc, (div_lt_one hc).mpr h⟩
    rw [← inv_div] at he
    exact ⟨spontaneous_mem ht, ordered_solutions ht he, ordered_extrema hb hK ht he⟩

/-- At the lattice Curie temperature the field-dependent magnetization is
the critical isotherm evaluated at h / (k Tc). -/
theorem lattice_critical_isotherm {J k h : ℝ} {q : ℕ} (hJ : 0 < J) (hq : 0 < q)
    (hk : 0 < k) (hh : 0 < h) (m : ℝ) :
    let c := curieTemperature J q k
    SelfConsistent (k*c)⁻¹ (J*q) h m ↔ m = criticalMagnetization (h / (k*c)) := by
  dsimp only
  have hK : 0 < J*q := mul_pos hJ (by exact_mod_cast hq)
  have he : k * curieTemperature J q k = J*q := by unfold curieTemperature; field_simp
  rw [he, SelfConsistent, inv_mul_eq_div, add_div,
    show J * q * m / (J * q) = m by field_simp]
  exact critical_isotherm_solution (div_pos hh hK) m

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions 1 1 1 1) :=
  ⟨admissible_temperatures one_pos⟩

end ChemPaperLib.StatisticalMechanics.MeanFieldMagnetization
