import ChemPaperLib.StatisticalMechanics.BoltzmannGibbs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Curie and Curie-Weiss response of localized moments

For a classical isotropic moment the axial direction cosine is uniform on
[-1,1] before applying the Boltzmann tilt. For a quantum spin, n = 2J is a
positive integer and the Zeeman multiplet contains n+1 equally spaced levels.
The field coupled to normalized magnetization and the field coupled to bulk
magnetization differ by the saturation magnetization. All response
coefficients below refer to the zero-field paramagnetic branch.

The spin bound pairs opposite levels and estimates the hyperbolic sine
remainder. Its strictness away from zero excludes order at the critical
temperature. The positive slope of the fixed-point residual and saturation
give existence below the transition.

## ModelAssumptions

The spin is nonzero, the thermal and magnetic scales are positive, and the
molecular field favors alignment. There are no spatial correlations.
-/

namespace ChemPaperLib.MaterialsAndSolidState.CurieWeiss

noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology
open ChemPaperLib.StatisticalMechanics.BoltzmannGibbs

/-- Unnormalized moment of the tilted classical direction cosine. -/
def angularMoment (p : ℕ) (x : ℝ) : ℝ :=
  ∫ u in (-1 : ℝ)..1, u ^ p * Real.exp (x * u)

/-- Classical axial polarization per moment in units of its magnitude. -/
def classicalPolarization (x : ℝ) : ℝ := angularMoment 1 x / angularMoment 0 x

private theorem angularMoment_deriv (p : ℕ) :
    HasDerivAt (angularMoment p) (angularMoment (p + 1) 0) 0 := by
  let F := fun (x u : ℝ) => u ^ p * Real.exp (x * u)
  let D := fun (x u : ℝ) => u ^ p * (Real.exp (x * u) * u)
  have hc (x : ℝ) : Continuous (F x) := by dsimp [F]; fun_prop
  have hd (x : ℝ) : Continuous (D x) := by dsimp [D]; fun_prop
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (μ := volume) (a := -1) (b := 1) (bound := fun _ => Real.exp 1)
    (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall fun x => (hc x).aestronglyMeasurable)
    ((hc 0).intervalIntegrable ..) (hd 0).aestronglyMeasurable
    (Eventually.of_forall fun u hu x hx => by
      rw [uIoc_of_le (by norm_num)] at hu
      have hu' : |u| ≤ 1 := abs_le.mpr ⟨hu.1.le, hu.2⟩
      have hx' : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
      have hxu : x * u ≤ 1 := (le_abs_self _).trans (by
        rw [abs_mul]; nlinarith [mul_nonneg (sub_nonneg.mpr hx') (abs_nonneg u)])
      simp only [D, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
      calc
        _ ≤ 1 * (Real.exp 1 * 1) := by gcongr; exact pow_le_one₀ (abs_nonneg _) hu'
        _ = _ := by ring)
    (intervalIntegrable_const)
    (Eventually.of_forall fun u _ x _ => by
      simpa [F, D] using (((hasDerivAt_id x).mul_const u).exp.const_mul (u ^ p)))
  apply h.2.congr_deriv
  simp [angularMoment, D, pow_succ]

private theorem classical_zero : classicalPolarization 0 = 0 := by
  norm_num [classicalPolarization, angularMoment, integral_id]

theorem classical_slope : HasDerivAt classicalPolarization (1 / 3) 0 := by
  apply ((angularMoment_deriv 1).fun_div (angularMoment_deriv 0) (by
    norm_num [angularMoment])).congr_deriv
  norm_num [angularMoment, integral_pow, integral_id]

/-- The field-dependent bulk magnetization for independent classical moments. -/
def classicalMagnetization (N mu k T H : ℝ) : ℝ :=
  (N * mu) * classicalPolarization ((mu / (k * T)) * H)

theorem curie_law (N mu k T : ℝ) (hk : 0 < k) (hT : 0 < T) :
    HasDerivAt (classicalMagnetization N mu k T) ((N * mu ^ 2 / (3 * k)) / T) 0 := by
  have h := (hasDerivAt_id (0 : ℝ)).const_mul (mu / (k * T))
  have hp : HasDerivAt classicalPolarization (1 / 3) ((mu / (k * T)) * 0) := by simpa using classical_slope
  apply ((hp.comp 0 h).const_mul (N * mu)).congr_deriv
  field_simp

/-- Differential of molecular-field feedback on the unmagnetized branch. -/
theorem molecular_field_response {P M : ℝ → ℝ} {s chi L : ℝ}
    (hp : HasDerivAt P s 0) (hm : HasDerivAt M chi 0) (hz : M 0 = 0)
    (heq : ∀ᶠ H in 𝓝 0, M H = P (H + L * M H)) :
    chi = s * (1 + L * chi) := by
  have hi : HasDerivAt (fun H : ℝ => H + L * M H) (1 + L * chi) 0 :=
    (hasDerivAt_id (0 : ℝ)).fun_add (hm.const_mul L)
  have hh := hp.comp_of_eq 0 hi (by simp [hz])
  exact hm.unique (hh.congr_of_eventuallyEq (f₁ := M) heq)

private theorem feedback_branch {P : ℝ → ℝ} {s L : ℝ} (hs : HasStrictDerivAt P s 0)
    (hz : P 0 = 0) (hne : 1 - L * s ≠ 0) :
    ∃ M : ℝ → ℝ, M 0 = 0 ∧ (∀ᶠ H in 𝓝 0, M H = P (H + L * M H)) ∧
      HasDerivAt M (s / (1 - L * s)) 0 := by
  let F := fun u => u - L * P u
  have hF : HasStrictDerivAt F (1 - L * s) 0 :=
    (hasStrictDerivAt_id (0 : ℝ)).fun_sub (hs.const_mul L)
  let G := hF.localInverse F (1 - L * s) 0 hne
  have hF0 : F 0 = 0 := by simp [F, hz]
  have hG0 : G 0 = 0 := by
    have h := (hF.eventually_left_inverse hne).self_of_nhds
    change G (F 0) = 0 at h
    simpa [hF0] using h
  have hr : ∀ᶠ H in 𝓝 0, F (G H) = H := hF0 ▸ hF.eventually_right_inverse hne
  refine ⟨fun H => P (G H), by simpa only [hG0] using hz, ?_, ?_⟩
  · filter_upwards [hr] with H hh
    apply congrArg P
    dsimp [F] at hh
    linarith
  · have hg : HasDerivAt G (1 - L * s)⁻¹ 0 := hF0 ▸ (hF.to_localInverse hne).hasDerivAt
    simpa only [div_eq_mul_inv, Function.comp_def] using hs.hasDerivAt.comp_of_eq 0 hg hG0.symm

private theorem angularMoment_smooth (p : ℕ) : ContDiff ℝ 1 (angularMoment p) :=
  (show ContDiff ℝ 1 (fun z : ℝ × ℝ => z.2 ^ p * Real.exp (z.1 * z.2)) by
    fun_prop).parametric_intervalIntegral

/-- A local paramagnetic solution with finite differential susceptibility. -/
def ResponseBranch (P : ℝ → ℝ) (L chi : ℝ) : Prop :=
  ∃ M : ℝ → ℝ, M 0 = 0 ∧ (∀ᶠ H in 𝓝 0, M H = P (H + L * M H)) ∧ HasDerivAt M chi 0

private theorem response_branch_iff {P : ℝ → ℝ} {T C : ℝ} (hT : 0 < T)
    (hs : HasStrictDerivAt P (C / T) 0) (hz : P 0 = 0) (L chi : ℝ) :
    ResponseBranch P L chi ↔ T ≠ L * C ∧ chi = C / (T - L * C) := by
  constructor
  · rintro ⟨M, hm, he, hd⟩
    have h := molecular_field_response hs.hasDerivAt hd hm he
    field_simp at h
    have hb : chi * (T - L * C) = C := by linarith only [h]
    have hoff : T ≠ L * C := by
      intro heq
      rw [heq, sub_self, mul_zero] at hb
      rw [← hb, mul_zero] at heq
      exact hT.ne' heq
    exact ⟨hoff, (eq_div_iff (sub_ne_zero.mpr hoff)).mpr hb⟩
  · rintro ⟨hoff, rfl⟩
    have hden : 1 - L * (C / T) ≠ 0 := by
      intro h; apply hoff
      field_simp at h
      linarith
    obtain ⟨M, hm, he, hd⟩ := feedback_branch hs hz hden
    refine ⟨M, hm, he, hd.congr_deriv ?_⟩
    field_simp [sub_ne_zero.mpr hoff]

/-- The susceptibility and the existence of the differentiable branch
    both follow from molecular-field feedback. -/
theorem curie_weiss_law (N mu k T L chi : ℝ) (hk : 0 < k) (hT : 0 < T) :
    ResponseBranch (classicalMagnetization N mu k T) L chi ↔
      T ≠ L * (N * mu ^ 2 / (3 * k)) ∧
        chi = (N * mu ^ 2 / (3 * k)) / (T - L * (N * mu ^ 2 / (3 * k))) := by
  have hc : ContDiffAt ℝ 1 classicalPolarization 0 :=
    (angularMoment_smooth 1).contDiffAt.div (angularMoment_smooth 0).contDiffAt
      (by norm_num [angularMoment])
  have hinner : ContDiffAt ℝ 1 (fun H : ℝ => mu / (k * T) * H) 0 := by fun_prop
  have hc' : ContDiffAt ℝ 1 classicalPolarization (mu / (k * T) * 0) := by simpa using hc
  have hm : ContDiffAt ℝ 1 (classicalMagnetization N mu k T) 0 :=
    contDiffAt_const.mul (hc'.comp 0 hinner)
  exact response_branch_iff hT
    (hm.hasStrictDerivAt (curie_law N mu k T hk hT) one_ne_zero)
    (by simp [classicalMagnetization, classical_zero]) L chi

/-- Normalized axial projection of a Zeeman level, with n = 2J. -/
def projection (n : ℕ) (i : Fin (n + 1)) : ℝ := (2 * (i.val : ℝ) - n) / n

private theorem projection_rev (n : ℕ) (i : Fin (n + 1)) :
    projection n i.rev = -projection n i := by
  have h : i.rev.val = n - i.val := by rw [Fin.val_rev]; omega
  simp only [projection, h, Nat.cast_sub (by omega : i.val ≤ n)]
  ring

private theorem projection_bounds (n : ℕ) (hn : 0 < n) (i : Fin (n + 1)) :
    |projection n i| ≤ 1 := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have hi : (i.val : ℝ) ≤ n := by exact_mod_cast (show i.val ≤ n by omega)
  rw [projection, abs_le, le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val]

private theorem square_sum (n : ℕ) (b : ℝ) :
    (∑ i ∈ Finset.range n, (2 * (i : ℝ) - b) ^ 2) =
      n * (b ^ 2 - 2 * b * (n - 1) + 2 * (n - 1) * (2 * n - 1) / 3) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

theorem spin_second_moment (n : ℕ) (hn : 0 < n) :
    (∑ i, (projection n i) ^ 2) = (n + 1 : ℝ) * (((n : ℝ) + 2) / (3 * n)) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [projection, div_pow, ← Finset.sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (2 * (i : ℝ) - n) ^ 2), square_sum, Nat.cast_succ]
  field_simp
  ring

/-- Finite-spin Brillouin function as the normalized canonical Zeeman mean. -/
def brillouin (n : ℕ) (x : ℝ) : ℝ :=
  (∑ i, projection n i * Real.exp (x * projection n i)) /
    (∑ i, Real.exp (x * projection n i))

theorem brillouin_canonical (n : ℕ) (x : ℝ) :
    brillouin n x = ∑ i, boltz 1 (fun j => -(x * projection n j)) i * projection n i := by
  simp only [boltz, Z, one_mul, neg_neg, div_mul_eq_mul_div, ← Finset.sum_div, brillouin]
  simp only [mul_comm (Real.exp _) (projection n _)]

private theorem reflected_sum (n : ℕ) (f : ℝ → ℝ) :
    (∑ i, f (-projection n i)) = ∑ i, f (projection n i) := by
  simp_rw [← projection_rev]
  exact Equiv.sum_comp Fin.revPerm (fun i => f (projection n i))

private theorem paired_partition (n : ℕ) (x : ℝ) :
    (∑ i, Real.exp (x * projection n i)) = ∑ i, Real.cosh (x * projection n i) := by
  have h := reflected_sum n (fun s => Real.exp (x * s))
  simp only [mul_neg] at h
  simp only [Real.cosh_eq, ← Finset.sum_div, Finset.sum_add_distrib, h]
  ring

private theorem paired_numerator (n : ℕ) (x : ℝ) :
    (∑ i, projection n i * Real.exp (x * projection n i)) =
      ∑ i, projection n i * Real.sinh (x * projection n i) := by
  have h := reflected_sum n (fun s => s * Real.exp (x * s))
  simp only [mul_neg, neg_mul, Finset.sum_neg_distrib] at h
  simp only [Real.sinh_eq, mul_div_assoc', mul_sub, ← Finset.sum_div, Finset.sum_sub_distrib]
  linarith only [h]

private theorem paired_mean (n : ℕ) (x : ℝ) :
    brillouin n x = (∑ i, projection n i * Real.sinh (x * projection n i)) /
      (∑ i, Real.cosh (x * projection n i)) := by
  rw [brillouin, paired_partition, paired_numerator]

theorem brillouin_odd (n : ℕ) (x : ℝ) : brillouin n (-x) = -brillouin n x := by
  simp only [paired_mean, neg_mul, Real.sinh_neg, Real.cosh_neg, mul_neg,
    Finset.sum_neg_distrib, neg_div]

private theorem brillouin_zero (n : ℕ) : brillouin n 0 = 0 := by simp [paired_mean]

theorem brillouin_slope (n : ℕ) (hn : 0 < n) :
    HasDerivAt (brillouin n) (((n : ℝ) + 2) / (3 * n)) 0 := by
  have ha (i : Fin (n + 1)) := (hasDerivAt_id (0 : ℝ)).mul_const (projection n i)
  have hn' := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    ((ha i).sinh.const_mul (projection n i))
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (ha i).cosh
  simp only [id_eq, zero_mul, Real.cosh_zero, one_mul, Real.sinh_zero] at hn' hd
  simp_rw [show brillouin n = _ from funext (paired_mean n)]
  apply (hn'.fun_div hd (by simp; positivity)).congr_deriv
  simp [← sq, spin_second_moment n hn, Nat.cast_add_one]
  field_simp

/-- At fixed saturation moment, the finite-spin linear response tends to
    that of a classical rotor as J increases. -/
theorem classical_limit :
    Tendsto (fun n : ℕ => deriv (brillouin n) 0) atTop (𝓝 (deriv classicalPolarization 0)) := by
  have h : Tendsto (fun n : ℕ => (2 / 3 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [classical_slope.deriv]
  have hl : Tendsto (fun n : ℕ => (1 / 3 : ℝ) + (2 / 3 : ℝ) / n) atTop (𝓝 (1 / 3)) := by
    simpa using (h.const_add (1 / 3 : ℝ))
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [(brillouin_slope n hn).deriv]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

private theorem brillouin_smooth (n : ℕ) : ContDiff ℝ 1 (brillouin n) := by
  apply ContDiff.div
  · exact ContDiff.sum (s := Finset.univ)
      (f := fun i x => projection n i * Real.exp (x * projection n i)) (fun _ _ => by fun_prop)
  · exact ContDiff.sum (s := Finset.univ)
      (f := fun i x => Real.exp (x * projection n i)) (fun _ _ => by fun_prop)
  · intro x
    exact (Finset.sum_pos (fun i _ => Real.exp_pos (x * projection n i)) Finset.univ_nonempty).ne'

theorem brillouin_le_one (n : ℕ) (hn : 0 < n) (x : ℝ) : brillouin n x ≤ 1 := by
  rw [brillouin, div_le_one (Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty)]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_of_le_one_left (Real.exp_pos _).le ((le_abs_self _).trans (projection_bounds n hn i))

private theorem nonneg_from_derivative {f d : ℝ → ℝ} (h0 : f 0 = 0)
    (hd : ∀ z, HasDerivAt f (d z) z) (hs : ∀ z, 0 ≤ z → 0 ≤ d z) {z : ℝ}
    (hz : 0 ≤ z) : 0 ≤ f z := by
  rw [← h0]
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
    ((continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn)
    (fun t _ => (hd t).hasDerivWithinAt) (fun t ht => hs t (interior_subset ht))
    (show (0 : ℝ) ∈ Ici 0 from (le_refl (0 : ℝ))) hz hz

private theorem sinh_remainder {z : ℝ} (hz : 0 ≤ z) :
    3 * (Real.sinh z - z) ≤ z * (Real.cosh z - 1) := by
  have h1 (t : ℝ) (ht : 0 ≤ t) : 0 ≤ t * Real.cosh t - Real.sinh t := by
    apply nonneg_from_derivative (f := fun y => y * Real.cosh y - Real.sinh y)
      (d := fun y => y * Real.sinh y) (by simp) _ _ ht
    · intro y
      apply (((hasDerivAt_id y).mul (Real.hasDerivAt_cosh y)).sub
        (Real.hasDerivAt_sinh y)).congr_deriv
      dsimp; ring
    · intro y hy; exact mul_nonneg hy (Real.sinh_nonneg_iff.mpr hy)
  have h2 (t : ℝ) (ht : 0 ≤ t) : 0 ≤ t * Real.sinh t - 2 * Real.cosh t + 2 := by
    apply nonneg_from_derivative (f := fun y => y * Real.sinh y - 2 * Real.cosh y + 2)
      (d := fun y => y * Real.cosh y - Real.sinh y) (by simp) _ h1 ht
    intro y
    apply ((((hasDerivAt_id y).mul (Real.hasDerivAt_sinh y)).sub
      ((Real.hasDerivAt_cosh y).const_mul 2)).add_const 2).congr_deriv
    dsimp; ring
  have h3 : 0 ≤ z * (Real.cosh z + 2) - 3 * Real.sinh z := by
    apply nonneg_from_derivative (f := fun y => y * (Real.cosh y + 2) - 3 * Real.sinh y)
      (d := fun y => y * Real.sinh y - 2 * Real.cosh y + 2) (by simp) _ h2 hz
    intro y
    apply (((hasDerivAt_id y).mul ((Real.hasDerivAt_cosh y).add_const 2)).sub
      ((Real.hasDerivAt_sinh y).const_mul 3)).congr_deriv
    dsimp; ring
  linarith only [h3]

private theorem level_bound (s x : ℝ) (hs : |s| ≤ 1) (hx : 0 < x) :
    s * Real.sinh (x * s) ≤ s ^ 2 * x + x / 3 * (Real.cosh (x * s) - 1) := by
  wlog h : 0 ≤ s generalizing s
  · simpa [mul_neg, Real.sinh_neg, Real.cosh_neg] using
      this (-s) (by simpa using hs) (by linarith)
  have hr := mul_le_mul_of_nonneg_left (sinh_remainder (mul_nonneg hx.le h)) h
  have hsq : s ^ 2 ≤ 1 := by
    have := (abs_le.mp hs).2
    nlinarith [mul_nonneg (sub_nonneg.mpr this) (show 0 ≤ 1 + s by linarith)]
  have hb := mul_le_mul_of_nonneg_right hsq
    (mul_nonneg hx.le (sub_nonneg.mpr (Real.one_le_cosh (x * s))))
  linarith only [hr, hb]

/-- The tangent at zero strictly dominates every positive-field polarization. -/
theorem brillouin_lt_tangent (n : ℕ) (hn : 0 < n) {x : ℝ} (hx : 0 < x) :
    brillouin n x < (((n : ℝ) + 2) / (3 * n)) * x := by
  let v := ((n : ℝ) + 2) / (3 * n)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hv : 1 / 3 < v := by
    dsimp [v]; rw [lt_div_iff₀ (by positivity)]; linarith
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    level_bound (projection n i) x (projection_bounds n hn i) hx)
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, spin_second_moment n hn]
    at hs
  have hp0 : projection n 0 = -1 := by simp [projection, hn'.ne']
  have he : 0 < ∑ i, (Real.cosh (x * projection n i) - 1) := by
    apply Finset.sum_pos' (fun i _ => sub_nonneg.mpr (Real.one_le_cosh _))
    refine ⟨0, Finset.mem_univ _, sub_pos.mpr (Real.one_lt_cosh.mpr ?_)⟩
    rw [hp0]; positivity
  have hlt := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hv hx) he
  rw [Finset.sum_sub_distrib] at hs hlt
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Nat.cast_succ] at hs hlt
  rw [paired_mean, div_lt_iff₀ (Finset.sum_pos (fun i _ => Real.cosh_pos _) Finset.univ_nonempty)]
  change _ < v * x * _
  change _ ≤ ((n : ℝ) + 1) * v * x + _ at hs
  linarith only [hs, hlt]

/-- Zero-field Gibbs equilibrium in the molecular field L*m. The moment
    magnitude mu equals g*J*mu_B for the Zeeman multiplet. -/
def zeemanEquilibrium (n : ℕ) (mu k T L m : ℝ) : Prop :=
  m = ∑ i, boltz (1 / (k * T)) (fun j => -(mu * (L * m) * projection n j)) i * projection n i

theorem self_consistency (n : ℕ) (mu k T L m : ℝ) :
    zeemanEquilibrium n mu k T L m ↔ m = brillouin n ((mu * L / (k * T)) * m) := by
  rw [zeemanEquilibrium, brillouin_canonical]
  simp only [boltz, Z, one_mul, mul_neg, neg_neg]
  ring_nf
  simp only [mul_comm, mul_left_comm, mul_assoc]

private theorem positive_fixed_point {P : ℝ → ℝ} {v a : ℝ} (hp : HasDerivAt P v 0)
    (hz : P 0 = 0) (hcP : Continuous P) (hbP : P a ≤ 1) (ha : 1 < v * a) :
    ∃ m, 0 < m ∧ m = P (a * m) := by
  let f := fun m => P (a * m) - m
  have h0 : f 0 = 0 := by simp [f, hz]
  have hb : HasDerivAt P v (a * 0) := by
    simpa using hp
  have hd : HasDerivAt f (v * a - 1) 0 := by
    simpa [f, Function.comp_def] using
      (hb.comp 0 ((hasDerivAt_id (0 : ℝ)).const_mul a)).fun_sub (hasDerivAt_id (0 : ℝ))
  have hs := hd.tendsto_slope_zero_right.eventually (Ioi_mem_nhds (sub_pos.mpr ha))
  have hm : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 ∧ 0 < f t := by
    filter_upwards [self_mem_nhdsWithin, (nhdsWithin_le_nhds (s := Ioi 0))
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)), hs] with t ht ht' h
    refine ⟨ht, ht', ?_⟩
    simp only [smul_eq_mul, zero_add, h0, sub_zero] at h
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr ht)).mp h
  obtain ⟨t, ht, ht', hft⟩ := hm.exists
  have hc : Continuous f := (hcP.comp
    (continuous_const.mul continuous_id)).sub continuous_id
  have he : f 1 ≤ 0 := by simpa [f] using hbP
  obtain ⟨m, hm, hfm⟩ := intermediate_value_Icc' ht'.le hc.continuousOn
    (show (0 : ℝ) ∈ Icc (f 1) (f t) from ⟨he, hft.le⟩)
  exact ⟨m, ht.trans_le hm.1, (sub_eq_zero.mp hfm).symm⟩

private theorem nonzero_fixed_point_iff {P : ℝ → ℝ} {v a : ℝ} (ha : 0 < a)
    (hp : HasDerivAt P v 0) (hz : P 0 = 0) (hc : Continuous P) (hb : P a ≤ 1)
    (ho : ∀ x, P (-x) = -P x) (ht : ∀ x, 0 < x → P x < v * x) :
    (∃ m, m ≠ 0 ∧ m = P (a * m)) ↔ 1 < v * a := by
  constructor
  · rintro ⟨m, hm, hf⟩
    obtain ⟨p, hpos, hfp⟩ : ∃ p, 0 < p ∧ p = P (a * p) := by
      rcases lt_or_gt_of_ne hm with hneg | hpos
      · refine ⟨-m, neg_pos.mpr hneg, ?_⟩
        rw [mul_neg, ho, ← hf]
      · exact ⟨m, hpos, hf⟩
    have hlt := ht _ (mul_pos ha hpos)
    rw [← hfp, ← mul_assoc] at hlt
    exact (lt_mul_iff_one_lt_left hpos).mp hlt
  · intro h
    obtain ⟨m, hm, hf⟩ := positive_fixed_point hp hz hc hb h
    exact ⟨m, hm.ne', hf⟩

theorem nonzero_equilibrium_iff (n : ℕ) (hn : 0 < n) {mu k T L : ℝ}
    (hmu : 0 < mu) (hk : 0 < k) (hT : 0 < T) (hL : 0 < L) :
    (∃ m, m ≠ 0 ∧ zeemanEquilibrium n mu k T L m) ↔
      T < (((n : ℝ) + 2) / (3 * n)) * (mu * L / k) := by
  let a := mu * L / (k * T)
  let v := ((n : ℝ) + 2) / (3 * n)
  have ha : 0 < a := by dsimp [a]; positivity
  have he : v * a = (v * (mu * L / k)) / T := by dsimp [a]; ring
  change _ ↔ T < v * (mu * L / k)
  rw [← one_lt_div hT, ← he]
  simp_rw [self_consistency]
  exact nonzero_fixed_point_iff ha (brillouin_slope n hn) (brillouin_zero n)
    (brillouin_smooth n).continuous (brillouin_le_one n hn a) (brillouin_odd n)
    (fun _ hx => brillouin_lt_tangent n hn hx)

private theorem angular_pair (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ u in (-1 : ℝ)..1, f u) = ∫ u in (-1 : ℝ)..1, (f u + f (-u)) / 2 := by
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add (hf.intervalIntegrable ..)
    ((show Continuous (fun u : ℝ => f (-u)) from hf.comp continuous_neg).intervalIntegrable ..),
    intervalIntegral.integral_comp_neg]
  norm_num

private theorem classical_pair (x : ℝ) : classicalPolarization x =
    (∫ u in (-1 : ℝ)..1, u * Real.sinh (x * u)) /
      (∫ u in (-1 : ℝ)..1, Real.cosh (x * u)) := by
  have hn := angular_pair (fun u => u * Real.exp (x * u)) (by fun_prop)
  have hd := angular_pair (fun u => Real.exp (x * u)) (by fun_prop)
  simp only [mul_neg, neg_mul, ← sub_eq_add_neg, ← mul_sub, div_eq_mul_inv] at hn
  simp only [mul_neg] at hd
  simp only [classicalPolarization, angularMoment, pow_one, pow_zero, one_mul,
    Real.cosh_eq, Real.sinh_eq, hn, hd, div_eq_mul_inv, mul_assoc]

private theorem classical_den_pos (x : ℝ) : 0 < angularMoment 0 x := by
  simp only [angularMoment, pow_zero, one_mul]
  apply intervalIntegral.intervalIntegral_pos_of_pos _ (fun _ => Real.exp_pos _) (by norm_num)
  exact (show Continuous (fun u : ℝ => Real.exp (x * u)) by fun_prop).intervalIntegrable ..

private theorem classical_lt_tangent {x : ℝ} (hx : 0 < x) :
    classicalPolarization x < (1 / 3) * x := by
  have hd : 0 < ∫ u in (-1 : ℝ)..1, Real.cosh (x * u) :=
    intervalIntegral.intervalIntegral_pos_of_pos
      ((show Continuous (fun u : ℝ => Real.cosh (x * u)) by fun_prop).intervalIntegrable ..)
      (fun _ => Real.cosh_pos _) (by norm_num)
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun u => u * Real.sinh (x * u))
    (g := fun u => u ^ 2 * x + x / 3 * (Real.cosh (x * u) - 1))
    (by norm_num : (-1 : ℝ) < 1) (by fun_prop) (by fun_prop)
    (fun u hu => level_bound u x (abs_le.mpr ⟨hu.1.le, hu.2⟩) hx)
    (by
      refine ⟨1 / 2, by norm_num [mem_Icc], ?_⟩
      have hr := sinh_remainder (show 0 ≤ x * (1 / 2) by positivity)
      have ht := mul_pos hx (sub_pos.mpr (Real.one_lt_cosh.mpr
        (show x * (1 / 2) ≠ 0 by positivity)))
      linarith only [hr, ht])
  rw [intervalIntegral.integral_add, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub,
    integral_pow, intervalIntegral.integral_const] at h
  · rw [classical_pair, div_lt_iff₀ hd]
    norm_num at h
    linarith only [h]
  all_goals apply Continuous.intervalIntegrable; fun_prop

/-- For bulk field coupling L, the classical Weiss pole is also the exact
    threshold for spontaneous polarization. The bulk moment is N*mu*m. -/
theorem classical_transition {N mu k T L : ℝ} (hN : 0 < N) (hmu : 0 < mu)
    (hk : 0 < k) (hT : 0 < T) (hL : 0 < L) :
    (∃ m, m ≠ 0 ∧ m = classicalPolarization ((mu / (k * T)) * (L * (N * mu * m)))) ↔
      T < L * (N * mu ^ 2 / (3 * k)) := by
  let a := (mu / (k * T)) * (L * (N * mu))
  have ha : 0 < a := by dsimp [a]; positivity
  have he (m : ℝ) : mu / (k * T) * (L * (N * mu * m)) = a * m := by dsimp [a]; ring
  have ht : (1 / 3) * a = (L * (N * mu ^ 2 / (3 * k))) / T := by dsimp [a]; ring
  simp_rw [he]
  rw [← one_lt_div hT, ← ht]
  apply nonzero_fixed_point_iff ha classical_slope classical_zero
  · exact (angularMoment_smooth 1).continuous.div (angularMoment_smooth 0).continuous
      (fun x => (classical_den_pos x).ne')
  · rw [classicalPolarization, div_le_one (classical_den_pos a)]
    simp only [angularMoment, pow_one, pow_zero, one_mul]
    apply intervalIntegral.integral_mono_on (by norm_num)
    · apply Continuous.intervalIntegrable; fun_prop
    · apply Continuous.intervalIntegrable; fun_prop
    · intro u hu
      exact mul_le_of_le_one_left (Real.exp_pos _).le hu.2
  · intro x
    simp only [classical_pair, neg_mul, Real.sinh_neg, Real.cosh_neg, mul_neg,
      intervalIntegral.integral_neg, neg_div]
  · exact fun _ hx => classical_lt_tangent hx

/-- Finite-spin susceptibility per unit saturation magnetization. -/
theorem spin_curie_weiss_law (n : ℕ) (hn : 0 < n) (mu k T L chi : ℝ)
    (hT : 0 < T) :
    let C := (((n : ℝ) + 2) / (3 * n)) * (mu / k)
    ResponseBranch (fun H => brillouin n ((mu / (k * T)) * H)) L chi ↔
      T ≠ L * C ∧ chi = C / (T - L * C) := by
  dsimp only
  have hi := (hasDerivAt_id (0 : ℝ)).const_mul (mu / (k * T))
  have hd := (brillouin_slope n hn).comp_of_eq 0 hi (by simp)
  have hp : HasDerivAt (fun H => brillouin n ((mu / (k * T)) * H))
      (((((n : ℝ) + 2) / (3 * n)) * (mu / k)) / T) 0 := by
    apply hd.congr_deriv
    ring
  have hc : ContDiff ℝ 1 (fun H => brillouin n ((mu / (k * T)) * H)) :=
    (brillouin_smooth n).comp (contDiff_const.mul contDiff_id)
  exact response_branch_iff hT (hc.contDiffAt.hasStrictDerivAt hp one_ne_zero)
    (by simp [brillouin_zero]) L chi

/-- Model parameters use the exchange field per unit normalized polarization. -/
structure ModelAssumptions (n : ℕ) (g muB k T L : ℝ) : Prop where
  spin_pos : 0 < n
  lande_pos : 0 < g
  magneton_pos : 0 < muB
  boltzmann_pos : 0 < k
  temperature_pos : 0 < T
  exchange_pos : 0 < L

private theorem admissible_example : ModelAssumptions 1 1 1 1 1 1 :=
  ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- With J = n/2 and mu = g*J*muB, the same positive Weiss temperature
    locates the susceptibility pole and the onset of spontaneous order. -/
theorem modelAssumptions_bridge {n : ℕ} {g muB k T L : ℝ}
    (h : ModelAssumptions n g muB k T L) :
    let J := (n : ℝ) / 2
    let mu := g * J * muB
    let C := (((n : ℝ) + 2) / (3 * n)) * (mu / k)
    let theta := L * C
    0 < theta ∧
      (∀ m, zeemanEquilibrium n mu k T L m ↔ m = brillouin n (g * J * muB * L * m / (k * T))) ∧
      ((∃ m, m ≠ 0 ∧ zeemanEquilibrium n mu k T L m) ↔ T < theta) ∧
      (∀ chi, ResponseBranch (fun H => brillouin n ((mu / (k * T)) * H)) L chi ↔
        T ≠ theta ∧ chi = C / (T - theta)) := by
  rcases h with ⟨hn, hg, hb, hk, hT, hL⟩
  dsimp only
  have hmu : 0 < g * ((n : ℝ) / 2) * muB := by positivity
  refine ⟨by positivity, fun m => ?_, ?_, fun chi => spin_curie_weiss_law n hn _ _ _ _ chi hT⟩
  · rw [self_consistency]
    ring_nf
  · convert nonzero_equilibrium_iff n hn hmu hk hT hL using 2; ring

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions 1 1 1 1 1 1) :=
  ⟨admissible_example⟩

end ChemPaperLib.MaterialsAndSolidState.CurieWeiss
