import ChemPaperLib.Structure.SachsTheorem
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Combinatorics.SimpleGraph.Star

/-! # Coulson's real logarithmic formula

## ModelAssumptions

The finite simple graph represents a carbon skeleton with one orbital per vertex.
Energies are measured relative to the common on-site energy in units of the absolute
resonance integral. With negative hopping, a positive adjacency eigenvalue is a
bonding orbital. At half filling in a symmetric spectrum, each such orbital holds
two electrons. Any remaining electrons occupy zero modes and contribute zero.
The energy below is the positive magnitude of the binding contribution. The star
and path examples compare graph energies of carbon skeletons in this model.

Reference: C. A. Coulson, *On the calculation of the energy in unsaturated
hydrocarbon molecules*, Proc. Cambridge Philos. Soc. 36 (1940), 201–203.
-/

namespace ChemPaperLib.Structure.CoulsonFormula

open MeasureTheory Set Real Matrix Finset SimpleGraph
open ChemPaperLib.Structure.AdjacencySpectrum ChemPaperLib.Structure.SachsTheorem

noncomputable section

/-- At fixed positive t, integrating this kernel over y gives 2π; integrating in t
at fixed nonzero y gives the logarithmic integrand. -/
private def kernel (t y : ℝ) : ℝ := (2 * t) * (1 + (t * y) ^ 2)⁻¹

private lemma kernel_cont : Continuous (Function.uncurry kernel) := by
  unfold Function.uncurry kernel
  fun_prop (disch := intros; positivity)

private lemma kernel_mass {t : ℝ} (ht : 0 < t) : (∫ y, kernel t y) = 2 * π := by
  unfold kernel
  rw [integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_of_pos ht]
  field_simp

private lemma kernel_primitive (a y : ℝ) (hy : y ≠ 0) :
    (∫ t in 0..a, kernel t y) = log (1 + y ^ 2 * a ^ 2) / y ^ 2 := by
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ => log (1 + y ^ 2 * u ^ 2) / y ^ 2)
      (kernel t y) t := by
    have h := (((((hasDerivAt_id t).pow 2).const_mul (y ^ 2)).const_add 1).log
      (by dsimp; positivity)).div_const (y ^ 2)
    change HasDerivAt _ (kernel t y) t
    apply h.congr_deriv
    change y ^ 2 * ((2 : ℝ) * t ^ (2 - 1 : ℕ) * 1) / (1 + y ^ 2 * t ^ 2) / y ^ 2 =
      2 * t * (1 + (t * y) ^ 2)⁻¹
    rw [mul_pow t y, mul_comm (t ^ 2) (y ^ 2)]
    field_simp
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((kernel_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable
      (μ := volume) 0 a)
  simpa using h

private lemma scalar_data (a : ℝ) :
    Integrable (fun y : ℝ => log (1 + y ^ 2 * a ^ 2) / y ^ 2) ∧
      (∫ y : ℝ, log (1 + y ^ 2 * a ^ 2) / y ^ 2) = 2 * π * |a| := by
  let μ := volume.restrict (Ioc 0 |a|)
  have hpos : ∀ᵐ t ∂μ, 0 < t := (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => ht.1
  have hprod : Integrable (Function.uncurry kernel) (μ.prod volume) := by
    apply (integrable_prod_iff kernel_cont.aestronglyMeasurable).2
    constructor
    · filter_upwards [hpos] with t ht
      exact (integrable_inv_one_add_mul_sq ht.ne').const_mul _
    · apply (integrableOn_const (s := Ioc 0 |a|) (C := 2 * π) (by simp)).congr
      filter_upwards [hpos] with t ht
      change 2 * π = ∫ y, ‖kernel t y‖
      rw [← kernel_mass ht]
      exact integral_congr_ae (ae_of_all _ fun y => (Real.norm_of_nonneg
        (show 0 ≤ kernel t y by unfold kernel; positivity)).symm)
  have heq : (fun y => ∫ t, kernel t y ∂μ) =ᵐ[volume]
      (fun y : ℝ => log (1 + y ^ 2 * a ^ 2) / y ^ 2) := by
    filter_upwards [volume.ae_ne (0 : ℝ)] with y hy
    simpa only [intervalIntegral.integral_of_le (abs_nonneg a), sq_abs, μ]
      using kernel_primitive |a| y hy
  refine ⟨hprod.integral_prod_right.congr heq, ?_⟩
  rw [← integral_congr_ae heq, ← integral_integral_swap hprod,
    integral_congr_ae (hpos.mono fun _ ht => kernel_mass ht)]
  simp [μ, abs_nonneg, mul_comm]

theorem scalar_coulson (a : ℝ) :
    (1 / (2 * π)) * (∫ y : ℝ, log (1 + y ^ 2 * a ^ 2) / y ^ 2) = |a| := by
  rw [(scalar_data a).2]
  field_simp

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem det_eq_prod {A : Matrix V V ℝ} (h : A.IsHermitian) (y : ℝ) :
    (1 + y ^ 2 • A ^ 2).det = ∏ j, (1 + y ^ 2 * (h.eigenvalues j) ^ 2) := by
  let U := Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary
  have hd : A = U (diagonal h.eigenvalues) := h.spectral_theorem
  conv_lhs => rw [hd, ← map_pow, ← map_smul, ← map_one U, ← map_add]
  rw [Unitary.conjStarAlgAut_apply, det_mul, det_mul, mul_right_comm, ← det_mul]
  rw [show (↑h.eigenvectorUnitary : Matrix V V ℝ) * star ↑h.eigenvectorUnitary = 1 from
    Unitary.coe_mul_star_self _, det_one, one_mul, diagonal_pow]
  rw [← diagonal_smul, ← diagonal_one, diagonal_add, det_diagonal]
  rfl

theorem one_le_det {A : Matrix V V ℝ} (h : A.IsHermitian) (y : ℝ) :
    1 ≤ (1 + y ^ 2 • A ^ 2).det := by
  rw [det_eq_prod h]
  exact Finset.one_le_prod₀ fun j _ => by nlinarith [sq_nonneg (y * h.eigenvalues j)]

private lemma log_det_sum {A : Matrix V V ℝ} (h : A.IsHermitian) (y : ℝ) :
    log (1 + y ^ 2 • A ^ 2).det / y ^ 2 =
      ∑ j, log (1 + y ^ 2 * (h.eigenvalues j) ^ 2) / y ^ 2 := by
  rw [det_eq_prod h, log_prod (fun _ _ => by positivity), Finset.sum_div]

theorem integrable_log_det {A : Matrix V V ℝ} (h : A.IsHermitian) :
    Integrable (fun y : ℝ => log (1 + y ^ 2 • A ^ 2).det / y ^ 2) := by
  simp_rw [log_det_sum h]
  exact integrable_finsetSum _ fun j _ => (scalar_data (h.eigenvalues j)).1

theorem matrix_coulson {A : Matrix V V ℝ} (h : A.IsHermitian) :
    ∑ j, |h.eigenvalues j| = (1 / (2 * π)) * ∫ y : ℝ, log (1 + y ^ 2 • A ^ 2).det / y ^ 2 := by
  simp_rw [log_det_sum h]
  rw [integral_finsetSum _ (fun j _ => (scalar_data (h.eigenvalues j)).1), Finset.mul_sum]
  simp_rw [scalar_coulson]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem graph_coulson : piEnergy G = (1 / (2 * π)) *
    ∫ y : ℝ, log (1 + y ^ 2 • (G.adjMatrix ℝ) ^ 2).det / y ^ 2 :=
  matrix_coulson (adjacency_hermitian G)

/-- A half-filled configuration with one electron in each zero mode. -/
def occupation (x : ℝ) : ℕ := if 0 < x then 2 else if x = 0 then 1 else 0

theorem occupation_at_half_filling
    (hs : (charPoly G).roots.map Neg.neg = (charPoly G).roots) :
    (∑ j, occupation (eigenvalue G j)) = Fintype.card V := by
  have he := congrArg (fun s : Multiset ℝ => (s.map occupation).sum) hs
  simp only [charPoly, (adjacency_hermitian G).roots_charpoly_eq_eigenvalues,
    Multiset.map_map, Function.comp_def] at he
  change ∑ j, occupation (-eigenvalue G j) = ∑ j, occupation (eigenvalue G j) at he
  have hpair (x : ℝ) : occupation x + occupation (-x) = 2 := by
    rcases lt_trichotomy x 0 with h | h | h
    · simp [occupation, h, h.ne, h.not_gt]
    · simp [occupation, h]
    · simp [occupation, h, h.ne', h.not_gt]
  have hp := congrArg (fun f : V → ℕ => ∑ i, f i) (funext fun i => hpair (eigenvalue G i))
  simp only [sum_add_distrib, he, sum_const, card_univ, smul_eq_mul] at hp
  omega

theorem half_filling_of_symmetric
    (hs : (charPoly G).roots.map Neg.neg = (charPoly G).roots) :
    piEnergy G = 2 * ∑ j ∈ univ.filter (fun i => 0 < eigenvalue G i), eigenvalue G j := by
  let p (x : ℝ) := if 0 < x then x else 0
  have he := congrArg (fun s : Multiset ℝ => (s.map p).sum) hs
  simp only [charPoly, (adjacency_hermitian G).roots_charpoly_eq_eigenvalues,
    Multiset.map_map, Function.comp_def] at he
  change ∑ j, p (-eigenvalue G j) = ∑ j, p (eigenvalue G j) at he
  rw [piEnergy, Finset.sum_filter]
  calc
    _ = ∑ j, (p (eigenvalue G j) + p (-eigenvalue G j)) := by
      apply sum_congr rfl
      intro j _
      rcases lt_trichotomy (eigenvalue G j) 0 with hj | hj | hj
      · simp [p, abs_of_neg hj, hj.not_gt, hj]
      · simp [p, hj]
      · simp [p, abs_of_pos hj, hj, hj.not_gt]
    _ = _ := by rw [sum_add_distrib, he, two_mul]

/-- Uniform Hückel site energy and negative hopping determine every orbital level.
Spectral symmetry provides the neutral half-filled occupation. -/
structure ModelAssumptions where
  siteEnergy : ℝ
  hopping : ℝ
  hopping_neg : hopping < 0
  level : V → ℝ
  level_eq : ∀ j, level j = siteEnergy + hopping * eigenvalue G j
  symmetricSpectrum : (charPoly G).roots.map Neg.neg = (charPoly G).roots

/-- Measured in hopping units, the half-filled binding energy is the real Coulson integral. -/
theorem occupied_energy_coulson (model : ModelAssumptions G) :
    (∑ j, (occupation (eigenvalue G j) : ℝ) * (model.siteEnergy - model.level j)) /
      |model.hopping| = (1 / (2 * π)) *
        ∫ y : ℝ, log (1 + y ^ 2 • (G.adjMatrix ℝ) ^ 2).det / y ^ 2 := by
  rw [← graph_coulson G, half_filling_of_symmetric G model.symmetricSpectrum,
    div_eq_iff (abs_ne_zero.mpr model.hopping_neg.ne), abs_of_neg model.hopping_neg,
    sum_filter, Finset.mul_sum, Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  rw [model.level_eq]
  rcases lt_trichotomy (eigenvalue G j) 0 with h | h | h
  · simp [occupation, h.not_gt, h.ne]
  · simp [occupation, h]
  · simp [occupation, h]
    ring

theorem half_filling_of_bipartite (hb : G.IsBipartite) :
    piEnergy G = 2 * ∑ j ∈ univ.filter (fun i => 0 < eigenvalue G i), eigenvalue G j :=
  half_filling_of_symmetric G (roots_symmetric_of_bipartite G hb)

open Polynomial

/-- Squared modulus at the reciprocal imaginary argument, evaluated using real matrices. -/
theorem det_eq_normSq (A : Matrix V V ℝ) (y : ℝ) :
    (1 + y ^ 2 • A ^ 2).det =
      Complex.normSq (1 - (Complex.I * y) • A.map Complex.ofRealHom).det := by
  let B := A.map Complex.ofRealHom
  let z := Complex.I * (y : ℂ)
  let D : Matrix V V ℂ := 1 - z • B
  have hc : (starRingEnd ℂ).mapMatrix D = 1 + z • B := by
    rw [show D = 1 - z • B from rfl, map_sub, map_one, RingHom.mapMatrix_apply,
      Matrix.map_smul' _ _ _ (map_mul _)]
    have hb : B.map (starRingEnd ℂ) = B := by ext i j; simp [B]
    simp [hb, z, neg_smul]
  have hD : D * (1 + z • B) = 1 + (y : ℂ) ^ 2 • B ^ 2 := by
    rw [show D = 1 - z • B from rfl, sub_mul, one_mul, Matrix.mul_add, mul_one,
      smul_mul_smul_comm, ← sq, ← sq, sub_add_eq_sub_sub, add_sub_cancel_right]
    simp [z, mul_pow, Complex.I_sq, neg_smul]
  apply Complex.ofReal_injective
  change Complex.ofRealHom _ = (Complex.normSq D.det : ℂ)
  rw [← Complex.mul_conj, (starRingEnd ℂ).map_det, hc, ← Matrix.det_mul, hD,
    Complex.ofRealHom.map_det, map_add, map_one, RingHom.mapMatrix_apply,
    Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_pow, map_pow]
  rfl

private lemma eval_reverse_det (A : Matrix V V ℝ) (z : ℂ) :
    A.charpoly.reverse.eval₂ Complex.ofRealHom z = (1 - z • A.map Complex.ofRealHom).det := by
  let f := eval₂RingHom Complex.ofRealHom z
  rw [Matrix.reverse_charpoly, Matrix.charpolyRev]
  change f _ = _
  rw [f.map_det, map_sub, map_one, RingHom.mapMatrix_apply,
    Matrix.map_smul' _ _ _ (map_mul _)]
  congr 1
  ext i j
  simp [f]

/-- The real polynomial with coefficient sequence c and even powers up to 2N. -/
def evenSum (c : ℕ → ℝ) (N : ℕ) (y : ℝ) : ℝ := ∑ k ∈ range (N + 1), c k * y ^ (2 * k)

/-- Reversed characteristic coefficients in descending powers of the original polynomial. -/
def HasEvenCoefficients (c : ℕ → ℝ) : Prop :=
  (∀ k, 2 * k ≤ Fintype.card V →
    (charPoly G).coeff (Fintype.card V - 2 * k) = (-1 : ℝ) ^ k * c k) ∧
  (∀ i, i ≤ Fintype.card V → Odd i → (charPoly G).coeff (Fintype.card V - i) = 0)

theorem imaginary_det_eq_evenSum {c : ℕ → ℝ} (h : HasEvenCoefficients G c) (y : ℝ) :
    (1 - (Complex.I * y) • (G.adjMatrix ℝ).map Complex.ofRealHom).det =
      (evenSum c (Fintype.card V / 2) y : ℂ) := by
  rw [← eval_reverse_det]
  change (charPoly G).reverse.eval₂ _ _ = _
  have hd := (charPoly G).reverse_natDegree_le
  rw [charPoly_natDegree] at hd
  rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hd)]
  unfold evenSum
  push_cast
  symm
  apply sum_of_injOn (fun k : ℕ => 2 * k)
  · intro a _ b _ hab
    dsimp at hab
    omega
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_range] at hk ⊢
    omega
  · intro i hi hn
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    have ho : Odd i := by
      use i / 2
      by_contra! bad
      apply hn
      exact ⟨i / 2, Finset.mem_range.mpr (by omega), by dsimp; omega⟩
    rw [coeff_reverse, charPoly_natDegree, revAt_le hi', h.2 i hi' ho, map_zero, zero_mul]
  · intro k hk
    have hk' := mem_range.mp hk
    have hk'' : 2 * k ≤ Fintype.card V := by omega
    rw [coeff_reverse, charPoly_natDegree, revAt_le hk'', h.1 k hk'', map_mul, map_pow]
    simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_neg, Complex.ofReal_one]
    rw [mul_pow Complex.I, pow_mul Complex.I, Complex.I_sq]
    calc
      _ = (c k : ℂ) * (y : ℂ) ^ (2 * k) * (((-1 : ℂ) ^ 2) ^ k) := by norm_num
      _ = _ := by rw [← pow_mul, Nat.mul_comm 2 k, pow_mul, sq]; ring

theorem det_eq_evenSum_sq {c : ℕ → ℝ} (h : HasEvenCoefficients G c) (y : ℝ) :
    (1 + y ^ 2 • (G.adjMatrix ℝ) ^ 2).det = evenSum c (Fintype.card V / 2) y ^ 2 := by
  rw [det_eq_normSq, imaginary_det_eq_evenSum G h, Complex.normSq_ofReal, sq]

theorem forest_even_coefficients (ha : G.IsAcyclic) :
    HasEvenCoefficients G (fun k => (matchingCount G k : ℝ)) :=
  ⟨forest_coeff_even G ha, fun _ hk ho => forest_coeff_odd G ha hk ho⟩

theorem forest_det (ha : G.IsAcyclic) (y : ℝ) :
    (1 + y ^ 2 • (G.adjMatrix ℝ) ^ 2).det =
      evenSum (fun k => (matchingCount G k : ℝ)) (Fintype.card V / 2) y ^ 2 :=
  det_eq_evenSum_sq G (forest_even_coefficients G ha) y

private lemma even_integrand {c : ℕ → ℝ} (h : HasEvenCoefficients G c) (y : ℝ) :
    log (evenSum c (Fintype.card V / 2) y) / y ^ 2 =
      (1 / 2 : ℝ) * ∑ j, log (1 + y ^ 2 * (eigenvalue G j) ^ 2) / y ^ 2 := by
  unfold eigenvalue
  rw [← log_det_sum (adjacency_hermitian G), det_eq_evenSum_sq G h, log_pow]
  ring

private lemma even_integrable {c : ℕ → ℝ} (h : HasEvenCoefficients G c) :
    Integrable (fun y => log (evenSum c (Fintype.card V / 2) y) / y ^ 2) := by
  simp_rw [even_integrand G h]
  exact (integrable_finsetSum _ fun j _ => (scalar_data (eigenvalue G j)).1).const_mul _

theorem even_coulson {c : ℕ → ℝ} (h : HasEvenCoefficients G c) :
    piEnergy G = (1 / π) * ∫ y : ℝ, log (evenSum c (Fintype.card V / 2) y) / y ^ 2 := by
  rw [graph_coulson]
  simp_rw [even_integrand G h, log_det_sum (adjacency_hermitian G)]
  rw [integral_const_mul]
  unfold eigenvalue
  ring

theorem forest_coulson (ha : G.IsAcyclic) :
    piEnergy G = (1 / π) * ∫ y : ℝ,
      log (evenSum (fun k => (matchingCount G k : ℝ)) (Fintype.card V / 2) y) / y ^ 2 :=
  even_coulson G (forest_even_coefficients G ha)

/-- Absolute even coefficients, extended by zero beyond the number of vertices. -/
def absCoeff (k : ℕ) : ℝ :=
  if 2 * k ≤ Fintype.card V then |(charPoly G).coeff (Fintype.card V - 2 * k)| else 0

private lemma odd_coeff_zero_of_symmetric
    (hs : (charPoly G).roots.map Neg.neg = (charPoly G).roots)
    (i : ℕ) (hi : i ≤ Fintype.card V) (ho : Odd i) :
    (charPoly G).coeff (Fintype.card V - i) = 0 := by
  have he := Multiset.esymm_neg (charPoly G).roots i
  rw [hs, ho.neg_one_pow, neg_one_mul] at he
  have hz : (charPoly G).roots.esymm i = 0 := by linarith
  have hsp : (charPoly G).Splits := (adjacency_hermitian G).splits_charpoly
  rw [coeff_eq_esymm_roots_of_splits hsp (by simp), charPoly_natDegree,
    Nat.sub_sub_self hi, hz, mul_zero]

theorem even_coefficients_of_symmetric
    (hs : (charPoly G).roots.map Neg.neg = (charPoly G).roots)
    (hsign : ∀ k, 2 * k ≤ Fintype.card V →
      (charPoly G).coeff (Fintype.card V - 2 * k) = (-1 : ℝ) ^ k * absCoeff G k) :
    HasEvenCoefficients G (absCoeff G) :=
  ⟨hsign, odd_coeff_zero_of_symmetric G hs⟩

/-- At the imaginary argument each even coefficient receives one factor of (-1)^k. -/
theorem symmetric_det (hs : (charPoly G).roots.map Neg.neg = (charPoly G).roots) (y : ℝ) :
    (1 + y ^ 2 • (G.adjMatrix ℝ) ^ 2).det =
      evenSum (fun k => (-1 : ℝ) ^ k * (charPoly G).coeff (Fintype.card V - 2 * k))
        (Fintype.card V / 2) y ^ 2 := by
  apply det_eq_evenSum_sq
  refine ⟨fun k _ => ?_, odd_coeff_zero_of_symmetric G hs⟩
  rw [← mul_assoc, ← mul_pow]
  norm_num

theorem forest_absCoeff (ha : G.IsAcyclic) (k : ℕ) :
    absCoeff G k = matchingCount G k := by
  unfold absCoeff
  split_ifs with hk
  · simp [forest_coeff_even G ha k hk, abs_mul, abs_pow]
  · have he : (univ : Finset V).powersetCard (2 * k) = ∅ := by
      apply powersetCard_eq_empty.mpr
      simpa using Nat.lt_of_not_ge hk
    simp [matchingCount, he]

private lemma forest_has_absCoeff (ha : G.IsAcyclic) : HasEvenCoefficients G (absCoeff G) := by
  simpa only [funext (forest_absCoeff G ha)] using forest_even_coefficients G ha

private lemma sum_extend {N M : ℕ} (hN : Fintype.card V / 2 = N) (h : N ≤ M) (y : ℝ) :
    evenSum (absCoeff G) N y = evenSum (absCoeff G) M y := by
  apply sum_subset (range_mono (Nat.succ_le_succ h))
  intro k _ hk
  have : ¬ 2 * k ≤ Fintype.card V := by simp only [Finset.mem_range] at hk; omega
  simp [absCoeff, this]

private lemma term_nonneg (y : ℝ) (k : ℕ) : 0 ≤ absCoeff G k * y ^ (2 * k) := by
  rw [pow_mul]
  apply mul_nonneg _ (pow_nonneg (sq_nonneg y) _)
  unfold absCoeff
  split <;> positivity

private lemma sum_pos (N : ℕ) (y : ℝ) : 0 < evenSum (absCoeff G) N y := by
  apply Finset.sum_pos' (fun k _ => term_nonneg G y k)
  exact ⟨0, by simp, by simp [absCoeff, coeff_leading_eq_one]⟩

variable {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]

private lemma compare_series (hle : ∀ k, absCoeff G k ≤ absCoeff H k) (y : ℝ) :
    let s := evenSum (absCoeff G) (Fintype.card V / 2) y
    let t := evenSum (absCoeff H) (Fintype.card W / 2) y
    s ≤ t ∧ ((∃ k, absCoeff G k < absCoeff H k) → y ≠ 0 → s < t) := by
  dsimp only
  rw [sum_extend G rfl (le_max_left _ (Fintype.card W / 2)),
    sum_extend H rfl (le_max_right (Fintype.card V / 2) _)]
  have hterm (k : ℕ) : absCoeff G k * y ^ (2 * k) ≤ absCoeff H k * y ^ (2 * k) :=
    mul_le_mul_of_nonneg_right (hle k) (by rw [pow_mul]; positivity)
  refine ⟨sum_le_sum fun k _ => hterm k, ?_⟩
  rintro ⟨k, hk⟩ hy
  apply sum_lt_sum (fun j _ => hterm j)
  refine ⟨k, Finset.mem_range.mpr ?_, mul_lt_mul_of_pos_right hk (by rw [pow_mul]; positivity)⟩
  by_contra! hout
  have hV : ¬ 2 * k ≤ Fintype.card V := by omega
  have hW : ¬ 2 * k ≤ Fintype.card W := by omega
  simp [absCoeff, hV, hW] at hk

/-- Pointwise ordering of the absolute even coefficient vectors implies energy ordering. -/
theorem energy_mono (hG : HasEvenCoefficients G (absCoeff G))
    (hH : HasEvenCoefficients H (absCoeff H)) (hle : ∀ k, absCoeff G k ≤ absCoeff H k) :
    piEnergy G ≤ piEnergy H := by
  rw [even_coulson G hG, even_coulson H hH]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply integral_mono (even_integrable G hG) (even_integrable H hH)
  intro y
  exact div_le_div_of_nonneg_right (Real.log_le_log (sum_pos G _ y)
    (compare_series G H hle y).1) (sq_nonneg y)

/-- A strict coefficient inequality gives strict inequality of the integrands off zero. -/
theorem energy_strictMono (hG : HasEvenCoefficients G (absCoeff G))
    (hH : HasEvenCoefficients H (absCoeff H)) (hle : ∀ k, absCoeff G k ≤ absCoeff H k)
    (hlt : ∃ k, absCoeff G k < absCoeff H k) : piEnergy G < piEnergy H := by
  rw [even_coulson G hG, even_coulson H hH]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have hlt' : ∀ᵐ y : ℝ ∂volume,
      log (evenSum (absCoeff G) (Fintype.card V / 2) y) / y ^ 2 <
      log (evenSum (absCoeff H) (Fintype.card W / 2) y) / y ^ 2 := by
    filter_upwards [volume.ae_ne (0 : ℝ)] with y hy
    exact div_lt_div_of_pos_right (Real.log_lt_log (sum_pos G _ y)
      ((compare_series G H hle y).2 hlt hy)) (sq_pos_of_ne_zero hy)
  have hle' := hlt'.mono fun _ h => h.le
  have hi := even_integrable G hG
  have hj := even_integrable H hH
  apply (integral_mono_ae hi hj hle').lt_of_ne
  intro he
  obtain ⟨y, hy, hy'⟩ := (hlt'.and ((integral_eq_iff_of_ae_le hi hj hle').mp he)).exists
  exact hy.ne hy'

/-- The coefficientwise partial order on matching-count sequences induces a preorder on graphs. -/
def MatchingLE : Prop := ∀ k, matchingCount G k ≤ matchingCount H k

theorem forest_energy_mono (hG : G.IsAcyclic) (hH : H.IsAcyclic) (hle : MatchingLE G H) :
    piEnergy G ≤ piEnergy H := by
  apply energy_mono G H (forest_has_absCoeff G hG) (forest_has_absCoeff H hH)
  simpa only [forest_absCoeff G hG, forest_absCoeff H hH, Nat.cast_le, MatchingLE] using hle

theorem forest_energy_strictMono (hG : G.IsAcyclic) (hH : H.IsAcyclic) (hle : MatchingLE G H)
    (hlt : ∃ k ≥ 1, matchingCount G k < matchingCount H k) : piEnergy G < piEnergy H := by
  apply energy_strictMono G H (forest_has_absCoeff G hG) (forest_has_absCoeff H hH)
  · simpa only [forest_absCoeff G hG, forest_absCoeff H hH, Nat.cast_le, MatchingLE] using hle
  · obtain ⟨k, _, hk⟩ := hlt
    exact ⟨k, by simpa only [forest_absCoeff G hG, forest_absCoeff H hH, Nat.cast_lt] using hk⟩

theorem star_four_charPoly : charPoly (starGraph (0 : Fin 4)) = X ^ 4 - 3 * X ^ 2 := by
  rw [charPoly, Matrix.charpoly, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, submatrix_apply, charmatrix_apply,
    adjMatrix_apply, starGraph_adj]
  norm_num [Fin.succAbove]
  ring

theorem star_four_matchings (k : ℕ) : matchingCount (starGraph (0 : Fin 4)) k =
    (if k = 0 then 1 else if k = 1 then 3 else 0) := by
  have h := forest_absCoeff _ (isAcyclic_starGraph (0 : Fin 4)) k
  rw [absCoeff, star_four_charPoly, Fintype.card_fin] at h
  by_cases hk : k ≤ 2
  · interval_cases k <;> norm_num [coeff_X_pow, ← Polynomial.C_ofNat (R := ℝ) 3, Polynomial.coeff_one,
      coeff_C_mul] at h ⊢ <;> exact_mod_cast h.symm
  · have hout : ¬ 2 * k ≤ 4 := by omega
    simpa [hout, show k ≠ 0 by omega, show k ≠ 1 by omega] using h.symm

theorem path_four_matchings (k : ℕ) : matchingCount (pathGraph 4) k =
    (if k = 0 then 1 else if k = 1 then 3 else if k = 2 then 1 else 0) := by
  have h := forest_absCoeff _ (isAcyclic_pathGraph 4) k
  rw [absCoeff, butadiene_charPoly, Fintype.card_fin] at h
  by_cases hk : k ≤ 2
  · interval_cases k <;> norm_num [coeff_X_pow, ← Polynomial.C_ofNat (R := ℝ) 3, Polynomial.coeff_one,
      coeff_C_mul] at h ⊢ <;> exact_mod_cast h.symm
  · have hout : ¬ 2 * k ≤ 4 := by omega
    simpa [hout, show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega] using h.symm

theorem star_path_matching_order : MatchingLE (starGraph (0 : Fin 4)) (pathGraph 4) ∧
    matchingCount (starGraph (0 : Fin 4)) 2 < matchingCount (pathGraph 4) 2 := by
  constructor
  · intro k
    rw [star_four_matchings, path_four_matchings]
    split_ifs <;> decide
  · norm_num [star_four_matchings, path_four_matchings]

theorem star_energy_lt_path : piEnergy (starGraph (0 : Fin 4)) < piEnergy (pathGraph 4) :=
  forest_energy_strictMono _ _ (isAcyclic_starGraph _) (isAcyclic_pathGraph _)
    star_path_matching_order.1 ⟨2, by decide, star_path_matching_order.2⟩

private lemma energy_of_roots (s : Multiset ℝ) (hs : (charPoly G).roots = s) :
    piEnergy G = (s.map abs).sum := by
  rw [← hs, charPoly, (adjacency_hermitian G).roots_charpoly_eq_eigenvalues, Multiset.map_map]
  rfl

theorem star_four_roots : (charPoly (starGraph (0 : Fin 4))).roots =
    ({0, 0, √3, -√3} : Multiset ℝ) := by
  rw [star_four_charPoly, ← roots_multiset_prod_X_sub_C ({0, 0, √3, -√3} : Multiset ℝ)]
  congr 1
  apply Polynomial.funext
  intro x
  simp
  linear_combination x ^ 2 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

theorem path_four_roots : (charPoly (pathGraph 4)).roots =
    ({(√5 + 1) / 2, -((√5 + 1) / 2), (√5 - 1) / 2, -((√5 - 1) / 2)} : Multiset ℝ) := by
  let a := (√5 + 1) / 2
  let b := (√5 - 1) / 2
  change _ = ({a, -a, b, -b} : Multiset ℝ)
  rw [butadiene_charPoly, ← roots_multiset_prod_X_sub_C ({a, -a, b, -b} : Multiset ℝ)]
  congr 1
  apply Polynomial.funext
  intro x
  have hab : a * b = 1 := by
    dsimp [a, b]
    linear_combination Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5) / 4
  have hsum : a ^ 2 + b ^ 2 = 3 := by
    dsimp [a, b]
    linear_combination Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5) / 2
  simp
  linear_combination x ^ 2 * hsum - (a * b + 1) * hab

theorem ethylene_roots : (charPoly (pathGraph 2)).roots = ({1, -1} : Multiset ℝ) := by
  rw [← roots_multiset_prod_X_sub_C ({1, -1} : Multiset ℝ)]
  congr 1
  rw [charPoly, Matrix.charpoly, Matrix.det_fin_two]
  norm_num [charmatrix_apply, adjMatrix_apply, pathGraph_adj]
  ring

theorem star_four_energy : piEnergy (starGraph (0 : Fin 4)) = 2 * √3 := by
  rw [energy_of_roots _ _ star_four_roots]
  simp [two_mul, abs_of_nonneg (sqrt_nonneg 3)]

theorem path_four_energy : piEnergy (pathGraph 4) = 2 * √5 := by
  rw [energy_of_roots _ _ path_four_roots]
  have h : (1 : ℝ) ≤ √5 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  simp [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (show 0 ≤ √5 + 1 by positivity),
    abs_div]
  ring

theorem ethylene_energy : piEnergy (pathGraph 2) = 2 := by
  rw [energy_of_roots _ _ ethylene_roots]
  norm_num

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions (pathGraph 2)) := by
  refine ⟨⟨0, -1, by norm_num, fun j => -eigenvalue (pathGraph 2) j,
    fun _ => by simp, ?_⟩⟩
  rw [ethylene_roots]
  simpa using Multiset.pair_comm (-1 : ℝ) 1

end ChemPaperLib.Structure.CoulsonFormula
