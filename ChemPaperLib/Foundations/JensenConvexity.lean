import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic

/-!
# Jensen inequality and convexity of thermodynamic potentials

For a convex thermodynamic potential on a real normed vector space and a finite probability
vector over composition states, the potential at the mean composition is bounded by the
mean of the potentials, and the two-point convexity inequality places the mixture potential
below the chord joining the endmembers. A twice differentiable potential on an open interval
is convex if and only if its second derivative is nonnegative: the forward direction uses
the monotonicity of the derivative of a convex function, and the reverse direction is the
second-derivative criterion. Any point that minimises a convex potential on a convex set
locally is a global minimiser, and a strictly convex potential has at most one minimiser.
The statements cover finite probability vectors and normed real vector spaces of any finite
or infinite dimension; measure-theoretic versions and non-convex potentials are outside the
model.
-/

namespace ChemPaperLib.Foundations.JensenConvexity

noncomputable section

open Set

variable {ι : Type*} [Fintype ι]

/-- Finite probability weights over `ι`. -/
structure ModelAssumptions (ι : Type*) [Fintype ι] where
  w : ι → ℝ
  x : ι → ℝ
  w_nonneg : ∀ i, 0 ≤ w i
  w_sum : ∑ i, w i = 1

/-- Convex Jensen inequality for a finite probability vector, a convex potential on a real
normed vector space and the mean composition. -/
theorem jensen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {f : E → ℝ}
    (hf : ConvexOn ℝ s f) (w : ι → ℝ) (x : ι → E) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hx : ∀ i, x i ∈ s) :
    f (∑ i, w i • x i) ≤ ∑ i, w i * f (x i) := by
  have := hf.map_sum_le (t := Finset.univ) (fun i _ => hw i)
    (by simpa using hw1) (fun i _ => hx i)
  simpa [smul_eq_mul] using this

/-- Two-point convexity: the potential of a mixture is below the chord. -/
theorem secant_bound {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f) {x y : ℝ} (hx : x ∈ s)
    (hy : y ∈ s) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    f ((1 - t) * x + t * y) ≤ (1 - t) * f x + t * f y := by
  have h := hf.2 hx hy (by linarith : (0 : ℝ) ≤ 1 - t) ht0 (by ring)
  simpa [smul_eq_mul] using h

/-- Convexity on an interval follows from a nonnegative second derivative. -/
theorem convex_of_deriv2_nonneg {a b : ℝ} {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Ioo a b)) (hf' : DifferentiableOn ℝ (deriv f) (Ioo a b))
    (h2 : ∀ x ∈ Ioo a b, 0 ≤ deriv (deriv f) x) : ConvexOn ℝ (Ioo a b) f := by
  refine convexOn_of_deriv2_nonneg' (convex_Ioo a b) hf hf' ?_
  intro x hx
  simpa [Function.iterate_succ, Function.comp_def] using h2 x hx

/-- The derivative of a convex differentiable function is monotone, so its derivative is
nonnegative. This is the forward direction of the second-derivative criterion. -/
theorem deriv2_nonneg_of_convex {a b : ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Ioo a b) f) (hfd : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x) :
    ∀ x ∈ Ioo a b, 0 ≤ deriv (deriv f) x := by
  intro x hx
  have hmono : MonotoneOn (deriv f) (Ioo a b) := hf.monotoneOn_deriv hfd
  have hdw : 0 ≤ derivWithin (deriv f) (Ioo a b) x := hmono.derivWithin_nonneg
  rw [derivWithin_of_isOpen isOpen_Ioo hx] at hdw
  exact hdw

/-- On an open interval, a twice differentiable potential is convex if and only if its
second derivative is nonnegative. -/
theorem convex_iff_deriv2_nonneg {a b : ℝ} {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Ioo a b)) (hf' : DifferentiableOn ℝ (deriv f) (Ioo a b)) :
    ConvexOn ℝ (Ioo a b) f ↔ ∀ x ∈ Ioo a b, 0 ≤ deriv (deriv f) x := by
  constructor
  · intro hc
    exact deriv2_nonneg_of_convex hc
      (fun x hx => hf.differentiableAt (isOpen_Ioo.mem_nhds hx))
  · intro h2
    exact convex_of_deriv2_nonneg hf hf' h2

/-- A local minimiser of a convex potential on a convex set in a real normed space is a
global minimiser. -/
theorem local_min_is_global {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {f : E → ℝ} (hs : Convex ℝ s) (hf : ConvexOn ℝ s f)
    {x : E} (hx : x ∈ s) {ε : ℝ} (hε : 0 < ε)
    (hmin : ∀ y ∈ s, ‖y - x‖ < ε → f x ≤ f y) {z : E} (hz : z ∈ s) : f x ≤ f z := by
  by_contra hlt
  rw [not_le] at hlt
  set t := min (1 / 2) (ε / (2 * (‖z - x‖ + 1))) with _ht
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_bound : t ≤ ε / (2 * (‖z - x‖ + 1)) := min_le_right _ _
  have hden : 0 < ‖z - x‖ + 1 := by positivity
  have hpt : (1 - t) • x + t • z ∈ s :=
    hs hx hz (by linarith) ht_pos.le (by ring)
  have hnear : ‖((1 - t) • x + t • z) - x‖ < ε := by
    have hrw : (1 - t) • x + t • z - x = t • (z - x) := by module
    rw [hrw, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have h1 : t * ‖z - x‖ ≤ (ε / (2 * (‖z - x‖ + 1))) * ‖z - x‖ :=
      mul_le_mul_of_nonneg_right ht_bound (norm_nonneg _)
    have h2 : (ε / (2 * (‖z - x‖ + 1))) * ‖z - x‖ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg (z - x), hε]
    linarith
  have hconv : f ((1 - t) • x + t • z) ≤ (1 - t) • f x + t • f z :=
    hf.2 hx hz (by linarith) ht_pos.le (by ring)
  simp only [smul_eq_mul] at hconv
  have := hmin _ hpt hnear
  nlinarith

/-- A strictly convex potential has at most one minimiser on a convex set. -/
theorem strict_unique_min {s : Set ℝ} {f : ℝ → ℝ} (hf : StrictConvexOn ℝ s f) {x y : ℝ}
    (hx : x ∈ s) (hy : y ∈ s) (hfx : IsMinOn f s x) (hfy : IsMinOn f s y) : x = y :=
  hf.eq_of_isMinOn hfx hfy hx hy

/-- Jensen with a uniform probability vector. -/
theorem jensen_uniform {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f) (x : ι → ℝ)
    [Nonempty ι] (hx : ∀ i, x i ∈ s) :
    f ((∑ i, x i) / Fintype.card ι) ≤ (∑ i, f (x i)) / Fintype.card ι := by
  have _hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have h := jensen (E := ℝ) hf (fun _ => 1 / (Fintype.card ι : ℝ)) x
    (fun _ => by positivity) (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp) hx
  have h1 : (∑ i, (1 / (Fintype.card ι : ℝ)) • x i) = (∑ i, x i) / Fintype.card ι := by
    rw [show (1 / (Fintype.card ι : ℝ)) = (Fintype.card ι : ℝ)⁻¹ by ring]
    simp only [smul_eq_mul]
    rw [← Finset.mul_sum]
    ring
  have h2 : (∑ i, (1 / (Fintype.card ι : ℝ)) * f (x i)) =
      (∑ i, f (x i)) / Fintype.card ι := by
    simp only [div_eq_mul_inv]
    rw [← Finset.mul_sum]
    ring
  rw [h1, h2] at h
  exact h

/-- A constant potential is convex on any convex set. -/
theorem convex_zero {s : Set ℝ} (hs : Convex ℝ s) : ConvexOn ℝ s (fun _ => (0 : ℝ)) := by
  refine ⟨hs, ?_⟩
  intro
  simp

/-- A nonnegative multiple of the quadratic potential is convex. -/
theorem convex_smul_sq {s : Set ℝ} (hs : Convex ℝ s) {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ s (fun x => c * x ^ 2) := by
  refine ⟨hs, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  have hpos : 0 ≤ a * b * (x - y) ^ 2 :=
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  have key : (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
    nlinarith [hpos]
  nlinarith [key, hc]

/-- The quadratic potential is strictly convex. -/
theorem strict_convex_sq : StrictConvexOn ℝ univ (fun x : ℝ => x ^ 2) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  simp only [smul_eq_mul]
  have hpos : 0 < a * b := mul_pos ha hb
  have hsq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
  nlinarith [hpos, hsq]

/-- Adding a linear term preserves convexity. -/
theorem convex_add_linear {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f) (c : ℝ) :
    ConvexOn ℝ s (fun x => f x + c * x) := by
  refine ⟨hf.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := hf.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h ⊢
  nlinarith [h]

/-- The sum of two convex potentials is convex. -/
theorem convex_sum {s : Set ℝ} {f g : ℝ → ℝ} (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ s g) :
    ConvexOn ℝ s (fun x => f x + g x) := by
  refine ⟨hf.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have h1 := hf.2 hx hy ha hb hab
  have h2 := hg.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h1 h2 ⊢
  nlinarith [h1, h2]

/-- The pointwise maximum of two convex potentials is convex. -/
theorem convex_max {s : Set ℝ} {f g : ℝ → ℝ} (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ s g) :
    ConvexOn ℝ s (fun x => max (f x) (g x)) := by
  refine ⟨hf.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have h1 := hf.2 hx hy ha hb hab
  have h2 := hg.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h1 h2 ⊢
  apply max_le
  · calc f (a * x + b * y) ≤ a * f x + b * f y := h1
      _ ≤ a * max (f x) (g x) + b * max (f y) (g y) := by
        nlinarith [le_max_left (f x) (g x), le_max_left (f y) (g y), ha, hb]
  · calc g (a * x + b * y) ≤ a * g x + b * g y := h2
      _ ≤ a * max (f x) (g x) + b * max (f y) (g y) := by
        nlinarith [le_max_right (f x) (g x), le_max_right (f y) (g y), ha, hb]

/-- The quadratic potential is convex on the whole line. -/
theorem convex_sq : ConvexOn ℝ univ (fun x : ℝ => x ^ 2) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  nlinarith [sq_nonneg (a * x - b * y), mul_nonneg ha hb, sq_nonneg (x - y)]

theorem modelAssumptions_bridge (M : ModelAssumptions ι) :
    0 < ∑ i, M.w i ∧ (∑ i, M.w i * M.x i) ^ 2 ≤ ∑ i, M.w i * (M.x i) ^ 2 := by
  refine ⟨by rw [M.w_sum]; norm_num, ?_⟩
  have h := jensen (E := ℝ) (s := Set.univ) (f := fun x : ℝ => x ^ 2) convex_sq
    M.w M.x M.w_nonneg M.w_sum (fun i => Set.mem_univ _)
  simpa [smul_eq_mul] using h

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions Unit) :=
  ⟨⟨fun _ => 1, fun _ => 0, fun _ => zero_le_one, by simp⟩⟩

end ChemPaperLib.Foundations.JensenConvexity
