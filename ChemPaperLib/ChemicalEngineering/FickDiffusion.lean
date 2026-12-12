import ChemPaperLib.ChemicalEngineering.Transport
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Steady one-dimensional Fick diffusion

A dilute binary mixture diffuses through a plane slab of constant diffusivity.
There is no convection or reaction. The flux and concentration are continuous
up to the faces, and the differential laws hold in the interior. Flux is
positive in the direction from the left face to the right face.

For films in series, interface concentrations are shared by adjacent films.
Each film carries the same flux, and its coefficient relates that flux to its
own concentration drop. Summing the drops eliminates the internal interfaces.
-/

namespace ChemPaperLib.ChemicalEngineering.FickDiffusion

open Set
open scoped BigOperators

noncomputable section

/-- Boundary data, Fick's local law and steady flux conservation on a slab. -/
structure ModelAssumptions (D L a b : ℝ) (c J : ℝ → ℝ) : Prop where
  diffusivity_pos : 0 < D
  thickness_pos : 0 < L
  left_value : c 0 = a
  right_value : c L = b
  concentration_continuous : ContinuousOn c (Icc 0 L)
  flux_continuous : ContinuousOn J (Icc 0 L)
  fick : ∀ x ∈ Ioo 0 L, ∃ g, HasDerivAt c g x ∧ J x = -D * g
  steady : ∀ x ∈ Ioo 0 L, HasDerivAt J 0 x

/-- Affine interpolant for the two face concentrations. -/
def affineConcentration (L a b x : ℝ) : ℝ := a + ((b - a) / L) * x

/-- Flux obtained from the local Fick law on the affine solution with drop d. -/
def slabFlux (D L d : ℝ) : ℝ := -D * deriv (affineConcentration L d 0) 0

private theorem affine_derivative (L a b x : ℝ) :
    HasDerivAt (affineConcentration L a b) ((b - a) / L) x := by
  unfold affineConcentration
  exact (((hasDerivAt_id x).const_mul ((b - a) / L)).const_add a).congr_deriv (mul_one _)

private theorem slabFlux_eval (D L d : ℝ) : slabFlux D L d = D * d / L := by
  rw [slabFlux, (affine_derivative ..).deriv]
  ring

private theorem increment_of_slope {f : ℝ → ℝ} {L x m : ℝ}
    (hc : ContinuousOn f (Icc 0 L)) (hd : ∀ t ∈ Ioo 0 L, HasDerivAt f m t)
    (hx : x ∈ Icc 0 L) : f x - f 0 = m * x := by
  rcases hx.1.eq_or_lt with he | hp
  · simp [← he]
  obtain ⟨_, _, hs⟩ := exists_hasDerivAt_eq_slope f (fun _ => m) hp
    (hc.mono (Icc_subset_Icc_right hx.2))
    (fun t ht => hd t ⟨ht.1, ht.2.trans_le hx.2⟩)
  simpa only [sub_zero] using ((eq_div_iff (sub_ne_zero.mpr hp.ne')).mp hs).symm

variable {D L a b : ℝ} {c J : ℝ → ℝ}

/-- Steady conservation makes the flux uniform, including at both faces. -/
theorem steadyFlux_constant (h : ModelAssumptions D L a b c J) {x : ℝ}
    (hx : x ∈ Icc 0 L) : J x = J 0 := by
  simpa only [zero_mul, sub_eq_zero] using increment_of_slope h.flux_continuous h.steady hx

/-- The mean concentration slope fixes the uniform slab flux. -/
theorem steadyFlux_eq (h : ModelAssumptions D L a b c J) {x : ℝ} (hx : x ∈ Icc 0 L) :
    J x = D * (a - b) / L := by
  obtain ⟨t, ht, hs⟩ := exists_hasDerivAt_eq_slope c (deriv c) h.thickness_pos
    h.concentration_continuous (fun u hu => by
      obtain ⟨_, hd, _⟩ := h.fick u hu
      exact hd.differentiableAt.hasDerivAt)
  obtain ⟨g, hd, hf⟩ := h.fick t ht
  rw [hd.deriv, h.left_value, h.right_value, sub_zero] at hs
  rw [steadyFlux_constant h hx, ← steadyFlux_constant h (Ioo_subset_Icc_self ht), hf, hs]
  ring

/-- Uniform flux and positive diffusivity fix the entire concentration profile. -/
theorem concentration_eq_affine (h : ModelAssumptions D L a b c J) {x : ℝ}
    (hx : x ∈ Icc 0 L) : c x = affineConcentration L a b x := by
  have hd (t : ℝ) (ht : t ∈ Ioo 0 L) : HasDerivAt c ((b - a) / L) t := by
    obtain ⟨g, hg, hf⟩ := h.fick t ht
    apply hg.congr_deriv
    apply mul_left_cancel₀ h.diffusivity_pos.ne'
    rw [steadyFlux_eq h (Ioo_subset_Icc_self ht)] at hf
    linear_combination hf
  have hi := increment_of_slope h.concentration_continuous hd hx
  rw [h.left_value] at hi
  unfold affineConcentration
  linarith only [hi]

/-- Both observables of every solution agree with their boundary-determined values. -/
theorem modelAssumptions_bridge (h : ModelAssumptions D L a b c J) :
    ∀ x ∈ Icc 0 L, c x = affineConcentration L a b x ∧ J x = D * (a - b) / L :=
  fun _ hx => ⟨concentration_eq_affine h hx, steadyFlux_eq h hx⟩

/-- The affine profile and its constant flux realize the boundary value problem. -/
theorem affineSolution (hD : 0 < D) (hL : 0 < L) :
    ModelAssumptions D L a b (affineConcentration L a b) (fun _ => slabFlux D L (a - b)) where
  diffusivity_pos := hD
  thickness_pos := hL
  left_value := by simp [affineConcentration]
  right_value := by simp [affineConcentration, hL.ne']
  concentration_continuous := fun x _ => (affine_derivative L a b x).continuousAt.continuousWithinAt
  flux_continuous := continuousOn_const
  fick := fun x _ => ⟨_, affine_derivative L a b x, by rw [slabFlux_eval]; ring⟩
  steady := fun x _ => hasDerivAt_const x _

/-- Scaling the diffusivity scales the flux by the same factor. -/
theorem slabFlux_scale_diffusivity (s D L d : ℝ) :
    slabFlux (s * D) L d = s * slabFlux D L d := by simp only [slabFlux_eval]; ring

/-- Scaling the concentration drop scales the flux by the same factor. -/
theorem slabFlux_scale_drop (s D L d : ℝ) :
    slabFlux D L (s * d) = s * slabFlux D L d := by simp only [slabFlux_eval]; ring

/-- With positive driving drop the flux strictly decreases with positive thickness. -/
theorem slabFlux_strictAntiOn_thickness {D d : ℝ} (hD : 0 < D) (hd : 0 < d) :
    StrictAntiOn (fun L => slabFlux D L d) (Ioi 0) := by
  intro x hx y _ hxy
  simp only [slabFlux_eval]
  exact div_lt_div_of_pos_left (mul_pos hD hd) hx hxy

/-- With positive driving drop the flux strictly increases with diffusivity. -/
theorem slabFlux_strictMono_diffusivity {L d : ℝ} (hL : 0 < L) (hd : 0 < d) :
    StrictMono (fun D => slabFlux D L d) := by
  intro x y hxy
  simpa only [slabFlux_eval] using div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hxy hd) hL

/-- Flux strictly increases with the signed concentration drop. -/
theorem slabFlux_strictMono_drop {D L : ℝ} (hD : 0 < D) (hL : 0 < L) :
    StrictMono (slabFlux D L) := by
  intro x y hxy
  simpa only [slabFlux_eval] using div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hxy hD) hL

/-- A single slab obeys the film law with mass-transfer coefficient D / L. -/
theorem filmLaw_of_slab (h : ModelAssumptions D L a b c J) {x : ℝ} (hx : x ∈ Icc 0 L) :
    J x = (D / L) * (a - b) := by rw [steadyFlux_eq h hx]; ring

/-- Film i joins nodes i and i+1. Sharing nodes enforces concentration continuity. -/
def FilmsInSeries (n : ℕ) (k s : ℕ → ℝ) (q : ℝ) : Prop :=
  ∀ i < n, q = k i * (s i - s (i + 1))

variable {n : ℕ} {k s : ℕ → ℝ} {q : ℝ}

private theorem film_drop (hf : FilmsInSeries n k s q) (hk : ∀ i < n, 0 < k i)
    {i : ℕ} (hi : i < n) : s i - s (i + 1) = q * (1 / k i) := by
  rw [hf i hi]
  field_simp [(hk i hi).ne']

/-- Telescoping the film drops gives the driving drop at any common flux. -/
theorem series_drop (hf : FilmsInSeries n k s q) (hk : ∀ i < n, 0 < k i) :
    s 0 - s n = q * ∑ i ∈ Finset.range n, 1 / k i := by
  rw [Finset.mul_sum]
  calc
    s 0 - s n = ∑ i ∈ Finset.range n, (s i - s (i + 1)) := by
      simpa only [neg_sub_neg] using (Finset.sum_range_sub (fun i => -s i) n).symm
    _ = _ := Finset.sum_congr rfl fun i hi => film_drop hf hk (Finset.mem_range.mp hi)

private theorem resistance_pos (hn : 0 < n) (hk : ∀ i < n, 0 < k i) :
    0 < ∑ i ∈ Finset.range n, 1 / k i :=
  Finset.sum_pos (fun i hi => one_div_pos.mpr (hk i (Finset.mem_range.mp hi)))
    ⟨0, Finset.mem_range.mpr hn⟩

/-- The series flux is determined for every driving drop, including zero. -/
theorem series_flux_eq (hn : 0 < n) (hf : FilmsInSeries n k s q) (hk : ∀ i < n, 0 < k i) :
    q = (s 0 - s n) / (∑ i ∈ Finset.range n, 1 / k i) :=
  (eq_div_iff (resistance_pos hn hk).ne').mpr (series_drop hf hk).symm

/-- A nonzero-flux measurement of the overall coefficient K gives additive resistances. -/
theorem series_reciprocal {K : ℝ} (hf : FilmsInSeries n k s q) (hk : ∀ i < n, 0 < k i)
    (hq : q ≠ 0) (hK : q = K * (s 0 - s n)) : 1 / K = ∑ i ∈ Finset.range n, 1 / k i := by
  have hK' : K ≠ 0 := fun he => hq (by simpa [he] using hK)
  rw [series_drop hf hk] at hK
  apply (div_eq_iff hK').mpr
  apply mul_left_cancel₀ hq
  linear_combination hK

/-- Every film coefficient bounds the overall coefficient from above. -/
theorem series_coefficient_le_film {K : ℝ} (hf : FilmsInSeries n k s q)
    (hk : ∀ i < n, 0 < k i) (hq : q ≠ 0) (hK : q = K * (s 0 - s n))
    {i : ℕ} (hi : i < n) : K ≤ k i := by
  apply le_of_one_div_le_one_div (hk i hi)
  rw [series_reciprocal hf hk hq hK]
  exact Finset.single_le_sum (fun j hj => (one_div_pos.mpr (hk j (Finset.mem_range.mp hj))).le)
    (Finset.mem_range.mpr hi)

/-- For forward flux the film with the smaller coefficient has the larger drop. -/
theorem slowerFilm_larger_drop (hf : FilmsInSeries n k s q) (hk : ∀ i < n, 0 < k i)
    (hq : 0 ≤ q) {i j : ℕ} (hi : i < n) (hj : j < n) (hij : k i ≤ k j) :
    s j - s (j + 1) ≤ s i - s (i + 1) := by
  rw [film_drop hf hk hi, film_drop hf hk hj]
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (hk i hi) hij) hq

end

theorem modelAssumptions_nonempty : ∃ c J, Nonempty (ModelAssumptions 1 1 1 0 c J) :=
  ⟨_, _, ⟨affineSolution one_pos one_pos⟩⟩

end ChemPaperLib.ChemicalEngineering.FickDiffusion
