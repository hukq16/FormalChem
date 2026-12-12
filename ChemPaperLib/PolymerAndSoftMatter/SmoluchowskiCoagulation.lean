import ChemPaperLib.PolymerAndSoftMatter.StokesEinstein
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.ODE.Gronwall

/-!
# Constant-kernel Brownian coagulation

Reference: M. von Smoluchowski, Z. Phys. Chem. 92 (1917), 129-168.
Two independently diffusing equal spheres meet at absorbing contact. The
exterior steady diffusion profile has unit concentration at infinity. The
encounter calculation neglects hydrodynamic and electrostatic interactions.
The hierarchy uses a constant pair kernel K, with no shear, double-layer
repulsion or size-dependent mobility. An unordered pair is counted once,
so the quadratic number-loss coefficient is K/2.

Index n represents a cluster of n+1 monomers. All sums run over positive
physical sizes, including the full gain convolution without a size cutoff.
-/

namespace ChemPaperLib.PolymerAndSoftMatter.SmoluchowskiCoagulation

noncomputable section

open Set
open Finset (range sum_congr mem_range sum_range_one)

/-- Inward absorption rate per unit bulk concentration through a contact sphere. -/
def absorbingKernel (D R : ℝ) : ℝ :=
  4 * Real.pi * R ^ 2 * D * deriv (fun r : ℝ => 1 - R / r) R

theorem absorbingKernel_eq {D R : ℝ} (hR : 0 < R) :
    absorbingKernel D R = 4 * Real.pi * D * R := by
  have h := (((hasDerivAt_const R R).fun_div (hasDerivAt_id R) hR.ne').const_sub 1).deriv
  simp only [id_eq] at h
  rw [absorbingKernel, h]
  field_simp
  ring

/-- Relative diffusion doubles, and contact is at the sum of the two radii. -/
def equalSphereKernel (kB T eta r trap : ℝ) : ℝ :=
  absorbingKernel (2 * StokesEinstein.diffusionCoefficient kB T eta r trap) (2 * r)

theorem equalSphereKernel_eq {kB T eta r trap : ℝ} (he : 0 < eta) (hr : 0 < r)
    (hp : 0 < trap) : equalSphereKernel kB T eta r trap = 8 * kB * T / (3 * eta) := by
  rw [equalSphereKernel, absorbingKernel_eq (by positivity), StokesEinstein.stokesEinstein hp]
  field_simp [Real.pi_ne_zero]
  ring

theorem equalSphereKernel_radius_independent {kB T eta r r' trap : ℝ}
    (he : 0 < eta) (hr : 0 < r) (hr' : 0 < r') (hp : 0 < trap) :
    equalSphereKernel kB T eta r trap = equalSphereKernel kB T eta r' trap := by
  rw [equalSphereKernel_eq he hr hp, equalSphereKernel_eq he hr' hp]

/-- For a fixed encounter flux (fixed pair potential), p is the sticking probability. -/
theorem stickingRate_bound {K p : ℝ} (hK : 0 < K) (hp : p ∈ Icc 0 1) :
    0 ≤ p * K ∧ p * K ≤ K ∧ (p * K = K ↔ p = 1) := by
  constructor
  · exact mul_nonneg hp.1 hK.le
  constructor
  · simpa using mul_le_mul_of_nonneg_right hp.2 hK.le
  · nth_rw 2 [← one_mul K]
    exact mul_left_inj' hK.ne'

def number (c : ℕ → ℝ) : ℝ := ∑' n, c n

def mass (c : ℕ → ℝ) : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) * c n

def gain (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => ∑ i ∈ range (n + 1), c i * c (n - i)

def rate (K : ℝ) (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  K / 2 * gain c n - (K * number c) * c n

/-- Classical size equations with absolute moments and a summable majorant
for the size-weighted derivatives on a time interval. The majorant justifies
differentiation under the infinite sum. -/
structure RegularSolutionOn (K : ℝ) (c : ℝ → ℕ → ℝ) (s : Set ℝ) : Prop where
  isOpen : IsOpen s
  connected : IsPreconnected s
  equation : ∀ t ∈ s, ∀ n, HasDerivAt (fun u => c u n) (rate K (c t) n) t
  finiteNumber : ∀ t ∈ s, Summable fun n => ‖c t n‖
  finiteMass : ∀ t ∈ s, Summable fun (n : ℕ) => ‖((n : ℝ) + 1) * c t n‖
  domination : ∃ b : ℕ → ℝ, Summable b ∧
    ∀ t ∈ s, ∀ n : ℕ, ((n : ℝ) + 1) * ‖rate K (c t) n‖ ≤ b n

private lemma gain_sum {c : ℕ → ℝ} (hc : Summable fun n => ‖c n‖) :
    HasSum (gain c) (number c * number c) := by
  rw [← hasSum_nat_add_iff' 1]
  simpa [gain, number] using hasSum_sum_range_mul_of_summable_norm hc hc

private lemma weighted_gain_sum {c : ℕ → ℝ} (hc : Summable fun n => ‖c n‖)
    (hm : Summable fun (n : ℕ) => ‖((n : ℝ) + 1) * c n‖) :
    HasSum (fun (n : ℕ) => ((n : ℝ) + 1) * gain c n)
      (mass c * number c + number c * mass c) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one, gain, Nat.cast_zero, zero_add, mul_zero, sub_zero]
  apply ((hasSum_sum_range_mul_of_summable_norm hm hc).add
    (hasSum_sum_range_mul_of_summable_norm hc hm)).congr_fun
  intro n
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hi))]
  push_cast
  ring

theorem number_hasDerivAt {K t : ℝ} {c : ℝ → ℕ → ℝ} {s : Set ℝ}
    (h : RegularSolutionOn K c s) (ht : t ∈ s) :
    HasDerivAt (fun u => number (c u)) (-(K / 2) * number (c t) ^ 2) t := by
  obtain ⟨b, hb, hbound⟩ := h.domination
  have hd := hasDerivAt_tsum_of_isPreconnected hb h.isOpen h.connected
    (fun n u hu => h.equation u hu n) (fun n u hu => (hbound u hu n).trans' (by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (norm_nonneg (rate K (c u) n))]))
    ht (h.finiteNumber t ht).of_norm ht
  have hs := ((gain_sum (h.finiteNumber t ht)).mul_left (K / 2)).sub
    ((h.finiteNumber t ht).of_norm.hasSum.mul_left (K * number (c t)))
  change HasDerivAt _ (∑' n, rate K (c t) n) t at hd
  apply hd.congr_deriv
  change (∑' n, (K / 2 * gain (c t) n - (K * number (c t)) * c t n)) = _
  rw [hs.tsum_eq]
  unfold number
  ring

theorem mass_conserved {K t M₀ : ℝ} {c : ℝ → ℕ → ℝ} {s : Set ℝ}
    (h : RegularSolutionOn K c s) (h₀ : 0 ∈ s) (ht : t ∈ s) (hM : mass (c 0) = M₀) :
    mass (c t) = M₀ := by
  obtain ⟨b, hb, hbound⟩ := h.domination
  have hd (u : ℝ) (hu : u ∈ s) : HasDerivAt (fun v => mass (c v)) 0 u := by
    have d := hasDerivAt_tsum_of_isPreconnected hb h.isOpen h.connected
      (fun n v hv => (h.equation v hv n).const_mul ((n : ℝ) + 1))
      (fun n v hv => by
        have hn : 0 ≤ (n : ℝ) + 1 := by positivity
        simpa [norm_mul, Real.norm_eq_abs, abs_of_nonneg hn] using hbound v hv n) hu
      (h.finiteMass u hu).of_norm hu
    have hs := ((weighted_gain_sum (h.finiteNumber u hu) (h.finiteMass u hu)).mul_left
      (K / 2)).sub ((h.finiteMass u hu).of_norm.hasSum.mul_left (K * number (c u)))
    have hz : HasSum (fun (n : ℕ) => ((n : ℝ) + 1) * rate K (c u) n) 0 := by
      convert hs.congr_fun (g := fun (n : ℕ) => ((n : ℝ) + 1) * rate K (c u) n)
        (fun n => by dsimp [rate]; ring) using 1
      unfold mass
      ring
    simpa only [hz.tsum_eq, mass] using d
  exact (h.isOpen.is_const_of_deriv_eq_zero h.connected
    (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hd u hu).deriv) ht h₀).trans hM

/-- The inverse initial fractional loss rate. -/
def halfTime (K N₀ : ℝ) : ℝ := 2 / (K * N₀)

private abbrev remaining (K N₀ t : ℝ) : ℝ := 1 / (1 + (K * N₀ / 2) * t)

def numberProfile (K N₀ t : ℝ) : ℝ := N₀ * remaining K N₀ t

private lemma remaining_deriv {K N₀ t : ℝ} (hd : 1 + (K * N₀ / 2) * t ≠ 0) :
    HasDerivAt (remaining K N₀) (-(K * N₀ / 2) * remaining K N₀ t ^ 2) t := by
  apply ((hasDerivAt_const t (1 : ℝ)).fun_div
    (((hasDerivAt_id t).const_mul (K * N₀ / 2)).const_add 1) hd).congr_deriv
  simp only [remaining, id_eq, div_pow]
  ring

theorem numberProfile_hasDerivAt {K N₀ t : ℝ} (hK : 0 ≤ K) (hN : 0 ≤ N₀) (ht : 0 ≤ t) :
    HasDerivAt (numberProfile K N₀) (-(K / 2) * numberProfile K N₀ t ^ 2) t := by
  apply ((remaining_deriv (show 1 + (K * N₀ / 2) * t ≠ 0 by positivity)).const_mul N₀).congr_deriv
  unfold numberProfile
  ring

private lemma linear_zero {f a : ℝ → ℝ} (h₀ : f 0 = 0) (ha : ContinuousOn a (Ici 0))
    (hf : ∀ x ≥ 0, HasDerivAt f (a x * f x) x) {t : ℝ} (ht : 0 ≤ t) : f t = 0 := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (ha.mono (Icc_subset_Ici_self (a := t)))
  apply eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (HasDerivAt.continuousOn fun x (hx : x ∈ Icc 0 t) => hf x hx.1)
    (fun x hx => (hf x hx.1).hasDerivWithinAt) h₀ (K := B) _ t ⟨ht, le_rfl⟩
  intro x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hB x ⟨hx.1, hx.2.le⟩) (norm_nonneg _)

private lemma unique_profile {K N₀ : ℝ} {N : ℝ → ℝ} (hK : 0 ≤ K) (hN : 0 ≤ N₀)
    (h₀ : N 0 = N₀) (hd : ∀ x ≥ 0, HasDerivAt N (-(K / 2) * N x ^ 2) x)
    {t : ℝ} (ht : 0 ≤ t) : N t = numberProfile K N₀ t := by
  let P := numberProfile K N₀
  have hp (x : ℝ) (hx : 0 ≤ x) := numberProfile_hasDerivAt hK hN hx
  apply sub_eq_zero.mp
  apply linear_zero (f := fun x => N x - P x) (a := fun x => -(K / 2) * (N x + P x))
    (by simp [P, numberProfile, remaining, h₀]) _ _ ht
  · exact continuousOn_const.mul ((HasDerivAt.continuousOn hd).add (HasDerivAt.continuousOn hp))
  · intro x hx
    convert (hd x hx).sub (hp x hx) using 1
    dsimp [P]
    ring

theorem numberSolution_unique {K N₀ : ℝ} {N : ℝ → ℝ} (hK : 0 < K) (hN : 0 < N₀)
    (h₀ : N 0 = N₀) (hd : ∀ x ≥ 0, HasDerivAt N (-(K / 2) * N x ^ 2) x)
    {t : ℝ} (ht : 0 ≤ t) : N t = N₀ / (1 + t / halfTime K N₀) := by
  rw [unique_profile hK.le hN.le h₀ hd ht]
  simp only [numberProfile, remaining, halfTime, div_div_eq_mul_div]
  ring_nf

theorem halfTime_characterization {K N₀ t : ℝ} (hK : 0 < K) (hN : 0 < N₀) (ht : 0 ≤ t) :
    halfTime K N₀ = 1 / ((K / 2) * N₀) ∧
      (numberProfile K N₀ t = N₀ / 2 ↔ t = halfTime K N₀) := by
  have hd : 0 < 1 + K * N₀ / 2 * t := by positivity
  unfold halfTime numberProfile remaining
  constructor
  · field_simp
  · field_simp
    constructor <;> intro h <;> nlinarith [mul_pos hK hN]

/-- The concentration of size n+1 for monodisperse initial data. -/
def monodisperse (K N₀ t : ℝ) (n : ℕ) : ℝ :=
  N₀ * remaining K N₀ t ^ 2 * (1 - remaining K N₀ t) ^ n

theorem monodisperse_initial (K N₀ : ℝ) (n : ℕ) :
    monodisperse K N₀ 0 n = if n = 0 then N₀ else 0 := by
  cases n <;> simp [monodisperse, remaining]

private lemma remaining_bounds {K N₀ t : ℝ} (hK : 0 ≤ K) (hN : 0 ≤ N₀) (ht : 0 ≤ t) :
    0 < remaining K N₀ t ∧ remaining K N₀ t ≤ 1 := by
  unfold remaining
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity : 0 < 1 + K * N₀ / 2 * t)).mpr
    nlinarith [mul_nonneg (mul_nonneg hK hN) ht]

theorem monodisperse_number {K N₀ t : ℝ} (hK : 0 ≤ K) (hN : 0 ≤ N₀) (ht : 0 ≤ t) :
    HasSum (monodisperse K N₀ t) (numberProfile K N₀ t) := by
  obtain ⟨hp, hp'⟩ := remaining_bounds hK hN ht
  have h := hasSum_geometric_of_lt_one (sub_nonneg.mpr hp') (sub_lt_self 1 hp)
  change HasSum (fun n : ℕ => N₀ * remaining K N₀ t ^ 2 * (1 - remaining K N₀ t) ^ n) _
  convert h.mul_left (N₀ * remaining K N₀ t ^ 2) using 1
  simp only [numberProfile, sub_sub_cancel]
  field_simp

theorem monodisperse_mass {K N₀ t : ℝ} (hK : 0 ≤ K) (hN : 0 ≤ N₀) (ht : 0 ≤ t) :
    HasSum (fun (n : ℕ) => ((n : ℝ) + 1) * monodisperse K N₀ t n) N₀ := by
  obtain ⟨hp, hp'⟩ := remaining_bounds hK hN ht
  have hq : ‖1 - remaining K N₀ t‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hp')]
    linarith
  have hs := ((hasSum_coe_mul_geometric_of_norm_lt_one hq).add
    (hasSum_geometric_of_norm_lt_one hq)).mul_left (N₀ * remaining K N₀ t ^ 2)
  convert hs.congr_fun (g := fun (n : ℕ) => ((n : ℝ) + 1) * monodisperse K N₀ t n)
    (fun n => by dsimp [monodisperse]; ring) using 1
  simp only [sub_sub_cancel]
  field_simp
  ring

private lemma geometric_gain (A q : ℝ) (n : ℕ) :
    gain (fun i => A * q ^ i) (n + 1) = (n + 1 : ℕ) * A ^ 2 * q ^ n := by
  unfold gain
  calc
    _ = ∑ _i ∈ range (n + 1), A ^ 2 * q ^ n := by
      apply sum_congr rfl
      intro i hi
      have hin : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
      calc
        _ = A ^ 2 * (q ^ i * q ^ (n - i)) := by ring
        _ = _ := by rw [← pow_add, Nat.add_sub_of_le hin]
    _ = _ := by simp; ring

theorem monodisperse_solves {K N₀ t : ℝ} (hK : 0 ≤ K) (hN : 0 ≤ N₀) (ht : 0 ≤ t) (n : ℕ) :
    HasDerivAt (fun v => monodisperse K N₀ v n) (rate K (monodisperse K N₀ t) n) t := by
  have hp := remaining_deriv (show 1 + K * N₀ / 2 * t ≠ 0 by positivity)
  have hNsum := (monodisperse_number hK hN ht).tsum_eq
  apply (((hp.fun_pow 2).const_mul N₀).fun_mul ((hp.const_sub 1).fun_pow n)).congr_deriv
  rw [rate, number, hNsum]
  cases n with
  | zero => simp [gain, monodisperse, numberProfile]; ring
  | succ n =>
    unfold monodisperse
    rw [geometric_gain]
    simp only [Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one, numberProfile, pow_succ]
    ring


/-- The number law fixes the loss coefficient. Each gain uses only smaller
clusters, so induction and uniqueness for a scalar linear equation determine
every size class from monodisperse initial data. -/
theorem monodisperse_unique {K N₀ : ℝ} {c : ℝ → ℕ → ℝ} (hK : 0 ≤ K) (hN : 0 ≤ N₀)
    (hreg : ∀ t ≥ 0, ∃ s, t ∈ s ∧ RegularSolutionOn K c s)
    (h₀ : ∀ n, c 0 n = if n = 0 then N₀ else 0) (n : ℕ) :
    ∀ t ≥ 0, c t n = monodisperse K N₀ t n := by
  have hn₀ : number (c 0) = N₀ := by simp [number, h₀]
  have hd (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (fun u => number (c u)) (-(K / 2) * number (c t) ^ 2) t := by
    obtain ⟨s, hs, h⟩ := hreg t ht
    exact number_hasDerivAt h hs
  have hnum (t : ℝ) (ht : 0 ≤ t) : number (c t) = number (monodisperse K N₀ t) :=
    (unique_profile hK hN hn₀ hd ht).trans (monodisperse_number hK hN ht).tsum_eq.symm
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t ht
    apply sub_eq_zero.mp
    apply linear_zero (f := fun u => c u n - monodisperse K N₀ u n)
      (a := fun u => -(K * number (c u))) (by rw [h₀, monodisperse_initial, sub_self])
      (continuousOn_const.mul (HasDerivAt.continuousOn hd) |>.neg) _ ht
    intro u hu
    obtain ⟨s, hs, h⟩ := hreg u hu
    have hg : gain (c u) n = gain (monodisperse K N₀ u) n := by
      cases n with
      | zero => rfl
      | succ m =>
        apply sum_congr rfl
        intro i hi
        rw [ih i (mem_range.mp hi) u hu, ih (m - i) (by omega) u hu]
    convert (h.equation u hs n).sub (monodisperse_solves hK hN hu n) using 1
    simp only [rate, hg, hnum u hu]
    ring

theorem meanSize_linear {K N₀ t : ℝ} (hK : 0 ≤ K) (hN : 0 < N₀) (ht : 0 ≤ t) :
    mass (monodisperse K N₀ t) / number (monodisperse K N₀ t) =
      1 + (K * N₀ / 2) * t := by
  rw [mass, number, (monodisperse_mass hK hN.le ht).tsum_eq,
    (monodisperse_number hK hN.le ht).tsum_eq, numberProfile]
  unfold remaining
  have hd : 0 < 1 + K * N₀ / 2 * t := by positivity
  field_simp

structure ModelAssumptions where
  kB : ℝ
  temperature : ℝ
  viscosity : ℝ
  radius : ℝ
  trap : ℝ
  initialNumber : ℝ
  sticking : ℝ
  kB_pos : 0 < kB
  temperature_pos : 0 < temperature
  viscosity_pos : 0 < viscosity
  radius_pos : 0 < radius
  trap_pos : 0 < trap
  initialNumber_pos : 0 < initialNumber
  sticking_mem : sticking ∈ Icc 0 1

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    let K := equalSphereKernel M.kB M.temperature M.viscosity M.radius M.trap
    K = 8 * M.kB * M.temperature / (3 * M.viscosity) ∧
      M.sticking * K ≤ K ∧ (M.sticking * K = K ↔ M.sticking = 1) ∧
      numberProfile K M.initialNumber (halfTime K M.initialNumber) = M.initialNumber / 2 := by
  dsimp only
  have he := equalSphereKernel_eq (kB := M.kB) (T := M.temperature)
    M.viscosity_pos M.radius_pos M.trap_pos
  have hK : 0 < equalSphereKernel M.kB M.temperature M.viscosity M.radius M.trap := by
    rw [he]
    exact div_pos (mul_pos (mul_pos (by norm_num) M.kB_pos) M.temperature_pos)
      (mul_pos (by norm_num) M.viscosity_pos)
  have hs := stickingRate_bound hK M.sticking_mem
  have ht : 0 < halfTime _ M.initialNumber := div_pos (by norm_num) (mul_pos hK M.initialNumber_pos)
  exact ⟨he, hs.2.1, hs.2.2, (halfTime_characterization hK M.initialNumber_pos ht.le).2.mpr rfl⟩

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨{
    kB := 1
    kB_pos := zero_lt_one
    temperature := 1
    temperature_pos := zero_lt_one
    viscosity := 1
    viscosity_pos := zero_lt_one
    radius := 1
    radius_pos := zero_lt_one
    trap := 1
    trap_pos := zero_lt_one
    initialNumber := 1
    initialNumber_pos := zero_lt_one
    sticking := 1
    sticking_mem := ⟨zero_le_one, le_rfl⟩ }⟩

end ChemPaperLib.PolymerAndSoftMatter.SmoluchowskiCoagulation
