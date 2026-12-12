import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Rigid rotor rotational spectrum: line spacing and intensity envelope

A rigid linear rotor has rotational energies `B J (J+1)`. The selection rule `ΔJ = ±1` is
adopted rather than derived from electric-dipole matrix elements, and the line intensity is
the degeneracy-weighted Boltzmann population `(2J+1) exp(-E_J / kT)` of the lower level.
With these conventions the lines are equally spaced by `2B`. The continuous intensity
envelope is increasing on `[0, max 0 J*]` and decreasing on `[max 0 J*, ∞)` for every
positive `B` and `kT`, where `J* = (√(2kT/B) - 1)/2`; writing the peak as `max 0 J*` also
covers the case in which the continuous maximum lies at negative `J`, outside the physical
half-line. The adjacent-line ratio `I(J+1)/I(J)` is only a necessary condition for an
interior peak: `I(J+1) ≤ I(J)` does not by itself locate the maximum on the lattice. With
`B = 8` and `kT = 1` the intensities satisfy `I 2 < I 1 < I 0`, so the right-hand drop still
holds at `J = 1` although the peak sits at `J = 0`; with `B = log 3 / 2` and `kT = 1` the
lines at `J = 0` and `J = 1` are equally intense, giving an adjacent double peak. The
global lattice criterion is `lineIntensity_nat_max_of_local_peak`, which upgrades a
discrete local maximum over `ℕ`, endpoints and ties included, to the maximum over all `J`.
The model excludes centrifugal distortion, asymmetric tops and internal rotation.
-/

namespace ChemPaperLib.SpectroscopyAndPhotochemistry.RotationalSpectrum

noncomputable section

open Real

/-- Spectroscopic parameters of one rigid rotor at fixed temperature. -/
structure ModelAssumptions where
  B : ℝ
  B_pos : 0 < B
  kT : ℝ
  kT_pos : 0 < kT

/-- Rotational energy of the level with quantum number `J`, in units of the rotational constant. -/
noncomputable def energy (B J : ℝ) : ℝ := B * (J * (J + 1))

/-- Position of the transition `J → J+1` in the same units as the energy. -/
noncomputable def linePosition (B J : ℝ) : ℝ := energy B (J + 1) - energy B J

/-- Separation between consecutive lines of the rigid rotor spectrum. -/
noncomputable def lineSpacing (B : ℝ) : ℝ := 2 * B

/-- Boltzmann-weighted intensity of the absorption line originating at `J`. -/
noncomputable def lineIntensity (B kT J : ℝ) : ℝ :=
  (2 * J + 1) * Real.exp (-(energy B J) / kT)

/-- Continuous stationary point of the intensity envelope. -/
noncomputable def peakQuantum (B kT : ℝ) : ℝ := (Real.sqrt (2 * kT / B) - 1) / 2

theorem energy_zero (B : ℝ) : energy B 0 = 0 := by
  simp [energy]

theorem energy_nonneg {B J : ℝ} (hB : 0 ≤ B) (hJ : 0 ≤ J) : 0 ≤ energy B J := by
  unfold energy
  positivity

private theorem energy_hasDerivAt (B J : ℝ) :
    HasDerivAt (energy B) (B * (2 * J + 1)) J := by
  have h1 : HasDerivAt (fun x : ℝ => x * (x + 1)) (2 * J + 1) J := by
    have h := (hasDerivAt_id J).mul ((hasDerivAt_id J).add_const 1)
    simp only [id_eq] at h
    have hd : (1 : ℝ) * (J + 1) + J * 1 = 2 * J + 1 := by ring
    rw [hd] at h
    exact h
  exact h1.const_mul B

theorem energy_strictMonoOn {B : ℝ} (hB : 0 < B) : StrictMonoOn (energy B) (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  · intro J _
    exact (energy_hasDerivAt B J).continuousAt.continuousWithinAt
  · intro J hJ
    have hpos : 0 < J := by simpa using hJ
    rw [(energy_hasDerivAt B J).deriv]
    have : 0 < 2 * J + 1 := by linarith
    exact mul_pos hB this

theorem linePosition_eq (B J : ℝ) : linePosition B J = 2 * B * (J + 1) := by
  unfold linePosition energy
  ring

/-- Special case `J = 0` of `lines_equally_spaced`, kept private to avoid duplicating the
registered general statement. -/
private theorem lineSpacing_eq (B : ℝ) : linePosition B 1 - linePosition B 0 = lineSpacing B := by
  unfold linePosition lineSpacing energy
  ring

theorem lines_equally_spaced (B J : ℝ) :
    linePosition B (J + 1) - linePosition B J = lineSpacing B := by
  unfold linePosition lineSpacing energy
  ring

theorem lineSpacing_pos {B : ℝ} (hB : 0 < B) : 0 < lineSpacing B := by
  unfold lineSpacing
  linarith

theorem linePosition_pos {B J : ℝ} (hB : 0 < B) (hJ : 0 ≤ J) : 0 < linePosition B J := by
  rw [linePosition_eq]
  have : 0 < J + 1 := by linarith
  positivity

theorem lineIntensity_pos (B kT J : ℝ) (hJ : 0 ≤ J) :
    0 < lineIntensity B kT J := by
  unfold lineIntensity
  have : 0 < 2 * J + 1 := by linarith
  positivity

theorem lineIntensity_hasDerivAt (B kT J : ℝ) (hkT : 0 < kT) :
    HasDerivAt (lineIntensity B kT)
      (Real.exp (-(energy B J) / kT) * (2 - B * (2 * J + 1) ^ 2 / kT)) J := by
  have hderiv : HasDerivAt (fun x : ℝ => -(energy B x) / kT) (-(B * (2 * J + 1)) / kT) J :=
    (energy_hasDerivAt B J).neg.div_const kT
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-(energy B x) / kT))
      (Real.exp (-(energy B J) / kT) * (-(B * (2 * J + 1)) / kT)) J := hderiv.exp
  have hdeg : HasDerivAt (fun x : ℝ => 2 * x + 1) 2 J := by
    have h := ((hasDerivAt_id J).const_mul 2).add_const 1
    simpa only [id_eq, mul_one, add_zero] using h
  have h := hdeg.mul hexp
  refine h.congr_deriv ?_
  have hsquare : (2 * J + 1) ^ 2 = 4 * J ^ 2 + 4 * J + 1 := by ring
  rw [hsquare]
  field_simp
  ring

/-- The continuous stationary point satisfies `B (2J*+1)² = 2 kT`. -/
theorem peakQuantum_stationary {B kT : ℝ} (hB : 0 < B) (hkT : 0 < kT) :
    B * (2 * peakQuantum B kT + 1) ^ 2 = 2 * kT := by
  unfold peakQuantum
  have hsq : Real.sqrt (2 * kT / B) ^ 2 = 2 * kT / B :=
    Real.sq_sqrt (by positivity)
  have h2 : 2 * ((Real.sqrt (2 * kT / B) - 1) / 2) + 1 = Real.sqrt (2 * kT / B) := by ring
  rw [h2, hsq]
  field_simp

/-- On the physical half-line, `B (2J+1)² < 2 kT` exactly below the stationary point. -/
theorem lt_peakQuantum_iff {B kT J : ℝ} (hB : 0 < B) (hJ : 0 ≤ J) :
    B * (2 * J + 1) ^ 2 < 2 * kT ↔ J < peakQuantum B kT := by
  have hpos : 0 ≤ 2 * J + 1 := by linarith
  have h1 : B * (2 * J + 1) ^ 2 < 2 * kT ↔ (2 * J + 1) ^ 2 < 2 * kT / B := by
    rw [lt_div_iff₀ hB]
    constructor <;> intro h <;> nlinarith [h]
  rw [h1, ← Real.lt_sqrt hpos]
  unfold peakQuantum
  constructor <;> intro h <;> linarith

/-- On the physical half-line, `2 kT ≤ B (2J+1)²` exactly at or above the stationary point. -/
theorem peakQuantum_le_iff {B kT J : ℝ} (hB : 0 < B) (hJ : 0 ≤ J) :
    2 * kT ≤ B * (2 * J + 1) ^ 2 ↔ peakQuantum B kT ≤ J := by
  have h := lt_peakQuantum_iff (B := B) (kT := kT) (J := J) hB hJ
  rw [← not_lt, ← not_lt]
  exact h.not

/-- The intensity increases strictly below the physical peak `max 0 J*`. -/
theorem lineIntensity_deriv_pos_of_lt_peak {B kT J : ℝ} (hB : 0 < B) (hkT : 0 < kT)
    (hJ : 0 ≤ J) (h : J < max 0 (peakQuantum B kT)) :
    0 < deriv (lineIntensity B kT) J := by
  have hJlt : J < peakQuantum B kT := by
    by_cases hle : peakQuantum B kT ≤ 0
    · rw [max_eq_left hle] at h
      linarith
    · have hgt : 0 < peakQuantum B kT := lt_of_not_ge hle
      rw [max_eq_right hgt.le] at h
      exact h
  have hlt := (lt_peakQuantum_iff hB hJ).mpr hJlt
  rw [(lineIntensity_hasDerivAt B kT J hkT).deriv]
  have hexp : 0 < Real.exp (-(energy B J) / kT) := Real.exp_pos _
  have hfactor : 0 < 2 - B * (2 * J + 1) ^ 2 / kT := by
    rw [sub_pos, div_lt_iff₀ hkT]
    linarith
  exact mul_pos hexp hfactor

/-- The intensity decreases strictly above the physical peak `max 0 J*`. -/
theorem lineIntensity_deriv_neg_of_peak_lt {B kT J : ℝ} (hB : 0 < B) (hkT : 0 < kT)
    (h : max 0 (peakQuantum B kT) < J) : deriv (lineIntensity B kT) J < 0 := by
  have hJ0 : 0 < J := lt_of_le_of_lt (le_max_left _ _) h
  have hgt : 2 * kT < B * (2 * J + 1) ^ 2 := by
    by_cases hle : peakQuantum B kT ≤ 0
    · have h2 : 2 * kT ≤ B := by
        unfold peakQuantum at hle
        have _hnum : Real.sqrt (2 * kT / B) - 1 ≤ 0 := by linarith
        have hsqrt : Real.sqrt (2 * kT / B) ≤ 1 := by linarith
        have hsq : 2 * kT / B ≤ 1 := by
          have h1 : Real.sqrt (2 * kT / B) ^ 2 ≤ (1 : ℝ) ^ 2 := by
            nlinarith [Real.sqrt_nonneg (2 * kT / B), hsqrt]
          have h2 : 2 * kT / B ≤ 1 ^ 2 := by
            rwa [Real.sq_sqrt (by positivity)] at h1
          simpa using h2
        rw [div_le_one hB] at hsq
        linarith
      have hsq2 : 1 < (2 * J + 1) ^ 2 := by nlinarith
      nlinarith [mul_pos hB (sub_pos.mpr hsq2)]
    · have hpos : 0 < peakQuantum B kT := lt_of_not_ge hle
      rw [max_eq_right hpos.le] at h
      have hsqrt : Real.sqrt (2 * kT / B) < 2 * J + 1 := by
        unfold peakQuantum at h
        linarith
      have hpos2 : 0 ≤ 2 * J + 1 := by linarith
      have h2 : Real.sqrt (2 * kT / B) ^ 2 < (2 * J + 1) ^ 2 := by
        rw [sq_lt_sq]
        rwa [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hpos2]
      rw [Real.sq_sqrt (by positivity), div_lt_iff₀ hB] at h2
      linarith
  rw [(lineIntensity_hasDerivAt B kT J hkT).deriv]
  have hexp : 0 < Real.exp (-(energy B J) / kT) := Real.exp_pos _
  have hfactor : 2 - B * (2 * J + 1) ^ 2 / kT < 0 := by
    rw [sub_neg, lt_div_iff₀ hkT]
    linarith
  exact mul_neg_of_pos_of_neg hexp hfactor

/-- The intensity envelope increases strictly on the physical interval `[0, max 0 J*]`. -/
theorem lineIntensity_strictMonoOn_physical {B kT : ℝ} (hB : 0 < B) (hkT : 0 < kT) :
    StrictMonoOn (lineIntensity B kT) (Set.Icc 0 (max 0 (peakQuantum B kT))) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · intro J _
    exact (lineIntensity_hasDerivAt B kT J hkT).continuousAt.continuousWithinAt
  · intro J hJ
    rw [interior_Icc] at hJ
    exact lineIntensity_deriv_pos_of_lt_peak hB hkT hJ.1.le hJ.2

/-- The intensity envelope decreases strictly above the physical peak `max 0 J*`. -/
theorem lineIntensity_strictAntiOn_physical {B kT : ℝ} (hB : 0 < B) (hkT : 0 < kT) :
    StrictAntiOn (lineIntensity B kT) (Set.Ici (max 0 (peakQuantum B kT))) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · intro J _
    exact (lineIntensity_hasDerivAt B kT J hkT).continuousAt.continuousWithinAt
  · intro J hJ
    rw [interior_Ici] at hJ
    exact lineIntensity_deriv_neg_of_peak_lt hB hkT hJ

/-- Discrete ratio of adjacent line intensities. -/
theorem lineIntensity_ratio {B kT J : ℝ} (hkT : 0 < kT) (hJ : 2 * J + 1 ≠ 0) :
    lineIntensity B kT (J + 1) / lineIntensity B kT J =
      ((2 * J + 3) / (2 * J + 1)) * Real.exp (-(2 * B * (J + 1)) / kT) := by
  have hexp : Real.exp (-(energy B (J + 1)) / kT) =
      Real.exp (-(energy B J) / kT) * Real.exp (-(2 * B * (J + 1)) / kT) := by
    rw [← Real.exp_add]
    congr 1
    unfold energy
    field_simp
    ring
  have hfac : 2 * (J + 1) + 1 = 2 * J + 3 := by ring
  unfold lineIntensity
  rw [hfac, hexp]
  field_simp

/-- Adjacent-line test: the neighbour at `J+1` is at least as intense as the line at `J`
exactly when the logarithmic degeneracy gain is at most the Boltzmann loss. This is a
necessary condition only, not a peak criterion: it constrains the upward slope at `J` but
does not locate the maximum on the lattice (see the counterexamples in the module
docstring and the sufficient condition `lineIntensity_nat_max_of_local_peak`). -/
theorem lineIntensity_ratio_ge_one_iff {B kT J : ℝ} (hkT : 0 < kT) (hJ : 0 ≤ J) :
    1 ≤ lineIntensity B kT (J + 1) / lineIntensity B kT J ↔
      2 * B * (J + 1) ≤ kT * Real.log ((2 * J + 3) / (2 * J + 1)) := by
  have hden : 2 * J + 1 ≠ 0 := by positivity
  rw [lineIntensity_ratio hkT hden]
  have hq : 0 < (2 * J + 3) / (2 * J + 1) := by positivity
  have hqinv : 0 < ((2 * J + 3) / (2 * J + 1))⁻¹ := inv_pos.mpr hq
  have hE : 0 < Real.exp (-(2 * B * (J + 1)) / kT) := Real.exp_pos _
  have hstep : 1 ≤ ((2 * J + 3) / (2 * J + 1)) * Real.exp (-(2 * B * (J + 1)) / kT) ↔
      ((2 * J + 3) / (2 * J + 1))⁻¹ ≤ Real.exp (-(2 * B * (J + 1)) / kT) := by
    constructor
    · intro h
      have := mul_le_mul_of_nonneg_left h hqinv.le
      rwa [mul_one, ← mul_assoc, inv_mul_cancel₀ hq.ne', one_mul] at this
    · intro h
      have := mul_le_mul_of_nonneg_left h hq.le
      rwa [mul_inv_cancel₀ hq.ne'] at this
  rw [hstep, ← Real.log_le_log_iff hqinv hE, Real.log_inv, Real.log_exp]
  rw [show -(2 * B * (J + 1)) / kT = -(2 * B * (J + 1) / kT) by ring]
  have h2 : -Real.log ((2 * J + 3) / (2 * J + 1)) ≤ -(2 * B * (J + 1) / kT) ↔
      2 * B * (J + 1) / kT ≤ Real.log ((2 * J + 3) / (2 * J + 1)) := neg_le_neg_iff
  rw [h2, div_le_iff₀ hkT]
  constructor <;> intro h <;> nlinarith [h]

/-- Global lattice criterion: if the line at `J : ℕ` is a discrete local maximum, that is
`J = 0` with `I 1 ≤ I 0`, or `J = k+1` with `I k ≤ I (k+1)` and `I (k+2) ≤ I (k+1)`, then it
is at least as intense as every line of the lattice. Both hypotheses are needed: the first
rules out a maximum above `J`, the second a maximum below it. Equality is allowed at both
ends, so adjacent double peaks are covered. -/
theorem lineIntensity_nat_max_of_local_peak {B kT : ℝ} (hB : 0 < B) (hkT : 0 < kT) {J : ℕ}
    (hpeak : (J = 0 ∧ lineIntensity B kT 1 ≤ lineIntensity B kT 0) ∨
      ∃ k : ℕ, J = k + 1 ∧ lineIntensity B kT k ≤ lineIntensity B kT (k + 1) ∧
        lineIntensity B kT (k + 2) ≤ lineIntensity B kT (k + 1)) :
    ∀ m : ℕ, lineIntensity B kT m ≤ lineIntensity B kT J := by
  have hmono := lineIntensity_strictMonoOn_physical hB hkT
  have hanti := lineIntensity_strictAntiOn_physical hB hkT
  have hP0 : (0 : ℝ) ≤ max 0 (peakQuantum B kT) := le_max_left _ _
  rcases hpeak with ⟨rfl, h10⟩ | ⟨k, rfl, hkk1, hk2k1⟩
  · have hlt1 : max 0 (peakQuantum B kT) < 1 := by
      by_contra hle
      have hge : (1 : ℝ) ≤ max 0 (peakQuantum B kT) := not_lt.mp hle
      have hmem0 : (0 : ℝ) ∈ Set.Icc 0 (max 0 (peakQuantum B kT)) := ⟨le_rfl, hP0⟩
      have hmem1 : (1 : ℝ) ∈ Set.Icc 0 (max 0 (peakQuantum B kT)) := ⟨zero_le_one, hge⟩
      linarith [hmono hmem0 hmem1 zero_lt_one]
    intro m
    rcases m with _ | n
    · push_cast
      exact le_rfl
    · push_cast
      have hle1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
        have := Nat.cast_nonneg (α := ℝ) n
        linarith
      have hmem1 : (1 : ℝ) ∈ Set.Ici (max 0 (peakQuantum B kT)) := hlt1.le
      have hmem2 : ((n : ℝ) + 1) ∈ Set.Ici (max 0 (peakQuantum B kT)) := by
        show max 0 (peakQuantum B kT) ≤ (n : ℝ) + 1
        linarith
      linarith [hanti.antitoneOn hmem1 hmem2 hle1]
  · have hkk1' : lineIntensity B kT (k : ℝ) ≤ lineIntensity B kT ((k : ℝ) + 1) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hkk1
    have hk2k1' : lineIntensity B kT ((k : ℝ) + 2) ≤ lineIntensity B kT ((k : ℝ) + 1) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hk2k1
    have hkltP : (k : ℝ) < max 0 (peakQuantum B kT) := by
      by_contra hle
      have hle' : max 0 (peakQuantum B kT) ≤ (k : ℝ) := not_lt.mp hle
      have hmem1 : (k : ℝ) ∈ Set.Ici (max 0 (peakQuantum B kT)) := hle'
      have hmem2 : ((k : ℝ) + 1) ∈ Set.Ici (max 0 (peakQuantum B kT)) := by
        show max 0 (peakQuantum B kT) ≤ (k : ℝ) + 1
        linarith
      exact absurd hkk1' (not_le.mpr (hanti hmem1 hmem2 (by linarith)))
    have hPlt : max 0 (peakQuantum B kT) < (k : ℝ) + 2 := by
      by_contra hle
      have hle' : (k : ℝ) + 2 ≤ max 0 (peakQuantum B kT) := not_lt.mp hle
      have hmem1 : ((k : ℝ) + 1) ∈ Set.Icc 0 (max 0 (peakQuantum B kT)) :=
        ⟨by positivity, by linarith⟩
      have hmem2 : ((k : ℝ) + 2) ∈ Set.Icc 0 (max 0 (peakQuantum B kT)) :=
        ⟨by positivity, hle'⟩
      exact absurd hk2k1' (not_le.mpr (hmono hmem1 hmem2 (by linarith)))
    intro m
    by_cases hm : m ≤ k
    · push_cast
      have hmk : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hm
      have hmem1 : (m : ℝ) ∈ Set.Icc 0 (max 0 (peakQuantum B kT)) := ⟨by positivity, by linarith⟩
      have hmem2 : (k : ℝ) ∈ Set.Icc 0 (max 0 (peakQuantum B kT)) := ⟨by positivity, by linarith⟩
      linarith [hmono.monotoneOn hmem1 hmem2 hmk]
    · have hm' : k < m := Nat.lt_of_not_le hm
      by_cases hm2 : k + 2 ≤ m
      · push_cast
        have hm2' : (k : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast hm2
        have hmem1 : ((k : ℝ) + 2) ∈ Set.Ici (max 0 (peakQuantum B kT)) := by
          show max 0 (peakQuantum B kT) ≤ (k : ℝ) + 2
          linarith
        have hmem2 : (m : ℝ) ∈ Set.Ici (max 0 (peakQuantum B kT)) := by
          show max 0 (peakQuantum B kT) ≤ (m : ℝ)
          linarith
        linarith [hanti.antitoneOn hmem1 hmem2 hm2']
      · have hmk : m = k + 1 := by omega
        subst hmk
        exact le_rfl


theorem modelAssumptions_bridge (M : ModelAssumptions) :
    0 < energy M.B 1 ∧ 0 < lineSpacing M.B ∧ linePosition M.B 0 = lineSpacing M.B ∧
      0 < lineIntensity M.B M.kT 0 ∧
      M.B * (2 * peakQuantum M.B M.kT + 1) ^ 2 = 2 * M.kT := by
  refine ⟨?_, ?_, ?_, ?_, peakQuantum_stationary M.B_pos M.kT_pos⟩
  · unfold energy
    nlinarith [M.B_pos]
  · unfold lineSpacing
    linarith [M.B_pos]
  · unfold linePosition energy lineSpacing
    ring
  · exact lineIntensity_pos _ _ _ le_rfl

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨1, one_pos, 1, one_pos⟩⟩

end ChemPaperLib.SpectroscopyAndPhotochemistry.RotationalSpectrum
