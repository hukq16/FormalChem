import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Tactic

/-!
# Positron annihilation and pair production

Spatial momentum is written in energy units, q = c p. A massive particle of rest
energy r has positive-branch energy sqrt(r^2 + |q|^2); a photon has energy |q|.
The Euclidean norm on (r,q) implements this dispersion relation. Its triangle
inequality bounds the total energy at fixed total spatial momentum.

The recoil target starts at rest and retains its mass. Threshold means the least
kinematically possible incident energy, irrespective of the cross section.
The longitudinal line model uses a thermalized positron, neglects binding and
kinetic corrections to the energy sum, and resolves the bound electron momentum
along the detector axis to first order. Three-photon channels are excluded.
The quoted 511 keV rest energy is rounded.

Reference: G. F. Knoll, Radiation Detection and Measurement, 4th ed., Ch. 2.
-/

namespace ChemPaperLib.NuclearAndRadiochemistry.PositronAnnihilationPairProduction

noncomputable section

abbrev Momentum := EuclideanSpace ℝ (Fin 3)

/-- Positive-branch energy for rest energy r and scaled spatial momentum q. -/
def energy (r : ℝ) (q : Momentum) : ℝ := ‖WithLp.toLp 2 (r, q)‖

private theorem energy_sq (r : ℝ) (q : Momentum) :
    energy r q ^ 2 = r ^ 2 + ‖q‖ ^ 2 := by
  change ‖WithLp.toLp 2 (r, q)‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖r‖ ^ 2 + ‖q‖ ^ 2 = _
  rw [Real.norm_eq_abs, sq_abs]

/-- Relativistic dispersion in physical momentum and mass units. -/
theorem mass_shell (m c : ℝ) (p : Momentum) :
    energy (m * c ^ 2) (c • p) ^ 2 = (c * ‖p‖) ^ 2 + (m * c ^ 2) ^ 2 := by
  rw [energy_sq, norm_smul, Real.norm_eq_abs, mul_pow (|c|), sq_abs]
  ring

private theorem energy_add_le (a b : ℝ) (p q : Momentum) :
    energy (a + b) (p + q) ≤ energy a p + energy b q :=
  norm_add_le (WithLp.toLp 2 (a, p)) (WithLp.toLp 2 (b, q))

private theorem massive_energy_gt {r : ℝ} (hr : 0 < r) (p : Momentum) :
    ‖p‖ < energy r p := by
  have h := energy_sq r p
  have hE : 0 ≤ energy r p := norm_nonneg _
  nlinarith [sq_pos_of_pos hr, norm_nonneg p]

/-- Any free pair with positive rest energies has timelike total four-momentum. -/
theorem massive_pair_timelike {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p q : Momentum) :
    ‖p + q‖ < energy a p + energy b q :=
  (massive_energy_gt (add_pos ha hb) _).trans_le (energy_add_le a b p q)

/-- An isolated pair cannot annihilate to any single on-shell photon. -/
theorem no_single_photon_annihilation {r : ℝ} (hr : 0 < r) (p q : Momentum) :
    ¬ ∃ k : Momentum, p + q = k ∧ energy r p + energy r q = ‖k‖ := by
  rintro ⟨_, rfl, h⟩
  exact (massive_pair_timelike hr hr p q).ne h.symm

/-- A single vacuum photon cannot create a free electron and positron. -/
theorem no_vacuum_pair_production {r : ℝ} (hr : 0 < r) (k : Momentum) :
    ¬ ∃ p q : Momentum, k = p + q ∧ ‖k‖ = energy r p + energy r q := by
  rintro ⟨p, q, rfl, h⟩
  exact (massive_pair_timelike hr hr p q).ne h

/-- Rest-pair conservation for two photons of scaled momenta p and q. -/
def RestAnnihilation (r : ℝ) (p q : Momentum) : Prop :=
  p + q = 0 ∧ ‖p‖ + ‖q‖ = 2 * r

/-- Each photon carries exactly one electron rest energy. -/
theorem rest_photon_energies {r : ℝ} {p q : Momentum} (h : RestAnnihilation r p q) :
    ‖p‖ = r ∧ ‖q‖ = r := by
  obtain ⟨hp, hE⟩ := h
  have hop : p = -q := eq_neg_of_add_eq_zero_left hp
  rw [hop, norm_neg] at hE ⊢
  exact ⟨by linarith, by linarith⟩

/-- The photon momenta are nonzero and exactly opposite. -/
theorem rest_photons_back_to_back {r : ℝ} (hr : 0 < r) {p q : Momentum}
    (h : RestAnnihilation r p q) : p ≠ 0 ∧ q ≠ 0 ∧ p = -q := by
  obtain ⟨hp, hq⟩ := rest_photon_energies h
  exact ⟨norm_pos_iff.mp (hp.trans_gt hr), norm_pos_iff.mp (hq.trans_gt hr),
    eq_neg_of_add_eq_zero_left h.1⟩

/-- In keV, using the rounded rest energy, each photon gives the 511 keV line. -/
theorem annihilation_line_keV {p q : Momentum} (h : RestAnnihilation 511 p q) :
    ‖p‖ = 511 ∧ ‖q‖ = 511 := rest_photon_energies h

/-- Kinematically allowed photon energies for a rest target of rest energy R.
Here r is the rest energy of each produced lepton and u is the beam direction. -/
def targetEnergies (r R : ℝ) (u : Momentum) : Set ℝ :=
  {k | 0 ≤ k ∧ ∃ p q t : Momentum, p + q + t = k • u ∧
    energy r p + energy r q + energy R t = k + R}

/-- Incoming squared invariant energy for a photon and a stationary target. -/
theorem photon_target_invariant (k R : ℝ) {u : Momentum} (hu : ‖u‖ = 1) :
    (k + R) ^ 2 - ‖k • u‖ ^ 2 = R ^ 2 + 2 * R * k := by
  rw [norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
  ring

/-- The three outgoing mass shells bound the invariant by the summed rest masses. -/
theorem final_invariant_lower_bound {r R k : ℝ} {u : Momentum}
    (h : k ∈ targetEnergies r R u) :
    (r + r + R) ^ 2 ≤ (k + R) ^ 2 - ‖k • u‖ ^ 2 := by
  obtain ⟨_, p, q, t, hp, hE⟩ := h
  have hmin : energy (r + r + R) (k • u) ≤ k + R := by
    rw [← hp, ← hE]
    exact (energy_add_le (r + r) R (p + q) t).trans
      (add_le_add_left (energy_add_le r r p q) (energy R t))
  have hs : energy (r + r + R) (k • u) ^ 2 ≤ (k + R) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hmin 2
  rw [energy_sq] at hs
  linarith

private theorem energy_scale {s : ℝ} (hs : 0 ≤ s) (r : ℝ) (p : Momentum) :
    energy (s * r) (s • p) = s * energy r p := by
  change ‖s • WithLp.toLp 2 (r, p)‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
  rfl

/-- A common velocity splits the incoming momentum in proportion to rest mass. -/
private theorem threshold_state {r R k : ℝ} (hr : 0 < r) (hR : 0 < R) (hk : 0 ≤ k)
    {u : Momentum} (hu : ‖u‖ = 1) (heq : R ^ 2 + 2 * R * k = (r + r + R) ^ 2) :
    k ∈ targetEnergies r R u := by
  let S := r + r + R
  have hS : 0 < S := by dsimp [S]; positivity
  have hsum : r / S + r / S + R / S = 1 := by
    rw [← add_div, ← add_div, div_self hS.ne']
  let v := k • u
  have htotal : energy S v = k + R := by
    have hs := energy_sq S v
    have hi := photon_target_invariant k R hu
    change R ^ 2 + 2 * R * k = S ^ 2 at heq
    change (k + R) ^ 2 - ‖v‖ ^ 2 = _ at hi
    have hpos : 0 ≤ energy S v := norm_nonneg _
    nlinarith
  have hpart (a : ℝ) (ha : 0 ≤ a) :
      energy a ((a / S) • v) = a / S * energy S v := by
    have hs := energy_scale (div_nonneg ha hS.le) S v
    rwa [div_mul_cancel₀ a hS.ne'] at hs
  refine ⟨hk, (r / S) • v, (r / S) • v, (R / S) • v, ?_, ?_⟩
  · rw [← add_smul, ← add_smul, hsum, one_smul]
  · rw [hpart r hr.le, hpart R hR.le, ← add_mul, ← add_mul, hsum, one_mul, htotal]

/-- Exact least photon energy, including recoil of a nucleus of finite mass M. -/
theorem nuclear_pair_threshold {m M c : ℝ} (hm : 0 < m) (hM : 0 < M) (hc : 0 < c)
    {u : Momentum} (hu : ‖u‖ = 1) :
    IsLeast (targetEnergies (m * c ^ 2) (M * c ^ 2) u) (2 * m * c ^ 2 * (1 + m / M)) := by
  let r := m * c ^ 2
  let R := M * c ^ 2
  let k := 2 * m * c ^ 2 * (1 + m / M)
  have hr : 0 < r := by dsimp [r]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hk : 0 < k := by dsimp [k]; positivity
  have heq : R ^ 2 + 2 * R * k = (r + r + R) ^ 2 := by
    dsimp [r, R, k]
    field_simp
    ring
  refine ⟨threshold_state hr hR hk.le hu heq, ?_⟩
  intro x hx
  have h := final_invariant_lower_bound hx
  rw [photon_target_invariant x _ hu] at h
  change (r + r + R) ^ 2 ≤ R ^ 2 + 2 * R * x at h
  rw [← heq] at h
  exact le_of_mul_le_mul_left (le_of_add_le_add_left h) (by positivity : 0 < 2 * R)

/-- With rest energies rounded to MeV, photons below 1.022 MeV cannot create a pair. -/
theorem no_pair_below_1_022_MeV {R k : ℝ} (hR : 0 < R) {u : Momentum}
    (hu : ‖u‖ = 1) (hk : k < 1.022) : k ∉ targetEnergies 0.511 R u := by
  intro h
  have hs := final_invariant_lower_bound h
  rw [photon_target_invariant k _ hu] at hs
  nlinarith [mul_pos hR (sub_pos.mpr hk)]

/-- Recoil against a free electron at rest gives the triplet-production threshold. -/
theorem free_electron_triplet_threshold {m c : ℝ} (hm : 0 < m) (hc : 0 < c)
    {u : Momentum} (hu : ‖u‖ = 1) :
    IsLeast (targetEnergies (m * c ^ 2) (m * c ^ 2) u) (4 * m * c ^ 2) := by
  have h := nuclear_pair_threshold hm hm hc hu
  rwa [div_self hm.ne', show 2 * m * c ^ 2 * (1 + 1) = 4 * m * c ^ 2 by ring] at h

/-- Opposing axial photon momenta in energy units; p is the signed electron
momentum in physical units and E is the energy in the positive detector. -/
def LongitudinalEvent (r c p E : ℝ) : Prop :=
  ∃ f b : ℝ, 0 ≤ f ∧ b ≤ 0 ∧ f + b = c * p ∧ |f| + |b| = 2 * r ∧ E = |f|

/-- The two conservation laws give the signed Doppler shift from the line center. -/
theorem longitudinal_doppler_shift {r c p E : ℝ} (h : LongitudinalEvent r c p E) :
    E - r = c * p / 2 := by
  obtain ⟨f, b, hf, hb, hp, he, rfl⟩ := h
  rw [abs_of_nonneg hf, abs_of_nonpos hb] at he
  rw [abs_of_nonneg hf]
  linarith

/-- The span between two observed energies scales with the projected momentum span. -/
theorem doppler_line_width {r c p q E F : ℝ} (hc : 0 < c)
    (he : LongitudinalEvent r c p E) (hf : LongitudinalEvent r c q F) :
    |F - E| = c / 2 * |q - p| := by
  have h : F - E = c / 2 * (q - p) := by
    linarith [longitudinal_doppler_shift he, longitudinal_doppler_shift hf]
  rw [h, abs_mul, abs_of_pos (half_pos hc)]

/-- A measured energy width recovers the corresponding longitudinal momentum width. -/
theorem momentum_width_from_line {r c p q E F : ℝ} (hc : 0 < c)
    (he : LongitudinalEvent r c p E) (hf : LongitudinalEvent r c q F) :
    |q - p| = 2 * |F - E| / c := by
  rw [doppler_line_width hc he hf]
  field_simp

/-- Positive electron mass, target mass and light speed, and a normalized beam. -/
structure ModelAssumptions where
  m : ℝ
  M : ℝ
  c : ℝ
  u : Momentum
  electron_mass_pos : 0 < m
  target_mass_pos : 0 < M
  light_speed_pos : 0 < c
  beam_unit : ‖u‖ = 1

/-- The model parameters determine the least allowed incident energy. -/
theorem modelAssumptions_bridge (A : ModelAssumptions) :
    IsLeast (targetEnergies (A.m * A.c ^ 2) (A.M * A.c ^ 2) A.u)
      (2 * A.m * A.c ^ 2 * (1 + A.m / A.M)) :=
  nuclear_pair_threshold A.electron_mass_pos A.target_mass_pos A.light_speed_pos A.beam_unit

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨{
    m := 1
    M := 1
    c := 1
    u := PiLp.single 2 0 (1 : ℝ)
    electron_mass_pos := zero_lt_one
    target_mass_pos := zero_lt_one
    light_speed_pos := zero_lt_one
    beam_unit := by simp [PiLp.norm_single] }⟩

end ChemPaperLib.NuclearAndRadiochemistry.PositronAnnihilationPairProduction
