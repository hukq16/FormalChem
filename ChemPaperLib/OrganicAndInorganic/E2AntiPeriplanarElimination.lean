import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic

/-!
# Anti-periplanar E2 elimination

Use a common viewing direction along the reacting carbon-carbon bond. In a
three-component orbital basis, the first component is invariant under bond
rotation and the other two form a transverse pair. The acceptor's transverse
lobe has reversed phase. Radial overlap and fixed normalization factors are
absorbed into the two coefficients. This is an angular overlap model.

The chair coordinates describe one adjacent carbon pair up to rotation and
reflection. An axial departure leaves a ring bond and an exocyclic bond at
each end. E/Z refers to the higher-priority surviving ligand at each end,
when both priorities are defined. At a fixed reaction site, the retained ligands move continuously without
crossing the plane of the two breaking bonds during flattening.
-/

namespace ChemPaperLib.OrganicAndInorganic.E2AntiPeriplanarElimination

noncomputable section

open Real

/-- Coefficients in the invariant channel and the two transverse channels. -/
structure Orbital where
  invariant : ℝ
  transverseX : ℝ
  transverseY : ℝ

def donor (angle : ℝ) : Orbital := ⟨1, cos angle, sin angle⟩

def acceptor (s p angle : ℝ) : Orbital :=
  ⟨s, -p * cos angle, -p * sin angle⟩

def orbitalOverlap (d a : Orbital) : ℝ :=
  d.invariant * a.invariant + d.transverseX * a.transverseX + d.transverseY * a.transverseY

theorem orbitalOverlap_rotation (s p front back : ℝ) :
    orbitalOverlap (donor front) (acceptor s p back) = s - p * cos (back - front) := by
  unfold orbitalOverlap donor acceptor
  rw [cos_sub]
  ring

theorem orbitalOverlap_anti (s p front : ℝ) :
    orbitalOverlap (donor front) (acceptor s p (front + π)) = s + p := by
  simp [orbitalOverlap_rotation]

/-- Squared coupling at relative angle theta, in the front bond's frame. -/
def overlapStrength (s p theta : ℝ) : ℝ :=
  (orbitalOverlap (donor 0) (acceptor s p theta)) ^ 2

theorem overlapStrength_deficit (s p theta : ℝ) :
    overlapStrength s p π - overlapStrength s p theta =
      p * (1 + cos theta) * (2 * s + p * (1 - cos theta)) := by
  simp [overlapStrength, orbitalOverlap_rotation]
  ring

theorem overlapStrength_globalMaximum {s p : ℝ} (hs : 0 ≤ s) (hp : 0 ≤ p) (theta : ℝ) :
    overlapStrength s p theta ≤ overlapStrength s p π := by
  apply sub_nonneg.mp
  rw [overlapStrength_deficit]
  exact mul_nonneg (mul_nonneg hp (by linarith [neg_one_le_cos theta]))
    (add_nonneg (by linarith) (mul_nonneg hp (sub_nonneg.mpr (cos_le_one theta))))

/-- Anti alignment modulo one full turn. -/
def IsAnti (theta : ℝ) : Prop := ∃ k : ℤ, π + k * (2 * π) = theta

theorem overlapStrength_maximal_iff {s p : ℝ} (hs : 0 < s) (hp : 0 < p) (theta : ℝ) :
    overlapStrength s p theta = overlapStrength s p π ↔ IsAnti theta := by
  have hpos : 0 < 2 * s + p * (1 - cos theta) :=
    add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg hp.le (sub_nonneg.mpr (cos_le_one theta)))
  change _ ↔ ∃ k : ℤ, π + k * (2 * π) = theta
  rw [← Real.cos_eq_neg_one_iff]
  have h := overlapStrength_deficit s p theta
  constructor
  · intro heq
    have hz : p * (1 + cos theta) * (2 * s + p * (1 - cos theta)) = 0 := by linarith
    have := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hpos.ne')).resolve_left hp.ne'
    linarith
  · intro hc
    rw [hc] at h
    linarith

/-- With only transverse overlap, syn and anti have the same squared coupling. -/
theorem syn_anti_tie_without_invariant_channel (p : ℝ) :
    overlapStrength 0 p 0 = overlapStrength 0 p π := by
  simp [overlapStrength, orbitalOverlap_rotation]

/-- For a fixed positive orbital gap the second-order energy shift is lowest at anti. -/
theorem anti_energy_shift_strict {s p gap theta : ℝ}
    (hs : 0 < s) (hp : 0 < p) (hg : 0 < gap) (h : ¬ IsAnti theta) :
    -(overlapStrength s p π) / gap < -(overlapStrength s p theta) / gap := by
  apply div_lt_div_of_pos_right _ hg
  exact neg_lt_neg ((overlapStrength_globalMaximum hs.le hp.le theta).lt_of_ne
    (fun heq => h ((overlapStrength_maximal_iff hs hp theta).mp heq)))

/-- Non-ring sites at either end of a chair bond. -/
inductive Site where
  | axial
  | equatorial

/-- Newman azimuths of the front and back non-ring bonds in an ideal chair. -/
def frontAngle : Site → ℝ
  | .axial => 0
  | .equatorial => π - π / 3

def backAngle : Site → ℝ
  | .axial => π
  | .equatorial => π / 3

def chairDihedral (front back : Site) : ℝ := backAngle back - frontAngle front

theorem chair_axial_dihedral : chairDihedral .axial .axial = π := by
  simp [chairDihedral, backAngle, frontAngle]

theorem chair_nonaxial_gauche (front back : Site)
    (h : ¬ (front = .axial ∧ back = .axial)) : cos (chairDihedral front back) = 1 / 2 := by
  cases front <;> cases back
  · exact False.elim (h ⟨rfl, rfl⟩)
  · simp [chairDihedral, frontAngle, backAngle, cos_pi_div_three]
  · simp [chairDihedral, frontAngle, backAngle]
  · have ha : π / 3 - (π - π / 3) = -(π / 3) := by ring
    simp [chairDihedral, frontAngle, backAngle, ha, cos_pi_div_three]

theorem chair_anti_iff_transDiaxial (front back : Site) :
    IsAnti (chairDihedral front back) ↔ front = .axial ∧ back = .axial := by
  constructor
  · intro h
    by_contra hn
    have hcos := Real.cos_eq_neg_one_iff.mpr h
    linarith [chair_nonaxial_gauche front back hn]
  · rintro ⟨rfl, rfl⟩
    exact ⟨0, by simp [chair_axial_dihedral]⟩

theorem chair_overlap_maximal_iff_transDiaxial {s p : ℝ} (hs : 0 < s) (hp : 0 < p)
    (front back : Site) :
    overlapStrength s p (chairDihedral front back) = overlapStrength s p π ↔
      front = .axial ∧ back = .axial :=
  (overlapStrength_maximal_iff hs hp _).trans (chair_anti_iff_transDiaxial front back)

/-- Relative positions of the two higher-priority ligands in the alkene plane. -/
inductive Geometry where
  | Z
  | E

def sidesRealize (u v : ℝ) : Geometry → Prop
  | .Z => 0 < u * v
  | .E => u * v < 0

/-- Continuous lateral motions at a fixed site, with neither retained bond
crossing the departure plane. Normal components vanish upon flattening and
do not enter the side assignment. -/
def AntiProduct (frontSide backSide : ℝ) (g : Geometry) : Prop :=
  ∃ f b : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) ∧ ContinuousOn b (Set.Icc 0 1) ∧
    f 0 = frontSide ∧ b 0 = backSide ∧ (∀ t ∈ Set.Icc 0 1, f t * b t ≠ 0) ∧
    sidesRealize (f 1) (b 1) g

private theorem positive_at_start {f : ℝ → ℝ} (hc : ContinuousOn f (Set.Icc 0 1))
    (hn : ∀ t ∈ Set.Icc 0 1, f t ≠ 0) (h : 0 < f 1) : 0 < f 0 := by
  by_contra! hzero
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc zero_le_one hc (show 0 ∈ Set.Icc (f 0) (f 1)
    from ⟨hzero, h.le⟩)
  exact hn t ht heq

theorem rigid_product_iff (u v : ℝ) (g : Geometry) :
    AntiProduct u v g ↔ sidesRealize u v g := by
  constructor
  · rintro ⟨f, b, hf, hb, rfl, rfl, hn, h⟩
    cases g with
    | Z => exact positive_at_start (hf.mul hb) hn h
    | E =>
      change f 1 * b 1 < 0 at h
      exact neg_pos.mp (positive_at_start (hf.mul hb).neg
        (fun t ht => neg_ne_zero.mpr (hn t ht)) (neg_pos.mpr h))
  · intro h
    refine ⟨fun _ => u, fun _ => v, continuousOn_const, continuousOn_const, rfl, rfl, ?_, h⟩
    intro t ht
    cases g with
    | Z => exact (show 0 < u * v from h).ne'
    | E => exact (show u * v < 0 from h).ne

/-- Exactly one E/Z outcome at a fixed, nondegenerate reacting bond pair. -/
theorem rigid_product_existsUnique (u v : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃! g, AntiProduct u v g := by
  rcases lt_or_gt_of_ne (mul_ne_zero hu hv) with h | h
  · refine ⟨.E, (rigid_product_iff ..).mpr h, ?_⟩
    intro g hg
    cases g with
    | E => rfl
    | Z => exact False.elim (lt_asymm h ((rigid_product_iff ..).mp hg))
  · refine ⟨.Z, (rigid_product_iff ..).mpr h, ?_⟩
    intro g hg
    cases g with
    | Z => rfl
    | E => exact False.elim (lt_asymm h ((rigid_product_iff ..).mp hg))

/-- Which of the surviving bonds carries higher priority after axial departure. -/
inductive PriorityLigand where
  | ring
  | exocyclic

/-- The ring and equatorial bonds occupy opposite sides of the departure plane. -/
def frontRetainedAngle : PriorityLigand → ℝ
  | .ring => -(π - π / 3)
  | .exocyclic => frontAngle .equatorial

def backRetainedAngle : PriorityLigand → ℝ
  | .ring => -(π / 3)
  | .exocyclic => backAngle .equatorial

def chairProduct (front back : PriorityLigand) (g : Geometry) : Prop :=
  AntiProduct (sin (frontRetainedAngle front)) (sin (backRetainedAngle back)) g

/-- Ring paths stay on the same side. Each change of priority reverses the E/Z label. -/
theorem chair_product_geometry (front back : PriorityLigand) (g : Geometry) :
    chairProduct front back g ↔
      (g = .Z ∧ front = back) ∨ (g = .E ∧ front ≠ back) := by
  unfold chairProduct
  rw [rigid_product_iff]
  cases front <;> cases back <;> cases g <;>
    simp [frontRetainedAngle, backRetainedAngle, frontAngle, backAngle, sidesRealize,
      sin_pi_sub] <;> positivity

theorem rigid_product_degenerate_iff (u v : ℝ) :
    (¬ ∃ g, AntiProduct u v g) ↔ u = 0 ∨ v = 0 := by
  constructor
  · intro h
    by_contra! hn
    exact h (rigid_product_existsUnique u v hn.1 hn.2).exists
  · rintro (rfl | rfl) ⟨g, hg⟩ <;> cases g <;>
      simp [rigid_product_iff, sidesRealize] at hg

/-- Nonzero in-phase invariant and reversed transverse channels; a positive excitation gap. -/
structure ModelAssumptions where
  invariantWeight : ℝ
  transverseWeight : ℝ
  excitationGap : ℝ
  invariant_pos : 0 < invariantWeight
  transverse_pos : 0 < transverseWeight
  gap_pos : 0 < excitationGap

private theorem assumptions_inhabited : Nonempty ModelAssumptions :=
  ⟨⟨1, 1, 1, one_pos, one_pos, one_pos⟩⟩

theorem modelAssumptions_bridge (m : ModelAssumptions) (front back : Site)
    (frontPriority backPriority : PriorityLigand) :
    let strength := overlapStrength m.invariantWeight m.transverseWeight
    (strength (chairDihedral front back) = strength π ↔ front = .axial ∧ back = .axial) ∧
    (∀ theta, ¬ IsAnti theta → -strength π / m.excitationGap < -strength theta / m.excitationGap) ∧
    ((∃! g, IsAnti (chairDihedral front back) ∧ chairProduct frontPriority backPriority g) ↔
      front = .axial ∧ back = .axial) := by
  refine ⟨chair_overlap_maximal_iff_transDiaxial m.invariant_pos m.transverse_pos front back,
    fun _ h => anti_energy_shift_strict m.invariant_pos m.transverse_pos m.gap_pos h, ?_⟩
  constructor
  · rintro ⟨g, ⟨ha, _⟩, _⟩
    exact (chair_anti_iff_transDiaxial front back).mp ha
  · intro hsites
    have ha := (chair_anti_iff_transDiaxial front back).mpr hsites
    simp only [ha, true_and]
    apply rigid_product_existsUnique
    · cases frontPriority <;> simp [frontRetainedAngle, frontAngle, sin_pi_sub]
    · cases backPriority <;> simp [backRetainedAngle, backAngle]

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  assumptions_inhabited

end ChemPaperLib.OrganicAndInorganic.E2AntiPeriplanarElimination
