import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Valence-shell electron-pair repulsion

Gillespie and Hargittai, The VSEPR Model of Molecular Geometry (1991), Ch. 2.
Electron domains are represented by distinct directions on the unit sphere.
Coulomb energies use chord distances. The two-, three- and four-site
comparisons range over the entire sphere. For five sites the competitors
have two poles and an equatorial belt; for six they have antipodal pairs.
The discrete VSEPR rule orders site occupancies within each ideal parent.
It treats 90-degree contacts lexicographically. The ordering of contact
strengths alone does not fix tradeoffs between different numbers of them.
The model omits pi bonding and relativistic effects. The AX3E comparison
predicts only the direction of angular deformation.
-/

noncomputable section

namespace ChemPaperLib.OrganicAndInorganic.VSEPRGeometryPrediction

open scoped RealInnerProductSpace
open Finset

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Pair energy in units where the Coulomb constant and domain charges are one. -/
def energy {n : ℕ} (p : Fin n → Space) : ℝ :=
  (∑ i, ∑ j, (dist (p i) (p j))⁻¹) / 2

/-- Configurations with coincident domains are excluded from comparisons. -/
def Admissible {n : ℕ} (p : Fin n → Space) : Prop :=
  (∀ i, ‖p i‖ = 1) ∧ Function.Injective p

def Minimizes {n : ℕ} (p : Fin n → Space) : Prop :=
  Admissible p ∧ ∀ x : Fin n → Space, Admissible x → energy p ≤ energy x

private theorem chord_budget {n : ℕ} (p : Fin n → Space) (hp : ∀ i, ‖p i‖ = 1) :
    ∑ i, ∑ j, dist (p i) (p j) ^ 2 = 2 * (n : ℝ) ^ 2 - 2 * ‖∑ i, p i‖ ^ 2 := by
  simp_rw [dist_eq_norm, norm_sub_sq_real, hp]
  simp only [one_pow, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← inner_sum, ← sum_inner,
    real_inner_self_eq_norm_sq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

private theorem coulomb_tangent {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    r ^ 2 - s ^ 2 ≤ 2 * r ^ 3 * (s⁻¹ - r⁻¹) := by
  have h := mul_nonneg (sq_nonneg (s - r)) (show 0 ≤ s + 2 * r by linarith)
  field_simp [hr.ne', hs.ne']
  nlinarith [mul_nonneg hr.le h]

/-- The squared chord budget and a supporting line to the Coulomb potential
give global optimality of a centered equidistant configuration. -/
theorem centered_simplex_minimizes {n : ℕ} (p : Fin n → Space) (hp : Admissible p)
    (hc : ∑ i, p i = 0) {r : ℝ} (hr : 0 < r)
    (he : ∀ i j, i ≠ j → dist (p i) (p j) = r) : Minimizes p := by
  refine ⟨hp, fun x hx => ?_⟩
  have h := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ =>
    sum_le_sum (s := (univ : Finset (Fin n))) (fun j _ =>
      show dist (p i) (p j) ^ 2 - dist (x i) (x j) ^ 2 ≤
          2 * r ^ 3 * ((dist (x i) (x j))⁻¹ - (dist (p i) (p j))⁻¹) by
        by_cases hij : i = j
        · simp [hij]
        · rw [he i j hij]
          exact coulomb_tangent hr (dist_pos.mpr (hx.2.ne hij))))
  simp only [sum_sub_distrib, ← mul_sum, chord_budget _ hp.1, chord_budget _ hx.1, hc,
    norm_zero] at h
  unfold energy
  by_contra! hn
  have hn' : (∑ i, ∑ j, (dist (x i) (x j))⁻¹) - ∑ i, ∑ j, (dist (p i) (p j))⁻¹ < 0 := by
    linarith
  nlinarith [mul_neg_of_pos_of_neg (show 0 < 2 * r ^ 3 by positivity) hn',
    sq_nonneg ‖∑ i, x i‖]

def linearSites : Fin 2 → Space := ![!₂[0, 0, 1], !₂[0, 0, -1]]

def trigonalSites : Fin 3 → Space :=
  let s := Real.sqrt 3 / 2
  ![!₂[1, 0, 0], !₂[-1/2, s, 0], !₂[-1/2, -s, 0]]

def tetrahedralSites : Fin 4 → Space :=
  let s := Real.sqrt 3 / 3
  ![!₂[s, s, s], !₂[s, -s, -s], !₂[-s, s, -s], !₂[-s, -s, s]]

private theorem from_gram {n : ℕ} (p : Fin n → Space) {c : ℝ} (hlt : c < 1)
    (hc : ∑ i, p i = 0)
    (gram : ∀ i j, ⟪p i, p j⟫ = if i = j then 1 else c) :
    Minimizes p ∧ ∀ i j, i ≠ j → InnerProductGeometry.angle (p i) (p j) = Real.arccos c := by
  have hu (i : Fin n) : ‖p i‖ = 1 := by
    have h := gram i i
    simp only [↓reduceIte, real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (p i)]
  have hd (i j : Fin n) (hij : i ≠ j) : dist (p i) (p j) = Real.sqrt (2 - 2*c) := by
    rw [← Real.sqrt_sq (dist_nonneg (x := p i) (y := p j))]
    congr 1
    simp only [dist_eq_norm, norm_sub_sq_real, hu, gram, hij, ↓reduceIte]
    ring
  have hr : 0 < Real.sqrt (2 - 2*c) := Real.sqrt_pos.2 (by linarith)
  refine ⟨centered_simplex_minimizes p ⟨hu, ?_⟩ hc hr hd, ?_⟩
  · intro i j hij
    by_contra hn
    have := hd i j hn
    rw [hij, dist_self] at this
    linarith
  · intro i j hij
    simp [InnerProductGeometry.angle, hu, gram, hij]

private theorem trigonal_angle_value : Real.arccos (-(1/2 : ℝ)) = 2 * Real.pi / 3 := by
  rw [Real.arccos_neg, ← Real.cos_pi_div_three, Real.arccos_cos (by positivity)
    (by linarith [Real.pi_pos])]
  ring

theorem linear_minimum_angle : Minimizes linearSites ∧ ∀ i j, i ≠ j →
    InnerProductGeometry.angle (linearSites i) (linearSites j) = Real.pi := by
  rw [← Real.arccos_neg_one]
  apply from_gram _ (by norm_num)
  · ext t
    fin_cases t <;> norm_num [linearSites, Fin.sum_univ_succ]
  · intro i j
    rw [PiLp.inner_apply]
    fin_cases i <;> fin_cases j <;> norm_num [linearSites, PiLp.inner_apply, Fin.sum_univ_succ]

theorem trigonal_minimum_angle : Minimizes trigonalSites ∧ ∀ i j, i ≠ j →
    InnerProductGeometry.angle (trigonalSites i) (trigonalSites j) = 2 * Real.pi / 3 := by
  rw [← trigonal_angle_value]
  apply from_gram _ (by norm_num)
  · ext t
    fin_cases t <;> norm_num [trigonalSites, Fin.sum_univ_succ]
  · intro i j
    rw [PiLp.inner_apply]
    fin_cases i <;> fin_cases j <;> norm_num [trigonalSites, PiLp.inner_apply, Fin.sum_univ_succ,
      Real.inner_apply] <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem tetrahedral_minimum_angle : Minimizes tetrahedralSites ∧ ∀ i j, i ≠ j →
    InnerProductGeometry.angle (tetrahedralSites i) (tetrahedralSites j) =
      Real.arccos (-(1/3 : ℝ)) := by
  apply from_gram _ (by norm_num)
  · ext t
    fin_cases t <;> norm_num [tetrahedralSites, Fin.sum_univ_succ]
  · intro i j
    rw [PiLp.inner_apply]
    fin_cases i <;> fin_cases j <;> norm_num [tetrahedralSites, PiLp.inner_apply, Fin.sum_univ_succ,
      Real.inner_apply] <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

/-- Two fixed poles and a variable three-site belt. -/
def bipyramid (p : Fin 3 → Space) : Fin 5 → Space :=
  ![linearSites 0, linearSites 1, p 0, p 1, p 2]

private theorem bipyramid_split (p : Fin 3 → Space)
    (h : ∀ i j, dist (linearSites i) (p j) = Real.sqrt 2) :
    energy (bipyramid p) = energy linearSites + energy p + 6 / Real.sqrt 2 := by
  simp [energy, bipyramid, Fin.sum_univ_succ, h,
    fun i j => (dist_comm (p j) (linearSites i)).trans (h i j)]
  ring

private theorem unit_chord {a b : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    dist a b = Real.sqrt (2 - 2 * ⟪a, b⟫) := by
  rw [← Real.sqrt_sq (dist_nonneg (x := a) (y := b))]
  congr 1
  rw [dist_eq_norm, norm_sub_sq_real, ha, hb]
  ring

private theorem pole_belt_dist (i : Fin 2) (j : Fin 3) :
    dist (linearSites i) (trigonalSites j) = Real.sqrt 2 := by
  rw [unit_chord (linear_minimum_angle.1.1.1 i) (trigonal_minimum_angle.1.1.1 j), PiLp.inner_apply]
  fin_cases i <;> fin_cases j <;> norm_num [linearSites, trigonalSites, Fin.sum_univ_succ]

/-- In the two-pole equatorial-belt family the polar terms are constant,
so minimization of the full five-site energy reduces to the triangle. -/
theorem trigonal_bipyramid_minimum (p : Fin 3 → Space) (hp : Admissible p)
    (equator : ∀ i j, ⟪linearSites i, p j⟫ = 0) :
    energy (bipyramid trigonalSites) ≤ energy (bipyramid p) := by
  have h i j : dist (linearSites i) (p j) = Real.sqrt 2 := by
    simp [unit_chord (linear_minimum_angle.1.1.1 i) (hp.1 j), equator]
  rw [bipyramid_split _ pole_belt_dist, bipyramid_split _ h]
  linarith [trigonal_minimum_angle.1.2 p hp]

/-- The four inter-axis contacts of two antipodal pairs have two distances. -/
def axisEnergy (u v : Space) : ℝ := 2 * ((dist u v)⁻¹ + (dist u (-v))⁻¹)

/-- Three antipodal pairs contribute three fixed diameters and twelve
inter-axis contacts. Orthogonal axes attain the lower bound on each group. -/
def antipodalEnergy (u v w : Space) : ℝ :=
  3 / 2 + axisEnergy u v + axisEnergy u w + axisEnergy v w

def antipodalSites (u v w : Space) : Fin 6 → Space := ![u, -u, v, -v, w, -w]

private theorem antipodal_split (u v w : Space) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    energy (antipodalSites u v w) = antipodalEnergy u v w := by
  have diam (x : Space) (hx : ‖x‖ = 1) : dist x (-x) = 2 := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ x, norm_smul, hx]
    norm_num
  have flip (x y : Space) : dist (-x) y = dist x (-y) := by
    simpa only [neg_neg] using (dist_neg_neg x (-y))
  have swap (x y : Space) : dist y (-x) = dist x (-y) := (dist_comm _ _).trans (flip _ _)
  norm_num [energy, antipodalSites, antipodalEnergy, axisEnergy, Fin.sum_univ_succ,
    dist_neg_neg, flip, diam _ hu, diam _ hv, diam _ hw, dist_comm v u, dist_comm w u,
    dist_comm w v, swap u v, swap u w, swap v w]
  ring

private theorem axis_minimum {u v : Space} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h₁ : u ≠ v) (h₂ : u ≠ -v) : 4 / Real.sqrt 2 ≤ axisEnergy u v := by
  have hr : 0 < Real.sqrt 2 := by positivity
  have ha := coulomb_tangent hr (dist_pos.mpr h₁)
  have hb := coulomb_tangent hr (dist_pos.mpr h₂)
  have hc : dist u v ^ 2 + dist u (-v) ^ 2 = 4 := by
    simp [dist_eq_norm, norm_sub_sq_real, norm_add_sq_real, hu, hv]
    ring
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hd : 0 ≤ 2 * Real.sqrt 2 ^ 3 *
      ((dist u v)⁻¹ + (dist u (-v))⁻¹ - 2 * (Real.sqrt 2)⁻¹) := by linarith
  have hh := nonneg_of_mul_nonneg_right hd (show 0 < 2 * Real.sqrt 2 ^ 3 by positivity)
  unfold axisEnergy
  rw [div_eq_mul_inv]
  linarith

private theorem axis_orthogonal {u v : Space} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : ⟪u, v⟫ = 0) : axisEnergy u v = 4 / Real.sqrt 2 := by
  have hn : ‖-v‖ = 1 := by simpa
  simp [axisEnergy, unit_chord hu hv, unit_chord hu hn, h, div_eq_mul_inv]
  ring

/-- In the antipodal family the regular octahedron realizes all three
two-axis minima simultaneously. -/
theorem octahedral_minimum (u v w : Space) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv : u ≠ v ∧ u ≠ -v) (huw : u ≠ w ∧ u ≠ -w) (hvw : v ≠ w ∧ v ≠ -w) :
    3/2 + 12 / Real.sqrt 2 ≤ energy (antipodalSites u v w) ∧
    (⟪u, v⟫ = 0 → ⟪u, w⟫ = 0 → ⟪v, w⟫ = 0 →
      energy (antipodalSites u v w) = 3/2 + 12 / Real.sqrt 2) := by
  rw [antipodal_split u v w hu hv hw]
  unfold antipodalEnergy
  constructor
  · have a := axis_minimum hu hv huv.1 huv.2
    have b := axis_minimum hu hw huw.1 huw.2
    have c := axis_minimum hv hw hvw.1 hvw.2
    simp only [div_eq_mul_inv] at a b c ⊢
    linarith
  · intro a b c
    rw [axis_orthogonal hu hv a, axis_orthogonal hu hw b, axis_orthogonal hv hw c]
    ring

inductive Parent
  | linear | trigonalPlanar | tetrahedral | trigonalBipyramidal | octahedral

def Parent.sites : Parent → ℕ
  | .linear => 2
  | .trigonalPlanar => 3
  | .tetrahedral => 4
  | .trigonalBipyramidal => 5
  | .octahedral => 6

/-- Every domain occupies one site. Within the canonical catalog, capacity
therefore determines the unique compatible parent. -/
theorem steric_number_unique_parent (m k : ℕ) (lo : 2 ≤ m + k) (hi : m + k ≤ 6) :
    ∃! g : Parent, g.sites = m + k := by
  generalize hn : m + k = n at *
  interval_cases n
  all_goals first
    | exact ⟨.linear, rfl, fun g h => by cases g <;> simp_all [Parent.sites]⟩
    | exact ⟨.trigonalPlanar, rfl, fun g h => by cases g <;> simp_all [Parent.sites]⟩
    | exact ⟨.tetrahedral, rfl, fun g h => by cases g <;> simp_all [Parent.sites]⟩
    | exact ⟨.trigonalBipyramidal, rfl, fun g h => by cases g <;> simp_all [Parent.sites]⟩
    | exact ⟨.octahedral, rfl, fun g h => by cases g <;> simp_all [Parent.sites]⟩

/-- Effective positive charges at fixed separation. The empirical input is
the larger angular demand of a lone domain. -/
structure ModelAssumptions (bond lone : ℝ) : Prop where
  bond_pos : 0 < bond
  bond_lt_lone : bond < lone

theorem modelAssumptions_bridge {bond lone : ℝ} (h : ModelAssumptions bond lone) :
    0 < lone ∧ 1 < lone / bond :=
  ⟨h.bond_pos.trans h.bond_lt_lone, (one_lt_div h.bond_pos).2 h.bond_lt_lone⟩

theorem pair_repulsion_order {bond lone r : ℝ} (h : ModelAssumptions bond lone) (hr : 0 < r) :
    bond * bond / r < lone * bond / r ∧ lone * bond / r < lone * lone / r :=
  ⟨div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h.bond_lt_lone h.bond_pos) hr,
   div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h.bond_lt_lone
     (modelAssumptions_bridge h).1) hr⟩

/-- One polar lone pair and three bonds on a common latitude -z with
azimuthal gaps of 120 degrees. The two chord lengths are read from their
dot products. Energy is divided by three times the squared bond charge. -/
def pyramidalEnergy (q z : ℝ) : ℝ :=
  q / Real.sqrt (2 + 2*z) + 1 / Real.sqrt (3 * (1 - z^2))

private theorem pyramidal_stationarity {q z : ℝ} (hz : 0 ≤ z) (hz' : z < 1)
    (h : IsLocalMin (pyramidalEnergy q) z) :
    3 * q^2 * (1-z)^3 = 8 * z^2 := by
  let a := Real.sqrt (2 + 2*z)
  let b := Real.sqrt (3 * (1 - z^2))
  have ha : 0 < 2 + 2*z := by linarith
  have hb : 0 < 3 * (1 - z^2) := by nlinarith [mul_pos (sub_pos.mpr hz') (show 0 < 1+z by linarith)]
  have hap : 0 < a := Real.sqrt_pos.2 ha
  have hbp : 0 < b := Real.sqrt_pos.2 hb
  have da : HasDerivAt (fun t : ℝ => Real.sqrt (2 + 2*t)) (2 / (2*a)) z := by
    apply HasDerivAt.sqrt (f := fun t : ℝ => 2 + 2*t) _ ha.ne'
    convert (HasDerivAt.const_add 2 ((hasDerivAt_id z).const_mul 2)) using 1 <;> simp
  have db : HasDerivAt (fun t : ℝ => Real.sqrt (3*(1-t^2))) (3 * (-(2*z)) / (2*b)) z := by
    apply HasDerivAt.sqrt (f := fun t : ℝ => 3*(1-t^2)) _ hb.ne'
    convert (((hasDerivAt_id z).pow 2).const_sub 1).const_mul 3 using 1 <;> simp
  have dh := h.hasDerivAt_eq_zero (((hasDerivAt_const z q).div da hap.ne').add
    ((hasDerivAt_const z (1:ℝ)).div db hbp.ne'))
  change (0*a - q*(2/(2*a)))/a^2 + (0*b - 1*(3*(-(2*z))/(2*b)))/b^2 = 0 at dh
  field_simp [hap.ne', hbp.ne'] at dh
  have force : q*b^3 = 3*z*a^3 := by linarith
  have ds := congrArg (fun x : ℝ => x^2) force
  change (q * b^3)^2 = (3*z*a^3)^2 at ds
  rw [show (q * b^3)^2 = q^2 * (b^2)^3 by ring,
      show (3*z*a^3)^2 = 9*z^2 * (a^2)^3 by ring,
      (Real.sq_sqrt ha.le : a^2 = _), (Real.sq_sqrt hb.le : b^2 = _)] at ds
  have cancel : (3*q^2*(1-z)^3 - 8*z^2) * (9*(1+z)^3) = 0 := by
    linear_combination ds
  exact sub_eq_zero.mp ((mul_eq_zero.mp cancel).resolve_right (by positivity))

private theorem pyramidal_cosine_bounds {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1) :
    (-1 : ℝ) ≤ (3*z^2-1)/2 ∧ (3*z^2-1)/2 ≤ 1 := by
  constructor <;> nlinarith [sq_nonneg z,
    mul_pos (sub_pos.mpr hz') (show 0 < 1+z by linarith)]

/-- At an interior energy minimum the bond-bond angle of AX3E is strictly
smaller than the regular AX4 angle. No numerical deformation is fitted. -/
theorem pyramidal_bond_angle_compression {bond lone z : ℝ} (h : ModelAssumptions bond lone)
    (hz : 0 ≤ z) (hz' : z < 1) (hm : IsLocalMin (pyramidalEnergy (lone/bond)) z) :
    Real.arccos ((3*z^2-1)/2) < Real.arccos (-(1/3 : ℝ)) := by
  have q := (modelAssumptions_bridge h).2
  have station := pyramidal_stationarity hz hz' hm
  have hthird : 1/3 < z := by
    by_contra! hle
    have c := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2/3)
      (show 2/3 ≤ 1-z by linarith) 3
    have e := pow_le_pow_left₀ hz hle 2
    have u := one_lt_pow₀ q (by decide : 2 ≠ 0)
    nlinarith [mul_pos (sub_pos.mpr u) (pow_pos (sub_pos.mpr hz') 3)]
  apply Real.strictAntiOn_arccos (by constructor <;> norm_num) (pyramidal_cosine_bounds hz hz')
  nlinarith [mul_pos (show 0 < z-1/3 by linarith) (show 0 < z+1/3 by linarith)]

/-- In the two-pole three-belt labeling exactly the cross edges make
right angles. The contact graph is consequently complete bipartite. -/
theorem bipyramid_right_angles (i j : Fin 5) :
    InnerProductGeometry.angle (bipyramid trigonalSites i) (bipyramid trigonalSites j) =
      Real.pi / 2 ↔ (i.val < 2 ∧ 2 ≤ j.val) ∨ (j.val < 2 ∧ 2 ≤ i.val) := by
  rw [← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, PiLp.inner_apply]
  fin_cases i <;> fin_cases j <;> norm_num [bipyramid, trigonalSites, linearSites,
    Fin.sum_univ_succ, Real.inner_apply] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

structure Contacts where
  ll : ℕ
  lb : ℕ
  bb : ℕ

local instance : DecidableEq Contacts := fun x y =>
  decidable_of_iff (x.ll = y.ll ∧ x.lb = y.lb ∧ x.bb = y.bb) (by
    cases x
    cases y
    simp)

/-- Refine the catalog's lone-lone minimum: ties require the lone-bond
count, then the bond-bond count. This is an ordinal contact criterion. -/
def Contacts.AtMost (x y : Contacts) : Prop :=
  x.ll < y.ll ∨ x.ll = y.ll ∧ (x.lb < y.lb ∨ x.lb = y.lb ∧ x.bb ≤ y.bb)

/-- Count unordered right-angle edges with zero, one, or two lone endpoints. -/
def contactTally {n : ℕ} (edge : Fin n → Fin n → Bool) (lone : Fin n → Bool) : Contacts :=
  let edges := (univ : Finset (Fin n × Fin n)).filter fun (i, j) => i < j ∧ edge i j
  ⟨(edges.filter fun (i, j) => lone i && lone j).card,
   (edges.filter fun (i, j) => lone i != lone j).card,
   (edges.filter fun (i, j) => !lone i && !lone j).card⟩

/-- The geometric angle predicate uses the actual directions. -/
def rightEdge {n : ℕ} (p : Fin n → Space) (i j : Fin n) : Bool := by
  classical
  exact decide (InnerProductGeometry.angle (p i) (p j) = Real.pi / 2)

/-- The first a poles and first e equatorial sites represent an occupancy
class under permutations of poles and permutations of equatorial sites. -/
def bipyramidContacts (a : Fin 3) (e : Fin 4) : Contacts :=
  contactTally (rightEdge (bipyramid trigonalSites)) fun i =>
    if i.val < 2 then decide (i.val < a.val) else decide (i.val - 2 < e.val)

private theorem bipyramid_counts (a : Fin 3) (e : Fin 4) :
    bipyramidContacts a e =
      ⟨a.val * e.val, a.val * (3-e.val) + (2-a.val) * e.val, (2-a.val) * (3-e.val)⟩ := by
  have graph : rightEdge (bipyramid trigonalSites) = fun (i j : Fin 5) =>
      decide ((i.val < 2 ∧ 2 ≤ j.val) ∨ (j.val < 2 ∧ 2 ≤ i.val)) := by
    funext i j
    simp [rightEdge, bipyramid_right_angles]
  rw [bipyramidContacts, graph]
  revert a e
  decide

def BipyramidPreferred (a : Fin 3) (e : Fin 4) : Prop :=
  ∀ (a' : Fin 3) (e' : Fin 4), a.val + e.val = a'.val + e'.val →
    (bipyramidContacts a e).AtMost (bipyramidContacts a' e')

/-- Exactly the classes filling the equatorial sites first minimize the
ordered contact counts, for every possible number of lone domains. -/
theorem bipyramid_preferred_iff (a : Fin 3) (e : Fin 4) :
    BipyramidPreferred a e ↔ e.val = min 3 (a.val + e.val) := by
  revert a e
  unfold BipyramidPreferred
  simp only [bipyramid_counts]
  unfold Contacts.AtMost
  decide

/-- A single lone domain gives zero lone-lone contacts at both sites.
Two versus three lone-bond contacts select the equatorial site in SF4. -/
theorem single_lone_equatorial :
    bipyramidContacts 0 1 = ⟨0, 2, 4⟩ ∧ bipyramidContacts 1 0 = ⟨0, 3, 3⟩ ∧
    ∀ (a : Fin 3) (e : Fin 4), a.val + e.val = 1 →
      (BipyramidPreferred a e ↔ a = 0 ∧ e = 1) := by
  simp only [bipyramid_preferred_iff, bipyramid_counts]
  decide

/-- Two axial and two equatorial lone domains tie on the first count.
The mixed pair incurs a lone-lone contact. -/
theorem double_lone_equatorial :
    bipyramidContacts 0 2 = ⟨0, 4, 2⟩ ∧ bipyramidContacts 2 0 = ⟨0, 6, 0⟩ ∧
    bipyramidContacts 1 1 = ⟨1, 3, 2⟩ ∧
    ∀ (a : Fin 3) (e : Fin 4), a.val + e.val = 2 →
      (BipyramidPreferred a e ↔ a = 0 ∧ e = 2) := by
  simp only [bipyramid_preferred_iff, bipyramid_counts]
  decide

/-- Consecutive site labels are opposite ends of one coordinate axis. -/
def octahedralSites : Fin 6 → Space :=
  ![!₂[1,0,0], !₂[-1,0,0], !₂[0,1,0], !₂[0,-1,0], !₂[0,0,1], !₂[0,0,-1]]

private theorem octahedral_right_angles (i j : Fin 6) :
    InnerProductGeometry.angle (octahedralSites i) (octahedralSites j) = Real.pi / 2 ↔
      i.val / 2 ≠ j.val / 2 := by
  rw [← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, PiLp.inner_apply]
  fin_cases i <;> fin_cases j <;> norm_num [octahedralSites, Fin.sum_univ_succ, Real.inner_apply]

/-- A representative has d doubly occupied axes, followed by s singly
occupied axes. Reflections can exchange the two ends of any axis. -/
def octahedralContacts (d s : Fin 4) : Contacts :=
  contactTally (rightEdge octahedralSites) fun i =>
    decide (i.val / 2 < d.val ∨ i.val / 2 < d.val + s.val ∧ i.val % 2 = 0)

private theorem octahedral_counts (d s : Fin 4) (h : d.val + s.val ≤ 3) :
    let k := 2*d.val + s.val
    octahedralContacts d s =
      ⟨k.choose 2 - d.val, k * (6-k) - s.val, (6-k).choose 2 - (3-d.val-s.val)⟩ := by
  have graph : rightEdge octahedralSites = fun (i j : Fin 6) =>
      decide (i.val / 2 ≠ j.val / 2) := by
    funext i j
    simp [rightEdge, octahedral_right_angles]
  simp only [octahedralContacts, graph]
  revert d s
  decide

def OctahedralPreferred (d s : Fin 4) : Prop :=
  d.val + s.val ≤ 3 ∧ ∀ (d' s' : Fin 4), d'.val + s'.val ≤ 3 →
    2*d.val+s.val = 2*d'.val+s'.val →
      (octahedralContacts d s).AtMost (octahedralContacts d' s')

/-- Pair off lone domains on opposite sites as far as their number allows. -/
theorem octahedral_preferred_iff (d s : Fin 4) :
    OctahedralPreferred d s ↔ d.val + s.val ≤ 3 ∧ s.val ≤ 1 := by
  revert d s
  unfold OctahedralPreferred
  simp (config := { contextual := true }) only [octahedral_counts, and_congr_right_iff]
  unfold Contacts.AtMost
  decide

/-- Trans is the unique two-lone-pair symmetry class avoiding a right
lone-lone angle. In the cis class one such contact remains. -/
theorem octahedral_trans_before_cis :
    octahedralContacts 1 0 = ⟨0, 8, 4⟩ ∧ octahedralContacts 0 2 = ⟨1, 6, 5⟩ ∧
    ∀ (d s : Fin 4), 2*d.val + s.val = 2 →
      (OctahedralPreferred d s ↔ d = 1 ∧ s = 0) := by
  simp only [octahedral_preferred_iff, octahedral_counts _ _ (by decide : (1 : Fin 4).val + (0 : Fin 4).val ≤ 3),
    octahedral_counts _ _ (by decide : (0 : Fin 4).val + (2 : Fin 4).val ≤ 3)]
  decide

theorem modelAssumptions_nonempty : ModelAssumptions 1 2 :=
  ⟨zero_lt_one, by norm_num⟩

end ChemPaperLib.OrganicAndInorganic.VSEPRGeometryPrediction
