import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Darcy's law and one-dimensional groundwater flow

Saturated, isothermal, laminar flow of a fluid of constant density and viscosity through a
homogeneous isotropic porous medium is described by Darcy's law `q(x) = -K * h'(x)`, where `h` is
the hydraulic head and `K > 0` the hydraulic conductivity. The specific discharge `q` is a flux per
unit total cross-sectional area, so it carries the sign of `-h'`: flow is directed towards
decreasing head, and a constant head gives no flow at all. Combining Darcy's law with steady
continuity, `q' = 0`, makes the discharge constant in space, and a nonzero constant `K` then makes
the gradient of the head constant: the head profile is affine. It is that constant gradient, forced
jointly by steady continuity on the open column and by `K` being nonzero, and not continuity on the
closed column together with differentiability in the interior on its own, that excludes a nonlinear
profile such as `log (1 + x)`. Continuity of the head on the closed column and differentiability in
its interior only supply the values at the two faces and rule out a jump there, so the steady
profile of a column of length `L` is uniquely `headProfile h1 h2 L` with `h(0) = h1` and
`h(L) = h2`. Its discharge `K * (h1 - h2) / L` is linear in the head difference and invariant
under adding a constant to both heads, since head is defined only up to a datum.

A conservative tracer moves at the seepage velocity `q / theta`, where `theta` is the porosity: the
same volumetric flow that crosses a total cross-sectional area `A` as the specific discharge
`q = Q / A` crosses only the effective pore area `theta * A`, so the mean pore velocity is
`Q / (theta * A) = q / theta`. For `0 < q` and `0 < theta < 1` this strictly exceeds the specific
discharge by the factor `1 / theta`. For layered aquifers the equivalent conductivity of layers in
series is the thickness-weighted harmonic mean `(d1 + d2) / (d1 / K1 + d2 / K2)`, obtained by adding
the head drops each layer spends on a common discharge, while for layers in parallel it is the
width-weighted arithmetic mean `(K1 * w1 + K2 * w2) / (w1 + w2)`, obtained by adding the layer
discharges under a common gradient. Both means lie between the two conductivities. Taken with the
same positive weights `w1`, `w2` and with `K1` different from `K2`, the arithmetic mean strictly
exceeds the harmonic mean, and it equals it when the conductivities agree. Turbulent flow,
unsaturated media, reactive transport and transient heads lie outside the model; `K` is a lumped
medium property.
-/

namespace ChemPaperLib.EnvironmentalAndGeochemistry.DarcyFlow

noncomputable section

/-- Specific discharge from Darcy's law, `q = -K * h'`, evaluated at position `x`. It is a
volumetric flux per unit total cross-sectional area, not the velocity of the fluid in the pores. -/
def specificDischarge (K : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ := -K * deriv h x

/-- Steady head of a column of length `L` whose head is `h1` at the upstream face and `h2` at the
downstream face. -/
def headProfile (h1 h2 L : ℝ) : ℝ → ℝ := fun x => h1 + (h2 - h1) / L * x

/-- Discharge of a column of length `L` across the head difference `h1 - h2`: the closed form of
one-dimensional Darcy flow, `q = K * (h1 - h2) / L`. -/
def columnDischarge (K h1 h2 L : ℝ) : ℝ := K * (h1 - h2) / L

/-- Seepage velocity of a conservative tracer, the specific discharge divided by the porosity. -/
def seepageVelocity (q theta : ℝ) : ℝ := q / theta

/-- Head drop a layer of conductivity `K` and thickness `d` spends while carrying discharge `q`;
this is Darcy's law inverted for the head. -/
def headDrop (K d q : ℝ) : ℝ := q * d / K

/-- Equivalent conductivity of two layers in series, the thickness-weighted harmonic mean of their
conductivities. -/
def seriesConductivity (K1 K2 d1 d2 : ℝ) : ℝ := (d1 + d2) / (d1 / K1 + d2 / K2)

/-- Equivalent conductivity of two layers in parallel, the width-weighted arithmetic mean of their
conductivities. -/
def parallelConductivity (K1 K2 w1 w2 : ℝ) : ℝ := (K1 * w1 + K2 * w2) / (w1 + w2)

/-- Data for steady one-dimensional flow in a saturated homogeneous column: a positive conductivity,
a porosity strictly between zero and one, a positive column length, and a positive head drop
driving flow in the positive direction. -/
structure ModelAssumptions where
  K : ℝ
  K_pos : 0 < K
  theta : ℝ
  theta_pos : 0 < theta
  theta_lt_one : theta < 1
  L : ℝ
  L_pos : 0 < L
  h1 : ℝ
  h2 : ℝ
  h2_lt_h1 : h2 < h1

private theorem headProfile_hasDerivAt_gen (h1 h2 L x : ℝ) :
    HasDerivAt (headProfile h1 h2 L) ((h2 - h1) / L) x := by
  unfold headProfile
  have hlin : HasDerivAt (fun y : ℝ => (h2 - h1) / L * y) ((h2 - h1) / L) x := by
    simpa using (hasDerivAt_id x).const_mul ((h2 - h1) / L)
  convert (hasDerivAt_const x h1).add hlin using 1
  ring

/-- A function that is differentiable with zero derivative on an open interval and continuous on
its closure is constant there. This is what upgrades a constant discharge on the open interval to
a constant discharge on the closed column. -/
private theorem eq_const_of_deriv_eq_zero_closed {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt f 0 x) : ∃ k, ∀ x ∈ Set.Icc a b, f x = k := by
  obtain ⟨k, hk⟩ := IsOpen.exists_is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hd x hx).deriv)
  have heq : Set.EqOn f (fun _ => k) (Set.Ioo a b) := fun _ hx => hk _ hx
  exact ⟨k, fun _ hx => heq.of_subset_closure hcont continuousOn_const Set.Ioo_subset_Icc_self
    (by rw [closure_Ioo hab.ne]) hx⟩

/-- Darcy's law carries the sign of the hydraulic gradient: where the head is falling the
discharge points in the positive direction. -/
theorem specificDischarge_pos_of_deriv_neg {K : ℝ} (hK : 0 < K) {h : ℝ → ℝ} {x : ℝ}
    (hx : deriv h x < 0) : 0 < specificDischarge K h x := by
  unfold specificDischarge
  exact mul_pos_of_neg_of_neg (by linarith) hx

/-- Where the head is rising, the discharge points in the negative direction. -/
theorem specificDischarge_neg_of_deriv_pos {K : ℝ} (hK : 0 < K) {h : ℝ → ℝ} {x : ℝ}
    (hx : 0 < deriv h x) : specificDischarge K h x < 0 := by
  unfold specificDischarge
  exact mul_neg_of_neg_of_pos (by linarith) hx

/-- A constant head drives no flow at all: the hydrostatic state has zero discharge. -/
theorem specificDischarge_eq_zero_of_deriv_eq_zero {K : ℝ} {h : ℝ → ℝ} {x : ℝ}
    (hx : deriv h x = 0) : specificDischarge K h x = 0 := by
  simp [specificDischarge, hx]

/-- Steady one-dimensional flow has an affine head profile. With Darcy's law `q = -K * h'`, steady
continuity `q' = 0` makes the discharge constant on the open column; a nonzero conductivity then
makes the head gradient constant there, and a head that is continuous on the closed column has the
unique affine extension `headProfile h(0) h(L) L`. The constant gradient forced jointly by steady
continuity and by `K` being nonzero is what excludes nonlinear profiles such as `log (1 + x)`;
continuity on the closed column only excludes a jump at either face. -/
theorem head_affine_of_steady_flow {K L : ℝ} (hK : K ≠ 0) (hL : 0 < L) {h v : ℝ → ℝ}
    (hcont : ContinuousOn h (Set.Icc 0 L))
    (hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) L, HasDerivAt h (v x) x)
    (hsteady : ∀ x ∈ Set.Ioo (0 : ℝ) L, HasDerivAt (fun s => -K * v s) 0 x) :
    ∀ x ∈ Set.Icc 0 L, h x = headProfile (h 0) (h L) L x := by
  -- The specific discharge is constant on the open column.
  obtain ⟨c, hc⟩ := IsOpen.exists_is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
    (fun x hx => (hsteady x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hsteady x hx).deriv)
  have hx0 : L / 2 ∈ Set.Ioo (0 : ℝ) L := ⟨by linarith, by linarith⟩
  -- Hence the head gradient is constant on the open column as well.
  have hv : ∀ x ∈ Set.Ioo (0 : ℝ) L, v x = v (L / 2) := by
    intro x hx
    have h1 : -K * v x = c := hc x hx
    have h2 : -K * v (L / 2) = c := hc (L / 2) hx0
    have h3 : -K * v x = -K * v (L / 2) := by rw [h1, h2]
    exact mul_left_cancel₀ (neg_ne_zero.mpr hK) h3
  -- Subtracting the affine profile of that constant gradient leaves a constant head.
  have hg : ∀ x ∈ Set.Ioo (0 : ℝ) L,
      HasDerivAt (fun s : ℝ => h s - v (L / 2) * s) 0 x := by
    intro x hx
    have hlin : HasDerivAt (fun s : ℝ => v (L / 2) * s) (v (L / 2)) x := by
      simpa using (hasDerivAt_id x).const_mul (v (L / 2))
    have hd : HasDerivAt (fun s : ℝ => h s - v (L / 2) * s) (v x - v (L / 2)) x :=
      (hderiv x hx).sub hlin
    rw [hv x hx, sub_self] at hd
    exact hd
  have hgc : ContinuousOn (fun s => h s - v (L / 2) * s) (Set.Icc 0 L) :=
    hcont.sub (continuous_const.mul continuous_id).continuousOn
  obtain ⟨k, hk⟩ := eq_const_of_deriv_eq_zero_closed hL hgc hg
  -- The constant is fixed by the head at the upstream face, and the head at the downstream face
  -- then fixes the gradient.
  have hk0 : k = h 0 := by
    have h00 : h 0 - v (L / 2) * 0 = k := hk 0 ⟨le_refl 0, hL.le⟩
    simpa using h00.symm
  have hkL : h L - v (L / 2) * L = h 0 := by
    rw [← hk0]
    exact hk L ⟨hL.le, le_refl L⟩
  have hgrad : v (L / 2) = (h L - h 0) / L := by
    rw [eq_div_iff hL.ne']
    linarith
  intro x hx
  have hxval : h x - v (L / 2) * x = k := hk x hx
  have hxeq : h x = h 0 + v (L / 2) * x := by linarith
  rw [hxeq, headProfile, hgrad]

/-- The affine head profile of a column has the constant gradient `(h2 - h1) / L`. -/
theorem headProfile_hasDerivAt (h1 h2 L x : ℝ) :
    HasDerivAt (headProfile h1 h2 L) ((h2 - h1) / L) x :=
  headProfile_hasDerivAt_gen h1 h2 L x

/-- In the steady column the specific discharge is independent of position and equals the column
discharge `K * (h1 - h2) / L`. -/
theorem specificDischarge_headProfile {K h1 h2 L x : ℝ} (hL : L ≠ 0) :
    specificDischarge K (headProfile h1 h2 L) x = columnDischarge K h1 h2 L := by
  have hderiv : deriv (headProfile h1 h2 L) x = (h2 - h1) / L :=
    (headProfile_hasDerivAt h1 h2 L x).deriv
  unfold specificDischarge columnDischarge
  rw [hderiv]
  field_simp
  ring

/-- The column discharge depends on the head difference only: adding a constant datum to both
heads leaves it unchanged, as the head is defined only up to an additive constant. -/
theorem columnDischarge_shift_invariant (K h1 h2 L a : ℝ) :
    columnDischarge K (h1 + a) (h2 + a) L = columnDischarge K h1 h2 L := by
  unfold columnDischarge
  ring_nf

/-- A column of positive conductivity and positive length discharges in the positive direction
exactly when the downstream head is lower than the upstream head. -/
theorem columnDischarge_pos_iff {K h1 h2 L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    0 < columnDischarge K h1 h2 L ↔ h2 < h1 := by
  unfold columnDischarge
  rw [div_pos_iff_of_pos_right hL, mul_pos_iff_of_pos_left hK, sub_pos]

/-- Seepage velocity from the volumetric budget of a single flow. The volumetric flow `Q` crosses
the total cross-sectional area `A > 0` as the specific discharge `q = Q / A`, and the same flow
crosses only the effective pore area `theta * A` of that section, the part open to flow at porosity
`theta > 0`, so the mean pore velocity there is `Q / (theta * A)`. Eliminating `Q` between the two
gives `v = q / theta = q * theta ^ (-1)`, with no free parameter left but the porosity. -/
theorem seepageVelocity_eq_discharge_mul_inv_porosity {Q A theta : ℝ} (hA : 0 < A)
    (htheta : 0 < theta) :
    seepageVelocity (Q / A) theta = Q / (theta * A) ∧
      seepageVelocity (Q / A) theta = (Q / A) * theta⁻¹ := by
  have hpore : seepageVelocity (Q / A) theta = Q / (theta * A) := by
    unfold seepageVelocity
    rw [div_div, mul_comm A theta]
  refine ⟨hpore, ?_⟩
  rw [hpore]
  field_simp

/-- For a porosity strictly between zero and one the seepage velocity strictly exceeds the
specific discharge: the fluid in the pores must move faster than the flux per total area. -/
theorem seepageVelocity_gt_discharge {q theta : ℝ} (hq : 0 < q) (htheta : 0 < theta)
    (hpor : theta < 1) :
    q < seepageVelocity q theta := by
  unfold seepageVelocity
  rw [lt_div_iff₀ htheta]
  nlinarith

/-- Layers in series carry a common discharge; adding the head drops each layer spends on it gives
the series equivalent conductivity: `K_eq * (drop1 + drop2) / (d1 + d2) = q` with
`K_eq = (d1 + d2) / (d1 / K1 + d2 / K2)`. -/
theorem seriesDischarge_eq {K1 K2 d1 d2 q : ℝ} (hK1 : 0 < K1) (hK2 : 0 < K2)
    (hd1 : 0 < d1) (hd2 : 0 < d2) :
    seriesConductivity K1 K2 d1 d2 * (headDrop K1 d1 q + headDrop K2 d2 q) / (d1 + d2) = q := by
  unfold seriesConductivity headDrop
  have hsum : 0 < d1 + d2 := by linarith
  have hden : 0 < d1 / K1 + d2 / K2 := by positivity
  field_simp [hK1.ne', hK2.ne', hsum.ne', hden.ne']

/-- The series equivalent conductivity of two layers of distinct conductivities strictly exceeds the
smaller conductivity: adding a layer of different conductivity to the flow path does not beat the
better conductor. -/
theorem lt_seriesConductivity_of_ne {K1 K2 d1 d2 : ℝ} (hK1 : 0 < K1) (hK2 : 0 < K2)
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hne : K1 ≠ K2) :
    min K1 K2 < seriesConductivity K1 K2 d1 d2 := by
  unfold seriesConductivity
  have hD : 0 < d1 / K1 + d2 / K2 := by positivity
  rw [lt_div_iff₀ hD]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rw [min_eq_left hlt.le]
    have hstep : K1 * (d2 / K2) < d2 := by
      have hrw : K1 * (d2 / K2) = K1 * d2 / K2 := by ring
      rw [hrw, div_lt_iff₀ hK2]
      nlinarith
    rw [mul_add, mul_div_cancel₀ _ hK1.ne']
    linarith
  · rw [min_eq_right hlt.le]
    have hstep : K2 * (d1 / K1) < d1 := by
      have hrw : K2 * (d1 / K1) = K2 * d1 / K1 := by ring
      rw [hrw, div_lt_iff₀ hK1]
      nlinarith
    rw [mul_add, mul_div_cancel₀ _ hK2.ne']
    linarith

/-- Layers in parallel share the head gradient; adding their discharges and dividing by the total
width gives the parallel equivalent conductivity:
`K_eq * (w1 + w2) * g = K1 * w1 * g + K2 * w2 * g`. -/
theorem parallelDischarge_eq {K1 K2 w1 w2 g : ℝ} (hw : w1 + w2 ≠ 0) :
    parallelConductivity K1 K2 w1 w2 * (w1 + w2) * g = K1 * w1 * g + K2 * w2 * g := by
  unfold parallelConductivity
  field_simp

/-- The parallel equivalent conductivity of two layers of distinct conductivities is strictly less
than the larger conductivity: mixing in a poorer conductor lowers the result. -/
theorem parallelConductivity_lt_max_of_ne {K1 K2 w1 w2 : ℝ}
    (hw1 : 0 < w1) (hw2 : 0 < w2) (hne : K1 ≠ K2) :
    parallelConductivity K1 K2 w1 w2 < max K1 K2 := by
  unfold parallelConductivity
  have hW : 0 < w1 + w2 := by linarith
  rw [div_lt_iff₀ hW]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rw [max_eq_right hlt.le]
    nlinarith [mul_lt_mul_of_pos_right hlt hw1]
  · rw [max_eq_left hlt.le]
    nlinarith [mul_lt_mul_of_pos_right hlt hw2]

/-- The arithmetic and harmonic means of two distinct conductivities, taken with the same positive
weights, are strictly ordered: the parallel (arithmetic) equivalent conductivity strictly exceeds
the series (harmonic) one. The difference is `w1 * w2 * (K1 - K2)^2 / ((K1 * K2) * (w1 + w2))`
times the inverse of the harmonic denominator, so it vanishes exactly when the conductivities
agree. -/
theorem parallelConductivity_gt_seriesConductivity {K1 K2 w1 w2 : ℝ} (hK1 : 0 < K1)
    (hK2 : 0 < K2) (hw1 : 0 < w1) (hw2 : 0 < w2) (hne : K1 ≠ K2) :
    seriesConductivity K1 K2 w1 w2 < parallelConductivity K1 K2 w1 w2 := by
  have hW : 0 < w1 + w2 := by linarith
  have hD : 0 < w1 / K1 + w2 / K2 := by positivity
  have hmain : parallelConductivity K1 K2 w1 w2 - seriesConductivity K1 K2 w1 w2 =
      w1 * w2 * (K1 - K2) ^ 2 / (K1 * K2 * (w1 + w2) * (w1 / K1 + w2 / K2)) := by
    unfold parallelConductivity seriesConductivity
    field_simp [hK1.ne', hK2.ne', hW.ne', hD.ne']; ring
  have hsq : 0 < (K1 - K2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hpos : 0 < w1 * w2 * (K1 - K2) ^ 2 / (K1 * K2 * (w1 + w2) * (w1 / K1 + w2 / K2)) :=
    div_pos (mul_pos (mul_pos hw1 hw2) hsq)
      (mul_pos (mul_pos (mul_pos hK1 hK2) hW) hD)
  linarith

/-- Bridge between the model assumptions and the quantitative content of the model. A saturated
column with positive conductivity, porosity strictly between zero and one, positive length and a
positive head drop has positive specific discharge at the upstream face, equal there to the column
discharge; that discharge is positive, the seepage velocity is the discharge times the inverse
porosity and strictly exceeds it, and the steady profile ends at the prescribed downstream head. -/
theorem modelAssumptions_bridge (M : ModelAssumptions) :
    0 < specificDischarge M.K (headProfile M.h1 M.h2 M.L) 0 ∧
      specificDischarge M.K (headProfile M.h1 M.h2 M.L) 0 = columnDischarge M.K M.h1 M.h2 M.L ∧
      0 < columnDischarge M.K M.h1 M.h2 M.L ∧
      seepageVelocity (columnDischarge M.K M.h1 M.h2 M.L) M.theta =
        columnDischarge M.K M.h1 M.h2 M.L * M.theta⁻¹ ∧
      columnDischarge M.K M.h1 M.h2 M.L <
        seepageVelocity (columnDischarge M.K M.h1 M.h2 M.L) M.theta ∧
      headProfile M.h1 M.h2 M.L M.L = M.h2 := by
  obtain ⟨K, hK, theta, htheta, hlt, L, hL, h1, h2, h21⟩ := M
  have hq : 0 < columnDischarge K h1 h2 L :=
    (columnDischarge_pos_iff hK hL).mpr h21
  have hspec : specificDischarge K (headProfile h1 h2 L) 0 = columnDischarge K h1 h2 L :=
    specificDischarge_headProfile hL.ne'
  have hvel :
      seepageVelocity (columnDischarge K h1 h2 L) theta = columnDischarge K h1 h2 L * theta⁻¹ :=
    (seepageVelocity_eq_discharge_mul_inv_porosity (Q := K * (h1 - h2)) (A := L) hL htheta).2
  refine ⟨hspec ▸ hq, hspec, hq, hvel,
    seepageVelocity_gt_discharge hq htheta hlt, ?_⟩
  unfold headProfile
  field_simp
  ring

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions := by
  exact ⟨⟨1, zero_lt_one, 1 / 2, by norm_num, by norm_num, 1, zero_lt_one, 2, 1,
    by norm_num⟩⟩

end ChemPaperLib.EnvironmentalAndGeochemistry.DarcyFlow
