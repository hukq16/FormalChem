import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Symmetric liquid-drop fission

Rest masses are expressed in energy units. The two daughters conserve charge,
composition and volume. The spherical terms use constant surface tension and
uniform charge density. Shell effects, asymmetry of the split and prompt
neutrons are omitted. The shape path uses the cubic quadrupole expansion
(see K. Hagino, Nuclear Fission, Beijing 2020, slide 33); its maximum is a
model barrier, and the expansion is local to the sphere. The rate comparison
uses parabolic-barrier transmission at fixed incident energy, surface scale,
curvature and assault frequency. Scission motion is purely radial and the
post-scission relative mechanical energy is conserved.
-/

noncomputable section

namespace ChemPaperLib.NuclearAndRadiochemistry.NuclearFissionEnergetics

open Set Filter
open scoped Topology

/-- Binding energy from free constituent rest energies and nuclear rest energy. -/
def binding (p n Z N M : ℝ) := Z * p + N * n - M

theorem release_eq_binding_gain (p n Z N parent daughter : ℝ) :
    parent - 2 * daughter =
      2 * binding p n (Z / 2) (N / 2) daughter - binding p n Z N parent := by
  unfold binding
  ring

/-- Parent radius divided by fragment radius at equal density. -/
def radiusRatio : ℝ := (2 : ℝ) ^ ((3 : ℝ)⁻¹)

private theorem ratio_cube : radiusRatio ^ 3 = 2 :=
  Real.rpow_inv_natCast_pow (by norm_num) (by decide : (3 : ℕ) ≠ 0)

private theorem ratio_bounds : 1 < radiusRatio ∧ radiusRatio < 2 := by
  constructor
  · exact Real.one_lt_rpow (by norm_num) (by norm_num)
  · calc
      radiusRatio < (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one _

def surface (s R : ℝ) := s * R ^ 2

def coulombSelf (c Z R : ℝ) := c * Z ^ 2 / R

/-- The extensive term includes rest energy and bulk binding at fixed composition. -/
def dropRest (bulk s c A Z R : ℝ) :=
  bulk * A + surface s R + coulombSelf c Z R

theorem fragment_surface_sum (s R : ℝ) :
    2 * surface s (R / radiusRatio) = radiusRatio * surface s R := by
  unfold surface
  field_simp [ne_of_gt (lt_trans zero_lt_one ratio_bounds.1)]
  linear_combination - s * R ^ 2 * ratio_cube

theorem fragment_coulomb_sum (c Z R : ℝ) :
    2 * coulombSelf c (Z / 2) (R / radiusRatio) = radiusRatio / 2 * coulombSelf c Z R := by
  unfold coulombSelf
  rw [div_div_eq_mul_div]
  ring

theorem symmetric_release (bulk s c A Z R : ℝ) :
    dropRest bulk s c A Z R - 2 * dropRest bulk s c (A / 2) (Z / 2) (R / radiusRatio) =
      (1 - radiusRatio / 2) * coulombSelf c Z R - (radiusRatio - 1) * surface s R := by
  unfold dropRest
  linarith [fragment_surface_sum s R, fragment_coulomb_sum c Z R]

theorem exothermic_iff (bulk s c A Z R : ℝ) :
    2 * dropRest bulk s c (A / 2) (Z / 2) (R / radiusRatio) < dropRest bulk s c A Z R ↔
      (radiusRatio - 1) * surface s R / (1 - radiusRatio / 2) < coulombSelf c Z R := by
  rw [div_lt_iff₀ (by linarith [ratio_bounds.2] : 0 < 1 - radiusRatio / 2)]
  constructor <;> intro h <;> linarith [symmetric_release bulk s c A Z R]

/-- Even a charged drop can require energy to split, with positive coefficients. -/
theorem endothermic_example :
    ∃ s c : ℝ, 0 < s ∧ 0 < c ∧
      dropRest 10 s c 4 2 1 < 2 * dropRest 10 s c 2 1 (1 / radiusRatio) := by
  refine ⟨4, radiusRatio - 1, by norm_num, by linarith [ratio_bounds.1], ?_⟩
  have h := symmetric_release 10 4 (radiusRatio - 1) 4 2 1
  norm_num [surface, coulombSelf] at h
  rw [one_div]
  nlinarith [mul_pos (show 0 < radiusRatio by linarith [ratio_bounds.1])
    (show 0 < radiusRatio - 1 by linarith [ratio_bounds.1])]

def fissility (s c Z R : ℝ) := coulombSelf c Z R / (2 * surface s R)

theorem fissility_eq_charge_mass_ratio {R r₀ A : ℝ} (s c Z : ℝ)
    (hvol : R ^ 3 = r₀ ^ 3 * A) :
    fissility s c Z R = (c / (2 * s * r₀ ^ 3)) * (Z ^ 2 / A) := by
  unfold fissility surface coulombSelf
  calc
    _ = c * Z ^ 2 / (2 * s * R ^ 3) := by ring_nf
    _ = _ := by rw [hvol]; ring_nf

/-- Cubic excess energy in units of the spherical surface energy.
The two summands come from the surface and electrostatic shape factors. -/
def deformation (x q : ℝ) :=
  (2 / 5 * q ^ 2 - 4 / 105 * q ^ 3) + 2 * x * (-1 / 5 * q ^ 2 - 4 / 105 * q ^ 3)

def heights (x : ℝ) := deformation x '' Ici 0

def barrier (x : ℝ) := sSup (heights x)

private def quadratic (x : ℝ) := 2 / 5 * (1 - x)
private def cubic (x : ℝ) := 4 / 105 * (1 + 2 * x)

private theorem expansion (x q : ℝ) :
    deformation x q = quadratic x * q ^ 2 - cubic x * q ^ 3 := by
  unfold deformation quadratic cubic
  ring

/-- Prolate deformation at the maximum of the truncated shape energy. -/
def saddle (x : ℝ) := max 0 (7 * (1 - x) / (1 + 2 * x))

private theorem saddle_nonneg (x : ℝ) : 0 ≤ saddle x := le_max_left ..

theorem saddle_maximizes {x : ℝ} (hx : 0 ≤ x) :
    IsGreatest (heights x) (deformation x (saddle x)) := by
  refine ⟨⟨saddle x, saddle_nonneg x, rfl⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  change 0 ≤ q at hq
  rw [expansion, expansion]
  have hb : 0 < cubic x := by unfold cubic; linarith
  by_cases h : x ≤ 1
  · have hs : saddle x = 7 * (1 - x) / (1 + 2 * x) := by
      unfold saddle
      exact max_eq_right (by positivity)
    have he : 3 * cubic x * saddle x = 2 * quadratic x := by
      rw [hs]; unfold cubic quadratic
      field_simp [show 1 + 2 * x ≠ 0 by linarith]; ring
    have hp : 0 ≤ saddle x := le_max_left ..
    have hn := mul_nonneg (mul_nonneg hb.le (sq_nonneg (q - saddle x)))
      (show 0 ≤ 2 * q + saddle x by linarith)
    linear_combination (norm := (ring_nf; norm_num)) (he * ((saddle x) ^ 2 - q ^ 2) + hn) / 2
  · have hs : saddle x = 0 := max_eq_left (div_nonpos_of_nonpos_of_nonneg
        (by linarith) (by linarith))
    rw [hs]
    have ha : quadratic x ≤ 0 := by unfold quadratic; linarith
    nlinarith [mul_nonpos_of_nonpos_of_nonneg ha (sq_nonneg q),
      mul_nonneg hb.le (pow_nonneg hq 3)]

theorem barrier_eq_peak {x : ℝ} (hx : 0 ≤ x) :
    barrier x = deformation x (saddle x) :=
  (saddle_maximizes hx).csSup_eq

private theorem shape_order {x y q : ℝ} (h : x ≤ y) (hq : 0 ≤ q) :
    deformation y q ≤ deformation x q := by
  unfold deformation
  apply add_le_add (le_refl _)
  exact mul_le_mul_of_nonpos_right (by linarith) (by nlinarith [pow_nonneg hq 3, sq_nonneg q])

theorem barrier_antitone : AntitoneOn barrier (Ici 0) := by
  intro x hx y hy h
  rw [barrier_eq_peak hx, barrier_eq_peak hy]
  exact (shape_order h (le_max_left .. : 0 ≤ saddle y)).trans
    ((saddle_maximizes hx).2 ⟨_, saddle_nonneg y, rfl⟩)

theorem barrier_zero_iff {x : ℝ} (hx : 0 ≤ x) : barrier x = 0 ↔ 1 ≤ x := by
  rw [barrier_eq_peak hx]
  constructor
  · contrapose!
    intro h
    have hd : 0 < 1 + 2 * x := by linarith
    have hq : 0 < 7 * (1 - x) / (1 + 2 * x) := div_pos (by linarith) hd
    rw [saddle, max_eq_right hq.le, expansion]
    have he : quadratic x - cubic x * (7 * (1 - x) / (1 + 2 * x)) = (2 / 15) * (1 - x) := by
      unfold quadratic cubic
      field_simp [hd.ne']; ring
    have hp := mul_pos (sq_pos_of_pos hq) (show 0 < quadratic x -
      cubic x * (7 * (1 - x) / (1 + 2 * x)) by rw [he]; linarith)
    nlinarith
  · intro h
    have hs : saddle x = 0 := max_eq_left (div_nonpos_of_nonpos_of_nonneg
        (by linarith) (by linarith))
    simp [hs, deformation]

/-- Fixed-curvature parabolic-barrier transmission times the assault frequency.
The incident energy is the energy origin and k includes the surface scale. -/
def rate (frequency k x : ℝ) := frequency / (1 + Real.exp (k * barrier x))

theorem rate_mono_charge_mass_ratio {frequency k scale : ℝ}
    (hf : 0 < frequency) (hk : 0 < k) (hs : 0 < scale) :
    MonotoneOn (fun ratio => rate frequency k (scale * ratio)) (Ici 0) ∧
    StrictMonoOn (fun ratio => rate frequency k (scale * ratio)) {r | 0 ≤ r ∧ scale * r < 1} := by
  constructor
  · intro a ha b hb hab
    have h := barrier_antitone (mul_nonneg hs.le ha) (mul_nonneg hs.le hb)
      (mul_le_mul_of_nonneg_left hab hs.le)
    unfold rate
    exact div_le_div_of_nonneg_left hf.le (by positivity)
      (add_le_add_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hk.le)) 1)
  · intro a ha b hb hab
    have hxa : 0 ≤ scale * a := mul_nonneg hs.le ha.1
    have hxb : 0 ≤ scale * b := mul_nonneg hs.le hb.1
    have hxy : scale * a < scale * b := mul_lt_mul_of_pos_left hab hs
    have hsub : scale * b < 1 := hb.2
    let q := saddle (scale * b)
    have hq : 0 < q := by
      unfold q saddle
      exact lt_of_lt_of_le (div_pos (by linarith) (by linarith)) (le_max_right ..)
    have hc : -1 / 5 * q ^ 2 - 4 / 105 * q ^ 3 < 0 := by
      nlinarith [sq_pos_of_pos hq, pow_pos hq 3]
    have hd : deformation (scale * b) q < deformation (scale * a) q := by
      unfold deformation
      exact add_lt_add_of_le_of_lt (le_refl _) (mul_lt_mul_of_neg_right (by linarith) hc)
    have hbar : barrier (scale * b) < barrier (scale * a) := by
      rw [barrier_eq_peak hxb, barrier_eq_peak hxa]
      exact hd.trans_le ((saddle_maximizes hxa).2 ⟨q, hq.le, rfl⟩)
    unfold rate
    exact div_lt_div_of_pos_left hf (by positivity)
      (by linarith [Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hbar hk)])

def pairEnergy (k Z d : ℝ) := k * (Z / 2) ^ 2 / d

/-- Relative mechanical energy equals its value at scission. -/
def ConservesEnergy (K : ℝ → ℝ) (k Z d : ℝ) : Prop :=
  ∀ r ≥ d, K r + pairEnergy k Z r = K d + pairEnergy k Z d

theorem kinetic_gain {K : ℝ → ℝ} {k Z d r : ℝ} (h : ConservesEnergy K k Z d)
    (hr : d ≤ r) : K r - K d = k * (Z / 2) ^ 2 * (1 / d - 1 / r) := by
  have he := h r hr
  unfold pairEnergy at he
  linear_combination he

theorem kinetic_limit {K : ℝ → ℝ} {k Z d : ℝ} (h : ConservesEnergy K k Z d) :
    Tendsto K atTop (𝓝 (K d + pairEnergy k Z d)) := by
  have hz : Tendsto (pairEnergy k Z) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have ht := (tendsto_const_nhds (x := K d + pairEnergy k Z d)).sub hz
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop d] with r hr
  linarith [h r hr]

theorem kinetic_limit_from_rest {K : ℝ → ℝ} {k Z d : ℝ}
    (h : ConservesEnergy K k Z d) (hrest : K d = 0) :
    Tendsto K atTop (𝓝 (k * Z ^ 2 / (4 * d))) := by
  convert kinetic_limit h using 2
  rw [hrest, zero_add]; unfold pairEnergy; ring

structure ModelAssumptions (K : ℝ → ℝ) (k Z d : ℝ) : Prop where
  coupling_pos : 0 < k
  charge_pos : 0 < Z
  distance_pos : 0 < d
  starts_at_rest : K d = 0
  energy_conserved : ConservesEnergy K k Z d

private theorem assumptions_realized : ModelAssumptions (fun r => 1 - 1 / r) 1 2 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro r _
  norm_num [pairEnergy]

theorem modelAssumptions_bridge {K : ℝ → ℝ} {k Z d : ℝ}
    (h : ModelAssumptions K k Z d) :
    ∃ E > (0 : ℝ), E = k * Z ^ 2 / (4 * d) ∧ Tendsto K atTop (𝓝 E) := by
  refine ⟨_, div_pos (mul_pos h.coupling_pos (sq_pos_of_pos h.charge_pos))
    (mul_pos (by norm_num) h.distance_pos), rfl, ?_⟩
  exact kinetic_limit_from_rest h.energy_conserved h.starts_at_rest

end ChemPaperLib.NuclearAndRadiochemistry.NuclearFissionEnergetics

end

namespace ChemPaperLib.NuclearAndRadiochemistry.NuclearFissionEnergetics

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions (fun r => 1 - 1 / r) 1 2 1) :=
  ⟨assumptions_realized⟩

end ChemPaperLib.NuclearAndRadiochemistry.NuclearFissionEnergetics
