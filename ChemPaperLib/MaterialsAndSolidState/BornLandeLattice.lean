import ChemPaperLib.Thermodynamics.LegendreStability
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Born-Lande energy of an ionic lattice

The energy per ion pair combines point-charge Coulomb attraction (with a fixed
Madelung sum in nearest-neighbour units) and a fitted inverse-power repulsion.
Covalency, dispersion, zero-point motion and polarization are omitted.
See C. Kittel, Introduction to Solid State Physics, 8th ed. (2005), Ch. 3.

At fixed lattice shape the volume per ion pair is c * r^3, where r is the
nearest-neighbour distance. The conventional rocksalt cell has edge 2 * r and
contains four ion pairs, so c = 2. At equilibrium spacing s, the denominator
of the rocksalt bulk modulus is 18 * s^4 in Gaussian units and
18 * (4 * pi * eps) * s^4 in SI, where eps is the vacuum permittivity.

cohesiveEnergy gives the molar potential energy relative to separated ions.
Its value is negative for the bound lattice at equilibrium.
-/

namespace ChemPaperLib.MaterialsAndSolidState.BornLandeLattice

noncomputable section

open Set
open scoped Topology

/-- M is the Madelung constant, z the signed valence and e the charge unit. -/
def coulombCoefficient (M z e eps : ℝ) : ℝ := M * z ^ 2 * e ^ 2 / (4 * Real.pi * eps)

/-- Potential energy of one ion pair at separation r. -/
def potential (A B n r : ℝ) : ℝ := -A / r + B / r ^ n

def equilibriumSpacing (A B n : ℝ) : ℝ := (n * B / A) ^ (n - 1)⁻¹

/-- Equilibrium molar energy expressed in terms of the measured spacing. -/
def cohesiveEnergy (NA M z e eps n r : ℝ) : ℝ :=
  -(NA * M * z ^ 2 * e ^ 2) / (4 * Real.pi * eps * r) * (1 - 1 / n)

def pairVolume (c r : ℝ) : ℝ := c * r ^ 3

/-- Pressure along a uniform dilation, computed as -dU/dV. -/
def pressure (A B n c r : ℝ) : ℝ := -deriv (potential A B n) r / deriv (pairVolume c) r

/-- Isothermal bulk modulus along the same dilation, computed as -V dP/dV. -/
def bulkModulus (A B n c r : ℝ) : ℝ :=
  -pairVolume c r * deriv (pressure A B n c) r / deriv (pairVolume c) r

variable {A B n r : ℝ}

theorem potential_hasDerivAt (A B n : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (potential A B n)
      ((A * r ^ (n - 1) - n * B) / (r ^ (n - 1) * r ^ 2)) r := by
  have hd := ((hasDerivAt_const r (-A)).div (hasDerivAt_id r) hr.ne').add
    ((hasDerivAt_const r B).div (Real.hasDerivAt_rpow_const (p := n) (Or.inl hr.ne'))
      (Real.rpow_pos_of_pos hr n).ne')
  apply hd.congr_deriv
  simp only [id_eq, Real.rpow_sub_one hr.ne']
  field_simp [hr.ne', (Real.rpow_pos_of_pos hr n).ne']
  ring

variable (hA : 0 < A) (hB : 0 < B) (hn : 1 < n)

include hA hB hn

theorem equilibriumSpacing_pos : 0 < equilibriumSpacing A B n := by
  have : 0 < n := zero_lt_one.trans hn
  unfold equilibriumSpacing
  positivity

theorem equilibriumSpacing_power : (equilibriumSpacing A B n) ^ (n - 1) = n * B / A := by
  have : 0 < n := zero_lt_one.trans hn
  exact Real.rpow_inv_rpow (by positivity) (sub_pos.mpr hn).ne'

private theorem forceBalance :
    A * equilibriumSpacing A B n ^ (n - 1) = n * B := by
  rw [equilibriumSpacing_power hA hB hn]
  field_simp

theorem stationary_iff_eq_equilibrium (hr : 0 < r) :
    deriv (potential A B n) r = 0 ↔ r = equilibriumSpacing A B n := by
  rw [(potential_hasDerivAt A B n hr).deriv, div_eq_zero_iff]
  have hd : r ^ (n - 1) * r ^ 2 ≠ 0 := by positivity
  rw [or_iff_left hd, sub_eq_zero, ← forceBalance hA hB hn, mul_right_inj' hA.ne']
  exact Real.rpow_left_inj hr.le (equilibriumSpacing_pos hA hB hn).le (sub_pos.mpr hn).ne'

theorem equilibrium_repulsion :
    B = A * equilibriumSpacing A B n ^ (n - 1) / n := by
  rw [forceBalance hA hB hn]
  field_simp [(zero_lt_one.trans hn).ne']

theorem equilibrium_strict_global_min (hr : 0 < r) (hne : r ≠ equilibriumSpacing A B n) :
    potential A B n (equilibriumSpacing A B n) < potential A B n r := by
  let s := equilibriumSpacing A B n
  have hs : 0 < s := equilibriumSpacing_pos hA hB hn
  have balance : A * s ^ (n - 1) = n * B := forceBalance hA hB hn
  rcases lt_or_gt_of_ne hne with h | h
  · have dec : StrictAntiOn (potential A B n) (Icc r s) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc ..)
      · exact fun x hx => (potential_hasDerivAt A B n (hr.trans_le hx.1)).continuousAt.continuousWithinAt
      intro x hx
      rw [interior_Icc] at hx
      have hxpos := hr.trans hx.1
      rw [(potential_hasDerivAt A B n hxpos).deriv, ← balance]
      exact div_neg_of_neg_of_pos (sub_neg.mpr (mul_lt_mul_of_pos_left
        (Real.rpow_lt_rpow hxpos.le hx.2 (sub_pos.mpr hn)) hA)) (by positivity)
    exact dec (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h
  · have inc : StrictMonoOn (potential A B n) (Icc s r) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc ..)
      · exact fun x hx => (potential_hasDerivAt A B n (hs.trans_le hx.1)).continuousAt.continuousWithinAt
      intro x hx
      rw [interior_Icc] at hx
      have hxpos := hs.trans hx.1
      rw [(potential_hasDerivAt A B n hxpos).deriv, ← balance]
      exact div_pos (sub_pos.mpr (mul_lt_mul_of_pos_left
        (Real.rpow_lt_rpow hs.le hx.1 (sub_pos.mpr hn)) hA)) (by positivity)
    exact inc (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h

theorem equilibrium_energy :
    potential A B n (equilibriumSpacing A B n) =
      -A / equilibriumSpacing A B n * (1 - 1 / n) := by
  let s := equilibriumSpacing A B n
  have hs : 0 < s := equilibriumSpacing_pos hA hB hn
  change -A / s + B / s ^ n = -A / s * (1 - 1 / n)
  have hb : B = A * (s ^ n / s) / n := by
    rw [← Real.rpow_sub_one hs.ne']
    exact equilibrium_repulsion hA hB hn
  rw [hb]
  field_simp [hs.ne', (Real.rpow_pos_of_pos hs n).ne', (zero_lt_one.trans hn).ne']
  ring

omit hA hB hn in
theorem bornLande_molar_energy (NA M z e eps : ℝ)
    (hC : 0 < coulombCoefficient M z e eps) (hB : 0 < B) (hn : 1 < n) :
    let A := coulombCoefficient M z e eps
    let s := equilibriumSpacing A B n
    NA * potential A B n s = cohesiveEnergy NA M z e eps n s := by
  dsimp only
  rw [equilibrium_energy hC hB hn]
  unfold cohesiveEnergy coulombCoefficient
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem equilibrium_curvature_hasDerivAt :
    let s := equilibriumSpacing A B n
    HasDerivAt (deriv (potential A B n)) ((n - 1) * A / s ^ 3) s := by
  let s := equilibriumSpacing A B n
  have hs : 0 < s := equilibriumSpacing_pos hA hB hn
  have hp := Real.hasDerivAt_rpow_const (p := n - 1) (Or.inl hs.ne')
  have hd := (((hp.const_mul A).sub_const (n * B)).div (hp.mul (hasDerivAt_pow 2 s))
    (show s ^ (n - 1) * s ^ 2 ≠ 0 by positivity))
  apply (hd.congr_deriv ?_).congr_of_eventuallyEq
  · filter_upwards [lt_mem_nhds hs] with x hx
    exact (potential_hasDerivAt A B n hx).deriv
  · change _ = (n - 1) * A / s ^ 3
    simp only [Pi.mul_apply, show A * s ^ (n - 1) = n * B from forceBalance hA hB hn, sub_self,
      zero_mul, sub_zero, Real.rpow_sub_one hs.ne' (n - 1)]
    field_simp [hs.ne', (Real.rpow_pos_of_pos hs (n - 1)).ne']

theorem equilibrium_curvature_pos :
    0 < deriv (deriv (potential A B n)) (equilibriumSpacing A B n) := by
  rw [(equilibrium_curvature_hasDerivAt hA hB hn).deriv]
  exact div_pos (mul_pos (sub_pos.mpr hn) hA) (pow_pos (equilibriumSpacing_pos hA hB hn) _)

omit hA hB hn in
private theorem volume_deriv (c : ℝ) : deriv (pairVolume c) = fun x => 3 * c * x ^ 2 := by
  funext x
  have hd := ((hasDerivAt_pow 3 x).const_mul c).deriv
  change deriv (fun y => c * y ^ 3) x = _
  rw [hd]
  norm_num
  ring

theorem equilibrium_bulkModulus {c : ℝ} (hc : 0 < c) :
    let s := equilibriumSpacing A B n
    bulkModulus A B n c s = (n - 1) * A / (9 * c * s ^ 4) := by
  let s := equilibriumSpacing A B n
  have hs : 0 < s := equilibriumSpacing_pos hA hB hn
  have hz : deriv (potential A B n) s = 0 :=
    (stationary_iff_eq_equilibrium hA hB hn hs).mpr rfl
  have hd := (equilibrium_curvature_hasDerivAt hA hB hn).neg.div
    ((hasDerivAt_pow 2 s).const_mul (3 * c)) (show 3 * c * s ^ 2 ≠ 0 by positivity)
  change -pairVolume c s * deriv (pressure A B n c) s / deriv (pairVolume c) s = _
  have hp : pressure A B n c = -deriv (potential A B n) / (fun y => 3 * c * y ^ 2) := by
    funext x
    simp only [pressure, volume_deriv, Pi.div_apply, Pi.neg_apply]
  rw [show equilibriumSpacing A B n = s from rfl] at hd
  rw [hp, hd.deriv, volume_deriv]
  simp only [Pi.neg_apply, hz, neg_zero, zero_mul, sub_zero, pairVolume]
  change _ = (n - 1) * A / (9 * c * s ^ 4)
  field_simp [hs.ne', hc.ne']
  ring

theorem equilibrium_bulkModulus_pos {c : ℝ} (hc : 0 < c) :
    0 < bulkModulus A B n c (equilibriumSpacing A B n) := by
  rw [equilibrium_bulkModulus hA hB hn hc]
  have := equilibriumSpacing_pos hA hB hn
  exact div_pos (mul_pos (sub_pos.mpr hn) hA) (by positivity)

omit hA hB hn

/-- Equilibrium bulk modulus in SI for rocksalt, with volume 2 * r^3 per ion pair. -/
theorem rocksalt_bulkModulus (M z e eps : ℝ) (hC : 0 < coulombCoefficient M z e eps)
    (hB : 0 < B) (hn : 1 < n) :
    let A := coulombCoefficient M z e eps
    let s := equilibriumSpacing A B n
    bulkModulus A B n 2 s =
      (n - 1) * M * z ^ 2 * e ^ 2 / (18 * (4 * Real.pi * eps) * s ^ 4) := by
  dsimp only
  rw [equilibrium_bulkModulus hC hB hn (by norm_num : (0 : ℝ) < 2)]
  unfold coulombCoefficient
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Linear dependence on M at fixed equilibrium spacing and Born exponent. -/
theorem cohesiveEnergy_madelung_scale (k NA M z e eps n r : ℝ) :
    cohesiveEnergy NA (k * M) z e eps n r = k * cohesiveEnergy NA M z e eps n r := by
  unfold cohesiveEnergy
  ring

/-- Quadratic dependence on valence at fixed equilibrium spacing and Born exponent. -/
theorem cohesiveEnergy_charge_scale (k NA M z e eps n r : ℝ) :
    cohesiveEnergy NA M (k * z) e eps n r = k ^ 2 * cohesiveEnergy NA M z e eps n r := by
  unfold cohesiveEnergy
  ring

/-- Physical inputs for an occupied ionic lattice at fixed shape. -/
structure ModelAssumptions where
  madelung : ℝ
  valence : ℝ
  chargeUnit : ℝ
  permittivity : ℝ
  avogadro : ℝ
  repulsion : ℝ
  exponent : ℝ
  volumeFactor : ℝ
  madelung_pos : 0 < madelung
  valence_ne_zero : valence ≠ 0
  chargeUnit_pos : 0 < chargeUnit
  permittivity_pos : 0 < permittivity
  avogadro_pos : 0 < avogadro
  repulsion_pos : 0 < repulsion
  exponent_gt_one : 1 < exponent
  volumeFactor_pos : 0 < volumeFactor

theorem modelAssumptions_bridge (m : ModelAssumptions) :
    let A := coulombCoefficient m.madelung m.valence m.chargeUnit m.permittivity
    let U := potential A m.repulsion m.exponent
    let s := equilibriumSpacing A m.repulsion m.exponent
    0 < s ∧ (∀ r > 0, deriv U r = 0 ↔ r = s) ∧
      (∀ r > 0, r ≠ s → U s < U r) ∧
      m.avogadro * U s =
        cohesiveEnergy m.avogadro m.madelung m.valence m.chargeUnit m.permittivity m.exponent s ∧
      m.avogadro * U s < 0 ∧ 0 < deriv (deriv U) s ∧
      bulkModulus A m.repulsion m.exponent m.volumeFactor s =
        (m.exponent - 1) * A / (9 * m.volumeFactor * s ^ 4) ∧
      0 < bulkModulus A m.repulsion m.exponent m.volumeFactor s := by
  let A := coulombCoefficient m.madelung m.valence m.chargeUnit m.permittivity
  have hA : 0 < A := div_pos
    (mul_pos (mul_pos m.madelung_pos (sq_pos_of_ne_zero m.valence_ne_zero))
      (pow_pos m.chargeUnit_pos _))
    (mul_pos (mul_pos (by norm_num) Real.pi_pos) m.permittivity_pos)
  have hB := m.repulsion_pos
  have hn := m.exponent_gt_one
  have hs := equilibriumSpacing_pos hA hB hn
  refine ⟨hs, fun _ hr => stationary_iff_eq_equilibrium hA hB hn hr,
    fun _ hr => equilibrium_strict_global_min hA hB hn hr,
    bornLande_molar_energy _ _ _ _ _ hA hB hn, ?_, equilibrium_curvature_pos hA hB hn,
    equilibrium_bulkModulus hA hB hn m.volumeFactor_pos,
    equilibrium_bulkModulus_pos hA hB hn m.volumeFactor_pos⟩
  rw [equilibrium_energy hA hB hn]
  exact mul_neg_of_pos_of_neg m.avogadro_pos (mul_neg_of_neg_of_pos
    (div_neg_of_neg_of_pos (neg_neg_of_pos hA) hs) (sub_pos.mpr ((div_lt_one (zero_lt_one.trans hn)).mpr hn)))

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨{
    madelung := 1
    valence := 1
    chargeUnit := 1
    permittivity := 1
    avogadro := 1
    repulsion := 1
    exponent := 2
    volumeFactor := 1
    madelung_pos := zero_lt_one
    valence_ne_zero := one_ne_zero
    chargeUnit_pos := zero_lt_one
    permittivity_pos := zero_lt_one
    avogadro_pos := zero_lt_one
    repulsion_pos := zero_lt_one
    exponent_gt_one := by norm_num
    volumeFactor_pos := zero_lt_one }⟩

end ChemPaperLib.MaterialsAndSolidState.BornLandeLattice
