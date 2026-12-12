import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# Radiation dose quantities and shielding estimators

The mass coordinate parametrizes deposited energy. Radiation weighting is applied
within a tissue, then normalized tissue weights give the effective dose.

A steady, isotropic point source of a single energy emits the same number of
particles per unit time through every enclosing sphere. Finite source size and air
scatter are neglected. A homogeneous shield removes a constant fraction of the
uncollided beam per unit path length. The scattered contribution relative to the
transmitted primary dose is empirical and can depend on thickness. Geometry,
shielding and source strength are held fixed during each exposure.

Catalog reference: Knoll, Radiation Detection and Measurement (4th ed., 2010), Ch. 17.
-/

namespace ChemPaperLib.NuclearAndRadiochemistry.RadiationDoseShielding

noncomputable section

open scoped BigOperators

/-- Local absorbed dose for deposited energy as a function of irradiated mass. -/
def absorbedDose (energy : ℝ → ℝ) (mass : ℝ) : ℝ := deriv energy mass

/-- Radiation types contribute additively to the equivalent dose in one tissue. -/
def equivalentDose {R : Type*} (types : Finset R) (weight dose : R → ℝ) : ℝ :=
  ∑ i ∈ types, weight i * dose i

/-- Tissue contributions to effective dose, using tissue equivalent doses. -/
def effectiveDose {T : Type*} [Fintype T] (weight equivalent : T → ℝ) : ℝ :=
  ∑ i, weight i * equivalent i

theorem absorbedDose_of_energy_derivative {energy : ℝ → ℝ} {mass D : ℝ}
    (h : HasDerivAt energy D mass) : absorbedDose energy mass = D := h.deriv

/-- A uniform deposition density gives the same dose in every mass element. -/
theorem absorbedDose_uniform (offset density mass : ℝ) :
    absorbedDose (fun m => offset + density * m) mass = density := by
  apply absorbedDose_of_energy_derivative
  simpa using ((hasDerivAt_id mass).const_mul density).const_add offset

theorem equivalentDose_single {R : Type*} (i : R) (weight dose : R → ℝ) :
    equivalentDose {i} weight dose = weight i * dose i := by
  simp [equivalentDose]

theorem effectiveDose_uniform {T : Type*} [Fintype T] {weight : T → ℝ}
    (hnorm : ∑ i, weight i = 1) (H : ℝ) : effectiveDose weight (fun _ => H) = H := by
  simp [effectiveDose, ← Finset.sum_mul, hnorm]

/-- Normalized nonnegative tissue weights preserve a common interval of doses. -/
theorem effectiveDose_bounds {T : Type*} [Fintype T] {weight H : T → ℝ} {lo hi : ℝ}
    (hw : ∀ i, 0 ≤ weight i) (hnorm : ∑ i, weight i = 1)
    (hH : ∀ i, lo ≤ H i ∧ H i ≤ hi) :
    lo ≤ effectiveDose weight H ∧ effectiveDose weight H ≤ hi := by
  constructor
  · calc lo = effectiveDose weight (fun _ => lo) := (effectiveDose_uniform hnorm lo).symm
         _ ≤ effectiveDose weight H :=
           Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hH i).1 (hw i)
  · calc effectiveDose weight H ≤ effectiveDose weight (fun _ => hi) :=
           Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hH i).2 (hw i)
         _ = hi := effectiveDose_uniform hnorm hi

/-- Area times uniform radial fluence (or fluence rate) equals the source total. -/
def SphereBalance (fluence : ℝ → ℝ) (source : ℝ) : Prop :=
  ∀ r, 0 < r → fluence r * (4 * Real.pi * r ^ 2) = source

theorem fluence_of_sphere_balance {fluence : ℝ → ℝ} {source r : ℝ}
    (balance : SphereBalance fluence source) (hr : 0 < r) :
    fluence r = source / (4 * Real.pi * r ^ 2) :=
  (eq_div_iff (by positivity)).2 (balance r hr)

theorem fluence_inverse_square {fluence : ℝ → ℝ} {source r₀ r : ℝ}
    (balance : SphereBalance fluence source) (h₀ : 0 < r₀) (hr : 0 < r) :
    fluence r = fluence r₀ * (r₀ / r) ^ 2 := by
  rw [fluence_of_sphere_balance balance hr, fluence_of_sphere_balance balance h₀]
  field_simp [Real.pi_ne_zero, h₀.ne', hr.ne']

/-- Dose per unit fluence times the uncollided fluence rate at a given radius. -/
def doseRate (conversion : ℝ) (flux : ℝ → ℝ) (r : ℝ) : ℝ := conversion * flux r

theorem doseRate_inverse_square {flux : ℝ → ℝ} {source r₀ r : ℝ}
    (balance : SphereBalance flux source) (h₀ : 0 < r₀) (hr : 0 < r) (conversion : ℝ) :
    doseRate conversion flux r = doseRate conversion flux r₀ * (r₀ / r) ^ 2 := by
  unfold doseRate
  rw [fluence_inverse_square balance h₀ hr, mul_assoc]

theorem doseRate_double_distance {flux : ℝ → ℝ} {source r : ℝ}
    (balance : SphereBalance flux source) (hr : 0 < r) (conversion : ℝ) :
    doseRate conversion flux (2 * r) = doseRate conversion flux r / 4 := by
  rw [doseRate_inverse_square balance hr (by positivity : 0 < 2 * r) conversion]
  field_simp [hr.ne']
  ring

/-- Unit incident transmission and local removal on the physical thickness half-line. -/
def HomogeneousRemoval (transmission : ℝ → ℝ) (mu : ℝ) : Prop :=
  transmission 0 = 1 ∧ ∀ x ∈ Set.Ici 0,
    HasDerivWithinAt transmission (-mu * transmission x) (Set.Ici 0) x

theorem transmission_of_removal {transmission : ℝ → ℝ} {mu x : ℝ}
    (removal : HomogeneousRemoval transmission mu) (hx : 0 ≤ x) :
    transmission x = Real.exp (-(mu * x)) := by
  let f := fun y => transmission y * Real.exp (mu * y)
  have hd (y : ℝ) (hy : y ∈ Set.Ici 0) : HasDerivWithinAt f 0 (Set.Ici 0) y := by
    have he : HasDerivAt (fun z : ℝ => Real.exp (mu * z)) (Real.exp (mu * y) * mu) y := by
      simpa using ((hasDerivAt_id y).const_mul mu).exp
    convert (removal.2 y hy).mul he.hasDerivWithinAt using 1
    ring
  have bound := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd (fun _ _ => le_refl ‖(0 : ℝ)‖)
    (show (0 : ℝ) ∈ Set.Ici 0 from le_refl (0 : ℝ)) (show x ∈ Set.Ici 0 from hx)
  have heq : f x = f 0 := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using bound))
  have hone : transmission x * Real.exp (mu * x) = 1 := by
    simpa [f, removal.1] using heq
  rw [Real.exp_neg, ← one_div]
  exact (eq_div_iff (Real.exp_pos _).ne').2 hone

theorem transmission_bounds {transmission : ℝ → ℝ} {mu x : ℝ}
    (removal : HomogeneousRemoval transmission mu) (hmu : 0 ≤ mu) (hx : 0 ≤ x) :
    0 < transmission x ∧ transmission x ≤ 1 := by
  rw [transmission_of_removal removal hx]
  exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hmu hx))⟩

/-- Empirical scattered dose relative to the primary is added to the primary. -/
def shieldedRate (incident transmission scatterFraction : ℝ) : ℝ :=
  incident * transmission + scatterFraction * (incident * transmission)

/-- Ratio of total dose to primary dose for a given relative scatter contribution. -/
def buildupFactor (scatterFraction : ℝ) : ℝ := 1 + scatterFraction

theorem shieldedRate_with_buildup {transmission : ℝ → ℝ} {mu x : ℝ}
    (removal : HomogeneousRemoval transmission mu) (hx : 0 ≤ x) (incident scatter : ℝ) :
    shieldedRate incident (transmission x) scatter =
      incident * Real.exp (-(mu * x)) * buildupFactor scatter := by
  rw [transmission_of_removal removal hx]
  unfold shieldedRate buildupFactor
  ring

theorem primaryRate_le_shieldedRate {incident transmission scatter : ℝ}
    (hi : 0 ≤ incident) (ht : 0 ≤ transmission) (hs : 0 ≤ scatter) :
    incident * transmission ≤ shieldedRate incident transmission scatter := by
  unfold shieldedRate
  exact le_add_of_nonneg_right (mul_nonneg hs (mul_nonneg hi ht))

/-- Integrate dose rate over the exposure interval. -/
def exposureDose (rate : ℝ → ℝ) (duration : ℝ) : ℝ := ∫ t in (0 : ℝ)..duration, rate t

theorem exposureDose_constant (rate duration : ℝ) :
    exposureDose (fun _ => rate) duration = duration * rate := by
  simp [exposureDose]

theorem time_distance_shielding {flux transmission : ℝ → ℝ} {source mu r₀ r x : ℝ}
    (balance : SphereBalance flux source) (h₀ : 0 < r₀) (hr : 0 < r)
    (removal : HomogeneousRemoval transmission mu) (hx : 0 ≤ x)
    (conversion duration scatter : ℝ) :
    exposureDose (fun _ => shieldedRate (doseRate conversion flux r) (transmission x) scatter)
      duration = duration * doseRate conversion flux r₀ * (r₀ / r) ^ 2 *
        Real.exp (-(mu * x)) * buildupFactor scatter := by
  rw [exposureDose_constant, shieldedRate_with_buildup removal hx,
    doseRate_inverse_square balance h₀ hr]
  ring

/-- Physical inputs for one stationary single-energy exposure. -/
structure ModelAssumptions where
  source : ℝ
  source_nonneg : 0 ≤ source
  flux : ℝ → ℝ
  sphere_balance : SphereBalance flux source
  mu : ℝ
  mu_nonneg : 0 ≤ mu
  transmission : ℝ → ℝ
  removal : HomogeneousRemoval transmission mu
  conversion : ℝ
  conversion_nonneg : 0 ≤ conversion
  scatter : ℝ
  scatter_nonneg : 0 ≤ scatter

/-- The physical model gives the combined estimate and bounds on its primary component. -/
theorem modelAssumptions_bridge (M : ModelAssumptions) {r₀ r x duration : ℝ}
    (h₀ : 0 < r₀) (hr : 0 < r) (hx : 0 ≤ x) (hd : 0 ≤ duration) :
    let rate := doseRate M.conversion M.flux r
    let dose := exposureDose (fun _ => shieldedRate rate (M.transmission x) M.scatter) duration
    dose = duration * doseRate M.conversion M.flux r₀ * (r₀ / r) ^ 2 *
      Real.exp (-(M.mu * x)) * buildupFactor M.scatter ∧
    0 ≤ duration * (rate * M.transmission x) ∧
    duration * (rate * M.transmission x) ≤ duration * rate ∧
    duration * (rate * M.transmission x) ≤ dose := by
  dsimp only
  have ht := transmission_bounds M.removal M.mu_nonneg hx
  have hi : 0 ≤ doseRate M.conversion M.flux r := by
    rw [doseRate, fluence_of_sphere_balance M.sphere_balance hr]
    exact mul_nonneg M.conversion_nonneg (div_nonneg M.source_nonneg (by positivity))
  refine ⟨time_distance_shielding M.sphere_balance h₀ hr M.removal hx _ _ _,
    mul_nonneg hd (mul_nonneg hi ht.1.le), ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hi ht.2) hd
  · rw [exposureDose_constant]
    exact mul_le_mul_of_nonneg_left (primaryRate_le_shieldedRate hi ht.1.le M.scatter_nonneg) hd

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨{
    source := 0
    source_nonneg := le_rfl
    flux := fun _ => 0
    sphere_balance := fun _ _ => zero_mul _
    mu := 0
    mu_nonneg := le_rfl
    transmission := fun _ => 1
    removal := ⟨rfl, fun x _ => by simpa using (hasDerivAt_const x (1 : ℝ)).hasDerivWithinAt⟩
    conversion := 1
    conversion_nonneg := zero_le_one
    scatter := 0
    scatter_nonneg := le_rfl }⟩

end ChemPaperLib.NuclearAndRadiochemistry.RadiationDoseShielding
