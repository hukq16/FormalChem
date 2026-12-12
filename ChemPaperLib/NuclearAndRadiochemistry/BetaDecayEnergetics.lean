import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Beta decay and electron capture

Masses are rest energies (c = 1). Atomic bookkeeping neglects electronic
binding, vacancy energies and nuclear excitation. Neutrinos are massless.
An open channel has strictly positive available kinetic energy.

The endpoint energy balance uses the recoil at the endpoint. For a parent
at rest the two-body mass shell gives that recoil explicitly. Spectral means
below neglect recoil and Coulomb distortion. In scaled lepton momentum u,
the allowed phase space is proportional to u^2 du times the squared neutrino
energy. Linear and quadratic kinetic energy dispersions describe the
ultrarelativistic and nonrelativistic approximations, respectively.
-/

noncomputable section

namespace ChemPaperLib.NuclearAndRadiochemistry.BetaDecayEnergetics

/-- Neutral atom assembled from a nucleus and its electrons. -/
def atom (nucleus electron : ℝ) (charge : ℕ) : ℝ :=
  nucleus + charge * electron

/-- Rest energy released from the initial and final massive particles. -/
def release (initial final : ℝ) : ℝ := initial - final

theorem betaMinus_atomic (p d m : ℝ) (z : ℕ) :
    release p (d + m) = atom p m z - atom d m (z + 1) := by
  simp [release, atom, Nat.cast_add]
  ring

theorem betaPlus_atomic (p d m : ℝ) (z : ℕ) :
    release p (d + m) = atom p m (z + 1) - atom d m z - 2 * m := by
  simp [release, atom, Nat.cast_add]
  ring

theorem capture_atomic (p d m : ℝ) (z : ℕ) :
    release (p + m) d = atom p m (z + 1) - atom d m z := by
  simp [release, atom, Nat.cast_add]
  ring

theorem betaMinus_open_iff (p d m : ℝ) (z : ℕ) :
    0 < release p (d + m) ↔ atom d m (z + 1) < atom p m z := by
  rw [betaMinus_atomic p d m z, sub_pos]

theorem capture_open_iff (p d m : ℝ) (z : ℕ) :
    0 < release (p + m) d ↔ atom d m z < atom p m (z + 1) := by
  rw [capture_atomic p d m z, sub_pos]

theorem betaPlus_open_iff (p d m : ℝ) (z : ℕ) :
    0 < release p (d + m) ↔ 2 * m < atom p m (z + 1) - atom d m z := by
  rw [betaPlus_atomic p d m z, sub_pos]

theorem capture_only_iff (p d m : ℝ) (z : ℕ) :
    (0 < release (p + m) d ∧ ¬ 0 < release p (d + m)) ↔
      atom p m (z + 1) - atom d m z ∈ Set.Ioc 0 (2 * m) := by
  rw [capture_atomic p d m z, betaPlus_open_iff p d m z, not_lt]
  rfl

theorem betaPlus_implies_capture {p d m : ℝ} (hm : 0 < m)
    (hp : 0 < release p (d + m)) : 0 < release (p + m) d := by
  unfold release at *
  linarith

/-- Energy allocations with a specified daughter recoil and a massless neutrino. -/
def energiesAtRecoil (q recoil : ℝ) : Set ℝ :=
  {t | 0 ≤ t ∧ ∃ nu : ℝ, 0 ≤ nu ∧ t + nu + recoil = q}

theorem energiesAtRecoil_interval (q recoil : ℝ) :
    energiesAtRecoil q recoil = Set.Icc 0 (q - recoil) := by
  ext t
  constructor
  · rintro ⟨ht, nu, hn, h⟩
    exact ⟨ht, by linarith⟩
  · rintro ⟨ht, hu⟩
    exact ⟨ht, q - recoil - t, by linarith, by ring⟩

theorem endpoint_at_recoil {q recoil : ℝ} (hr : recoil ≤ q) :
    IsGreatest (energiesAtRecoil q recoil) (q - recoil) := by
  rw [energiesAtRecoil_interval]
  exact ⟨⟨sub_nonneg.mpr hr, le_rfl⟩, fun _ h => h.2⟩

/-- In the parent rest frame the unobserved daughter-neutrino system has
nonnegative energy and invariant mass at least the daughter mass. The
subtracted momentum squared follows from the charged lepton mass shell. -/
def restFrameEnergies (p d m : ℝ) : Set ℝ :=
  {t | 0 ≤ t ∧ 0 ≤ p - (m + t) ∧
    d^2 ≤ (p - (m + t))^2 - ((m + t)^2 - m^2)}

/-- The largest kinetic energy saturates the daughter mass shell, so the
neutrino can have zero energy there. The recoil is q*(q+2*m)/(2*p). -/
theorem endpoint_recoil_mass_shell {p d m : ℝ} (hp : 0 < p) (hd : 0 ≤ d)
    (hm : 0 ≤ m) (hq : d + m ≤ p) :
    let q := release p (d + m)
    let r := q * (q + 2 * m) / (2 * p)
    IsGreatest (restFrameEnergies p d m) (q - r) ∧
      (d + r)^2 - d^2 = (m + (q - r))^2 - m^2 := by
  let q := release p (d + m)
  let r := q * (q + 2 * m) / (2 * p)
  change IsGreatest (restFrameEnergies p d m) (q - r) ∧ _
  have balance : q = p - (d + m) := rfl
  have q0 : 0 ≤ q := by linarith
  have r0 : 0 ≤ r := by dsimp only [r]; positivity
  have eqr : r * (2 * p) = q * (q + 2 * m) := by
    exact div_mul_cancel₀ _ (by positivity)
  have nonneg : 0 ≤ (q - r) * (2 * p) := by
    nlinarith only [eqr, mul_nonneg q0 (show 0 ≤ 2*p - q - 2*m by linarith)]
  have shell : (d + r)^2 - d^2 = (m + (q - r))^2 - m^2 := by
    rw [balance] at eqr ⊢
    nlinarith only [eqr]
  refine ⟨⟨⟨nonneg_of_mul_nonneg_left nonneg (by positivity : 0 < 2*p), ?_, ?_⟩, ?_⟩, shell⟩
  · linarith
  · rw [show p - (m + (q - r)) = d + r by linarith]
    linarith only [shell]
  · rintro t ⟨_, _, ht⟩
    apply le_of_mul_le_mul_right (a := 2*p) _ (by positivity)
    rw [balance] at eqr ⊢
    nlinarith only [ht, eqr]

/-- Expectation of kinetic energy in the dimensionless momentum variable. -/
def meanEnergy (kinetic density : ℝ → ℝ) : ℝ :=
  (∫ u in (0:ℝ)..1, kinetic u * density u) / (∫ u in (0:ℝ)..1, density u)

/-- Scaling kinetic energies at fixed normalized spectral shape scales their mean. -/
theorem meanEnergy_fixed_shape (e : ℝ) (fraction density : ℝ → ℝ) :
    meanEnergy (fun u => e * fraction u) density = e * meanEnergy fraction density := by
  simp only [meanEnergy, mul_assoc, intervalIntegral.integral_const_mul]
  ring

/-- With kinetic fraction u^n the neutrino carries fraction 1-u^n.
The constant a absorbs momentum and energy scales and the matrix element. -/
def phaseWeight (n : ℕ) (a u : ℝ) : ℝ := a * (u^2 * (1 - u^n)^2)

private theorem phaseMoment (k n : ℕ) :
    (∫ u in (0:ℝ)..1, u^k * (1 - u^n)^2) =
      1 / ((k : ℝ) + 1) - 2 / ((k : ℝ) + n + 1) +
      1 / ((k : ℝ) + n + n + 1) := by
  have expand (u : ℝ) : u^k * (1 - u^n)^2 =
      (u^k - 2 * u^(k+n)) + u^(k+n+n) := by simp only [pow_add]; ring
  simp_rw [expand]
  have hi (j : ℕ) : IntervalIntegrable (fun u : ℝ => u^j)
      MeasureTheory.volume 0 1 := (continuous_id.pow j).intervalIntegrable ..
  rw [intervalIntegral.integral_add ((hi k).sub ((hi (k+n)).const_mul 2)) (hi _),
    intervalIntegral.integral_sub (hi k) ((hi (k+n)).const_mul 2),
    intervalIntegral.integral_const_mul]
  simp [integral_pow, div_eq_mul_inv]

private theorem phaseMean {a : ℝ} (ha : 0 < a) (e : ℝ) (n : ℕ) :
    meanEnergy (fun u => e * u^n) (phaseWeight n a) =
      e * ((∫ u in (0:ℝ)..1, u^(n+2) * (1-u^n)^2) /
        (∫ u in (0:ℝ)..1, u^2 * (1-u^n)^2)) := by
  rw [meanEnergy_fixed_shape]
  unfold meanEnergy phaseWeight
  have factor (u : ℝ) : u^n * (a * (u^2 * (1-u^n)^2)) =
      a * (u^(n+2) * (1-u^n)^2) := by rw [pow_add]; ring
  simp_rw [factor]
  simp only [intervalIntegral.integral_const_mul, mul_div_mul_left _ _ ha.ne']

theorem ultrarelativistic_mean {a : ℝ} (ha : 0 < a) (e : ℝ) :
    meanEnergy (fun u => e * u^1) (phaseWeight 1 a) = e / 2 := by
  rw [phaseMean ha, phaseMoment, phaseMoment]
  norm_num
  ring

theorem nonrelativistic_mean {a : ℝ} (ha : 0 < a) (e : ℝ) :
    meanEnergy (fun u => e * u^2) (phaseWeight 2 a) = e / 3 := by
  rw [phaseMean ha, phaseMoment, phaseMoment]
  norm_num
  ring

theorem no_common_mean_fraction {e a : ℝ} (he : 0 < e) (ha : 0 < a) :
    ¬ ∃ c : ℝ, meanEnergy (fun u => e * u^1) (phaseWeight 1 a) = c * e ∧
      meanEnergy (fun u => e * u^2) (phaseWeight 2 a) = c * e := by
  rw [ultrarelativistic_mean ha, nonrelativistic_mean ha]
  rintro ⟨c, h₁, h₂⟩
  linarith

/-- Conditions for a positive-energy positron branch and nonzero spectral weight. -/
structure ModelAssumptions (p d m a : ℝ) : Prop where
  electron_pos : 0 < m
  parent_above_rest : d + m < p
  strength_pos : 0 < a

private theorem assumptions_witness : ModelAssumptions 5 2 1 1 :=
  ⟨by norm_num, by norm_num, by norm_num⟩

theorem modelAssumptions_bridge {p d m a : ℝ} (h : ModelAssumptions p d m a) :
    let q := release p (d + m)
    0 < q ∧ q < release (p + m) d ∧
      meanEnergy (fun u => q * u^1) (phaseWeight 1 a) = q / 2 ∧
      meanEnergy (fun u => q * u^2) (phaseWeight 2 a) = q / 3 := by
  dsimp only
  exact ⟨sub_pos.mpr h.parent_above_rest, by unfold release; linarith [h.electron_pos],
    ultrarelativistic_mean h.strength_pos _, nonrelativistic_mean h.strength_pos _⟩

end ChemPaperLib.NuclearAndRadiochemistry.BetaDecayEnergetics

end

namespace ChemPaperLib.NuclearAndRadiochemistry.BetaDecayEnergetics

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions 5 2 1 1) :=
  ⟨assumptions_witness⟩

end ChemPaperLib.NuclearAndRadiochemistry.BetaDecayEnergetics
