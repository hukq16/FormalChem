import ChemPaperLib.SpectroscopyAndPhotochemistry.RotationalSpectrum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Weak static fields in a rigid rotor

Work in a symmetry sector (fixed space and body projections in a symmetric
top) in which the reference energy is isolated from its coupled neighbours.
Use real direction-cosine matrix elements. A bookkeeping parameter multiplies
the prescribed field. The equations below match the first two powers in the
eigenvalue equation, in intermediate normalization. No convergence of the
perturbation series, in particular at a crossing, is asserted.
-/

namespace ChemPaperLib.SpectroscopyAndPhotochemistry.StarkEffect

noncomputable section

open scoped BigOperators Interval
open RotationalSpectrum

/-- Energies relative to the reference level are signed (neighbour minus
reference). The remaining block of the direction-cosine operator does not
affect the energy through second order. -/
structure Sector (n : ℕ) where
  gap : Fin n → ℝ
  diagonal : ℝ
  coupling : Fin n → ℝ
  block : Fin n → Fin n → ℝ

/-- Work against the induced dipole during quasistatic charging. -/
def inducedWork (alpha field : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..field, (-alpha) * x

theorem inducedWork_quadratic (alpha field : ℝ) :
    inducedWork alpha field = -alpha * field ^ 2 / 2 := by
  rw [inducedWork, intervalIntegral.integral_const_mul, integral_id]
  ring

/-- The centre component of the dipole-field operator acting on a state
with centre amplitude a and complementary amplitudes v. -/
def centre {n : ℕ} (s : Sector n) (mu field a : ℝ) (v : Fin n → ℝ) : ℝ :=
  -(mu * field) * (s.diagonal * a + ∑ i, s.coupling i * v i)

def side {n : ℕ} (s : Sector n) (mu field a : ℝ) (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  -(mu * field) * (s.coupling i * a + ∑ k, s.block i k * v k)

/-- Expand H psi = E psi with reference amplitude one, other amplitudes
t*u + t^2*v, and energy relative to the reference t*l + t^2*q.
The scalar induced work acts as the identity at order two. -/
structure EnergyJet {n : ℕ} (s : Sector n) (mu field alpha l q : ℝ) where
  u : Fin n → ℝ
  v : Fin n → ℝ
  firstCentre : centre s mu field 1 0 = l
  firstSide : ∀ i, s.gap i * u i + side s mu field 1 0 i = 0
  secondCentre : centre s mu field 0 u + inducedWork alpha field = q
  secondSide : ∀ i, s.gap i * v i + side s mu field 0 u i = l * u i

variable {n : ℕ} {s : Sector n} {mu F alpha l q : ℝ}

theorem energyJet_exists (s : Sector n) (h : ∀ i, s.gap i ≠ 0) (mu F alpha : ℝ) :
    ∃ l q, Nonempty (EnergyJet s mu F alpha l q) := by
  let u := fun i => -side s mu F 1 0 i / s.gap i
  let a := centre s mu F 1 0
  refine ⟨a, _, ⟨{ u := u, v := fun i => (a * u i - side s mu F 0 u i) / s.gap i,
                    firstCentre := rfl, secondCentre := rfl, firstSide := ?_, secondSide := ?_ }⟩⟩
  · intro i
    dsimp [u]
    field_simp [h i]
    ring
  · intro i
    field_simp [h i]
    ring

theorem firstOrder_diagonal (j : EnergyJet s mu F alpha l q) :
    l = -(mu * F) * s.diagonal := by
  simpa [centre] using j.firstCentre.symm

/-- Subleading coefficient of the monic Jacobi angular polynomial. In
(1-x^2)y'' + (b-a-(a+b+2)x)y', the leading monomial of degree d
feeds d*(b-a) into degree d-1. The two diagonal entries are
-k*(k+a+b+1) for k=d,d-1. Back substitution gives this coefficient. -/
def jacobiSubleading (a b d : ℝ) : ℝ :=
  d * (b - a) / ((d - 1) * (d + a + b) - d * (d + a + b + 1))

/-- After removing the endpoint factors of the rotor wavefunction, the
angular basis is Jacobi with a=abs(M-K), b=abs(M+K). In x*p_d the
coefficient of p_d is obtained by subtracting the monic p_(d+1) and
reading the next coefficient. Changing normalization preserves it. -/
def rotorDiagonal (J : ℕ) (K M : ℤ) : ℝ :=
  let a := |(M : ℝ) - K|
  let b := |(M : ℝ) + K|
  let d := (J : ℝ) - (a + b) / 2
  jacobiSubleading a b d - jacobiSubleading a b (d + 1)

theorem symmetricTop_linear {J : ℕ} (hJ : 0 < J) (K M : ℤ)
    (hd : s.diagonal = rotorDiagonal J K M) (j : EnergyJet s mu F alpha l q) :
    l = -(mu * F) * K * M / ((J : ℝ) * (J + 1)) := by
  let a := |(M : ℝ) - K|
  let b := |(M : ℝ) + K|
  let d := (J : ℝ) - (a + b) / 2
  have e (x : ℝ) : (x - 1) * (x + a + b) - x * (x + a + b + 1) =
      -(2 * x + a + b) := by ring
  have e₀ : 2*d+a+b = 2*J := by dsimp [d]; ring
  have e₁ : 2*(d+1)+a+b = 2*((J : ℝ)+1) := by dsimp [d]; ring
  have hsq : b^2 - a^2 = 4 * (M : ℝ) * K := by
    dsimp [a,b]
    rw [sq_abs, sq_abs]
    ring
  rw [firstOrder_diagonal j, hd]
  change -(mu*F) * (jacobiSubleading a b d - jacobiSubleading a b (d+1)) = _
  rw [jacobiSubleading, jacobiSubleading, e, e, e₀, e₁]
  dsimp [d]
  field_simp
  grind only

theorem linearRotor_firstOrder {J : ℕ} (M : ℤ)
    (hd : s.diagonal = rotorDiagonal J 0 M) (j : EnergyJet s mu F alpha l q) :
    l = 0 := by simp [firstOrder_diagonal j, hd, rotorDiagonal, jacobiSubleading]

theorem firstOrder_noDipole (j : EnergyJet s 0 F alpha l q) : l = 0 := by
  simp [firstOrder_diagonal j]

theorem mixingAmplitude (j : EnergyJet s mu F alpha l q) (i : Fin n) (h : s.gap i ≠ 0) :
    j.u i = mu * F * s.coupling i / s.gap i := by
  apply (eq_div_iff h).2
  have e := j.firstSide i
  simp [side] at e
  linarith [mul_comm (s.gap i) (j.u i)]

theorem secondOrder_spectralSum (j : EnergyJet s mu F alpha l q)
    (h : ∀ i, s.gap i ≠ 0) :
    q = -(mu ^ 2 * F ^ 2) * (∑ i, s.coupling i ^ 2 / s.gap i) -
      alpha * F ^ 2 / 2 := by
  rw [← j.secondCentre, centre, mul_zero, zero_add, inducedWork_quadratic]
  simp_rw [mixingAmplitude j _ (h _)]
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    ring
  · ring

theorem nonpolar_quadratic (j : EnergyJet s 0 F alpha l q) :
    l = 0 ∧ q = -alpha * F ^ 2 / 2 := by
  exact ⟨firstOrder_noDipole j, by simpa [centre, inducedWork_quadratic] using j.secondCentre.symm⟩

theorem nonpolar_response_nonzero_iff (j : EnergyJet s 0 F alpha l q) :
    q ≠ 0 ↔ alpha ≠ 0 ∧ F ≠ 0 := by
  rw [(nonpolar_quadratic j).2]
  simp

/-- Multiplication by x in the associated Legendre basis has coefficients
(J+1-M)/(2J+1) upward and (J+M)/(2J+1) downward. The product of the
forward and reverse entries is unchanged by normalizing the basis and
equals the squared entry in the orthonormal basis. -/
def upwardWeight (J M : ℝ) : ℝ :=
  ((J + 1 - M) / (2 * J + 1)) * ((J + 1 + M) / (2 * (J + 1) + 1))

private theorem upwardWeight_eq (J M : ℝ) :
    upwardWeight J M = ((J + 1)^2 - M^2) / ((2 * J + 1) * (2 * J + 3)) := by
  unfold upwardWeight
  rw [div_mul_div_comm, show 2 * (J + 1) + 1 = 2 * J + 3 by ring]
  congr 1
  ring

def linearSector (B : ℝ) (J : ℕ) (M : ℤ) : Sector 2 where
  gap := ![energy B (J - (1 : ℝ)) - energy B J, linePosition B J]
  diagonal := 0
  coupling := ![Real.sqrt (upwardWeight (J - (1 : ℝ)) M), Real.sqrt (upwardWeight J M)]
  block := 0

theorem rotor_signedGaps (B : ℝ) (J : ℕ) (M : ℤ) :
    (linearSector B J M).gap 0 = -2 * B * J ∧
    (linearSector B J M).gap 1 = 2 * B * (J + 1) := by
  constructor
  · change energy B _ - energy B _ = _
    unfold energy
    ring
  · exact linePosition_eq B J

theorem linearRotor_secondOrder {B : ℝ} (hB : 0 < B) {J : ℕ} (hJ : 0 < J)
    {M : ℤ} (hm : |(M : ℝ)| ≤ J)
    (j : EnergyJet (linearSector B J M) mu F 0 l q) :
    q = mu ^ 2 * F ^ 2 * ((J : ℝ) * (J + 1) - 3 * M ^ 2) /
      (2 * B * J * (J + 1) * (2 * J - 1) * (2 * J + 3)) := by
  have hj : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hd : 0 < 2 * (J : ℝ) - 1 := by linarith
  have hm2 : (M : ℝ) ^ 2 ≤ (J : ℝ) ^ 2 := by
    simpa using (sq_le_sq₀ (abs_nonneg (M : ℝ)) (by positivity : 0 ≤ (J : ℝ))).mpr hm
  have g := rotor_signedGaps B J M
  have hn : ∀ i, (linearSector B J M).gap i ≠ 0 := by
    intro i
    fin_cases i
    · change (linearSector B J M).gap 0 ≠ 0
      rw [g.1]
      positivity
    · change (linearSector B J M).gap 1 ≠ 0
      rw [g.2]
      positivity
  rw [secondOrder_spectralSum j hn, Fin.sum_univ_two, g.1, g.2]
  simp only [linearSector, Matrix.cons_val_zero, Matrix.cons_val_one,
    upwardWeight_eq]
  have e1 : (J : ℝ) - 1 + 1 = J := by ring
  have e2 : 2 * ((J : ℝ) - 1) + 1 = 2 * J - 1 := by ring
  have e3 : 2 * ((J : ℝ) - 1) + 3 = 2 * J + 1 := by ring
  rw [e1, e2, e3, Real.sq_sqrt (by positivity : 0 ≤ ((J : ℝ)^2 - M^2) /
    ((2*J-1)*(2*J+1))), Real.sq_sqrt (div_nonneg (by nlinarith) (by positivity))]
  simp only [div_div]
  field_simp [hd.ne']
  field_simp [show (J : ℝ) * 2 - 1 ≠ 0 by linarith]
  ring

theorem rotor_cancellation (B : ℝ) (hB : 0 < B)
    (j : EnergyJet (linearSector B 3 2) mu F 0 l q) : q = 0 := by
  have e := linearRotor_secondOrder hB (by decide : 0 < 3) (M := 2) (by norm_num) j
  norm_num at e
  exact e

/-- The ground state couples to J=1,M=0 only. -/
def groundSector (B : ℝ) : Sector 1 where
  gap := fun _ => linePosition B 0
  diagonal := 0
  coupling := fun _ => Real.sqrt (upwardWeight 0 0)
  block := 0

theorem groundRotor_quadratic {B : ℝ} (hB : 0 < B)
    (j : EnergyJet (groundSector B) mu F 0 l q) :
    q = -(mu ^ 2 * F ^ 2) / (6 * B) := by
  have h : ∀ i, (groundSector B).gap i ≠ 0 := by
    intro i
    exact (linePosition_pos hB le_rfl).ne'
  rw [secondOrder_spectralSum j h]
  simp [groundSector, linePosition_eq, upwardWeight_eq]
  field_simp
  ring

/-- Uniformly shrinking signed gaps, as when the rotational constant
decreases at fixed quantum numbers. -/
def scaleGaps (s : Sector n) (B : ℝ) : Sector n :=
  { s with gap := fun i => B * s.gap i }

/-- With fixed dipole and field, a nonzero net spectral sum diverges in
magnitude as the common gap scale tends to zero from above. This is a
statement about the perturbative term, not the exact eigenenergy. -/
theorem shrinkingGaps_unbounded (s : Sector n) (mu F : ℝ)
    (hgap : ∀ i, s.gap i ≠ 0) (hm : mu ≠ 0) (hf : F ≠ 0)
    (hs : (∑ i, s.coupling i ^ 2 / s.gap i) ≠ 0) (R : ℝ) :
    ∃ δ > (0 : ℝ), ∀ B, 0 < B → B < δ → ∀ l q,
      EnergyJet (scaleGaps s B) mu F 0 l q → R < |q| := by
  let A := -(mu ^ 2 * F ^ 2) * (∑ i, s.coupling i ^ 2 / s.gap i)
  have ha : 0 < |A| := abs_pos.mpr (mul_ne_zero (neg_ne_zero.mpr
    (mul_ne_zero (pow_ne_zero _ hm) (pow_ne_zero _ hf))) hs)
  refine ⟨|A| / (|R| + 1), by positivity, ?_⟩
  intro B hb hδ l q j
  have e := secondOrder_spectralSum j (fun i => mul_ne_zero hb.ne' (hgap i))
  simp only [scaleGaps, zero_mul, zero_div, sub_zero] at e
  simp_rw [mul_comm B (s.gap _), ← div_div] at e
  rw [← Finset.sum_div, ← mul_div_assoc] at e
  change q = A / B at e
  rw [e, abs_div, abs_of_pos hb]
  apply (lt_div_iff₀ hb).2
  have hh := (lt_div_iff₀ (by positivity)).1 hδ
  nlinarith [mul_nonneg (sub_nonneg.mpr (le_abs_self R)) hb.le]

structure ModelAssumptions where
  B : ℝ
  B_pos : 0 < B
  mu : ℝ
  polar : mu ≠ 0
  field : ℝ
  applied : field ≠ 0

private theorem modelAssumptions_inhabited : Nonempty ModelAssumptions :=
  ⟨⟨1, by norm_num, 1, by norm_num, 1, by norm_num⟩⟩

theorem modelAssumptions_bridge (a : ModelAssumptions) :
    ∃ l q, Nonempty (EnergyJet (groundSector a.B) a.mu a.field 0 l q) ∧ l = 0 ∧ q < 0 := by
  obtain ⟨l, q, ⟨j⟩⟩ := energyJet_exists (groundSector a.B)
    (fun _ => (linePosition_pos a.B_pos le_rfl).ne') a.mu a.field 0
  refine ⟨l, q, ⟨j⟩, by simp [firstOrder_diagonal j, groundSector], ?_⟩
  rw [groundRotor_quadratic a.B_pos j]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos (sq_pos_of_ne_zero a.polar)
    (sq_pos_of_ne_zero a.applied))) (mul_pos (by norm_num) a.B_pos)

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  modelAssumptions_inhabited

end ChemPaperLib.SpectroscopyAndPhotochemistry.StarkEffect
