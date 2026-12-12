import ChemPaperLib.SpectroscopyAndPhotochemistry.ZeemanEffect
import ChemPaperLib.QuantumChemistry.WignerEckart

/-!
# Hyperfine structure of a single nucleus

Angular momenta use units of ℏ. Natural-number labels are twice the physical
spin. Each Clebsch–Gordan channel contributes one multiplet of dimension 2F+1.

## ModelAssumptions

The first-order effective Hamiltonian has a magnetic dipole constant A and an
electric quadrupole constant B. The quadrupole formula applies for I,J ≥ 1.
In a weak magnetic field the electronic moment has factor gJ and the nuclear
Zeeman moment is neglected. The constants are inputs. No second-order energy
correction is computed. The electric dipole is an electronic rank-one tensor
with the identity action on the nuclear factor.

Reference: C. H. Townes and A. L. Schawlow, *Microwave Spectroscopy* (1955), Ch. 8.
-/

namespace ChemPaperLib.SpectroscopyAndPhotochemistry.HyperfineStructure

noncomputable section

open Finset Matrix
open ChemPaperLib.QuantumChemistry ClebschGordan
open scoped Kronecker ComplexConjugate

/-- Parameters of one weak-field first-order hyperfine multiplet. -/
structure ModelAssumptions where
  twoJ : ℕ
  twoI : ℕ
  A : ℝ
  B : ℝ
  gJ : ℝ

private def ladder (j i : ℕ) : ℕ ↪ ℕ where
  toFun k := Nat.dist j i + 2 * k
  inj' := by intro k l h; dsimp at h; omega

private theorem ladder_apply (j i k : ℕ) : ladder j i k = Nat.dist j i + 2*k := rfl

/-- All doubled total spins, enumerated from |2J−2I| in steps of two. -/
def allowedTwoF (j i : ℕ) : Finset ℕ := (range (min j i + 1)).map (ladder j i)

theorem mem_allowedTwoF (j i f : ℕ) :
    f ∈ allowedTwoF j i ↔ ∃ k ≤ min j i, f = Nat.dist j i + 2 * k := by
  simp [allowedTwoF, ladder_apply, eq_comm]

theorem card_allowedTwoF (j i : ℕ) : (allowedTwoF j i).card = min j i + 1 := by
  simp [allowedTwoF]

/-- The enumerated labels are precisely the spins of the orthogonal CG multiplets. -/
theorem allowed_iff_channel (j i f : ℕ) :
    f ∈ allowedTwoF j i ↔ ∃ r : Channel j i, spin j i r = f := by
  rw [mem_allowedTwoF]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨(⟨k, by omega⟩ : Channel j i).rev, admissible_spin j i _⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r.rev.val, Nat.le_of_lt_succ r.rev.isLt, by
      simpa only [Fin.rev_rev, Nat.dist] using admissible_spin j i r.rev⟩

/-- Counting all magnetic substates recovers the product-space dimension. -/
theorem dimension_sum (j i : ℕ) :
    ∑ f ∈ allowedTwoF j i, (f + 1) = (j + 1) * (i + 1) := by
  rw [allowedTwoF, sum_map, ← Fin.sum_univ_eq_sum_range]
  exact dimension_identity j i

/-- A physical coupled ket for each allowed total spin and magnetic sublevel. -/
theorem coupled_multiplets (j i : ℕ) :
    DirectSum.IsInternal (tensorMultiplet (a := j) (b := i)) ∧
    ∀ f ∈ allowedTwoF j i, ∃ r : Channel j i, spin j i r = f ∧
      Module.finrank ℂ (multiplet r) = f + 1 ∧
      ∀ m : Level (spin j i r), AngularMomentum.casimir (X j i) (Y j i) (Z j i)
        (coupledBasis j i ⟨r,m⟩) = (casimirValue f : ℂ) • coupledBasis j i ⟨r,m⟩ := by
  refine ⟨(tensor_product_decomposition j i).1, ?_⟩
  intro f hf
  obtain ⟨r,rfl⟩ := (allowed_iff_channel j i f).mp hf
  exact ⟨r, rfl, multiplet_dimension r, fun m => coupled_casimir ⟨r,m⟩⟩

/-- F(F+1) − J(J+1) − I(I+1). -/
def casimirFactor (j i f : ℕ) : ℝ := casimirValue f - casimirValue j - casimirValue i

def dipoleEnergy (A : ℝ) (j i f : ℕ) : ℝ := A / 2 * casimirFactor j i f

/-- Difference between successive levels, indexed by the lower doubled spin. -/
theorem lande_interval (A : ℝ) (j i f : ℕ) :
    dipoleEnergy A j i (f+2) - dipoleEnergy A j i f = A * ((f+2 : ℝ)/2) := by
  unfold dipoleEnergy casimirFactor casimirValue
  push_cast
  ring

theorem lande_interval_ratio {A : ℝ} (hA : A ≠ 0) (j i f g : ℕ) :
    (dipoleEnergy A j i (f+2) - dipoleEnergy A j i f) /
      (dipoleEnergy A j i (g+2) - dipoleEnergy A j i g) = (f+2 : ℝ)/(g+2) := by
  rw [lande_interval, lande_interval]
  field_simp [hA]

/-- Denominator 2I(2I−1)J(2J−1) in doubled-spin coordinates. -/
def quadrupoleDenom (j i : ℕ) : ℝ :=
  2 * (i/2 : ℝ) * (i-1) * (j/2) * (j-1)

/-- First-order quadrupole displacement, with domain I,J ≥ 1. -/
def quadrupoleEnergy (B : ℝ) (j i f : ℕ) (_hj : 2 ≤ j) (_hi : 2 ≤ i) : ℝ :=
  let K := casimirFactor j i f
  B * (3/4 * K * (K+1) - casimirValue i * casimirValue j) / quadrupoleDenom j i

/-- Dipole and quadrupole terms of the first-order energy. -/
def firstOrderEnergy (M : ModelAssumptions) (f : ℕ) (hj : 2 ≤ M.twoJ) (hi : 2 ≤ M.twoI) : ℝ :=
  dipoleEnergy M.A M.twoJ M.twoI f + quadrupoleEnergy M.B M.twoJ M.twoI f hj hi

private theorem denominator_pos {j i : ℕ} (hj : 2 ≤ j) (hi : 2 ≤ i) : 0 < quadrupoleDenom j i := by
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hi' : (2 : ℝ) ≤ i := by exact_mod_cast hi
  unfold quadrupoleDenom
  have : 0 < (i : ℝ) - 1 := by linarith
  have : 0 < (j : ℝ) - 1 := by linarith
  positivity

/-- Dividing each interval by its upper F exposes the quadrupole term quadratic in F. -/
theorem normalized_interval (M : ModelAssumptions) (f : ℕ) (hj : 2 ≤ M.twoJ) (hi : 2 ≤ M.twoI) :
    let F := (f+2 : ℝ)/2
    (firstOrderEnergy M (f+2) hj hi - firstOrderEnergy M f hj hi) / F =
      M.A + 3*M.B * (2*F^2+1-2*(casimirValue M.twoJ + casimirValue M.twoI)) /
        (2*quadrupoleDenom M.twoJ M.twoI) := by
  have hd := (denominator_pos hj hi).ne'
  dsimp only
  unfold firstOrderEnergy quadrupoleEnergy dipoleEnergy casimirFactor casimirValue
  push_cast
  field_simp
  ring

/-- With nonzero B any two distinct adjacent intervals have different energy per upper F.
The cross-multiplied comparison remains valid even when a total interval vanishes. -/
theorem quadrupole_breaks_interval_rule (M : ModelAssumptions) (hj : 2 ≤ M.twoJ) (hi : 2 ≤ M.twoI)
    (hB : M.B ≠ 0) {f g : ℕ} (hfg : f ≠ g) :
    (firstOrderEnergy M (f+2) hj hi - firstOrderEnergy M f hj hi) * (g+2 : ℝ) ≠
      (firstOrderEnergy M (g+2) hj hi - firstOrderEnergy M g hj hi) * (f+2 : ℝ) := by
  intro h
  have cmp : (firstOrderEnergy M (f+2) hj hi - firstOrderEnergy M f hj hi) / ((f+2 : ℝ)/2) =
      (firstOrderEnergy M (g+2) hj hi - firstOrderEnergy M g hj hi) / ((g+2 : ℝ)/2) := by
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    linear_combination h/2
  rw [normalized_interval, normalized_interval, add_right_inj] at cmp
  have hd := (denominator_pos hj hi).ne'
  field_simp at cmp
  have hs : ((f : ℝ)+2)^2 = ((g : ℝ)+2)^2 := by linarith only [cmp]
  have eq := (sq_eq_sq₀ (by positivity) (by positivity)).mp hs
  exact hfg (Nat.cast_injective (R := ℝ) (add_right_cancel eq))

/-- Discrete antiderivative of (2F+1) times a quadratic in F(F+1). -/
private def primitive (a b c t : ℝ) : ℝ :=
  a * (t^3 - t)^2 / 3 + b * (t^4 - t^2) / 2 + c * t^2

private theorem ladder_integral (a b c d : ℝ) (n : ℕ) :
    (∑ k ∈ range n, let t := d + k
                    let x := t*(t+1)
                    (2*t+1) * (a*x^2 + b*x + c)) =
      primitive a b c (d+n) - primitive a b c d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    unfold primitive
    push_cast
    ring

/-- First two Casimir moments on a complete coupled ladder. -/
private theorem sum_quadratic (j i : ℕ) (a b c : ℝ) :
    let s := casimirValue j + casimirValue i
    (∑ f ∈ allowedTwoF j i, (f+1 : ℝ) * (a*(casimirValue f)^2 + b*casimirValue f + c)) =
      (j+1 : ℝ)*(i+1) * (a*(s^2 + 4/3*casimirValue j*casimirValue i) + b*s + c) := by
  dsimp only
  let d : ℝ := (Nat.dist j i : ℝ)/2
  rw [allowedTwoF, sum_map]
  trans primitive a b c (d + ↑(min j i + 1)) - primitive a b c d
  · rw [← ladder_integral]
    apply sum_congr rfl
    intro k _
    simp [ladder_apply, d, casimirValue]
    ring
  · unfold primitive d casimirValue Nat.dist
    rcases le_total j i with h | h
    · rw [min_eq_left h, Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]
      push_cast
      ring
    · rw [min_eq_right h, Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]
      push_cast
      ring

theorem dipole_center_of_gravity (A : ℝ) (j i : ℕ) :
    ∑ f ∈ allowedTwoF j i, (f+1 : ℝ) * dipoleEnergy A j i f = 0 := by
  convert sum_quadratic j i 0 (A/2) (-(A/2)*(casimirValue j + casimirValue i)) using 1
  · apply sum_congr rfl
    intro f _
    unfold dipoleEnergy casimirFactor
    ring
  · ring

theorem quadrupole_center_of_gravity (B : ℝ) (j i : ℕ) (hj : 2 ≤ j) (hi : 2 ≤ i) :
    ∑ f ∈ allowedTwoF j i, (f+1 : ℝ) * quadrupoleEnergy B j i f hj hi = 0 := by
  let s := casimirValue j + casimirValue i
  let u := B / quadrupoleDenom j i
  convert sum_quadratic j i (u*3/4) (u*3/4*(1-2*s))
    (u*(3/4*s*(s-1) - casimirValue j*casimirValue i)) using 1
  · apply sum_congr rfl
    intro f _
    unfold quadrupoleEnergy casimirFactor s u
    ring
  · unfold s
    ring

/-- Angular momentum matrices in the Cartesian order x,y,z. -/
def axes (n : ℕ) : Fin 3 → Matrix (Level n) (Level n) ℂ := ![xAxis n, yAxis n, zAxis n]

/-- Electronic and nuclear spin in the tensor-product basis. -/
def electronicSpin (j i : ℕ) (a : Fin 3) : Matrix (ProductIndex j i) (ProductIndex j i) ℂ :=
  axes j a ⊗ₖ 1

def nuclearSpin (j i : ℕ) (a : Fin 3) : Matrix (ProductIndex j i) (ProductIndex j i) ℂ :=
  1 ⊗ₖ axes i a

open TermSymbols (operatorDot)

theorem spins_commute (j i : ℕ) (a b : Fin 3) :
    Commute (electronicSpin j i a) (nuclearSpin j i b) := by
  simp [Commute, SemiconjBy, electronicSpin, nuclearSpin, ← mul_kronecker_mul]

theorem total_casimir_expansion (j i : ℕ) :
    let J := electronicSpin j i
    let I := nuclearSpin j i
    operatorDot (J+I) (J+I) = operatorDot J J + operatorDot I I +
      (2 : ℂ) • operatorDot J I := by
  simpa [two_smul] using TermSymbols.totalCasimir_expansion
    (electronicSpin j i) (nuclearSpin j i) (fun a => spins_commute j i a a)

theorem spin_dot_from_casimirs (j i : ℕ) :
    let J := electronicSpin j i
    let I := nuclearSpin j i
    operatorDot J I = (1/2 : ℂ) •
      (operatorDot (J+I) (J+I) - operatorDot J J - operatorDot I I) := by
  dsimp only
  rw [total_casimir_expansion]
  module

private theorem axes_squared (n : ℕ) :
    operatorDot (axes n) (axes n) = (casimirValue n : ℂ) • 1 := by
  let E := plus n
  let D := minus n
  let H := zAxis n
  have xy : xAxis n * xAxis n + yAxis n * yAxis n = (1/2 : ℂ) • (E*D+D*E) := by
    change ((1/2 : ℂ) • (E+D)) * _ + ((-Complex.I/2 : ℂ) • (E-D)) * _ = _
    change ((1/2 : ℂ) • (E+D)) * ((1/2 : ℂ) • (E+D)) +
      ((-Complex.I/2 : ℂ) • (E-D)) * ((-Complex.I/2 : ℂ) • (E-D)) = _
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      add_mul, mul_add, sub_mul, mul_sub]
    match_scalars <;> ring_nf <;> norm_num [Complex.I_sq]
  have comm : E*D-D*E = H+H := by
    have h := AngularMomentum.ladder_commutator (spin_cartesian n)
    have er : AngularMomentum.raising (xAxis n) (yAxis n) = E := by
      change (1/2 : ℂ) • (E+D) + Complex.I • ((-Complex.I/2 : ℂ) • (E-D)) = E
      simp only [smul_smul, smul_add, smul_sub]
      match_scalars <;> ring_nf <;> norm_num [Complex.I_sq]
    have dr : AngularMomentum.lowering (xAxis n) (yAxis n) = D := by
      change (1/2 : ℂ) • (E+D) - Complex.I • ((-Complex.I/2 : ℂ) • (E-D)) = D
      simp only [smul_smul, smul_add, smul_sub]
      match_scalars <;> ring_nf <;> norm_num [Complex.I_sq]
    rw [er, dr] at h
    exact h
  have diag : E*D + H*H - H = (casimirValue n : ℂ) • 1 := by
    ext u v : 1
    have prod : (E*D) u v = if u = v then (amplitude n u : ℂ)^2 else 0 := by
      simp [E, D, Matrix.mul_apply, minus, plus, ite_mul, conjTranspose_apply, sq,
        eq_comm]
      split_ifs with h <;> simp_all
    simp only [Matrix.sub_apply, Matrix.add_apply, prod, H, zAxis, diagonal_mul, diagonal_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs with h
    · subst v
      have hu : (u.val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ u.isLt
      have hs := Real.sq_sqrt (mul_nonneg (by positivity : 0 ≤ (u.val : ℝ)+1) (sub_nonneg.mpr hu))
      simp only [mul_one, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        ← Complex.ofReal_add, ← Complex.ofReal_sub, Complex.ofReal_inj]
      unfold amplitude ladderFactor
      rw [hs]
      unfold weight casimirValue
      ring
    · simp
  simp only [operatorDot, Fin.sum_univ_three, axes, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, xy]
  change (1/2 : ℂ) • (E*D+D*E) + H*H = _
  linear_combination (norm := module) diag - (1/2 : ℂ) • comm

private theorem factor_squares (j i : ℕ) :
    operatorDot (electronicSpin j i) (electronicSpin j i) = (casimirValue j : ℂ) • 1 ∧
    operatorDot (nuclearSpin j i) (nuclearSpin j i) = (casimirValue i : ℂ) • 1 := by
  constructor
  · simpa [operatorDot, electronicSpin, ← mul_kronecker_mul, Fin.sum_univ_three,
      add_kronecker, smul_kronecker, one_kronecker_one] using
      congrArg (fun A : Matrix (Level j) (Level j) ℂ => A ⊗ₖ (1 : Matrix (Level i) (Level i) ℂ))
        (axes_squared j)
  · simpa [operatorDot, nuclearSpin, ← mul_kronecker_mul, Fin.sum_univ_three,
      kronecker_add, kronecker_smul, one_kronecker_one] using
      congrArg (fun A : Matrix (Level i) (Level i) ℂ => (1 : Matrix (Level j) (Level j) ℂ) ⊗ₖ A)
        (axes_squared i)

private theorem total_squared (j i : ℕ) :
    let F := electronicSpin j i + nuclearSpin j i
    (operatorDot F F).toEuclideanLin = AngularMomentum.casimir (X j i) (Y j i) (Z j i) := by
  dsimp only
  let e := toLpLinAlgEquiv (n := ProductIndex j i) (R := ℂ) 2
  change e _ = _
  rw [operatorDot, Fin.sum_univ_three]
  change e (total (xAxis j) (xAxis i) * _ + total (yAxis j) (yAxis i) * _ +
    total (zAxis j) (zAxis i) * _) = _
  rw [map_add, map_add, map_mul, map_mul, map_mul]
  rfl

private theorem scalar_action {j i : ℕ} (c : ℂ) (v : Space j i) :
    (c • (1 : Matrix (ProductIndex j i) (ProductIndex j i) ℂ)).toEuclideanLin v = c • v := by
  let e := toLpLinAlgEquiv (n := ProductIndex j i) (R := ℂ) 2
  change (e (c • 1)) v = _
  rw [map_smul, map_one]
  rfl

/-- The scalar interaction acts diagonally on every normalized coupled ket. -/
theorem spin_dot_eigenvalue {j i : ℕ} (q : CoupledIndex j i) :
    (operatorDot (electronicSpin j i) (nuclearSpin j i)).toEuclideanLin (coupledBasis j i q) =
      ((casimirFactor j i (spin j i q.1) / 2 : ℝ) : ℂ) • coupledBasis j i q := by
  rw [spin_dot_from_casimirs, (factor_squares j i).1, (factor_squares j i).2]
  rw [map_smul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply, map_sub, LinearMap.sub_apply,
    total_squared, coupled_casimir, scalar_action, scalar_action]
  simp only [casimirFactor, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_ofNat]
  module

theorem dipole_hamiltonian_eigenvalue (M : ModelAssumptions) (q : CoupledIndex M.twoJ M.twoI) :
    let J := electronicSpin M.twoJ M.twoI
    let I := nuclearSpin M.twoJ M.twoI
    let v := coupledBasis M.twoJ M.twoI q
    (M.A : ℂ) • (operatorDot J I).toEuclideanLin v =
      (dipoleEnergy M.A M.twoJ M.twoI (spin _ _ q.1) : ℂ) • v := by
  dsimp only
  rw [spin_dot_eigenvalue, smul_smul]
  congr 1
  unfold dipoleEnergy
  push_cast
  ring

/-- Electronic projection coefficient in the F multiplet, omitting the nuclear magneton term. -/
def hyperfineLande (gJ : ℝ) (j i f : ℕ) : ℝ :=
  gJ * (casimirValue f + casimirValue j - casimirValue i) / (2 * casimirValue f)

/-- The factor is obtained by contracting the electronic moment with F on the coupled ket. -/
theorem hyperfine_lande_projection (M : ModelAssumptions) (q : CoupledIndex M.twoJ M.twoI)
    (hf : 0 < spin _ _ q.1) :
    let j := M.twoJ
    let i := M.twoI
    let f := spin j i q.1
    let J := electronicSpin j i
    let F := J + nuclearSpin j i
    let v := coupledBasis j i q
    (M.gJ : ℂ) • (operatorDot J F).toEuclideanLin v =
      ((hyperfineLande M.gJ j i f * casimirValue f : ℝ) : ℂ) • v := by
  dsimp only
  have dist (U V W : Fin 3 → Matrix (ProductIndex M.twoJ M.twoI) (ProductIndex M.twoJ M.twoI) ℂ) :
      operatorDot U (V+W) = operatorDot U V + operatorDot U W := by
    simp [operatorDot, mul_add, sum_add_distrib]
  rw [dist, map_add, LinearMap.add_apply, spin_dot_eigenvalue, (factor_squares _ _).1, scalar_action]
  have hn : casimirValue (spin _ _ q.1) ≠ 0 := by unfold casimirValue; positivity
  rw [show hyperfineLande M.gJ M.twoJ M.twoI (spin _ _ q.1) * casimirValue (spin _ _ q.1) =
    M.gJ * (casimirValue (spin _ _ q.1) + casimirValue M.twoJ - casimirValue M.twoI) / 2 by
      unfold hyperfineLande; field_simp [hn]]
  simp only [casimirFactor, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_ofNat]
  module

/-- Actual adjacent magnetic sublevels and their common weak-field energy spacing. -/
theorem weak_field_spacing (M : ModelAssumptions) {f : ℕ} (hf : f ∈ allowedTwoF M.twoJ M.twoI)
    (hpos : 0 < f) (muB field : ℝ) {m : ℤ} (hm : m ∈ ZeemanEffect.magneticTwoM f)
    (hlt : m < f) :
    let g := hyperfineLande M.gJ M.twoJ M.twoI f
    (∃ r : Channel M.twoJ M.twoI, spin _ _ r = f) ∧ casimirValue f ≠ 0 ∧
    m+2 ∈ ZeemanEffect.magneticTwoM f ∧
    ZeemanEffect.energyShift g muB field (m+2) - ZeemanEffect.energyShift g muB field m =
      g * muB * field := by
  have bounds := (ZeemanEffect.mem_magneticTwoM f m).mp hm
  exact ⟨(allowed_iff_channel _ _ _).mp hf, by unfold casimirValue; positivity,
    (ZeemanEffect.mem_magneticTwoM _ _).mpr (by omega), ZeemanEffect.adjacent_spacing _ _ _ _⟩

section ElectricDipole

open AngularMomentum WignerEckart Complex
open scoped InnerProductSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {j i u : ℕ}

/-- The same rectangular electronic matrix on each nuclear magnetic state. -/
def liftElectronic (i : ℕ) (D : Matrix (Level u) (Level j) ℂ) :
    Matrix (ProductIndex u i) (ProductIndex j i) ℂ := D ⊗ₖ 1

/-- The electronic transition intertwines every nuclear observable, including all three axes. -/
theorem nuclear_intertwining (D : Matrix (Level u) (Level j) ℂ) (N : Matrix (Level i) (Level i) ℂ) :
    ((1 : Matrix (Level u) (Level u) ℂ) ⊗ₖ N) * liftElectronic i D =
      liftElectronic i D * ((1 : Matrix (Level j) (Level j) ℂ) ⊗ₖ N) := by
  simp [liftElectronic, ← mul_kronecker_mul]

/-- Nuclear labels across a collection of spin sectors. -/
abbrev NuclearLabel := (n : ℕ) × Level n

/-- Matrix element of the spectator identity between arbitrary nuclear spin sectors. -/
def uncoupledDipole (D : Matrix (Level u) (Level j) ℂ) (y : Level u) (x : Level j)
    (v w : NuclearLabel) : ℂ := D y x * (if v = w then 1 else 0)

theorem uncoupled_fixed_sector (D : Matrix (Level u) (Level j) ℂ)
    (y : Level u) (x : Level j) (v w : Level i) :
    uncoupledDipole D y x ⟨i,v⟩ ⟨i,w⟩ = liftElectronic i D (y,v) (x,w) := by
  simp [uncoupledDipole, liftElectronic, Matrix.one_apply]

theorem nuclear_selection (D : Matrix (Level u) (Level j) ℂ) (y : Level u) (x : Level j)
    (v w : NuclearLabel) (h : uncoupledDipole D y x v w ≠ 0) :
    v.1 = w.1 ∧ weight v.1 v.2 = weight w.1 w.2 := by
  by_cases e : v = w
  · subst w
    exact ⟨rfl,rfl⟩
  · simp [uncoupledDipole, e] at h

/-- Columns of the CG change of basis for a single multiplet. -/
def channelColumns (r : Channel j i) : Matrix (ProductIndex j i) (Level (spin j i r)) ℂ :=
  fun p m => coupledBasis j i ⟨r,m⟩ p

private theorem ket_normalized (r : Channel j i) (m : Level (spin j i r)) :
    coupledBasis j i ⟨r,m⟩ = NormedSpace.normalize (descendant r m.val) := by
  ext p
  simpa only [descendant, cg_overlap, EuclideanSpace.basisFun_inner] using cg_from_ladder p ⟨r,m⟩

private theorem cartesian_product (j i : ℕ) : Cartesian (X j i) (Y j i) (Z j i) := by
  let e := toLpLinAlgEquiv (n := ProductIndex j i) (R := ℂ) 2
  have transport {P Q R : Matrix (ProductIndex j i) (ProductIndex j i) ℂ}
      (h : ⁅P,Q⁆ = I • R) : ⁅e P,e Q⁆ = I • e R := by
    simpa only [Ring.lie_def, map_sub, map_mul, map_smul] using congrArg e h
  have h := total_cartesian j i
  exact ⟨transport h.xy, transport h.yz, transport h.zx⟩

private theorem adjacent_kets (r : Channel j i) (m : Level (spin j i r)) (hm : m.val < spin j i r) :
    let v := coupledBasis j i ⟨r,m⟩
    let w := coupledBasis j i ⟨r,m+1⟩
    let t : ℂ := amplitude _ m
    lowering (X j i) (Y j i) v = t • w ∧ raising (X j i) (Y j i) w = t • v := by
  let D := lowering (X j i) (Y j i)
  let E := raising (X j i) (Y j i)
  let z := descendant r m.val
  let t := amplitude (spin j i r) m
  have hp : 0 < t := Real.sqrt_pos.mpr (mul_pos (by positivity) (sub_pos.mpr (by exact_mod_cast hm)))
  have hs : t^2 = ((m.val : ℝ)+1)*(spin j i r - (m.val : ℝ)) :=
    Real.sq_sqrt (mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hm.le)))
  have ed : E (D z) = ((t^2 : ℝ) : ℂ) • z := by
    rw [hs]
    change raising (X j i) (Y j i) (rung _ _ (m.val+1)) = _
    rw [raising_descendant (cartesian_product j i) (highest_spec r).2.1 (highest_spec r).2.2]
    congr 1
    push_cast
    ring
  have adj : E.adjoint = D := by
    dsimp [D, E]
    rw [total_raising, total_lowering, ← toEuclideanLin_conjTranspose_eq_adjoint]
    simp [total, conjTranspose_kronecker, minus]
  have eq : inner ℂ (D z) (D z) = inner ℂ z (E (D z)) := by
    conv_lhs => lhs; rw [← adj]
    rw [LinearMap.adjoint_inner_left]
  rw [ed, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at eq
  have hn : ‖D z‖ = t * ‖z‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hp.le (norm_nonneg _))).mp
    rw [mul_pow]
    apply Complex.ofReal_injective
    change (‖D z‖ : ℂ)^2 = (↑(t^2) : ℂ) * (‖z‖ : ℂ)^2 at eq
    simpa only [ofReal_mul, ofReal_pow] using eq
  dsimp only
  rw [ket_normalized, ket_normalized]
  simp only [Fin.val_add_one_of_lt (show m < Fin.last _ from hm)]
  change D (NormedSpace.normalize z) = (t : ℂ) • NormedSpace.normalize (D z) ∧
    E (NormedSpace.normalize (D z)) = (t : ℂ) • NormedSpace.normalize z
  constructor <;>
    simp only [NormedSpace.normalize, ← Complex.coe_smul, map_smul, ed, smul_smul,
      hn, ofReal_inv, ofReal_mul, ofReal_pow, _root_.mul_inv_rev]
    <;> congr 1 <;> field_simp [ofReal_ne_zero.mpr hp.ne']

private theorem column_actions (r : Channel j i) :
    let n := spin j i r
    let C := channelColumns r
    total (zAxis j) (zAxis i) * C = C * zAxis n ∧
    total (plus j) (plus i) * C = C * plus n ∧
    total (minus j) (minus i) * C = C * minus n := by
  let n := spin j i r
  let ket := fun m : Level n => coupledBasis j i ⟨r,m⟩
  have down (m : Level n) : lowering (X j i) (Y j i) (ket m) =
      (amplitude n m : ℂ) • ket (m+1) := by
    by_cases hm : m.val < n
    · exact (adjacent_kets r m hm).1
    · have hv : m.val = n := by have := m.isLt; omega
      have ⟨k, he, _, hz⟩ := quantized_ladder (cartesian_product j i)
        (highest_spec r).1 (highest_spec r).2.1 (highest_spec r).2.2
      have hkn : n = k := by exact_mod_cast (show (n : ℂ) = k by linear_combination 2*he)
      rw [← hkn] at hz
      simp [ket, ket_normalized, hv, NormedSpace.normalize, ← Complex.coe_smul, descendant,
        amplitude, ladderFactor]
      exact Or.inr hz
  have up (m : Level n) : raising (X j i) (Y j i) (ket m) =
      (amplitude n (m-1) : ℂ) • ket (m-1) := by
    by_cases hm : m = 0
    · subst m
      have last : (0 : Level n) - 1 = Fin.last n := sub_eq_iff_eq_add.mpr (by simp)
      simp [ket, ket_normalized, last, amplitude, ladderFactor, NormedSpace.normalize,
        ← Complex.coe_smul, descendant, rung, (highest_spec r).2.2]
    · have hv : (m-1).val < n := by
        rw [Fin.val_sub_one_of_ne_zero hm]
        have := m.isLt
        have := Fin.val_ne_zero_iff.mpr hm
        omega
      simpa only [sub_add_cancel] using (adjacent_kets r (m-1) hv).2
  have column (P : Matrix (ProductIndex j i) (ProductIndex j i) ℂ) (p : ProductIndex j i)
      (m : Level n) : (P * channelColumns r) p m = P.toEuclideanLin (ket m) p := rfl
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> ext p m : 1 <;> rw [column]
  · change Z j i (ket m) p = _
    rw [show Z j i (ket m) = _ from coupled_projection ⟨r,m⟩]
    simp [zAxis, channelColumns, mul_diagonal, mul_comm]
  · rw [← total_raising, up]
    have shift (l : Level n) : m = l+1 ↔ m-1 = l := sub_eq_iff_eq_add.symm
    simp [Matrix.mul_apply, plus, channelColumns, ket, shift, mul_comm]
    exact Or.inl rfl
  · rw [← total_lowering, down]
    simp [Matrix.mul_apply, minus, plus, channelColumns, ket, apply_ite (starRingEnd ℂ), mul_comm]
    exact Or.inl rfl

/-- Matrix of an electronic component between two coupled multiplets. -/
def coupledComponent (r : Channel j i) (s : Channel u i) (D : Matrix (Level u) (Level j) ℂ) :=
  (channelColumns s)ᴴ * liftElectronic i D * channelColumns r

private theorem coupled_commutator (r : Channel j i) (s : Channel u i)
    (P : Matrix (Level j) (Level j) ℂ) (Q : Matrix (Level u) (Level u) ℂ)
    (N : Matrix (Level i) (Level i) ℂ)
    (L : Matrix (Level (spin j i r)) (Level (spin j i r)) ℂ)
    (U : Matrix (Level (spin u i s)) (Level (spin u i s)) ℂ)
    (hl : total P N * channelColumns r = channelColumns r * L)
    (hu : U * (channelColumns s)ᴴ = (channelColumns s)ᴴ * total Q N)
    (D D' : Matrix (Level u) (Level j) ℂ) (a : ℂ) (h : Q * D - D * P = a • D') :
    U * coupledComponent r s D - coupledComponent r s D * L = a • coupledComponent r s D' := by
  have lift : total Q N * liftElectronic i D - liftElectronic i D * total P N =
      a • liftElectronic i D' := by
    have sub (V W : Matrix (Level u) (Level j) ℂ) :
        liftElectronic i (V-W) = liftElectronic i V - liftElectronic i W := by
      ext x y
      simp [liftElectronic, sub_mul]
    have eq := congrArg (liftElectronic i) h
    rw [sub] at eq
    simp only [total, liftElectronic, Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, smul_kronecker] at eq ⊢
    linear_combination (norm := abel) eq
  unfold coupledComponent
  calc
    _ = (channelColumns s)ᴴ * (total Q N * liftElectronic i D - liftElectronic i D * total P N) *
        channelColumns r := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      rw [hl, ← Matrix.mul_assoc U, hu]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [lift, Matrix.mul_smul, Matrix.smul_mul]

private theorem adjoint_actions (s : Channel u i) :
    let n := spin u i s
    let C := (channelColumns s)ᴴ
    zAxis n * C = C * total (zAxis u) (zAxis i) ∧
    plus n * C = C * total (plus u) (plus i) ∧
    minus n * C = C * total (minus u) (minus i) := by
  obtain ⟨z,p,m⟩ := column_actions s
  have hz (k : ℕ) : (zAxis k)ᴴ = zAxis k := by simp [zAxis, diagonal_conjTranspose]
  exact ⟨by simpa [total, conjTranspose_kronecker, hz] using congrArg conjTranspose z.symm,
    by simpa [total, minus, conjTranspose_kronecker] using congrArg conjTranspose m.symm,
    by simpa [total, minus, conjTranspose_kronecker] using congrArg conjTranspose p.symm⟩

/-- The spectator identity preserves the three rank-one Racah commutator laws after recoupling. -/
def coupledDipole (T : SphericalTensor j 2 u) (r : Channel j i) (s : Channel u i) :
    SphericalTensor (spin j i r) 2 (spin u i s) where
  component q := coupledComponent r s (T.component q)
  projection q := coupled_commutator r s _ _ _ _ _ (column_actions r).1
    (adjoint_actions s).1 _ _ _ (T.projection q)
  raising q := coupled_commutator r s _ _ _ _ _ (column_actions r).2.1
    (adjoint_actions s).2.1 _ _ _ (T.raising q)
  lowering q := coupled_commutator r s _ _ _ _ _ (column_actions r).2.2
    (adjoint_actions s).2.2 _ _ _ (T.lowering q)

/-- A nonzero coupled E1 element obeys both the electronic and total-spin triangle
rules, both zero-to-zero exclusions, and the magnetic projection rule. -/
theorem electric_dipole_selection (T : SphericalTensor j 2 u) (r : Channel j i) (s : Channel u i)
    (q : Level 2) (m : Level (spin j i r)) (v : Level (spin u i s))
    (h : coupledComponent r s (T.component q) v m ≠ 0) :
    let f := spin j i r
    let g := spin u i s
    (u+2 = j ∨ u = j ∨ u = j+2) ∧ (j ≠ 0 ∨ u ≠ 0) ∧
      (g+2 = f ∨ g = f ∨ g = f+2) ∧ (f ≠ 0 ∨ g ≠ 0) ∧
      (weight g v - weight f m = -1 ∨ weight g v - weight f m = 0 ∨
        weight g v - weight f m = 1) := by
  have nz : ∃ y x, T.component q y x ≠ 0 := by
    by_contra! hz
    have zero : T.component q = 0 := by ext y x; exact hz y x
    simp [zero, coupledComponent, liftElectronic] at h
  obtain ⟨y,x,he⟩ := nz
  obtain ⟨je,_,jz⟩ := dipole_selection_rules T y (x,q) he
  obtain ⟨fe,mag,fz⟩ := dipole_selection_rules (coupledDipole T r s) v (m,q) h
  exact ⟨je,jz,fe,fz,mag⟩

end ElectricDipole

/-- The hydrogen ground-state singlet and triplet have separation A. -/
theorem hydrogen_ground (A : ℝ) :
    allowedTwoF 1 1 = {0,2} ∧ (∑ f ∈ allowedTwoF 1 1, (f+1)) = 1+3 ∧
    1+3 = (1+1)*(1+1) ∧ dipoleEnergy A 1 1 0 = -3*A/4 ∧ dipoleEnergy A 1 1 2 = A/4 ∧
    dipoleEnergy A 1 1 2 - dipoleEnergy A 1 1 0 = A ∧
    dipoleEnergy A 1 1 0 + 3*dipoleEnergy A 1 1 2 = 0 := by
  refine ⟨by decide, dimension_sum 1 1, rfl, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [dipoleEnergy, casimirFactor, casimirValue] <;> ring

/-- The four sodium-23 P₃/₂ levels and their dipole intervals in descending order. -/
theorem sodium_intervals (A : ℝ) :
    allowedTwoF 3 3 = {0,2,4,6} ∧ (∑ f ∈ allowedTwoF 3 3, (f+1)) = 1+3+5+7 ∧
    1+3+5+7 = (3+1)*(3+1) ∧
    dipoleEnergy A 3 3 6 - dipoleEnergy A 3 3 4 = 3*A ∧
    dipoleEnergy A 3 3 4 - dipoleEnergy A 3 3 2 = 2*A ∧
    dipoleEnergy A 3 3 2 - dipoleEnergy A 3 3 0 = A ∧
    (∑ f ∈ allowedTwoF 3 3, (f+1 : ℝ)*dipoleEnergy A 3 3 f) = 0 := by
  refine ⟨by decide, dimension_sum 3 3, rfl, ?_, ?_, ?_, dipole_center_of_gravity _ _ _⟩ <;>
    norm_num [dipoleEnergy, casimirFactor, casimirValue] <;> ring

/-- The electronic LS factor 4/3 projects to 2/3 on every positive-F sodium P₃/₂ multiplet. -/
theorem sodium_hyperfine_lande {f : ℕ} (hf : 0 < f) :
    hyperfineLande (ZeemanEffect.landeFactor ⟨1,1⟩ 3 : ℝ) 3 3 f = 2/3 := by
  rw [ZeemanEffect.sodium_term_factors.2.2.2.2.2]
  have hn : casimirValue f ≠ 0 := by unfold casimirValue; positivity
  unfold hyperfineLande
  push_cast
  field_simp
  ring

/-- In sodium-23 the quadrupole shifts are 5B/4, B/4, −3B/4, B/4.
Their centroid vanishes and the first two total intervals violate 2:1 whenever B ≠ 0. -/
theorem sodium_quadrupole (A B : ℝ) (hB : B ≠ 0) :
    let Q := fun f => quadrupoleEnergy B 3 3 f (by decide) (by decide)
    let E := fun f => dipoleEnergy A 3 3 f + Q f
    Q 0 = 5*B/4 ∧ Q 2 = B/4 ∧ Q 4 = -3*B/4 ∧ Q 6 = B/4 ∧
    Q 0 + 3*Q 2 + 5*Q 4 + 7*Q 6 = 0 ∧ E 4 - E 2 ≠ 2*(E 2 - E 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [quadrupoleEnergy, quadrupoleDenom, dipoleEnergy, casimirFactor, casimirValue]
  all_goals first | (intro he; exact hB (by linarith)) | ring

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨1, 1, 1, 0, 2⟩⟩

end ChemPaperLib.SpectroscopyAndPhotochemistry.HyperfineStructure
