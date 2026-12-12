import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bisubstrate initial velocities

The ordered model resolves E, EA and EAB, with one irreversible turnover
releasing both products in the initial-rate assay. The random model resolves
E, EA, EB and EAB under rapid binding equilibrium. It does not assert that a
general random steady-state mechanism has a bilinear denominator. The ping-pong
model resolves E, EA, F and FB, with a product released at each displacement.

The reciprocal-line test concerns distinct levels of the fixed cosubstrate
and extrapolated lines. It distinguishes a nonzero constant denominator term
from a zero one when the coefficient of A is positive. Initial velocities
alone can agree for steady-state ordered and rapid-equilibrium random binding
at every substrate level. Imposing strict rapid equilibrium on the ordered
model instead removes its B-only weight, as in the product-binding model below.

Product inhibition requires a product-specific binding scheme. With the other
product absent, the last-released product Q binds free E. For steady-state
ordered binding, Q is competitive against A and noncompetitive against B.
For rapid-equilibrium ordered and random binding it can be competitive against
both substrates. Pure noncompetitive inhibition has proportional increases in
reciprocal slope and intercept.

For a bilinear denominator the mixed coefficient determines whether its total
degree is two. Counting forms alone fails: a four-form collision mechanism
with two interconverting conformers has a linear denominator, while the
four-form random binding model has a quadratic one. The collision model
does not resolve encounter complexes. These comparisons concern the stated
mechanisms and ordinary mass-action or rapid-equilibrium equations.

## ModelAssumptions

The reciprocal-line assay uses a positive numerator coefficient, a positive
A concentration and two distinct positive B concentrations. The constant and
B coefficients of the denominator are nonnegative and its A and AB
coefficients are positive. The product-inhibition experiment adds Q alone
at binding weight q relative to free E. The ordered model retains stationary
EA and EAB balances with irreversible turnover. The random comparison uses
rapid binding equilibrium. Both compare reciprocal lines at fixed positive
cosubstrate concentration and enzyme total.

References: Segel, Enzyme Kinetics (1975), Ch. 9; Cleland, Biochim. Biophys.
Acta 67 (1963), 104-137 and 173-187.
-/

namespace ChemPaperLib.Biochemistry.BisubstrateKinetics

noncomputable section

/-- Four coefficients in the order constant, A, B, AB. -/
structure Denominator where
  c : ℝ
  a : ℝ
  b : ℝ
  ab : ℝ

def Denominator.value (d : Denominator) (A B : ℝ) : ℝ :=
  d.c + d.a * A + d.b * B + d.ab * A * B

def initialRate (n : ℝ) (d : Denominator) (A B : ℝ) : ℝ :=
  n * A * B / d.value A B

def orderedDen (u r w s k : ℝ) : Denominator :=
  ⟨r * (s + k), u * (s + k), w * k, u * w⟩

def randomDen (a b c : ℝ) : Denominator := ⟨1, a, b, a * c⟩

def pingPongDen (Ka Kb k l : ℝ) : Denominator :=
  ⟨0, k * Kb, l * Ka, k + l⟩

/-- Eliminate free E and EA from stationary free-enzyme and ternary balances. -/
theorem ordered_steady_state {A B u r w s k E EA T Et : ℝ}
    (hE : u * A * E = r * EA + k * T) (hT : w * B * EA = (s + k) * T)
    (ht : Et = E + EA + T) (hd : 0 < (orderedDen u r w s k).value A B) :
    k * T = initialRate (Et * k * u * w) (orderedDen u r w s k) A B := by
  apply (eq_div_iff hd.ne').2
  dsimp [orderedDen, Denominator.value]
  rw [ht]
  linear_combination -k * w * B * hE - k * (r + u * A) * hT

/-- Both paths to EAB must agree; mass conservation then fixes the velocity. -/
theorem random_rapid_equilibrium {A B a b c f k E EA EB T Et : ℝ}
    (hA : EA = a * A * E) (hB : EB = b * B * E)
    (hAB : T = c * B * EA) (hBA : T = f * A * EB)
    (ht : Et = E + EA + EB + T) (hn : A * B * E ≠ 0)
    (hd : 0 < (randomDen a b c).value A B) :
    a * c = b * f ∧ k * T = initialRate (Et * k * a * c) (randomDen a b c) A B := by
  constructor
  · apply mul_right_cancel₀ hn
    linear_combination -c * B * hA + f * A * hB - hAB + hBA
  · apply (eq_div_iff hd.ne').2
    rw [ht, hAB, hA, hB]
    dsimp [Denominator.value, randomDen]
    ring

/-- The two binding balances include dissociation and irreversible product release.
The common flux transfers one enzyme between the E and F pools in each half-cycle. -/
theorem pingPong_steady_state {A B u r w s k l E EA F FB Et : ℝ}
    (hu : u ≠ 0) (hw : w ≠ 0)
    (hA : u * A * E = (r + k) * EA) (hB : w * B * F = (s + l) * FB)
    (hj : k * EA = l * FB) (ht : Et = E + EA + F + FB)
    (hd : 0 < (pingPongDen ((r + k) / u) ((s + l) / w) k l).value A B) :
    k * EA = initialRate (Et * k * l) (pingPongDen ((r + k) / u) ((s + l) / w) k l) A B := by
  apply (eq_div_iff hd.ne').2
  dsimp [Denominator.value, pingPongDen]
  rw [ht]
  field_simp [hu, hw]
  linear_combination -k * l * w * B * hA - k * l * u * A * hB + k * u * A * (s + l + w * B) * hj

/-- x is reciprocal A and y is reciprocal B. -/
def line (n : ℝ) (d : Denominator) (y x : ℝ) : ℝ :=
  ((d.c * y + d.b) * x + (d.a * y + d.ab)) / n

theorem reciprocal_rate {A B n : ℝ} (d : Denominator)
    (hA : 0 < A) (hB : 0 < B) (hn : 0 < n) (hd : 0 < d.value A B) :
    1 / initialRate n d A B = line n d (1 / B) (1 / A) := by
  have hv : initialRate n d A B ≠ 0 := (div_pos (mul_pos (mul_pos hn hA) hB) hd).ne'
  apply (div_eq_iff hv).2
  unfold initialRate line
  field_simp [hA.ne', hB.ne', hn.ne', hd.ne']
  unfold Denominator.value
  ring

private theorem incidence {n x y z : ℝ} (d : Denominator) (hn : n ≠ 0) (hy : y ≠ z) :
    line n d y x = line n d z x ↔ d.c * x + d.a = 0 := by
  unfold line
  rw [div_left_inj₀ hn]
  constructor
  · intro h
    apply (mul_eq_zero.mp (show (y - z) * (d.c * x + d.a) = 0 by linear_combination h)).resolve_left
    exact sub_ne_zero.mpr hy
  · intro h
    linear_combination (y - z) * h

/-- The common abscissa is unique, including when it lies outside the assay range. -/
theorem sequential_intersection {n x y z : ℝ} (d : Denominator)
    (hn : n ≠ 0) (hc : d.c ≠ 0) (hy : y ≠ z) :
    line n d y x = line n d z x ↔ x = -d.a / d.c := by
  rw [incidence d hn hy, eq_div_iff hc]
  constructor <;> intro h <;> linarith only [h, mul_comm d.c x]

/-- With no constant term, slopes agree and distinct intercepts preclude intersection. -/
theorem pingPong_parallel {n a b t y z : ℝ} (hn : n ≠ 0) (ha : a ≠ 0) (hy : y ≠ z) :
    (∀ x, line n ⟨0, a, b, t⟩ y x = (b / n) * x + (a * y + t) / n) ∧
    (∀ x, line n ⟨0, a, b, t⟩ y x ≠ line n ⟨0, a, b, t⟩ z x) := by
  constructor
  · intro x
    unfold line
    dsimp
    ring
  · intro x h
    exact ha (by simpa using (incidence _ hn hy).mp h)

/-- Competitive inhibition preserves the intercept and increases the slope. -/
def Competitive (m c m' c' : ℝ) : Prop := c' = c ∧ m < m'

/-- Broad noncompetitive (mixed) inhibition increases both reciprocal coefficients. -/
def Noncompetitive (m c m' c' : ℝ) : Prop := m < m' ∧ c < c'

/-- On positive reciprocal lines the pure case scales both coefficients equally. -/
def PureNoncompetitive (m c m' c' : ℝ) : Prop :=
  ∃ t : ℝ, 1 < t ∧ m' = t * m ∧ c' = t * c

theorem inhibition_conditions {m c dm dc : ℝ} (hc : 0 < c) :
    (Competitive m c (m + dm) (c + dc) ↔ dc = 0 ∧ 0 < dm) ∧
    (PureNoncompetitive m c (m + dm) (c + dc) ↔ 0 < dc ∧ dm * c = dc * m) := by
  constructor
  · simp [Competitive]
  · constructor
    · rintro ⟨t, ht, hm, hi⟩
      refine ⟨by nlinarith only [hi, mul_pos (sub_pos.mpr ht) hc], ?_⟩
      linear_combination c * hm - m * hi
    · rintro ⟨hi, hm⟩
      refine ⟨1 + dc / c, by linarith [div_pos hi hc], ?_, ?_⟩
      · field_simp [hc.ne']
        linear_combination hm
      · field_simp [hc.ne']

/-- Rapid-equilibrium product rebinding with the other product absent.
The weights are 1, A, b*B, A*B and p. For b=1 both paths to EAB have unit
association constants. For b=0 the B-first state has zero occupancy. -/
structure ProductBindingState (A B p b Et : ℝ) where
  E : ℝ
  EA : ℝ
  EB : ℝ
  T : ℝ
  EP : ℝ
  bindA : EA = A * E
  bindB : EB = b * B * E
  bindAB : T = B * EA
  bindP : EP = p * E
  total : Et = E + EA + EB + T + EP

/-- Under rapid equilibrium, free-E rebinding gives competition against both
substrates for ordered (b=0) and random (b=1) binding. The p=0 case supplies
the reference lines. -/
theorem free_enzyme_product_counterexample {A B p b Et : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hp : 0 ≤ p) (hb : b = 0 ∨ b = 1) (hEt : 0 < Et) :
    (∃ S : ProductBindingState A B p b Et, 0 < S.E) ∧
    (∀ S : ProductBindingState A B p b Et,
      S.T = initialRate Et ⟨1 + p, 1, b, 1⟩ A B ∧
      1 / S.T = ((1 + b * B + p) / (Et * B)) * (1 / A) + (1 + B) / (Et * B) ∧
      1 / S.T = ((1 + A + p) / (Et * A)) * (1 / B) + (b + A) / (Et * A)) ∧
    (0 < p →
      Competitive ((1 + b * B) / (Et * B)) ((1 + B) / (Et * B)) ((1 + b * B + p) / (Et * B)) ((1 + B) / (Et * B)) ∧
      Competitive ((1 + A) / (Et * A)) ((b + A) / (Et * A)) ((1 + A + p) / (Et * A)) ((b + A) / (Et * A)) ∧
      ¬ PureNoncompetitive ((1 + A) / (Et * A)) ((b + A) / (Et * A))
          ((1 + A + p) / (Et * A)) ((b + A) / (Et * A))) := by
  have hbn : 0 ≤ b := by rcases hb with rfl | rfl <;> norm_num
  have hd : 0 < (Denominator.mk (1 + p) 1 b 1).value A B := by
    dsimp [Denominator.value]; positivity
  refine ⟨?_, ?_, ?_⟩
  · let e := Et / (Denominator.mk (1 + p) 1 b 1).value A B
    refine ⟨⟨e, A * e, b * B * e, B * (A * e), p * e, rfl, rfl, rfl, rfl, ?_⟩, div_pos hEt hd⟩
    have he : e * (Denominator.mk (1 + p) 1 b 1).value A B = Et := div_mul_cancel₀ _ hd.ne'
    dsimp [Denominator.value] at he
    linear_combination -he
  · intro S
    have hv : S.T = initialRate Et ⟨1 + p, 1, b, 1⟩ A B := by
      apply (eq_div_iff hd.ne').2
      calc
        _ = (S.E + S.EA + S.EB + S.T + S.EP) * A * B := by
          rw [S.bindAB, S.bindA, S.bindB, S.bindP]
          dsimp [Denominator.value]; ring
        _ = _ := by rw [← S.total]
    refine ⟨hv, ?_⟩
    rw [hv, reciprocal_rate _ hA hB hEt hd]
    unfold line
    dsimp
    constructor <;> field_simp <;> ring
  · intro hi
    have hc : 0 < (b + A) / (Et * A) := div_pos (add_pos_of_nonneg_of_pos hbn hA) (mul_pos hEt hA)
    refine ⟨⟨rfl, (div_lt_div_iff_of_pos_right (mul_pos hEt hB)).2 (by linarith)⟩,
      ⟨rfl, (div_lt_div_iff_of_pos_right (mul_pos hEt hA)).2 (by linarith)⟩, ?_⟩
    rintro ⟨t, ht, _, h⟩
    nlinarith only [h, mul_pos (sub_pos.mpr ht) hc]

/-- Equilibrium occupancy EQ = q E weights the free-enzyme contribution to
the stationary ordered denominator, including its term linear in B. -/
def orderedProductDen (u r w s k q : ℝ) : Denominator :=
  ⟨r * (s + k) * (1 + q), u * (s + k), w * k * (1 + q), u * w⟩

/-- Reciprocal slope and intercept against 1/A at fixed B. -/
def Denominator.varyA (d : Denominator) (n B : ℝ) : ℝ × ℝ :=
  ((d.c + d.b * B) / (n * B), (d.a + d.ab * B) / (n * B))

/-- Reciprocal slope and intercept against 1/B at fixed A. -/
def Denominator.varyB (d : Denominator) (n A : ℝ) : ℝ × ℝ :=
  ((d.c + d.a * A) / (n * A), (d.b + d.ab * A) / (n * A))

private theorem reciprocal_axes (d : Denominator) {n A B : ℝ}
    (hn : 0 < n) (hA : 0 < A) (hB : 0 < B) (hd : 0 < d.value A B) :
    let a := d.varyA n B
    let b := d.varyB n A
    1 / initialRate n d A B = a.1 * (1 / A) + a.2 ∧
    1 / initialRate n d A B = b.1 * (1 / B) + b.2 := by
  rw [reciprocal_rate d hA hB hn hd]
  dsimp [Denominator.varyA, Denominator.varyB, line]
  constructor <;> field_simp
  ring

/-- With Q alone in the ordered steady-state assay, competition against A
coexists with mixed inhibition against B. The latter is pure exactly when
EA dissociation and ternary turnover have equal rate constants (r = k). -/
theorem ordered_product_inhibition {A B Et u r w s k q : ℝ}
    (hA : 0 < A) (hB : 0 < B) (het : 0 < Et) (hu : 0 < u) (hr : 0 < r)
    (hw : 0 < w) (hs : 0 ≤ s) (hk : 0 < k) (hq : 0 < q) :
    let n := Et * k * u * w
    let d := orderedDen u r w s k
    let dq := orderedProductDen u r w s k q
    let a := d.varyA n B
    let aq := dq.varyA n B
    let b := d.varyB n A
    let bq := dq.varyB n A
    (∀ E EA T EQ : ℝ, u * A * E = r * EA + k * T → w * B * EA = (s + k) * T →
      EQ = q * E → Et = E + EA + T + EQ → k * T = initialRate n dq A B) ∧
    (1 / initialRate n dq A B = aq.1 * (1 / A) + aq.2 ∧
     1 / initialRate n dq A B = bq.1 * (1 / B) + bq.2) ∧
    Competitive a.1 a.2 aq.1 aq.2 ∧ Noncompetitive b.1 b.2 bq.1 bq.2 ∧
    (PureNoncompetitive b.1 b.2 bq.1 bq.2 ↔ r = k) := by
  dsimp only
  have hn : 0 < Et * k * u * w := by positivity
  have hd : 0 < (orderedProductDen u r w s k q).value A B := by
    dsimp [orderedProductDen, Denominator.value]; positivity
  refine ⟨?_, reciprocal_axes _ hn hA hB hd, ?_, ?_, ?_⟩
  · intro E EA T EQ hE hT hQ ht
    apply (eq_div_iff hd.ne').2
    rw [ht, hQ]
    dsimp [orderedProductDen, Denominator.value]
    linear_combination -k * w * B * (1 + q) * hE - k * (r * (1 + q) + u * A) * hT
  · refine ⟨rfl, (div_lt_div_iff_of_pos_right (mul_pos hn hB)).2 ?_⟩
    dsimp [orderedDen, orderedProductDen]
    nlinarith only [show 0 < (r * (s + k) + w * k * B) * q by positivity]
  · constructor <;> apply (div_lt_div_iff_of_pos_right (mul_pos hn hA)).2 <;>
      dsimp [orderedDen, orderedProductDen]
    · nlinarith only [show 0 < r * (s + k) * q by positivity]
    · nlinarith only [show 0 < w * k * q by positivity]
  · dsimp [Denominator.varyB, orderedDen, orderedProductDen]
    constructor
    · rintro ⟨t, _, hm, hc⟩
      field_simp at hm hc
      apply mul_right_cancel₀ (show u * A * q ≠ 0 by positivity)
      linear_combination (k + u * A) * hm - (r + u * A) * hc
    · rintro rfl
      refine ⟨1 + r * q / (r + u * A), by linarith [show 0 < r * q / (r + u * A) by positivity], ?_, ?_⟩ <;>
        field_simp <;> ring

/-- The ordered model with unit rate constants and the random model with
first-binding weights 1 and 1/2 and second-binding weights 1/2 and 1 have
identical product-free velocities. With Q bound to free E, the random 1/B
intercept stays fixed and its velocity strictly exceeds the ordered velocity
at all positive A and B. The ordered 1/B intercept increases by
`ordered_product_inhibition`. -/
theorem ordered_random_indistinguishable (A B Et : ℝ) :
    let n := Et * (1 / 2)
    let d := randomDen 1 (1 / 2) (1 / 2)
    initialRate Et (orderedDen 1 1 1 1 1) A B = initialRate n d A B ∧
    ∀ q : ℝ, 0 < A → 0 < B → 0 < Et → 0 < q →
      let dq := { d with c := 1 + q }
      let b := d.varyB n A
      let bq := dq.varyB n A
      (∀ E EA EB T EQ : ℝ, EA = A * E → EB = (1 / 2) * B * E → T = (1 / 2) * B * EA →
        EQ = q * E → Et = E + EA + EB + T + EQ → T = initialRate n dq A B) ∧
      Competitive b.1 b.2 bq.1 bq.2 ∧
      initialRate Et (orderedProductDen 1 1 1 1 1 q) A B < initialRate n dq A B := by
  constructor
  · unfold initialRate Denominator.value orderedDen randomDen
    dsimp
    have h : (1:ℝ) + 1 * A + (1 / 2) * B + 1 * (1 / 2) * A * B =
        (1 * (1 + 1) + 1 * (1 + 1) * A + 1 * 1 * B + 1 * 1 * A * B) / 2 := by ring
    rw [h, div_div_eq_mul_div]
    congr 1
    ring
  intro q hA hB het hq
  refine ⟨?_, ?_, ?_⟩
  · intro E EA EB T EQ hEA hEB hT hQ ht
    apply (eq_div_iff (by dsimp [Denominator.value, randomDen]; positivity)).2
    rw [ht, hT, hEA, hEB, hQ]
    dsimp [Denominator.value, randomDen]
    ring
  · refine ⟨rfl, (div_lt_div_iff_of_pos_right (show 0 < Et * (1 / 2) * A by positivity)).2 ?_⟩
    dsimp [randomDen]
    linarith
  · unfold initialRate
    apply (div_lt_div_iff₀ (by dsimp [Denominator.value, orderedProductDen]; positivity)
      (by dsimp [Denominator.value, randomDen]; positivity)).2
    dsimp [Denominator.value, orderedProductDen, randomDen]
    nlinarith only [show 0 < Et * A * B * B * q by positivity]

open MvPolynomial

/-- The two distinct indeterminates represent A and B. -/
def Denominator.polynomial (d : Denominator) : MvPolynomial Bool ℝ :=
  C d.c + C d.a * X false + C d.b * X true + C d.ab * X false * X true

private theorem affine_degree_le (c a b : ℝ) :
    (C c + C a * X false + C b * X true : MvPolynomial Bool ℝ).totalDegree ≤ 1 := by
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply (totalDegree_add _ _).trans
    apply max_le
    · simp
    · simpa using totalDegree_mul (C a : MvPolynomial Bool ℝ) (X false)
  · simpa using totalDegree_mul (C b : MvPolynomial Bool ℝ) (X true)

theorem denominator_degree_two_iff (d : Denominator) :
    d.polynomial.totalDegree = 2 ↔ d.ab ≠ 0 := by
  have hlow := affine_degree_le d.c d.a d.b
  by_cases h : d.ab = 0
  · simp [Denominator.polynomial, h]
    omega
  · have hC : (C d.ab : MvPolynomial Bool ℝ) ≠ 0 := by simpa
    have hmix : (C d.ab * X false * X true : MvPolynomial Bool ℝ).totalDegree = 2 := by
      rw [totalDegree_mul_of_isDomain (mul_ne_zero hC (X_ne_zero _)) (X_ne_zero _),
        totalDegree_mul_of_isDomain hC (X_ne_zero _)]
      simp
    unfold Denominator.polynomial
    rw [totalDegree_add_eq_right_of_totalDegree_lt (by omega :
      (C d.c + C d.a * X false + C d.b * X true : MvPolynomial Bool ℝ).totalDegree <
        (C d.ab * X false * X true).totalDegree), hmix]
    simp [h]

private theorem reduced_against_substrates {p : MvPolynomial Bool ℝ}
    (hA : eval (fun b => if b then 1 else 0) p ≠ 0)
    (hB : eval (fun b => if b then 0 else 1) p ≠ 0) :
    IsRelPrime (X false * X true) p := by
  apply IsRelPrime.mul_left
  · apply (prime_X (R := ℝ) (i := false)).irreducible.isRelPrime_iff_not_dvd.mpr
    rintro ⟨q, rfl⟩
    exact hA (by simp)
  · apply (prime_X (R := ℝ) (i := true)).irreducible.isRelPrime_iff_not_dvd.mpr
    rintro ⟨q, rfl⟩
    exact hB (by simp)

/-- Compare a four-form random binder with a four-form double-displacement
collision cycle. Both E conformers exchange at unit rates. Each binds A and
releases P in one step; its F conformer binds B and releases Q in one step.
Summing the two free-form balances eliminates conformer exchange. Both
denominators are relatively prime to AB, so the degree difference persists
after cancellation. -/
theorem four_form_degree_counterexample {A B E₁ E₂ F₁ F₂ Et : ℝ}
    (hA : 0 < A) (hB : 0 < B)
    (h₁ : A * E₁ + E₁ = B * F₁ + E₂) (h₂ : A * E₂ + E₂ = B * F₂ + E₁)
    (ht : Et = E₁ + E₂ + F₁ + F₂) :
    A * (E₁ + E₂) = initialRate Et ⟨0, 1, 1, 0⟩ A B ∧
    (Denominator.mk 0 1 1 0).polynomial.totalDegree = 1 ∧
    (randomDen 1 1 1).polynomial.totalDegree = 2 ∧
    IsRelPrime (X false * X true) (Denominator.mk 0 1 1 0).polynomial ∧
    IsRelPrime (X false * X true) (randomDen 1 1 1).polynomial := by
  constructor
  · apply (eq_div_iff (by simpa [Denominator.value] using (add_pos hA hB).ne' :
      (Denominator.mk 0 1 1 0).value A B ≠ 0)).2
    dsimp [Denominator.value]
    rw [ht]
    linear_combination A * h₁ + A * h₂
  · constructor
    · have hu := affine_degree_le 0 1 1
      simp at hu
      simp [Denominator.polynomial]
      by_contra hn
      have hz : (X false + X true : MvPolynomial Bool ℝ).totalDegree = 0 := by omega
      have hconst := totalDegree_eq_zero_iff_eq_C.mp hz
      have hval := congrArg (eval (fun _ : Bool => (1:ℝ))) hconst
      norm_num at hval
    · refine ⟨(denominator_degree_two_iff _).2 (by norm_num [randomDen]), ?_, ?_⟩ <;>
        apply reduced_against_substrates <;> norm_num [Denominator.polynomial, randomDen]

/-- Elimination around a reversible cycle gives the forward-minus-reverse
product identity. All eight rates here are pseudo-first-order edge rates. -/
private theorem reversible_cycle_flux {f g h k r s t u e i j l v : ℝ}
    (h₁ : v = f * e - r * i) (h₂ : v = g * i - s * j)
    (h₃ : v = h * j - t * l) (h₄ : v = k * l - u * e) :
    v * (g * h * k + r * h * k + r * s * k + r * s * t) = e * (f * g * h * k - r * s * t * u) := by
  linear_combination g * h * k * h₁ + r * h * k * h₂ + r * s * k * h₃ + r * s * t * h₄

/-- Microscopic Haldane relation in both step orders. For ordered binding,
take (B2,B3,P2,P3) = (B,1,1,P). For double displacement, take (1,B,P,1).
Thus the P-release and B-binding steps may also occur in the opposite order. -/
theorem elementary_haldane {A B₂ B₃ P₂ P₃ Q f g h k r s t u e i j l v : ℝ}
    (hA : 0 < A) (hB₂ : 0 < B₂) (hB₃ : 0 < B₃)
    (hP₂ : 0 < P₂) (hP₃ : 0 < P₃) (he : 0 < e)
    (hg : 0 < g) (hh : 0 < h) (hk : 0 < k) (hr : 0 < r)
    (hs : 0 < s) (ht : 0 < t) (hu : 0 < u)
    (h₁ : v = (f * A) * e - r * i) (h₂ : v = (g * B₂) * i - (s * P₂) * j)
    (h₃ : v = (h * B₃) * j - (t * P₃) * l) (h₄ : v = k * l - (u * Q) * e) :
    v = 0 ↔ P₂ * P₃ * Q / (A * B₂ * B₃) = (f * g * h * k) / (r * s * t * u) := by
  have hflux := reversible_cycle_flux h₁ h₂ h₃ h₄
  have hd : 0 < g * B₂ * (h * B₃) * k + r * (h * B₃) * k + r * (s * P₂) * k + r * (s * P₂) * (t * P₃) := by positivity
  rw [div_eq_div_iff (mul_pos (mul_pos hA hB₂) hB₃).ne' (by positivity : 0 < r * s * t * u).ne']
  constructor
  · intro hz
    apply mul_left_cancel₀ he.ne'
    rw [hz, zero_mul] at hflux
    linear_combination hflux
  · intro hz
    apply mul_right_cancel₀ hd.ne'
    rw [zero_mul, hflux]
    linear_combination -e * hz

/-- In a reversible rapid-equilibrium ternary model, the forward and reverse
binding products Ks and Kp refer to the same free E. This yields the ratio of
the two apparent specificity constants at zero net flux. -/
theorem specificity_haldane {A B P Q Ks Kp k l E T U Et : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hs : 0 < Ks) (hp : 0 < Kp)
    (hl : 0 < l) (he : 0 < E) (het : 0 < Et)
    (hf : Ks * T = A * B * E) (hr : Kp * U = P * Q * E) :
    k * T - l * U = 0 ↔ P * Q / (A * B) = ((k * Et) / Ks) / ((l * Et) / Kp) := by
  have hratio : ((k * Et) / Ks) / ((l * Et) / Kp) = k * Kp / (l * Ks) := by
    field_simp
  rw [hratio, div_eq_div_iff (mul_pos hA hB).ne' (mul_pos hl hs).ne']
  constructor
  · intro hv
    apply mul_right_cancel₀ he.ne'
    linear_combination k * Kp * hf - l * Ks * hr - Ks * Kp * hv
  · intro hz
    apply mul_right_cancel₀ (mul_pos hs hp).ne'
    linear_combination k * Kp * hf - l * Ks * hr - E * hz

/-- Common physical domain for two initial-rate assays at distinct B levels. -/
structure ModelAssumptions where
  d : Denominator
  n : ℝ
  A : ℝ
  B₁ : ℝ
  B₂ : ℝ
  c_nonneg : 0 ≤ d.c
  a_pos : 0 < d.a
  b_nonneg : 0 ≤ d.b
  ab_pos : 0 < d.ab
  n_pos : 0 < n
  A_pos : 0 < A
  B₁_pos : 0 < B₁
  B₂_pos : 0 < B₂
  distinct : B₁ ≠ B₂

/-- Both sides of the constant-term diagnostic have admissible assays. -/
theorem modelAssumptions_satisfiable :
    (∃ M : ModelAssumptions, M.d.c = 0) ∧ (∃ M : ModelAssumptions, 0 < M.d.c) := by
  let witness (c : ℝ) (hc : 0 ≤ c) : ModelAssumptions :=
    ⟨⟨c, 1, 1, 1⟩, 1, 1, 1, 2, hc, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  exact ⟨⟨witness 0 le_rfl, rfl⟩, ⟨witness 1 zero_le_one, zero_lt_one⟩⟩

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    (∀ B ∈ ({M.B₁, M.B₂} : Set ℝ),
      0 < initialRate M.n M.d M.A B ∧
      1 / initialRate M.n M.d M.A B = line M.n M.d (1 / B) (1 / M.A)) ∧
    (∀ x, line M.n M.d (1 / M.B₁) x = line M.n M.d (1 / M.B₂) x ↔ M.d.c * x + M.d.a = 0) ∧
    (∀ x, 0 ≤ x → line M.n M.d (1 / M.B₁) x ≠ line M.n M.d (1 / M.B₂) x) := by
  have hlevels : 1 / M.B₁ ≠ 1 / M.B₂ := by simpa using M.distinct
  refine ⟨?_, fun _ => incidence M.d M.n_pos.ne' hlevels, ?_⟩
  · intro B hB
    have hb : 0 < B := by
      rcases (show B = M.B₁ ∨ B = M.B₂ by simpa using hB) with rfl | rfl
      · exact M.B₁_pos
      · exact M.B₂_pos
    have hd : 0 < M.d.value M.A B := by
      unfold Denominator.value
      exact add_pos_of_nonneg_of_pos
        (add_nonneg (add_nonneg M.c_nonneg (mul_pos M.a_pos M.A_pos).le)
          (mul_nonneg M.b_nonneg hb.le)) (mul_pos (mul_pos M.ab_pos M.A_pos) hb)
    exact ⟨div_pos (mul_pos (mul_pos M.n_pos M.A_pos) hb) hd,
      reciprocal_rate M.d M.A_pos hb M.n_pos hd⟩
  · intro x hx h
    exact (add_pos_of_nonneg_of_pos (mul_nonneg M.c_nonneg hx) M.a_pos).ne'
      ((incidence _ M.n_pos.ne' hlevels).mp h)

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions := by
  obtain ⟨m, _⟩ := modelAssumptions_satisfiable.1
  exact ⟨m⟩

end ChemPaperLib.Biochemistry.BisubstrateKinetics
