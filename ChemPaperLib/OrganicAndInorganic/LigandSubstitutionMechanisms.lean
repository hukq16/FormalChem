import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Ligand substitution and the kinetic trans effect

At fixed solvent activity, complex disappearance can receive a ligand-independent
contribution and a contribution from collisions with the entering ligand. Local
reaction order is the concentration elasticity of the measured rate. The resulting
kinetic limits do not uniquely identify a Langford-Gray mechanism. In particular,
a single-step interchange and association followed by leaving-group loss can give
the same complex disappearance. Product and intermediate signals are separate
observables in the mass balances below.

For trans-[PtCl2(L)(X)], compare substitution at X with L opposite X. Temperature,
prefactor, entering ligand and solvent channel are held fixed. The empirical input
to a kinetic series is differential stabilization of the activated and reactant
states. Ground-state weakening of Pt-X alone does not determine this series.
-/

namespace ChemPaperLib.OrganicAndInorganic.LigandSubstitutionMechanisms

noncomputable section

/-- Elementary flux with one complex and n entering ligands on the reactant side. -/
def channelFlux (n : ℕ) (k c y : ℝ) : ℝ := k * c * y ^ n

/-- Total loss per unit complex concentration; each event consumes one complex. -/
def observed (d a c y : ℝ) : ℝ :=
  (channelFlux 0 d c y + channelFlux 1 a c y) / c

/-- Local reaction order with respect to entering-ligand concentration. -/
def ligandOrder (d a c y : ℝ) : ℝ :=
  y * deriv (observed d a c) y / observed d a c y

theorem observed_affine {c : ℝ} (hc : 0 < c) (d a y : ℝ) :
    observed d a c y = d + a * y := by
  unfold observed channelFlux
  field_simp

theorem ligandOrder_formula {c : ℝ} (hc : 0 < c) (d a y : ℝ) :
    ligandOrder d a c y = a * y / (d + a * y) := by
  have h : observed d a c = fun z => d + a * z := funext (observed_affine hc d a)
  have hd : HasDerivAt (fun z : ℝ => d + a * z) a y := by
    simpa using (((hasDerivAt_id y).const_mul a).const_add d)
  simp only [ligandOrder, h, hd.deriv, mul_comm y a]

/-- Nonnegative channel constants with at least one active pathway. -/
structure Active (d a : ℝ) : Prop where
  independent_nonneg : 0 ≤ d
  dependent_nonneg : 0 ≤ a
  active : 0 < d + a

private theorem signal_pos {d a y : ℝ} (h : Active d a) (hy : 0 < y) : 0 < d + a * y := by
  rcases h with ⟨hd, ha, h⟩
  rcases ha.eq_or_lt with rfl | ha
  · simpa using h
  · exact add_pos_of_nonneg_of_pos hd (mul_pos ha hy)

theorem zero_order_iff {d a c y : ℝ} (h : Active d a) (hc : 0 < c) (hy : 0 < y) :
    ligandOrder d a c y = 0 ↔ a = 0 := by
  rw [ligandOrder_formula hc, div_eq_iff (signal_pos h hy).ne']
  simp [hy.ne']

theorem mixed_order_iff {d a c y : ℝ} (h : Active d a) (hc : 0 < c) (hy : 0 < y) :
    0 < ligandOrder d a c y ∧ ligandOrder d a c y < 1 ↔ 0 < d ∧ 0 < a := by
  rw [ligandOrder_formula hc, div_pos_iff_of_pos_right (signal_pos h hy),
    div_lt_iff₀ (signal_pos h hy), mul_pos_iff_of_pos_right hy, one_mul]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem first_order_iff {d a c y : ℝ} (h : Active d a) (hc : 0 < c) (hy : 0 < y) :
    ligandOrder d a c y = 1 ↔ d = 0 := by
  rw [ligandOrder_formula hc, div_eq_iff (signal_pos h hy).ne', one_mul]
  constructor <;> intro heq <;> linarith

/-- The three kinetic signatures exhaust positive-concentration experiments. -/
theorem kinetic_order_trichotomy {d a c y : ℝ} (h : Active d a) (hc : 0 < c) (hy : 0 < y) :
    ligandOrder d a c y = 0 ∨ (0 < ligandOrder d a c y ∧ ligandOrder d a c y < 1) ∨
      ligandOrder d a c y = 1 := by
  rcases h.dependent_nonneg.eq_or_lt with ha | ha
  · exact Or.inl ((zero_order_iff h hc hy).2 ha.symm)
  rcases h.independent_nonneg.eq_or_lt with hd | hd
  · exact Or.inr (Or.inr ((first_order_iff h hc hy).2 hd.symm))
  · exact Or.inr (Or.inl ((mixed_order_iff h hc hy).2 ⟨hd, ha⟩))

theorem dissociative_independence_iff {d a c : ℝ} (hc : 0 < c) :
    (∀ u v : ℝ, 0 < u → 0 < v → observed d a c u = observed d a c v) ↔ a = 0 := by
  simp only [observed_affine hc]
  constructor
  · intro h
    linarith [h 1 2 (by norm_num) (by norm_num)]
  · rintro rfl
    simp

theorem two_concentrations_identify {d a d' a' c u v : ℝ} (hc : 0 < c) (huv : u ≠ v)
    (hu : observed d a c u = observed d' a' c u)
    (hv : observed d a c v = observed d' a' c v) : d = d' ∧ a = a' := by
  simp only [observed_affine hc] at hu hv
  have heq : (a - a') * (u - v) = 0 := by linarith only [hu, hv]
  have ha := sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right (sub_ne_zero.mpr huv))
  exact ⟨by simpa [ha] using hu, ha⟩

inductive Route
  | interchange
  | stepwise

/-- Batch balances at buffered entering concentration y. S is parent complex,
I the five-coordinate adduct and P the substitution product. The stepwise
second step is irreversible with first-order constant b. -/
def Follows (route : Route) (a b y : ℝ) (S I P : ℝ → ℝ) : Prop :=
  ∀ t, let encounter := channelFlux 1 a (S t) y
       HasDerivAt S (-encounter) t ∧
       match route with
       | .interchange => HasDerivAt I 0 t ∧ HasDerivAt P encounter t
       | .stepwise => HasDerivAt I (encounter - b * I t) t ∧ HasDerivAt P (b * I t) t

/-- When the one-step route is specified, product formation identifies its
bimolecular constant and an initially absent adduct stays absent. -/
theorem interchange_second_order {a b y : ℝ} {S I P : ℝ → ℝ}
    (h : Follows .interchange a b y S I P) (hI : I 0 = 0)
    {t : ℝ} (hS : 0 < S t) (hy : 0 < y) :
    deriv P t / (S t * y) = a ∧ I t = 0 := by
  constructor
  · rw [(h t).2.2.deriv, div_eq_iff (mul_pos hS hy).ne']
    simp [channelFlux, mul_assoc]
  · exact (is_const_of_deriv_eq_zero (fun x => (h x).2.1.differentiableAt)
      (fun x => (h x).2.1.deriv) t 0).trans hI

/-- Both routes give the same measured disappearance coefficient at any
positive parent concentration, irrespective of adduct abundance. -/
theorem parent_loss_both_routes {route : Route} {a b y : ℝ} {S I P : ℝ → ℝ}
    (h : Follows route a b y S I P) {t : ℝ} (hc : 0 < S t) :
    -deriv S t / S t = a * y := by
  rw [(h t).1.deriv, neg_neg, div_eq_iff hc.ne']
  simp [channelFlux]
  ring

/-- Unit encounter and release constants and unit buffered ligand. The two
solutions start with one unit of parent only and have identical parent traces.
An assay with positive threshold e^(-1)/2 distinguishes their adducts at t=1. -/
theorem intermediate_detection_counterexample :
    ∃ S I P Q : ℝ → ℝ, S 0 = 1 ∧ I 0 = 0 ∧ P 0 = 0 ∧ Q 0 = 0 ∧
      Follows .interchange 1 1 1 S (fun _ => 0) P ∧ Follows .stepwise 1 1 1 S I Q ∧
      (∀ t ≥ 0, 0 < S t ∧ 0 ≤ I t ∧ 0 ≤ P t ∧ 0 ≤ Q t) ∧
      0 < Real.exp (-1) / 2 ∧ Real.exp (-1) / 2 < I 1 := by
  let S := fun t : ℝ => Real.exp (-t)
  let I := fun t : ℝ => t * S t
  have hs (t : ℝ) : HasDerivAt S (-S t) t := by
    simpa [S] using ((hasDerivAt_id t).neg.exp)
  have hi (t : ℝ) : HasDerivAt I (S t - I t) t := by
    simpa [I, Pi.mul_def, sub_eq_add_neg] using ((hasDerivAt_id t).mul (hs t))
  refine ⟨S, I, fun t => 1 - S t, fun t => 1 - S t - I t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [S]
  · simp [I]
  · simp [S]
  · simp [I, S]
  · intro t
    exact ⟨by simpa [channelFlux] using hs t, hasDerivAt_const _ _,
      by simpa [channelFlux] using (hs t).const_sub 1⟩
  · intro t
    refine ⟨by simpa [channelFlux] using hs t, by simpa [channelFlux] using hi t, ?_⟩
    convert ((hs t).const_sub 1).sub (hi t) using 1
    simp
  · intro t ht
    have hS : 0 < S t := Real.exp_pos _
    have hi0 : 0 ≤ I t := mul_nonneg ht hS.le
    have hmass : (t + 1) * S t ≤ 1 := by
      simpa [S, Real.exp_neg, ← div_eq_mul_inv] using
        (div_le_one (Real.exp_pos t)).2 (Real.add_one_le_exp t)
    change 0 < S t ∧ 0 ≤ I t ∧ 0 ≤ 1 - S t ∧ 0 ≤ 1 - S t - I t
    dsimp only [I] at hi0 ⊢
    exact ⟨hS, hi0, by linarith, by linarith⟩
  · positivity
  · simp only [I, S, one_mul]
    linarith [Real.exp_pos (-1)]

/-- Molar free energies for a fixed trans ligand in the reactant and activated
states, measured from a common reference. -/
structure Profile where
  reactant : ℝ
  activated : ℝ

def barrier (p : Profile) : ℝ := p.activated - p.reactant

/-- Transition-state population weight times the common kinetic prefactor.
Thermal is R*T in the same molar energy units as the profile. -/
def capture (prefactor thermal : ℝ) (p : Profile) : ℝ :=
  prefactor * Real.exp (-barrier p / thermal)

theorem trans_capture_ratio {prefactor thermal : ℝ} (hf : 0 < prefactor) (p q : Profile) :
    capture prefactor thermal q / capture prefactor thermal p =
      Real.exp ((barrier p - barrier q) / thermal) := by
  unfold capture
  rw [mul_div_mul_left _ _ hf.ne', ← Real.exp_sub]
  congr 1
  ring

/-- Positive entering concentration transmits the activation barrier ordering
to the full substitution rate, with a common ligand-independent channel. -/
theorem trans_rate_lt_iff {prefactor thermal c y : ℝ} (hf : 0 < prefactor)
    (hT : 0 < thermal) (hc : 0 < c) (hy : 0 < y) (d : ℝ) (p q : Profile) :
    observed d (capture prefactor thermal p) c y < observed d (capture prefactor thermal q) c y ↔
      barrier q < barrier p := by
  simp only [observed_affine hc, add_lt_add_iff_left, mul_lt_mul_iff_left₀ hy, capture,
    mul_lt_mul_iff_right₀ hf, Real.exp_lt_exp, div_lt_div_iff_of_pos_right hT, neg_lt_neg_iff]

/-- A calibrated ligand series: along the ranking, the activated-state energy
shift is smaller than the reactant-state shift. The rank can have any order type. -/
theorem trans_series_strictMono {L : Type*} [Preorder L] {prefactor thermal c y : ℝ}
    (hf : 0 < prefactor) (hT : 0 < thermal) (hc : 0 < c) (hy : 0 < y)
    (d : ℝ) (p : L → Profile)
    (hshift : ∀ i j, i < j → (p j).activated - (p i).activated < (p j).reactant - (p i).reactant) :
    StrictMono (fun i => observed d (capture prefactor thermal (p i)) c y) := by
  intro i j hij
  apply (trans_rate_lt_iff hf hT hc hy d (p i) (p j)).2
  unfold barrier
  linarith [hshift i j hij]

/-- For a shared dissociation asymptote, a smaller ground-state dissociation
energy can accompany a smaller substitution rate. Both barriers are positive. -/
theorem ground_state_order_counterexample :
    ∃ (p q : Profile) (asymptote : ℝ), 0 < asymptote - q.reactant ∧
      asymptote - q.reactant < asymptote - p.reactant ∧ 0 < barrier p ∧ 0 < barrier q ∧
      observed 1 (capture 1 1 q) 1 1 < observed 1 (capture 1 1 p) 1 1 := by
  refine ⟨⟨0, 2⟩, ⟨1, 4⟩, 5, by norm_num, by norm_num, by norm_num [barrier],
    by norm_num [barrier], ?_⟩
  apply (trans_rate_lt_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ _).2
  norm_num [barrier]

/-- A positive-concentration mixed-channel comparison for two trans ligands. -/
structure ModelAssumptions where
  complexConc : ℝ
  enteringConc : ℝ
  solventRate : ℝ
  prefactor : ℝ
  thermal : ℝ
  weak : Profile
  strong : Profile
  complex_pos : 0 < complexConc
  entering_pos : 0 < enteringConc
  solvent_pos : 0 < solventRate
  prefactor_pos : 0 < prefactor
  thermal_pos : 0 < thermal
  energy_shift : strong.activated - weak.activated < strong.reactant - weak.reactant

example : Nonempty ModelAssumptions :=
  ⟨⟨1, 1, 1, 1, 1, ⟨0, 2⟩, ⟨0, 1⟩, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩⟩

theorem modelAssumptions_bridge (m : ModelAssumptions) :
    let a := capture m.prefactor m.thermal m.weak
    let a' := capture m.prefactor m.thermal m.strong
    let n := ligandOrder m.solventRate a m.complexConc m.enteringConc
    0 < n ∧ n < 1 ∧ observed m.solventRate a m.complexConc m.enteringConc <
      observed m.solventRate a' m.complexConc m.enteringConc := by
  dsimp only
  have ha : 0 < capture m.prefactor m.thermal m.weak := mul_pos m.prefactor_pos (Real.exp_pos _)
  have h : Active m.solventRate (capture m.prefactor m.thermal m.weak) :=
    ⟨m.solvent_pos.le, ha.le, add_pos m.solvent_pos ha⟩
  obtain ⟨hl, hu⟩ := (mixed_order_iff h m.complex_pos m.entering_pos).2 ⟨m.solvent_pos, ha⟩
  refine ⟨hl, hu, (trans_rate_lt_iff m.prefactor_pos m.thermal_pos m.complex_pos
    m.entering_pos _ _ _).2 ?_⟩
  unfold barrier
  linarith [m.energy_shift]

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions := by
  refine ⟨⟨1, 1, 1, 1, 1, ⟨0, 2⟩, ⟨0, 1⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> norm_num

end ChemPaperLib.OrganicAndInorganic.LigandSubstitutionMechanisms
