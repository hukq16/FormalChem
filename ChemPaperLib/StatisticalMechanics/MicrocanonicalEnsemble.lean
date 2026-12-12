import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
# The microcanonical ensemble

Counting measure conditioned on a nonempty finite energy shell gives the
microstate probabilities. Their Gibbs entropy yields Boltzmann's formula.
For independent systems with separately fixed energies the shell is a product.

Temperature is the energy derivative with respect to entropy at fixed external
parameters. For discrete spectra its differential interpretation requires a
specified smooth interpolation of the shell counts. An unbounded spectrum
alone need not have increasing multiplicities. Two distinguishable oscillator
modes in units of one energy quantum give an exact growing example; energies
are measured above the ground state.

Reference: Pathria and Beale, Statistical Mechanics, 3rd ed., Chapters 1-2.
-/

namespace ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble

noncomputable section

open scoped Topology
variable {α β : Type*}

/-- The exact energy fiber in a finite collection of microstates. -/
def energyShell (states : Finset α) (energy : α → ℝ) (E : ℝ) : Finset α :=
  states.filter fun x => energy x = E

theorem mem_energyShell {states : Finset α} {energy : α → ℝ} {E : ℝ} {x : α} :
    x ∈ energyShell states energy E ↔ x ∈ states ∧ energy x = E :=
  Finset.mem_filter

/-- The fraction of shell states belonging to a given event. -/
def shellProbability (shell event : Finset α) : ℝ := by
  classical
  exact ((event ∩ shell).card : ℝ) / shell.card

theorem singleton_probability {s : Finset α} {x : α} (hx : x ∈ s) :
    shellProbability s {x} = (s.card : ℝ)⁻¹ := by
  classical
  simp [shellProbability, Finset.singleton_inter_of_mem hx, one_div]

theorem probability_outside_shell {s : Finset α} {x : α} (hx : x ∉ s) :
    shellProbability s {x} = 0 := by
  classical
  simp [shellProbability, hx]

theorem equal_a_priori {s : Finset α} {x y : α} (hx : x ∈ s) (hy : y ∈ s) :
    shellProbability s {x} = shellProbability s {y} :=
  (singleton_probability hx).trans (singleton_probability hy).symm

theorem shell_probability_normalized {s : Finset α} (hs : s.Nonempty) :
    ∑ x ∈ s, shellProbability s {x} = 1 := by
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  calc
    _ = ∑ _x ∈ s, (s.card : ℝ)⁻¹ := Finset.sum_congr rfl fun _ hx => singleton_probability hx
    _ = 1 := by simp [nsmul_eq_mul, hc]

/-- Gibbs entropy of the conditional counting distribution. -/
def shellEntropy (k : ℝ) (s : Finset α) : ℝ :=
  -k * ∑ x ∈ s, shellProbability s {x} * Real.log (shellProbability s {x})

theorem boltzmann_entropy {s : Finset α} (hs : s.Nonempty) (k : ℝ) :
    shellEntropy k s = k * Real.log s.card := by
  unfold shellEntropy
  have hsum : (∑ x ∈ s, shellProbability s {x} * Real.log (shellProbability s {x})) =
      ∑ x ∈ s, shellProbability s {x} * (-Real.log s.card) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [singleton_probability hx, Real.log_inv]
  rw [hsum, ← Finset.sum_mul, shell_probability_normalized hs]
  ring

theorem independent_probability_mul (s a : Finset α) (t b : Finset β) :
    shellProbability (s ×ˢ t) (a ×ˢ b) = shellProbability s a * shellProbability t b := by
  classical
  calc
    _ = (((a ∩ s) ×ˢ (b ∩ t)).card : ℝ) / (s ×ˢ t).card := by
      unfold shellProbability
      congr 3
      ext p
      simp only [Finset.mem_inter, Finset.mem_product]
      tauto
    _ = _ := by
      simp only [shellProbability, Finset.card_product, Nat.cast_mul]
      ring

theorem independent_entropy_add {s : Finset α} {t : Finset β}
    (hs : s.Nonempty) (ht : t.Nonempty) (k : ℝ) :
    shellEntropy k (s ×ˢ t) = shellEntropy k s + shellEntropy k t := by
  have hs' : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  have ht' : (t.card : ℝ) ≠ 0 := by exact_mod_cast ht.card_pos.ne'
  rw [boltzmann_entropy (hs.product ht), boltzmann_entropy hs, boltzmann_entropy ht,
    Finset.card_product, Nat.cast_mul, Real.log_mul hs' ht', mul_add]

/-- Entropy on a real energy coordinate for a chosen multiplicity interpolation. -/
def entropyProfile (k : ℝ) (count : ℝ → ℝ) (E : ℝ) : ℝ := k * Real.log (count E)

/-- The caloric derivative dU/dS at fixed external parameters. -/
def temperature (energyOfEntropy : ℝ → ℝ) (S : ℝ) : ℝ := deriv energyOfEntropy S

theorem entropyProfile_hasDerivAt {count : ℝ → ℝ} {E slope : ℝ} (k : ℝ)
    (hc : HasDerivAt count slope E) (hpos : 0 < count E) :
    HasDerivAt (entropyProfile k count) (k * (slope / count E)) E :=
  (hc.log hpos.ne').const_mul k

theorem temperature_eq_inv_entropy_deriv {U S : ℝ → ℝ} {E : ℝ}
    (hU : DifferentiableAt ℝ U (S E)) (hS : DifferentiableAt ℝ S E)
    (hinv : U ∘ S =ᶠ[𝓝 E] id) :
    temperature U (S E) = (deriv S E)⁻¹ := by
  have h := (hU.hasDerivAt.comp E hS.hasDerivAt).congr_of_eventuallyEq hinv.symm
  have hmul := h.unique (hasDerivAt_id E)
  exact eq_inv_of_mul_eq_one_left hmul

theorem temperature_pos_of_count_growth {k E slope : ℝ} {count U : ℝ → ℝ}
    (hk : 0 < k) (hc : HasDerivAt count slope E) (hcount : 0 < count E) (hg : 0 < slope)
    (hU : DifferentiableAt ℝ U (entropyProfile k count E))
    (hinv : U ∘ entropyProfile k count =ᶠ[𝓝 E] id) :
    0 < temperature U (entropyProfile k count E) := by
  have hS := entropyProfile_hasDerivAt k hc hcount
  rw [temperature_eq_inv_entropy_deriv hU hS.differentiableAt hinv, hS.deriv]
  exact inv_pos.mpr (mul_pos hk (div_pos hg hcount))

/-- Two oscillator occupation numbers with fixed total excitation. -/
def oscillatorShell (n : ℕ) : Finset (ℕ × ℕ) := Finset.antidiagonal n

theorem oscillator_spectrum_unbounded (B : ℝ) :
    ∃ (n : ℕ) (p : ℕ × ℕ), B < n ∧ p ∈ oscillatorShell n ∧ p.1 + p.2 = n := by
  obtain ⟨n, hn⟩ := exists_nat_gt B
  exact ⟨n, (n, 0), hn, by simp [oscillatorShell], Nat.add_zero n⟩

theorem oscillator_shell_card (n : ℕ) : (oscillatorShell n).card = n + 1 := by
  simp [oscillatorShell]

theorem oscillator_entropy_interpolation (k : ℝ) (n : ℕ) :
    shellEntropy k (oscillatorShell n) = entropyProfile k (fun E => E + 1) n := by
  have h : (oscillatorShell n).Nonempty := Finset.card_pos.mp (by rw [oscillator_shell_card]; omega)
  rw [boltzmann_entropy h, oscillator_shell_card]
  simp [entropyProfile]

/-- Energy coordinate obtained by inverting the oscillator entropy profile. -/
def oscillatorEnergy (k S : ℝ) : ℝ := Real.exp (S / k) - 1

theorem oscillator_temperature {k E : ℝ} (hk : 0 < k) (hE : 0 ≤ E) :
    temperature (oscillatorEnergy k) (entropyProfile k (fun x => x + 1) E) = (E + 1) / k ∧
    0 < temperature (oscillatorEnergy k) (entropyProfile k (fun x => x + 1) E) := by
  have hpos : 0 < E + 1 := by linarith
  have hcount : HasDerivAt (fun x : ℝ => x + 1) 1 E := (hasDerivAt_id E).add_const 1
  have hS := entropyProfile_hasDerivAt k hcount hpos
  have hU : Differentiable ℝ (oscillatorEnergy k) := by unfold oscillatorEnergy; fun_prop
  have hinv : oscillatorEnergy k ∘ entropyProfile k (fun x => x + 1) =ᶠ[𝓝 E] id := by
    filter_upwards [lt_mem_nhds (show -1 < E by linarith)] with x hx
    simp [Function.comp_apply, oscillatorEnergy, entropyProfile, hk.ne',
      Real.exp_log (show 0 < x + 1 by linarith)]
  rw [temperature_eq_inv_entropy_deriv (hU _) hS.differentiableAt hinv, hS.deriv]
  constructor
  · simp [div_eq_mul_inv, mul_comm]
  · exact inv_pos.mpr (mul_pos hk (div_pos one_pos hpos))

/-- A family of discrete shells, its count interpolation, and a local caloric coordinate. -/
structure ModelAssumptions where
  State : Type
  shells : ℕ → Finset State
  energy : ℕ → ℝ
  level : ℕ
  occupied : (shells level).Nonempty
  k : ℝ
  k_pos : 0 < k
  count : ℝ → ℝ
  interpolates : ∀ n, count (energy n) = (shells n).card
  slope : ℝ
  count_deriv : HasDerivAt count slope (energy level)
  growth : 0 < slope
  caloric : ℝ → ℝ
  caloric_regular : DifferentiableAt ℝ caloric (entropyProfile k count (energy level))
  caloric_inverse : caloric ∘ entropyProfile k count =ᶠ[𝓝 (energy level)] id

/-- The two-oscillator shell at unit excitation has a smooth inverse caloric coordinate. -/
theorem modelAssumptions_nonempty : Nonempty ModelAssumptions := by
  refine ⟨{
    State := ℕ × ℕ
    shells := oscillatorShell
    energy := Nat.cast
    level := 1
    occupied := Finset.card_pos.mp (by simp [oscillator_shell_card])
    k := 1
    k_pos := one_pos
    count := fun E => E + 1
    interpolates := fun n => by simp [oscillator_shell_card]
    slope := 1
    count_deriv := (hasDerivAt_id _).add_const 1
    growth := one_pos
    caloric := oscillatorEnergy 1
    caloric_regular := by unfold oscillatorEnergy; fun_prop
    caloric_inverse := ?_ }⟩
  filter_upwards [lt_mem_nhds (show (0 : ℝ) < (1 : ℕ) by norm_num)] with x hx
  simp [Function.comp_apply, oscillatorEnergy, entropyProfile, Real.exp_log (by linarith : 0 < x + 1)]

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    shellEntropy M.k (M.shells M.level) = entropyProfile M.k M.count (M.energy M.level) ∧
    0 < temperature M.caloric (shellEntropy M.k (M.shells M.level)) := by
  have heq : shellEntropy M.k (M.shells M.level) = entropyProfile M.k M.count (M.energy M.level) := by
    rw [boltzmann_entropy M.occupied, entropyProfile, M.interpolates]
  have hpos : 0 < M.count (M.energy M.level) := by
    rw [M.interpolates]
    exact_mod_cast M.occupied.card_pos
  exact ⟨heq, heq ▸ temperature_pos_of_count_growth M.k_pos M.count_deriv hpos M.growth
    M.caloric_regular M.caloric_inverse⟩

end

end ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble
