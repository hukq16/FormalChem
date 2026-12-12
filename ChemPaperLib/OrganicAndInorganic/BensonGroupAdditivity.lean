import ChemPaperLib.Thermodynamics.OpenThermodynamics
import Mathlib.Tactic

/-!
# Benson group additivity at 298 K

Benson, Thermochemical Kinetics (2nd ed., 1976), Ch. 2. An occurrence list
records first-shell groups. Each occurrence contributes its tabulated ideal-gas
increment and each species has a separate zero-order correction. The estimates
and their empirical uncertainties are inputs to this model.

For the isomer constructions, lists describe chains of interchangeable units
between two fixed, distinguishable end groups. Their order then has constitutional
meaning. Element inventories below omit the common end groups. Substitution
requires units with the same element inventory and compatible attachment sites.
These are constructions in this chain model, not a graph realization theorem for
arbitrary Benson count vectors.
-/

namespace ChemPaperLib.OrganicAndInorganic.BensonGroupAdditivity

open ChemPaperLib.Thermodynamics
open scoped BigOperators
noncomputable section

variable {G E I : Type*}

/-- Accumulate one increment per occurrence, with a zero-order offset. -/
def estimate (w : G → ℝ) (c : ℝ) (xs : List G) : ℝ := c + (xs.map w).sum

/-- Element counts of the units of a chain. -/
def composition (atoms : G → E → ℕ) (xs : List G) (e : E) : ℕ :=
  (xs.map (fun g => atoms g e)).sum

/-- Grouping individual occurrences gives the count-vector inner product. -/
theorem enthalpy_count_formula [Fintype G] [DecidableEq G] (w : G → ℝ) (c : ℝ)
    (xs : List G) : estimate w c xs = c + ∑ g, (xs.count g : ℝ) * w g := by
  unfold estimate
  congr 1
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have step (g : G) : (((a :: xs).count g : ℕ) : ℝ) * w g =
        (if g = a then w g else 0) + (xs.count g : ℝ) * w g := by
      by_cases h : g = a
      · subst g
        simp [List.count_cons_self, add_mul]
        ring
      · simp [h, Ne.symm h]
    simp [step, Finset.sum_add_distrib, ih]

/-- Concatenation at fixed correction is affine in the two count vectors. -/
theorem enthalpy_append (w : G → ℝ) (c : ℝ) (xs ys : List G) :
    estimate w c (xs ++ ys) = estimate w c xs + estimate w c ys - c := by
  simp [estimate]
  ring

/-- Permuting the same group occurrences preserves every elemental balance. -/
theorem composition_of_perm (atoms : G → E → ℕ) {xs ys : List G} (h : xs.Perm ys) :
    composition atoms xs = composition atoms ys := by
  funext e
  exact (h.map (fun g => atoms g e)).sum_eq

/-- Distinct ordered chains can coincide in composition and in every additive estimate. -/
theorem distinct_chains_same_estimates (atoms : G → E → ℕ) {a b : G} (hab : a ≠ b) :
    ∃ xs ys : List G, xs ≠ ys ∧ composition atoms xs = composition atoms ys ∧
      ∀ (w : G → ℝ) (c : ℝ), estimate w c xs = estimate w c ys := by
  refine ⟨[a, b], [b, a], by simp [hab], composition_of_perm atoms (List.Perm.swap ..), ?_⟩
  intro w c
  simp [estimate, add_comm]

private theorem replicate_gap (atoms : G → E → ℕ) (w : G → ℝ) (c : ℝ) {a b : G}
    (sameAtoms : atoms a = atoms b) (n : ℕ) :
    composition atoms (List.replicate n a) = composition atoms (List.replicate n b) ∧
    estimate w c (List.replicate n a) - estimate w c (List.replicate n b) =
      (n : ℝ) * (w a - w b) := by
  constructor
  · funext e
    simp [composition, sameAtoms]
  · simp [estimate, List.sum_replicate]
    ring

/-- Swapping equal-formula units realizes any nonzero integral multiple of their
increment gap. Distinct estimates witness distinct constitutions. -/
theorem isomers_prescribed_enthalpy_gap (atoms : G → E → ℕ) (w : G → ℝ) (c : ℝ)
    {a b : G} (sameAtoms : atoms a = atoms b) (different : w a ≠ w b)
    (k : ℤ) (hk : k ≠ 0) :
    ∃ xs ys : List G, xs ≠ ys ∧ composition atoms xs = composition atoms ys ∧
      estimate w c xs - estimate w c ys = (k : ℝ) * (w a - w b) := by
  have gap : ∃ xs ys : List G, composition atoms xs = composition atoms ys ∧
      estimate w c xs - estimate w c ys = (k : ℝ) * (w a - w b) := by
    cases k with
    | ofNat n => exact ⟨_, _, replicate_gap atoms w c sameAtoms n⟩
    | negSucc n =>
      obtain ⟨hc, hw⟩ := replicate_gap atoms w c sameAtoms (n + 1)
      refine ⟨_, _, hc.symm, ?_⟩
      push_cast at hw ⊢
      linarith
  obtain ⟨xs, ys, hc, hw⟩ := gap
  refine ⟨xs, ys, ?_, hc, hw⟩
  rintro rfl
  rw [sub_self] at hw
  exact (mul_ne_zero (by exact_mod_cast hk) (sub_ne_zero.mpr different)) hw.symm

/-- Change of the log-partition term on identifying equivalent orientations. -/
def symmetryShift (R q : ℝ) (sigma : ℕ+) : ℝ :=
  R * (Real.log (q / (sigma : ℝ)) - Real.log q)

theorem symmetry_entropy_shift (R : ℝ) {q : ℝ} (hq : 0 < q) (sigma : ℕ+) :
    symmetryShift R q sigma = -R * Real.log (sigma : ℝ) := by
  have hs : (0 : ℝ) < sigma := by exact_mod_cast sigma.property
  rw [symmetryShift, Real.log_div hq.ne' hs.ne']
  ring

variable [Fintype I]

section ReactionGroups
variable [Fintype G] [DecidableEq G]

/-- Signed stoichiometric sum with positive coefficients for products. -/
def reaction (nu : I → ℤ) (f : I → ℝ) : ℝ := ∑ i, (nu i : ℝ) * f i

/-- Net number of occurrences of a group across a reaction. -/
def groupChange (nu : I → ℤ) (xs : I → List G) (g : G) : ℝ :=
  reaction nu (fun i => ((xs i).count g : ℝ))

private theorem reaction_add (nu : I → ℤ) (f h : I → ℝ) :
    reaction nu (fun i => f i + h i) = reaction nu f + reaction nu h := by
  simp [reaction, mul_add, Finset.sum_add_distrib]

/-- The count matrix contracts with stoichiometry before the increments are applied. -/
theorem reaction_enthalpy (nu : I → ℤ) (xs : I → List G) (w : G → ℝ) (c : I → ℝ) :
    reaction nu (fun i => estimate w (c i) (xs i)) =
      reaction nu c + ∑ g, groupChange nu xs g * w g := by
  simp_rw [enthalpy_count_formula]
  rw [reaction_add]
  congr 1
  simpa [reaction, groupChange, stoichPotential, blockFlux, mul_comm] using
    (sum_stoichPotential (fun g i => ((xs i).count g : ℤ)) w (fun i => (nu i : ℝ)))

/-- The entropy difference includes the net symmetry correction in addition to
the group and zero-order terms. -/
theorem reaction_entropy (nu : I → ℤ) (xs : I → List G) (w : G → ℝ) (c q : I → ℝ)
    (R : ℝ) (sigma : I → ℕ+) (hq : ∀ i, 0 < q i) :
    reaction nu (fun i => estimate w (c i) (xs i) + symmetryShift R (q i) (sigma i)) =
      reaction nu c + ∑ g, groupChange nu xs g * w g -
        R * reaction nu (fun i => Real.log (sigma i : ℝ)) := by
  rw [reaction_add, reaction_enthalpy]
  simp only [symmetry_entropy_shift R (hq _) _, reaction, Finset.mul_sum]
  simp only [mul_neg, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg, mul_left_comm]

/-- At the reference temperature heat capacity uses its own group increments. -/
theorem reaction_heatCapacity (nu : I → ℤ) (xs : I → List G) (cp : G → ℝ) :
    reaction nu (fun i => estimate cp 0 (xs i)) = ∑ g, groupChange nu xs g * cp g := by
  simpa [reaction] using reaction_enthalpy nu xs cp (fun _ => 0)

/-- Conservation of all first-shell groups leaves only the zero-order corrections. -/
theorem group_balanced_cancellation (nu : I → ℤ) (xs : I → List G)
    (balanced : ∀ g, groupChange nu xs g = 0) (w : G → ℝ) (c : I → ℝ) :
    reaction nu (fun i => estimate w (c i) (xs i)) = reaction nu c := by
  simp [reaction_enthalpy, balanced]

/-- An isodesmic reaction conserves each bond type. Only the bond-additive
part cancels; the first-shell residual and corrections remain. Bond allocations
per group may be fractional to account for sharing a bond between centers. -/
theorem isodesmic_cancellation {B : Type*} [Fintype B] (nu : I → ℤ) (xs : I → List G)
    (bonds : G → B → ℝ) (energy : B → ℝ) (residual : G → ℝ) (c : I → ℝ)
    (balanced : ∀ b, ∑ g, groupChange nu xs g * bonds g b = 0) :
    reaction nu (fun i => estimate (fun g => (∑ b, bonds g b * energy b) + residual g)
      (c i) (xs i)) = reaction nu c + ∑ g, groupChange nu xs g * residual g := by
  rw [reaction_enthalpy]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm (f := fun g b => groupChange nu xs g * bonds g b * energy b)]
  simp [← Finset.sum_mul, balanced]

end ReactionGroups

/-- A homologous series with fixed ends inserts one copy of the same CH2 environment. -/
def homolog (base : List G) (ch2 : G) (n : ℕ) : List G := base ++ List.replicate n ch2

theorem homologous_CH2_increment (w : G → ℝ) (c : ℝ) (base : List G) (ch2 : G) (n : ℕ) :
    estimate w c (homolog base ch2 (n + 1)) - estimate w c (homolog base ch2 n) = w ch2 := by
  simp [homolog, estimate, List.replicate_succ]

/-- Transferring one common CH2 group between two series cancels its increment. -/
theorem homologous_exchange (w : G → ℝ) (ca cb : ℝ) (a b : List G) (ch2 : G) (m n : ℕ) :
    estimate w ca (homolog a ch2 (m + 1)) + estimate w cb (homolog b ch2 n) -
      (estimate w ca (homolog a ch2 m) + estimate w cb (homolog b ch2 (n + 1))) = 0 := by
  linarith [homologous_CH2_increment w ca a ch2 m, homologous_CH2_increment w cb b ch2 n]

/-- For equal group inventories and offsets, the isomerization entropy depends on
the ratio of symmetry numbers. -/
theorem entropy_of_permuted_groups (w : G → ℝ) (c R : ℝ) {xs ys : List G} (h : xs.Perm ys)
    {qx qy : ℝ} (hx : 0 < qx) (hy : 0 < qy) (sx sy : ℕ+) :
    (estimate w c ys + symmetryShift R qy sy) - (estimate w c xs + symmetryShift R qx sx) =
      -R * Real.log ((sy : ℝ) / (sx : ℝ)) := by
  have he := (h.map w).sum_eq
  have hsx : (0 : ℝ) < sx := by exact_mod_cast sx.property
  have hsy : (0 : ℝ) < sy := by exact_mod_cast sy.property
  rw [symmetry_entropy_shift R hx, symmetry_entropy_shift R hy, Real.log_div hsy.ne' hsx.ne']
  simp only [estimate, he]
  ring

/-- Empirical errors propagate with absolute stoichiometric coefficients. -/
theorem reaction_uncertainty (nu : I → ℤ) (observed fitted radius : I → ℝ)
    (bound : ∀ i, |observed i - fitted i| ≤ radius i) :
    |reaction nu observed - reaction nu fitted| ≤ ∑ i, |(nu i : ℝ)| * radius i := by
  simp only [reaction, ← Finset.sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ ∑ i, |(nu i : ℝ) * (observed i - fitted i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (bound i) (abs_nonneg _)

/-- Ideal-gas formation enthalpy data at the reference temperature. The user
supplies a species-specific uncertainty from calibration or measurement. -/
structure ModelAssumptions (G I : Type*) where
  groups : I → List G
  increments : G → ℝ
  offset : I → ℝ
  observed : I → ℝ
  radius : I → ℝ
  withinRadius : ∀ i, |observed i - estimate increments (offset i) (groups i)| ≤ radius i

theorem modelAssumptions_bridge [Fintype G] [DecidableEq G] (M : ModelAssumptions G I) (nu : I → ℤ) :
    |reaction nu M.observed -
      (reaction nu M.offset + ∑ g, groupChange nu M.groups g * M.increments g)| ≤
      ∑ i, |(nu i : ℝ)| * M.radius i := by
  rw [← reaction_enthalpy]
  exact reaction_uncertainty nu M.observed _ M.radius M.withinRadius

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions Unit Unit) :=
  ⟨{
    groups := fun _ => [()]
    increments := fun _ => 1
    offset := fun _ => 0
    observed := fun _ => 1
    radius := fun _ => 0
    withinRadius := fun _ => by simp [estimate] }⟩

end ChemPaperLib.OrganicAndInorganic.BensonGroupAdditivity
