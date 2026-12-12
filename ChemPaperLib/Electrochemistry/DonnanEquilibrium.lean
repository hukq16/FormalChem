import ChemPaperLib.Electrochemistry.ElectrochemicalPotential
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Donnan membrane equilibrium

## ModelAssumptions

Ideal activities are concentrations measured relative to a common standard concentration.
Both mobile ions equilibrate across the membrane with the same species standards on both sides.
The concentrations, gas constant, absolute temperature and Faraday constant are positive.
Each reservoir ion has concentration `s`. The signed immobile charge inside, in monovalent
concentration units, is `q`.
Internal electroneutrality therefore reads `p + q = n`. The pressure is the ideal
mobile-ion contribution relative to the reservoir.

Reference: F. G. Donnan, *Theorie der Membrangleichgewichte und Membranpotentiale bei
Vorhandensein von nicht dialysierenden Elektrolyten*, Z. Elektrochem. 17 (1911), 572–581.
-/

namespace ChemPaperLib.Electrochemistry.DonnanEquilibrium

open ElectrochemicalPotential Filter
open scoped Topology

noncomputable section

/-- The same ideal species at equal electrochemical potential inside and outside. -/
def IonEquilibrium (μ₀ R T z F cIn cOut φIn φOut : ℝ) : Prop :=
  electrochem (μ₀ + R * T * Real.log cIn) z F φIn =
    electrochem (μ₀ + R * T * Real.log cOut) z F φOut

variable {μ₀ μp μn R T z F p n po no s q φIn φOut : ℝ}

/-- In-minus-out potential from either mobile ion, with its signed valence. -/
theorem ionEquilibrium_iff_potential {cIn cOut : ℝ} (hi : 0 < cIn) (ho : 0 < cOut)
    (hzF : z * F ≠ 0) :
    IonEquilibrium μ₀ R T z F cIn cOut φIn φOut ↔
      φIn - φOut = R * T / (z * F) * Real.log (cOut / cIn) := by
  unfold IonEquilibrium
  rw [eq_comm, electrochem_eq_iff_galvani hzF, Real.log_div ho.ne' hi.ne']
  unfold galvaniDrop
  ring_nf

/-- The cation and anion compute the same potential with opposite charge signs. -/
theorem potential_from_both_ions (hp : 0 < p) (hn : 0 < n) (hpo : 0 < po)
    (hno : 0 < no) (hz : 0 < z) (hF : 0 < F)
    (ep : IonEquilibrium μp R T z F p po φIn φOut)
    (en : IonEquilibrium μn R T (-z) F n no φIn φOut) :
    φIn - φOut = R * T / (z * F) * Real.log (po / p) ∧
    φIn - φOut = R * T / (-z * F) * Real.log (no / n) :=
  ⟨(ionEquilibrium_iff_potential hp hpo (mul_ne_zero hz.ne' hF.ne')).mp ep,
   (ionEquilibrium_iff_potential hn hno (mul_ne_zero (neg_ne_zero.mpr hz.ne') hF.ne')).mp en⟩

/-- For charges +az and −bz, b cations and a anions form a neutral combination.
The weighted sum eliminates the membrane potential. -/
theorem valence_power_product {a b : ℕ} (hp : 0 < p) (hn : 0 < n) (hpo : 0 < po)
    (hno : 0 < no) (hRT : R * T ≠ 0)
    (ep : IonEquilibrium μp R T (a * z) F p po φIn φOut)
    (en : IonEquilibrium μn R T (-(b * z)) F n no φIn φOut) :
    p ^ b * n ^ a = po ^ b * no ^ a := by
  apply Real.log_injOn_pos (mul_pos (pow_pos hp _) (pow_pos hn _))
    (mul_pos (pow_pos hpo _) (pow_pos hno _))
  change Real.log (p ^ b * n ^ a) = Real.log (po ^ b * no ^ a)
  rw [Real.log_mul (pow_ne_zero _ hp.ne') (pow_ne_zero _ hn.ne'),
    Real.log_mul (pow_ne_zero _ hpo.ne') (pow_ne_zero _ hno.ne')]
  simp only [Real.log_pow]
  apply mul_left_cancel₀ hRT
  unfold IonEquilibrium electrochem at ep en
  linear_combination (b : ℝ) * ep + (a : ℝ) * en

/-- A 1:1 salt has equal concentration products for any common valence magnitude. -/
theorem symmetric_product (hp : 0 < p) (hn : 0 < n) (hpo : 0 < po) (hno : 0 < no)
    (hRT : R * T ≠ 0) (ep : IonEquilibrium μp R T z F p po φIn φOut)
    (en : IonEquilibrium μn R T (-z) F n no φIn φOut) : p * n = po * no := by
  simpa using valence_power_product (z := z) (a := 1) (b := 1) hp hn hpo hno hRT
    (by simpa using ep) (by simpa using en)

/-- Positive branch of the quadratic for the internal cation concentration. -/
def cation (s q : ℝ) : ℝ := (Real.sqrt (q ^ 2 + 4 * s ^ 2) - q) / 2

/-- Reversing the fixed charge exchanges the two mobile ions. -/
def anion (s q : ℝ) : ℝ := cation s (-q)

/-- Positive concentrations satisfying electroneutrality and the reservoir product law. -/
def IsComposition (s q p n : ℝ) : Prop :=
  0 < p ∧ 0 < n ∧ p + q = n ∧ p * n = s ^ 2

private theorem cation_pos (hs : 0 < s) (q : ℝ) : 0 < cation s q := by
  have h : q < Real.sqrt (q ^ 2 + 4 * s ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by nlinarith [sq_pos_of_pos hs])
  unfold cation
  linarith

/-- The explicit pair solves both constraints for every signed fixed charge. -/
theorem equilibrium_composition (hs : 0 < s) (q : ℝ) :
    IsComposition s q (cation s q) (anion s q) := by
  refine ⟨cation_pos hs q, cation_pos hs (-q), ?_, ?_⟩ <;>
    simp only [anion, cation, neg_sq, sub_neg_eq_add]
  · ring
  · nlinarith [Real.sq_sqrt (show 0 ≤ q ^ 2 + 4 * s ^ 2 by positivity)]

/-- Positivity selects the square root of the discriminant as the sum of the ions. -/
theorem composition_eq (h : IsComposition s q p n) :
    p = cation s q ∧ n = anion s q := by
  obtain ⟨hp, hn, hcharge, hprod⟩ := h
  have hsq : q ^ 2 + 4 * s ^ 2 = (p + n) ^ 2 := by
    rw [← hprod, show q = n - p by linarith]
    ring
  simp only [anion, cation, neg_sq, sub_neg_eq_add, hsq, Real.sqrt_sq (add_pos hp hn).le]
  constructor <;> linarith

/-- There is exactly one positive internal concentration pair. -/
theorem existsUnique_composition (hs : 0 < s) (q : ℝ) :
    ∃! c : ℝ × ℝ, IsComposition s q c.1 c.2 :=
  ⟨(cation s q, anion s q), equilibrium_composition hs q,
    fun _ h => Prod.ext (composition_eq h).1 (composition_eq h).2⟩

/-- Cation partition ratio, inside divided by outside. -/
def partitionRatio (s q : ℝ) : ℝ := cation s q / s

theorem partitionRatio_formula (s q : ℝ) :
    partitionRatio s q = (-q + Real.sqrt (q ^ 2 + 4 * s ^ 2)) / (2 * s) := by
  unfold partitionRatio cation
  ring

/-- Charge reversal reciprocates the partition ratio by exchanging cation and anion. -/
theorem partitionRatio_neg (hs : 0 < s) (q : ℝ) :
    partitionRatio s (-q) = (partitionRatio s q)⁻¹ := by
  have h := (equilibrium_composition hs q).2.2.2
  change cation s q * cation s (-q) = s ^ 2 at h
  unfold partitionRatio
  field_simp [hs.ne', (cation_pos hs q).ne']
  linarith only [h]

theorem partitionRatio_hasDerivAt (hs : 0 < s) (q : ℝ) :
    HasDerivAt (partitionRatio s) ((q / Real.sqrt (q ^ 2 + 4 * s ^ 2) - 1) / (2 * s)) q := by
  have hd : 0 < q ^ 2 + 4 * s ^ 2 := by positivity
  have h := (((((hasDerivAt_pow 2 q).add_const (4 * s ^ 2)).sqrt hd.ne').sub
    (hasDerivAt_id q)).div_const 2).div_const s
  convert h using 1
  · rfl
  · simp
    ring

theorem partitionRatio_strictAnti (hs : 0 < s) : StrictAnti (partitionRatio s) := by
  apply strictAnti_of_deriv_neg
  intro q
  rw [(partitionRatio_hasDerivAt hs q).deriv]
  apply div_neg_of_neg_of_pos _ (by positivity)
  apply sub_neg.mpr
  rw [div_lt_one (Real.sqrt_pos.2 (by positivity))]
  exact Real.lt_sqrt_of_sq_lt (by nlinarith [sq_pos_of_pos hs])

/-- Explicit potential of a monovalent salt, written using the cation partition ratio. -/
def potential (R T F s q : ℝ) : ℝ := R * T / F * Real.log ((partitionRatio s q)⁻¹)

/-- The explicit solution gives the actual membrane potential of any equilibrated,
electroneutral 1:1 system. -/
theorem potential_eq_of_equilibrium (hs : 0 < s) (hp : 0 < p) (hn : 0 < n)
    (hRT : R * T ≠ 0) (hF : F ≠ 0) (he : p + q = n)
    (ep : IonEquilibrium μp R T 1 F p s φIn φOut)
    (en : IonEquilibrium μn R T (-1) F n s φIn φOut) :
    φIn - φOut = potential R T F s q := by
  have hprod := symmetric_product hp hn hs hs hRT ep en
  have hc : IsComposition s q p n := ⟨hp, hn, he, by simpa [pow_two] using hprod⟩
  have hφ := (ionEquilibrium_iff_potential hp hs (by simpa using hF)).mp ep
  simpa [potential, partitionRatio, ← (composition_eq hc).1] using hφ

/-- The computed concentrations realize electrochemical equilibrium for both ions at
any exterior reference potential. -/
theorem explicit_ion_equilibria (hs : 0 < s) (hF : F ≠ 0) (μp μn R T q φOut : ℝ) :
    IonEquilibrium μp R T 1 F (cation s q) s (φOut + potential R T F s q) φOut ∧
    IonEquilibrium μn R T (-1) F (anion s q) s (φOut + potential R T F s q) φOut := by
  have hp := cation_pos hs q
  have hn : 0 < anion s q := cation_pos hs (-q)
  rw [ionEquilibrium_iff_potential hp hs (by simpa using hF),
    ionEquilibrium_iff_potential hn hs (by simpa using hF)]
  have hr : s / anion s q = partitionRatio s q := by
    calc s / anion s q = (partitionRatio s (-q))⁻¹ := by simp [partitionRatio, anion]
         _ = partitionRatio s q := by rw [partitionRatio_neg hs, inv_inv]
  constructor
  · simp [potential, partitionRatio]
  · rw [hr]
    simp [potential, div_neg]

theorem potential_eq_zero_iff (hs : 0 < s) (hRT : R * T ≠ 0) (hF : F ≠ 0) (q : ℝ) :
    potential R T F s q = 0 ↔ q = 0 := by
  have h0 : partitionRatio s 0 = 1 := by
    have hc : IsComposition s 0 s s := ⟨hs, hs, by ring, by ring⟩
    simp [partitionRatio, ← (composition_eq hc).1, hs.ne']
  have hr := div_pos (cation_pos hs q) hs
  change 0 < partitionRatio s q at hr
  unfold potential
  rw [mul_eq_zero, or_iff_right (div_ne_zero hRT hF), Real.log_inv, neg_eq_zero]
  have hlog : Real.log (partitionRatio s q) = 0 ↔ partitionRatio s q = 1 := by
    simpa only [Real.log_one] using
      (Real.log_injOn_pos.eq_iff (x := partitionRatio s q) (y := 1) hr (show (0 : ℝ) < 1 by norm_num))
  rw [hlog, ← h0]
  exact (partitionRatio_strictAnti hs).injective.eq_iff

/-- Physical input for an ideal 1:1 salt with equal external ion concentrations and
a signed immobile charge inside. Each mobile species has its own common standard state. -/
structure ModelAssumptions (μp μn R T F s q p n φIn φOut : ℝ) : Prop where
  gasConstant_pos : 0 < R
  temperature_pos : 0 < T
  faraday_pos : 0 < F
  reservoir_pos : 0 < s
  cation_pos : 0 < p
  anion_pos : 0 < n
  electroneutral : p + q = n
  cation_eq : IonEquilibrium μp R T 1 F p s φIn φOut
  anion_eq : IonEquilibrium μn R T (-1) F n s φIn φOut

/-- Observed equilibrium concentrations have the explicit composition, and the measured
potential vanishes exactly when the immobile charge does. -/
theorem modelAssumptions_bridge (h : ModelAssumptions μp μn R T F s q p n φIn φOut) :
    (p = cation s q ∧ n = anion s q) ∧ (φIn - φOut = 0 ↔ q = 0) := by
  have hRT := (mul_pos h.gasConstant_pos h.temperature_pos).ne'
  have hprod := symmetric_product h.cation_pos h.anion_pos h.reservoir_pos h.reservoir_pos
    hRT h.cation_eq h.anion_eq
  refine ⟨composition_eq ⟨h.cation_pos, h.anion_pos, h.electroneutral, ?_⟩, ?_⟩
  · simpa [pow_two] using hprod
  · rw [potential_eq_of_equilibrium h.reservoir_pos h.cation_pos h.anion_pos hRT
      h.faraday_pos.ne' h.electroneutral h.cation_eq h.anion_eq]
    exact potential_eq_zero_iff h.reservoir_pos hRT h.faraday_pos.ne' q

/-- van 't Hoff mobile-ion pressure inside minus outside. -/
def osmoticExcess (R T s q : ℝ) : ℝ := R * T * (cation s q + anion s q - 2 * s)

theorem osmoticExcess_formula (R T s q : ℝ) :
    osmoticExcess R T s q = R * T * (Real.sqrt (q ^ 2 + 4 * s ^ 2) - 2 * s) := by
  simp only [osmoticExcess, anion, cation, neg_sq, sub_neg_eq_add]
  ring

theorem osmoticExcess_lt_iff_abs_lt {q₁ q₂ : ℝ} (hRT : 0 < R * T) :
    osmoticExcess R T s q₁ < osmoticExcess R T s q₂ ↔ |q₁| < |q₂| := by
  rw [osmoticExcess_formula, osmoticExcess_formula, mul_lt_mul_iff_right₀ hRT,
    sub_lt_sub_iff_right, Real.sqrt_lt_sqrt_iff (by positivity), add_lt_add_iff_right,
    sq_lt_sq]

private theorem osmoticExcess_zero (R T : ℝ) (hs : 0 < s) : osmoticExcess R T s 0 = 0 := by
  rw [osmoticExcess_formula, show (0 : ℝ) ^ 2 + 4 * s ^ 2 = (2 * s) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]
  ring

theorem osmoticExcess_pos_iff (hs : 0 < s) (hRT : 0 < R * T) :
    0 < osmoticExcess R T s q ↔ q ≠ 0 := by
  simpa [osmoticExcess_zero R T hs] using
    (osmoticExcess_lt_iff_abs_lt (s := s) (q₁ := 0) (q₂ := q) hRT)

theorem osmoticExcess_eq_zero_iff (hs : 0 < s) (hRT : 0 < R * T) :
    osmoticExcess R T s q = 0 ↔ q = 0 := by
  constructor
  · contrapose!
    exact fun h => ((osmoticExcess_pos_iff hs hRT).2 h).ne'
  · rintro rfl
    exact osmoticExcess_zero R T hs

/-- In strong salt the dimensionless charge q/s tends to zero. -/
theorem partitionRatio_tendsto_one (q : ℝ) :
    Tendsto (fun s => partitionRatio s q) atTop (𝓝 1) := by
  have h : Tendsto (fun s : ℝ => q / s) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hc : Continuous (fun x : ℝ => (Real.sqrt (x ^ 2 + 4) - x) / 2) := by fun_prop
  have hl := (hc.tendsto 0).comp h
  apply (show Tendsto (fun s : ℝ => (Real.sqrt ((q / s) ^ 2 + 4) - q / s) / 2) atTop (𝓝 1) by
    norm_num [Function.comp_def, Real.sqrt_eq_iff_mul_self_eq] at hl ⊢
    exact hl).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  rw [show (q / s) ^ 2 + 4 = (q ^ 2 + 4 * s ^ 2) / s ^ 2 by field_simp,
    Real.sqrt_div (by positivity), Real.sqrt_sq hs.le, partitionRatio_formula]
  ring

theorem potential_tendsto_zero (R T F q : ℝ) :
    Tendsto (fun s => potential R T F s q) atTop (𝓝 0) := by
  have h := (partitionRatio_tendsto_one q).inv₀ one_ne_zero
  have hl := (Real.continuousAt_log (x := (1 : ℝ)⁻¹) (by norm_num)).tendsto.comp h
  simpa [potential, Function.comp_def] using hl.const_mul (R * T / F)

theorem modelAssumptions_nonempty :
    Nonempty (ModelAssumptions 0 0 1 1 1 1 1 (cation 1 1) (anion 1 1)
      (potential 1 1 1 1 1) 0) := by
  obtain ⟨hp, hn, hneutral, _⟩ := equilibrium_composition (s := 1) one_pos 1
  have h := explicit_ion_equilibria (s := 1) (F := 1) one_pos one_ne_zero 0 0 1 1 1 0
  exact ⟨⟨one_pos, one_pos, one_pos, one_pos, hp, hn, hneutral,
    by simpa only [zero_add] using h.1, by simpa only [zero_add] using h.2⟩⟩

end

end ChemPaperLib.Electrochemistry.DonnanEquilibrium
