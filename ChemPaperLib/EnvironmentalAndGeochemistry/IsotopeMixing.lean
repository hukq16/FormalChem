import ChemPaperLib.Foundations.Stoichiometry
import Mathlib.Tactic

/-!
# Two-endmember isotope mass balance

Two well-mixed endmembers A and B supply, per unit mass, `L_A, L_B > 0` atoms of the
denominator isotope and `H_A, H_B` atoms of the numerator isotope. Isotope amounts are
extensive and conserved under mixing, so a sample containing mass fraction `q` of A has
light amount `q L_A + (1-q) L_B` and heavy amount `q H_A + (1-q) H_B`. This conservation
is stated in the vocabulary of `ChemPaperLib.Foundations.Stoichiometry`: the mixture lies
in the stoichiometric compatibility class whose direction is the endmember difference, and
any linear functional annihilating that direction is constant along the class.

Writing `R = H / L` and `f = q L_A / (q L_A + (1-q) L_B)`, the exact ratio mixing law is
`R_mix = f R_A + (1-f) R_B`. Since the delta notation is an affine reparametrisation of the
ratio, `δ_mix = f δ_A + (1-f) δ_B` holds exactly, with `f = q` when the two endmembers have
equal denominator-isotope concentration and a computable concentration deviation otherwise.
Two isotope systems sharing a denominator are collinear in delta space, while disjoint
effective weights are excluded; the mixing fraction is recoverable only when the endmember
ratios differ. Fractionation, evaporation and three-endmember mixing are outside the model.
-/

namespace ChemPaperLib.EnvironmentalAndGeochemistry.IsotopeMixing

open Matrix
open scoped BigOperators

noncomputable section

/-- Delta notation of a ratio relative to a standard, in per mil. -/
noncomputable def delta (R Rstd : ℝ) : ℝ := (R / Rstd - 1) * 1000

/-- Two-endmember mixture of a scalar quantity with fraction `f` of the first endmember. -/
noncomputable def mix (f a b : ℝ) : ℝ := f * a + (1 - f) * b

/-- Amount vector of one endmember, indexed by light (0) and heavy (1) isotope. -/
noncomputable def endmember (L H : ℝ) : Fin 2 → ℝ := ![L, H]

/-- Amount vector of the mixture with mass fraction `q` of endmember A. -/
noncomputable def mixtureAmounts (q LA HA LB HB : ℝ) : Fin 2 → ℝ :=
  ![q * LA + (1 - q) * LB, q * HA + (1 - q) * HB]

/-- The one-column stoichiometric matrix whose column is the endmember difference. -/
noncomputable def mixingMatrix (LA HA LB HB : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  fun i _ => endmember LA HA i - endmember LB HB i

/-- Denominator-isotope amount of the mixture. -/
noncomputable def lightMixed (q LA LB : ℝ) : ℝ := q * LA + (1 - q) * LB

/-- Numerator-isotope amount of the mixture. -/
noncomputable def heavyMixed (q HA HB : ℝ) : ℝ := q * HA + (1 - q) * HB

/-- Isotope ratio of the mixture. -/
noncomputable def mixtureRatio (q LA HA LB HB : ℝ) : ℝ :=
  heavyMixed q HA HB / lightMixed q LA LB

/-- Fraction of the denominator isotope that comes from endmember A. -/
noncomputable def effectiveFraction (q LA LB : ℝ) : ℝ := q * LA / lightMixed q LA LB

/-- Mixing data for two well-mixed endmembers, including the requirement that the
endmember ratios differ so that the mixing fraction is identifiable. -/
structure ModelAssumptions where
  Rstd : ℝ
  Rstd_pos : 0 < Rstd
  RA : ℝ
  RA_pos : 0 < RA
  RB : ℝ
  RB_pos : 0 < RB
  RA_ne_RB : RA ≠ RB
  f : ℝ
  f_nonneg : 0 ≤ f
  f_le_one : f ≤ 1

theorem delta_affine (f RA RB Rstd : ℝ) (hR : Rstd ≠ 0) :
    delta (mix f RA RB) Rstd = f * delta RA Rstd + (1 - f) * delta RB Rstd := by
  unfold delta mix
  field_simp
  ring

theorem delta_affine_decomposition (R Rstd : ℝ) :
    delta R Rstd = 1000 * (R / Rstd) - 1000 := by
  unfold delta
  ring

theorem delta_zero (Rstd : ℝ) (hR : Rstd ≠ 0) : delta Rstd Rstd = 0 := by
  unfold delta
  field_simp
  ring

theorem delta_strictMono {Rstd : ℝ} (hR : 0 < Rstd) : StrictMono (fun R => delta R Rstd) := by
  intro a b hab
  unfold delta
  have h1 : a / Rstd < b / Rstd := by
    rw [div_lt_div_iff_of_pos_right hR]
    exact hab
  nlinarith

theorem mix_zero (a b : ℝ) : mix 0 a b = b := by
  unfold mix
  ring

theorem mix_one (a b : ℝ) : mix 1 a b = a := by
  unfold mix
  ring

theorem mix_idem (f a : ℝ) : mix f a a = a := by
  unfold mix
  ring

theorem mix_pos {f a b : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (ha : 0 < a) (hb : 0 < b) :
    0 < mix f a b := by
  unfold mix
  have h1 : 0 ≤ 1 - f := by linarith
  have h2 : 0 ≤ f * a := mul_nonneg hf0 ha.le
  have h3 : 0 ≤ (1 - f) * b := mul_nonneg h1 hb.le
  refine lt_of_le_of_ne (by linarith) (Ne.symm ?_)
  intro hzero
  have hfa : f * a = 0 := by linarith
  have hfb : (1 - f) * b = 0 := by linarith
  rcases mul_eq_zero.mp hfa with hf | ha0
  · have h1f : 1 - f = 1 := by linarith
    rw [h1f, one_mul] at hfb
    exact hb.ne' hfb
  · exact ha.ne' ha0

/-- The amount vector of the mixture lies in the stoichiometric compatibility class whose
direction is the endmember difference. -/
theorem mixtureAmounts_mem_compatClass {q LA HA LB HB : ℝ} :
    mixtureAmounts q LA HA LB HB - endmember LB HB ∈
      ChemPaperLib.Foundations.Stoichiometry.stoichSubspace (mixingMatrix LA HA LB HB) := by
  have hsub : mixtureAmounts q LA HA LB HB - endmember LB HB =
      q • (endmember LA HA - endmember LB HB) := by
    ext i
    fin_cases i <;> simp [mixtureAmounts, endmember] <;> ring
  have hcol : (mixingMatrix LA HA LB HB).col 0 = endmember LA HA - endmember LB HB := by
    ext i
    fin_cases i <;> simp [mixingMatrix, endmember, Matrix.col]
  rw [hsub, ChemPaperLib.Foundations.Stoichiometry.stoichSubspace_eq_span_cols]
  exact Submodule.smul_mem _ q (Submodule.subset_span ⟨0, hcol⟩)

/-- When both endmembers carry the same total isotope amount per unit mass, every
conserved linear functional is constant along the mixing class; in particular the total
isotope amount of the mixture equals the common endmember total. -/
theorem total_amount_conserved {q LA HA LB HB : ℝ} (h : LA + HA = LB + HB) :
    lightMixed q LA LB + heavyMixed q HA HB = LA + HA := by
  have hx := mixtureAmounts_mem_compatClass (q := q) (LA := LA) (HA := HA)
    (LB := LB) (HB := HB)
  have hy : (fun _ : Fin 2 => (1 : ℝ)) ∈
      ChemPaperLib.Foundations.Stoichiometry.conservationSubspace (mixingMatrix LA HA LB HB) := by
    rw [ChemPaperLib.Foundations.Stoichiometry.mem_conservationSubspace_iff]
    intro r
    fin_cases r
    simp [mixingMatrix, Matrix.col, endmember, dotProduct, Fin.sum_univ_two]
    linarith
  have hcon := ChemPaperLib.Foundations.Stoichiometry.conservation_on_compatClass hx hy
  have hval : dotProduct (fun _ : Fin 2 => (1 : ℝ)) (mixtureAmounts q LA HA LB HB) =
      lightMixed q LA LB + heavyMixed q HA HB := by
    simp [mixtureAmounts, lightMixed, heavyMixed, dotProduct, Fin.sum_univ_two]
  have hbase : dotProduct (fun _ : Fin 2 => (1 : ℝ)) (endmember LB HB) = LB + HB := by
    simp [endmember, dotProduct, Fin.sum_univ_two]
  rw [hval, hbase] at hcon
  linarith

/-- Exact ratio mixing: the mixture ratio is the effective-fraction weighted mean of the
endmember ratios. -/
theorem mixture_ratio_eq_mix {q LA HA LB HB : ℝ} (hLA : LA ≠ 0) (hLB : LB ≠ 0)
    (hden : lightMixed q LA LB ≠ 0) :
    mixtureRatio q LA HA LB HB =
      mix (effectiveFraction q LA LB) (HA / LA) (HB / LB) := by
  have hden' : q * LA + (1 - q) * LB ≠ 0 := by simpa [lightMixed] using hden
  simp only [mixtureRatio, heavyMixed, lightMixed, effectiveFraction, mix]
  field_simp
  ring

/-- Equal denominator-isotope concentrations make the effective fraction equal the mass
fraction. -/
theorem effectiveFraction_eq_q {q L : ℝ} (hL : L ≠ 0) : effectiveFraction q L L = q := by
  unfold effectiveFraction lightMixed
  have hden : q * L + (1 - q) * L = L := by ring
  rw [hden]
  field_simp

/-- Difference between the effective fraction and the mass fraction, showing the
concentration deviation term. -/
theorem effectiveFraction_sub (q LA LB : ℝ) (hden : lightMixed q LA LB ≠ 0) :
    effectiveFraction q LA LB - q = q * (1 - q) * (LA - LB) / lightMixed q LA LB := by
  have hden' : q * LA + (1 - q) * LB ≠ 0 := by simpa [lightMixed] using hden
  simp only [effectiveFraction, lightMixed]
  field_simp
  ring

/-- The delta value of the mixture is affine in the effective fraction. -/
theorem delta_mixture_exact {q LA HA LB HB Rstd : ℝ} (hLA : LA ≠ 0) (hLB : LB ≠ 0)
    (hden : lightMixed q LA LB ≠ 0) (hR : Rstd ≠ 0) :
    delta (mixtureRatio q LA HA LB HB) Rstd =
      mix (effectiveFraction q LA LB) (delta (HA / LA) Rstd) (delta (HB / LB) Rstd) := by
  rw [mixture_ratio_eq_mix hLA hLB hden]
  exact delta_affine _ _ _ _ hR

/-- Two isotope systems sharing the same effective denominator fraction are collinear in
delta space. The hypothesis `hf` records the shared denominator explicitly; disjoint
effective weights are excluded. -/
theorem two_isotope_collinear {q L1A L1B L2A L2B HA1 HB1 HA2 HB2 Rstd : ℝ}
    (h1A : L1A ≠ 0) (h1B : L1B ≠ 0) (h2A : L2A ≠ 0) (h2B : L2B ≠ 0)
    (hd1 : lightMixed q L1A L1B ≠ 0) (hd2 : lightMixed q L2A L2B ≠ 0)
    (hf : effectiveFraction q L1A L1B = effectiveFraction q L2A L2B) (hR : Rstd ≠ 0) :
    (delta (mixtureRatio q L1A HA1 L1B HB1) Rstd - delta (HB1 / L1B) Rstd) *
        (delta (HA2 / L2A) Rstd - delta (HB2 / L2B) Rstd) =
      (delta (mixtureRatio q L2A HA2 L2B HB2) Rstd - delta (HB2 / L2B) Rstd) *
        (delta (HA1 / L1A) Rstd - delta (HB1 / L1B) Rstd) := by
  have e1 := delta_mixture_exact (q := q) (LA := L1A) (HA := HA1) (LB := L1B)
    (HB := HB1) (Rstd := Rstd) h1A h1B hd1 hR
  have e2 := delta_mixture_exact (q := q) (LA := L2A) (HA := HA2) (LB := L2B)
    (HB := HB2) (Rstd := Rstd) h2A h2B hd2 hR
  rw [e1, e2, hf]
  unfold mix
  ring

/-- The mixing fraction is recovered from the delta values by the segment ratio, provided
the endmember ratios differ. -/
theorem fraction_from_delta {f RA RB Rstd : ℝ} (hR : Rstd ≠ 0) (h : RA ≠ RB) :
    f = (delta (mix f RA RB) Rstd - delta RB Rstd) / (delta RA Rstd - delta RB Rstd) := by
  rw [delta_affine f RA RB Rstd hR]
  have hd : delta RA Rstd - delta RB Rstd ≠ 0 := by
    intro hzero
    unfold delta at hzero
    field_simp at hzero
    have hsub : RA - RB = 0 := by linarith
    exact h (sub_eq_zero.mp hsub)
  have hq := delta_affine f RA RB Rstd hR
  field_simp
  linarith [hq]

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    0 < mix M.f M.RA M.RB ∧
      delta (mix M.f M.RA M.RB) M.Rstd =
        M.f * delta M.RA M.Rstd + (1 - M.f) * delta M.RB M.Rstd ∧
      M.f = (delta (mix M.f M.RA M.RB) M.Rstd - delta M.RB M.Rstd) /
        (delta M.RA M.Rstd - delta M.RB M.Rstd) := by
  refine ⟨mix_pos M.f_nonneg M.f_le_one M.RA_pos M.RB_pos,
    delta_affine M.f M.RA M.RB M.Rstd M.Rstd_pos.ne', ?_⟩
  exact fraction_from_delta M.Rstd_pos.ne' M.RA_ne_RB

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions := by
  exact ⟨⟨1, zero_lt_one, 1, zero_lt_one, 2, by norm_num, by norm_num,
    1 / 2, by norm_num, by norm_num⟩⟩

end ChemPaperLib.EnvironmentalAndGeochemistry.IsotopeMixing
