import ChemPaperLib.ChemicalEngineering.FickDiffusion
import ChemPaperLib.ChemicalEngineering.HenryLaw

/-!
# Two-film theory and overall mass-transfer coefficients

## ModelAssumptions

Two stagnant planar films carry the same steady diffusive flux toward the liquid.
The gas coordinate is expressed on a pressure basis and the liquid coordinate on
an ideal-dilute activity basis. Constant conversion factors between these coordinates
and molar concentration are absorbed into the respective transport parameters.
Each diffusivity and film thickness is positive. The interface is in local Henry
equilibrium, with neither interfacial resistance nor reaction.

Reference: R. E. Treybal, *Mass-Transfer Operations*, 3rd ed., McGraw-Hill (1980), Ch. 3.
-/

namespace ChemPaperLib.ChemicalEngineering.FilmTheory

open Filter Set Topology

noncomputable section

/-- Pressure and liquid activity at the interface are supplied by the Henry model. -/
structure ModelAssumptions where
  interface : HenryLaw.ModelAssumptions
  pG : ℝ
  cL : ℝ
  DG : ℝ
  DL : ℝ
  δG : ℝ
  δL : ℝ
  flux : ℝ
  gas_diffusivity_pos : 0 < DG
  liquid_diffusivity_pos : 0 < DL
  gas_thickness_pos : 0 < δG
  liquid_thickness_pos : 0 < δL
  gas_flux : flux = FickDiffusion.slabFlux DG δG (pG - interface.p)
  liquid_flux : flux = FickDiffusion.slabFlux DL δL (interface.x - cL)

/-- The common flux on the two sides, with the local linear equilibrium condition. -/
structure SteadyInterface (kG kL m pG cL ci pi N : ℝ) : Prop where
  gas : N = kG * (pG - pi)
  liquid : N = kL * (ci - cL)
  equilibrium : pi = m * ci

private theorem slab_film_law {D δ a b : ℝ} (hD : 0 < D) (hδ : 0 < δ) :
    FickDiffusion.slabFlux D δ (a - b) = (D / δ) * (a - b) :=
  FickDiffusion.filmLaw_of_slab (FickDiffusion.affineSolution hD hδ)
    (x := 0) ⟨le_rfl, hδ.le⟩

/-- The two Fick boundary-value solutions and Henry equilibrium give the film laws. -/
theorem modelAssumptions_bridge (s : ModelAssumptions) :
    let kG := s.DG / s.δG
    let kL := s.DL / s.δL
    let i := s.interface
    let m := HenryLaw.henryConstant i.R i.T i.pRef i.gas i.liq
    0 < kG ∧ 0 < kL ∧ 0 < m ∧ SteadyInterface kG kL m s.pG s.cL i.x i.p s.flux :=
  ⟨div_pos s.gas_diffusivity_pos s.gas_thickness_pos,
    div_pos s.liquid_diffusivity_pos s.liquid_thickness_pos,
    HenryLaw.henryConstant_pos s.interface.pRef_pos,
    s.gas_flux.trans (slab_film_law s.gas_diffusivity_pos s.gas_thickness_pos),
    s.liquid_flux.trans (slab_film_law s.liquid_diffusivity_pos s.liquid_thickness_pos),
    HenryLaw.modelAssumptions_bridge s.interface⟩

variable {kG kL m pG cL ci pi N : ℝ}

/-- Liquid coordinate obtained by solving the linear film balance. -/
def interfaceC (kG kL m pG cL : ℝ) : ℝ := (kG * pG + kL * cL) / (m * kG + kL)

/-- Elimination of the common flux characterizes the entire interfacial pair. -/
theorem balanced_iff_coordinates (hg : 0 < kG) (hl : 0 < kL) (hm : 0 < m) :
    (kG * (pG - pi) = kL * (ci - cL) ∧ pi = m * ci) ↔
      ci = interfaceC kG kL m pG cL ∧ pi = m * interfaceC kG kL m pG cL := by
  have hd := (add_pos (mul_pos hm hg) hl).ne'
  constructor
  · rintro ⟨hb, rfl⟩
    have hc : ci = interfaceC kG kL m pG cL := by
      apply (eq_div_iff hd).2
      linear_combination -hb
    exact ⟨hc, congrArg (m * ·) hc⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, rfl⟩
    unfold interfaceC
    field_simp [hd]
    ring

/-- The operating tie-line is flux continuity solved for the pressure displacement. -/
theorem tieLine_iff_balance (hg : 0 < kG) :
    pi - pG = -(kL / kG) * (ci - cL) ↔ kG * (pG - pi) = kL * (ci - cL) := by
  field_simp [hg.ne']
  constructor <;> intro h <;> linear_combination -h

/-- The operating tie-line meets the Henry line at exactly one (liquid, gas) pair. -/
theorem unique_tieLine_intersection (hg : 0 < kG) (hl : 0 < kL) (hm : 0 < m) :
    ∃! z : ℝ × ℝ, z.2 - pG = -(kL / kG) * (z.1 - cL) ∧ z.2 = m * z.1 := by
  let c := interfaceC kG kL m pG cL
  refine ⟨(c, m * c), ?_, ?_⟩
  · exact ⟨(tieLine_iff_balance hg).2
      ((balanced_iff_coordinates hg hl hm).2 ⟨rfl, rfl⟩).1, rfl⟩
  · rintro ⟨x, p⟩ ⟨ht, he⟩
    obtain ⟨hx, hp⟩ := (balanced_iff_coordinates hg hl hm).1
      ⟨(tieLine_iff_balance hg).1 ht, he⟩
    exact Prod.ext hx hp

/-- Common flux for a unit gas-basis driving force, evaluated on the liquid film. -/
def overallGas (kG kL m : ℝ) : ℝ := kL * interfaceC kG kL m 1 0

/-- A unit liquid-basis driving force corresponds to a gas-basis drop of m. -/
def overallLiquid (kG kL m : ℝ) : ℝ := kL * interfaceC kG kL m m 0

private theorem overallGas_formula : overallGas kG kL m = kG * kL / (m * kG + kL) := by
  simp only [overallGas, interfaceC, mul_one, mul_zero, add_zero]
  ring

/-- The two unit-drop experiments give slopes related by the Henry conversion factor. -/
theorem overallLiquid_eq_mul_overallGas (kG kL m : ℝ) :
    overallLiquid kG kL m = m * overallGas kG kL m := by
  simp only [overallLiquid, overallGas_formula, interfaceC, mul_zero, add_zero]
  ring

/-- Substitution of the unique interface into the liquid film yields both overall flux laws,
including at zero bulk driving force. -/
theorem overall_flux (hg : 0 < kG) (hl : 0 < kL) (hm : 0 < m)
    (s : SteadyInterface kG kL m pG cL ci pi N) :
    N = overallGas kG kL m * (pG - m * cL) ∧
    N = overallLiquid kG kL m * (pG / m - cL) := by
  have hc := ((balanced_iff_coordinates hg hl hm).1
    ⟨s.gas.symm.trans s.liquid, s.equilibrium⟩).1
  rw [s.liquid, hc, overallLiquid_eq_mul_overallGas, overallGas_formula, interfaceC]
  constructor <;> field_simp [(add_pos (mul_pos hm hg) hl).ne', hm.ne'] <;> ring

def gasResistance (kG : ℝ) : ℝ := 1 / kG
def liquidResistance (kL m : ℝ) : ℝ := m / kL
def totalResistance (kG kL m : ℝ) : ℝ := 1 / overallGas kG kL m

/-- The reciprocal slopes on the two bases are obtained from the unit-drop solution. -/
theorem resistances_in_series (hg : 0 < kG) (hl : 0 < kL) (hm : 0 < m) :
    totalResistance kG kL m = gasResistance kG + liquidResistance kL m ∧
    1 / overallLiquid kG kL m = 1 / kL + 1 / (m * kG) := by
  simp only [totalResistance, gasResistance, liquidResistance, overallLiquid_eq_mul_overallGas,
    overallGas_formula]
  constructor <;> field_simp [hg.ne', hl.ne', hm.ne', (add_pos (mul_pos hm hg) hl).ne']; ring

/-- Each individual film gives a strict upper bound in the common pressure basis. -/
theorem overallGas_bounds (hg : 0 < kG) (hl : 0 < kL) (hm : 0 < m) :
    0 < overallGas kG kL m ∧ overallGas kG kL m < min kG (kL / m) := by
  rw [overallGas_formula]
  have hd := add_pos (mul_pos hm hg) hl
  refine ⟨div_pos (mul_pos hg hl) hd, lt_min ?_ ?_⟩
  · apply (div_lt_iff₀ hd).2
    nlinarith only [mul_pos hg (mul_pos hm hg)]
  · apply (div_lt_div_iff₀ hd hm).2
    nlinarith only [mul_self_pos.mpr hl.ne']

def gasFraction (kG kL m : ℝ) : ℝ := gasResistance kG / totalResistance kG kL m
def liquidFraction (kG kL m : ℝ) : ℝ := liquidResistance kL m / totalResistance kG kL m

/-- The two positive shares of the pressure-basis driving force are complementary. -/
theorem resistance_fractions (hg : 0 < kG) (hl : 0 < kL) (hm : 0 < m) :
    gasFraction kG kL m ∈ Ioo 0 1 ∧ liquidFraction kG kL m ∈ Ioo 0 1 ∧
    liquidFraction kG kL m = 1 - gasFraction kG kL m := by
  have hG : 0 < gasResistance kG := one_div_pos.mpr hg
  have hL : 0 < liquidResistance kL m := div_pos hm hl
  rw [gasFraction, liquidFraction, (resistances_in_series hg hl hm).1]
  have ht := add_pos hG hL
  refine ⟨⟨div_pos hG ht, (div_lt_one ht).2 (by linarith)⟩,
    ⟨div_pos hL ht, (div_lt_one ht).2 (by linarith)⟩, ?_⟩
  field_simp [ht.ne']
  ring

/-- The larger film resistance bounds the total to within a factor of two. -/
theorem totalResistance_bounds (hg : 0 < kG) (hl : 0 < kL) (hm : 0 < m) :
    let R := max (gasResistance kG) (liquidResistance kL m)
    R < totalResistance kG kL m ∧ totalResistance kG kL m ≤ 2 * R := by
  dsimp only
  rw [(resistances_in_series hg hl hm).1]
  have hG : 0 < gasResistance kG := one_div_pos.mpr hg
  have hL : 0 < liquidResistance kL m := div_pos hm hl
  refine ⟨max_lt (by linarith) (by linarith), ?_⟩
  linarith only [le_max_left (gasResistance kG) (liquidResistance kL m),
    le_max_right (gasResistance kG) (liquidResistance kL m)]

/-- An infinitely conducting liquid film leaves the gas film in control. -/
theorem gas_controlled_limit (hg : 0 < kG) (hm : 0 < m) :
    Tendsto (fun l => overallGas kG l m) atTop (𝓝 kG) := by
  have h0 : Tendsto (fun l : ℝ => m / l) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h := (h0.const_add (1 / kG)).inv₀ (by simpa using (one_div_ne_zero hg.ne'))
  simp only [add_zero, one_div, inv_inv] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with l hl
  simpa [totalResistance, gasResistance, liquidResistance] using
    congrArg Inv.inv (resistances_in_series hg hl hm).1.symm

/-- An infinitely conducting gas film leaves the liquid film in control. -/
theorem liquid_controlled_limit (hl : 0 < kL) (hm : 0 < m) :
    Tendsto (fun g => overallGas g kL m) atTop (𝓝 (kL / m)) := by
  have h0 : Tendsto (fun g : ℝ => 1 / g) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h := (h0.add_const (m / kL)).inv₀ (by simpa using (div_ne_zero hm.ne' hl.ne'))
  simp only [zero_add, inv_div] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with g hg
  simpa [totalResistance, gasResistance, liquidResistance] using
    congrArg Inv.inv (resistances_in_series hg hl hm).1.symm

/-- Interfacial liquid coordinate expressed as the bulk value plus the liquid film drop. -/
def ratioC (m pG cL r : ℝ) : ℝ := cL + (pG - m * cL) / (m + r)

/-- Dividing the film balance by the gas coefficient isolates the ratio r = kL/kG. -/
theorem interfaceC_eq_ratioC (hg : 0 < kG) (hl : 0 < kL) (hm : 0 < m) :
    interfaceC kG kL m pG cL = ratioC m pG cL (kL / kG) := by
  unfold interfaceC ratioC
  field_simp [hg.ne', (add_pos (mul_pos hm hg) hl).ne', (add_pos hm (div_pos hl hg)).ne']
  ring

/-- For a nonzero driving force the interfacial liquid value is strictly internal. -/
theorem interfaceC_between (hg : 0 < kG) (hl : 0 < kL) (hm : 0 < m) (hne : pG ≠ m * cL) :
    interfaceC kG kL m pG cL ∈ Ioo (min cL (pG / m)) (max cL (pG / m)) := by
  have hd := add_pos (mul_pos hm hg) hl
  unfold interfaceC
  rcases lt_or_gt_of_ne hne with h | h
  · have hbulk : pG / m < cL := (div_lt_iff₀ hm).2 (by linarith only [h])
    rw [min_eq_right hbulk.le, max_eq_left hbulk.le]
    constructor
    · apply (div_lt_div_iff₀ hm hd).2
      nlinarith only [mul_lt_mul_of_pos_left h hl]
    · apply (div_lt_iff₀ hd).2
      nlinarith only [mul_lt_mul_of_pos_left h hg]
  · have hbulk : cL < pG / m := (lt_div_iff₀ hm).2 (by linarith only [h])
    rw [min_eq_left hbulk.le, max_eq_right hbulk.le]
    constructor
    · apply (lt_div_iff₀ hd).2
      nlinarith only [mul_lt_mul_of_pos_left h hg]
    · apply (div_lt_div_iff₀ hd hm).2
      nlinarith only [mul_lt_mul_of_pos_left h hl]

/-- Under absorption, increasing the ratio lowers both interfacial coordinates. -/
theorem interface_strictAntiOn_ratio (hm : 0 < m) (h : m * cL < pG) :
    StrictAntiOn (ratioC m pG cL) (Ioi 0) ∧
    StrictAntiOn (fun r => m * ratioC m pG cL r) (Ioi 0) := by
  have hc : StrictAntiOn (ratioC m pG cL) (Ioi 0) := by
    intro x hx y _ hxy
    exact add_lt_add_right (div_lt_div_of_pos_left (sub_pos.2 h) (add_pos hm hx)
      (add_lt_add_right hxy m)) _
  exact ⟨hc, fun _ hx _ hy hxy => mul_lt_mul_of_pos_left (hc hx hy hxy) hm⟩

/-- Under desorption, increasing the ratio raises both interfacial coordinates. -/
theorem interface_strictMonoOn_ratio (hm : 0 < m) (h : pG < m * cL) :
    StrictMonoOn (ratioC m pG cL) (Ioi 0) ∧
    StrictMonoOn (fun r => m * ratioC m pG cL r) (Ioi 0) := by
  have hc : StrictMonoOn (ratioC m pG cL) (Ioi 0) := by
    intro x hx y _ hxy
    have hd := div_lt_div_of_pos_left (sub_pos.2 h) (add_pos hm hx) (add_lt_add_right hxy m)
    simpa only [ratioC, ← neg_sub (m * cL) pG, neg_div, add_lt_add_iff_left, neg_lt_neg_iff]
      using hd
  exact ⟨hc, fun _ hx _ hy hxy => mul_lt_mul_of_pos_left (hc hx hy hxy) hm⟩

/-- At large ratio the interface approaches the liquid bulk and its Henry pressure. -/
theorem interface_ratio_limit (m pG cL : ℝ) :
    Tendsto (ratioC m pG cL) atTop (𝓝 cL) ∧
    Tendsto (fun r => m * ratioC m pG cL r) atTop (𝓝 (m * cL)) := by
  have hd : Tendsto (fun r : ℝ => (pG - m * cL) / (m + r)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)
  have hc : Tendsto (ratioC m pG cL) atTop (𝓝 cL) := by
    unfold ratioC
    simpa only [add_zero] using hd.const_add cL
  exact ⟨hc, hc.const_mul m⟩

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions := by
  obtain ⟨m⟩ := HenryLaw.modelAssumptions_nonempty
  refine ⟨{ interface := m, pG := m.p + m.x / 2, cL := m.x / 2
            DG := 1, DL := 1, δG := 1, δL := 1, flux := m.x / 2
            gas_diffusivity_pos := zero_lt_one
            liquid_diffusivity_pos := zero_lt_one
            gas_thickness_pos := zero_lt_one
            liquid_thickness_pos := zero_lt_one
            gas_flux := ?_, liquid_flux := ?_ }⟩
  · rw [slab_film_law zero_lt_one zero_lt_one]
    ring
  · rw [slab_film_law zero_lt_one zero_lt_one]
    ring

end
end ChemPaperLib.ChemicalEngineering.FilmTheory
