import ChemPaperLib.Kinetics.MassAction
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Ideal-solution pathway thermodynamics

Stoichiometric columns give products minus reactants, and the driving force is
minus the Gibbs energy change. For the strict feasibility theorem, index only
the active reactions and orient each column along its flux. Keep all species,
including reservoirs, in these columns: a steady pathway can balance internal
species while converting its boundary substrates to products. An internal
cycle has zero net conversion even at the boundary.

The loop sum of a potential is always zero. The obstruction is a nonzero
nonnegative cycle on the oriented support, even when its energy sum is zero.
Loop freedom characterizes existence over unrestricted positive concentrations
with consistent standard energies. A prescribed concentration window requires
the separate window criterion. Zero dissipation allows a stalled reaction at
nonzero affinity unless kinetics excludes stalling away from equilibrium.
-/

namespace ChemPaperLib.Biochemistry.PathwayThermodynamicFeasibility

open ChemPaperLib.Kinetics
open ReactionNetwork (columnMap)
open scoped BigOperators Matrix

noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Gibbs change of an ideal reaction at dimensionless activities c. -/
def gibbs (a : I → ℝ) (g0 rt : ℝ) (c : I → ℝ) : ℝ :=
  g0 + rt * (a ⬝ᵥ (Real.log ∘ c))

private theorem log_monomial (y : I → ℕ) {c : I → ℝ} (hc : IsPos c) :
    Real.log (monomial y c) = ∑ i, (y i : ℝ) * Real.log (c i) := by
  unfold monomial
  rw [Real.log_prod (fun i _ => pow_ne_zero _ (hc i).ne')]
  simp only [Real.log_pow]

/-- The mass-action reaction quotient yields the stoichiometric log sum. -/
theorem gibbs_from_massAction {C : Type*} [Fintype C] [DecidableEq I] [DecidableEq C]
    [DecidableEq J] (N : ReactionNetwork I C J) (j : J) (g0 rt : ℝ)
    {c : I → ℝ} (hc : IsPos c) :
    gibbs (N.rxnVec j) g0 rt c = g0 + rt * Real.log
      (monomial (N.complexVec (N.target j)) c / monomial (N.complexVec (N.source j)) c) := by
  have hp (y : I → ℕ) : 0 < monomial y c :=
    Finset.prod_pos fun i _ => pow_pos (hc i) _
  rw [Real.log_div (hp _).ne' (hp _).ne', log_monomial _ hc, log_monomial _ hc]
  simp [gibbs, dotProduct, ReactionNetwork.rxnVec, sub_mul, Finset.sum_sub_distrib]

/-- Standard formation potentials plus the ideal mixing term give species potentials. -/
theorem gibbs_eq_potential (a mu0 c : I → ℝ) (rt : ℝ) :
    gibbs a (mu0 ⬝ᵥ a) rt c = (mu0 + rt • (Real.log ∘ c)) ⬝ᵥ a := by
  rw [gibbs, add_dotProduct, smul_dotProduct, dotProduct_comm a]
  rfl

/-- The flux-weighted sum equals the potential change of the net conversion. -/
theorem netConversion_energy (A : J → I → ℝ) (w : J → ℝ) (mu : I → ℝ) :
    (∑ j, w j * (mu ⬝ᵥ A j)) = mu ⬝ᵥ columnMap A w := by
  change _ = mu ⬝ᵥ ∑ j, w j • A j
  simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]

/-- Additive Wegscheider criterion, applicable in particular to log equilibrium
constants: the energy data come from species potentials iff every cycle sum vanishes. -/
theorem potential_iff_cycleLaw (A : J → I → ℝ) (g : J → ℝ) :
    (∃ mu : I → ℝ, ∀ j, g j = mu ⬝ᵥ A j) ↔
      ∀ w, columnMap A w = 0 → ∑ j, w j * g j = 0 := by
  classical
  constructor
  · rintro ⟨mu, h⟩ w hw
    simp only [h, netConversion_energy, hw, dotProduct_zero]
  · intro h
    have hg : dotProductEquiv ℝ J g ∈ (columnMap A).ker.dualAnnihilator := by
      apply (Submodule.mem_dualAnnihilator _).mpr
      intro w hw
      change g ⬝ᵥ w = 0
      rw [dotProduct_comm]
      exact h w hw
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hg
    obtain ⟨f, hf⟩ := hg
    obtain ⟨mu, rfl⟩ := (dotProductEquiv ℝ I).surjective f
    refine ⟨mu, fun j => ?_⟩
    have he := LinearMap.congr_fun hf (Pi.single j 1)
    change mu ⬝ᵥ columnMap A (Pi.single j 1) = g ⬝ᵥ Pi.single j 1 at he
    simpa only [ReactionNetwork.columnMap_single, dotProduct_single_one] using he.symm

/-- A cycle respects every active direction and balances every species. -/
def CycleFree (A : J → I → ℝ) : Prop :=
  ∀ w : J → ℝ, (∀ j, 0 ≤ w j) → columnMap A w = 0 → w = 0

private theorem downhill_iff_cycleFree (A : J → I → ℝ) :
    (∃ mu : I → ℝ, ∀ j, mu ⬝ᵥ A j < 0) ↔ CycleFree A := by
  classical
  constructor
  · rintro ⟨mu, hm⟩ w hw hz
    have hsum := netConversion_energy A w (-mu)
    rw [hz, dotProduct_zero] at hsum
    simp only [neg_dotProduct] at hsum
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (hw j) (neg_nonneg.mpr (hm j).le))).mp hsum
    exact funext fun j => (mul_eq_zero.mp (hterm j (Finset.mem_univ _))).resolve_right
      (neg_ne_zero.mpr (hm j).ne)
  · intro h
    let mass := dotProductEquiv ℝ J (1 : J → ℝ)
    let simplex := Set.Icc (0 : J → ℝ) 1 ∩ mass ⁻¹' ({1} : Set ℝ)
    have hconv : Convex ℝ simplex :=
      (convex_Icc _ _).inter ((convex_singleton (1 : ℝ)).linear_preimage mass)
    have hcompact : IsCompact simplex := isCompact_Icc.inter_right
      (isClosed_singleton.preimage mass.continuous_of_finiteDimensional)
    have hout : 0 ∉ columnMap A '' simplex := by
      rintro ⟨w, hw, hz⟩
      have he := h w hw.1.1 hz
      have hone : mass w = 1 := hw.2
      simp [he] at hone
    obtain ⟨f, b, hfb, hb⟩ := geometric_hahn_banach_closed_point
      (hconv.linear_image (columnMap A))
      (hcompact.image (columnMap A).continuous_of_finiteDimensional).isClosed hout
    obtain ⟨mu, hmu⟩ := (dotProductEquiv ℝ I).surjective f.toLinearMap
    refine ⟨mu, fun j => ?_⟩
    have hs : Pi.single j (1 : ℝ) ∈ simplex := by
      refine ⟨⟨fun i => ?_, fun i => ?_⟩, ?_⟩
      · simp [Pi.single_apply]; split <;> norm_num
      · simp [Pi.single_apply]; split <;> norm_num
      · change (1 : J → ℝ) ⬝ᵥ Pi.single j 1 = 1
        simp
    have hj := hfb (A j) ⟨_, hs, ReactionNetwork.columnMap_single A j⟩
    have he := LinearMap.congr_fun hmu (A j)
    change mu ⬝ᵥ A j = f (A j) at he
    simpa only [he, map_zero] using hj.trans hb

/-- With free positive activities and consistent standard energies, loop freedom
is necessary and sufficient, including for an empty active support. -/
private theorem downhill_concentrations_iff_cycleFree (A : J → I → ℝ) (mu0 : I → ℝ)
    {rt : ℝ} (hrt : 0 < rt) :
    (∃ c : I → ℝ, IsPos c ∧ ∀ j, gibbs (A j) (mu0 ⬝ᵥ A j) rt c < 0) ↔ CycleFree A := by
  rw [← downhill_iff_cycleFree]
  constructor
  · rintro ⟨c, _, hc⟩
    exact ⟨mu0 + rt • (Real.log ∘ c), fun j => by simpa only [gibbs_eq_potential] using hc j⟩
  · rintro ⟨mu, hm⟩
    let c i := Real.exp ((mu i - mu0 i) / rt)
    refine ⟨c, fun _ => Real.exp_pos _, fun j => ?_⟩
    rw [gibbs_eq_potential]
    have he : mu0 + rt • (Real.log ∘ c) = mu := by
      ext i
      simp [c, hrt.ne', mul_comm rt]
    simpa only [he] using hm j

/-- On the support of a signed flux, rescale the columns by the signed flux.
Positive rescaling of an oriented column preserves the existence of a cycle. -/
def activeColumns (A : J → I → ℝ) (v : J → ℝ) (j : {j // v j ≠ 0}) : I → ℝ :=
  v j • A j

/-- For any signed flux, in particular an internally balanced steady flux,
its active directions can simultaneously descend iff no internal cycle is
supported in these directions. Inactive reactions impose no inequality. -/
theorem fluxFeasible_iff_cycleFree (A : J → I → ℝ) (v : J → ℝ) (mu0 : I → ℝ)
    {rt : ℝ} (hrt : 0 < rt) :
    (∃ c : I → ℝ, IsPos c ∧ ∀ j, v j ≠ 0 → v j * gibbs (A j) (mu0 ⬝ᵥ A j) rt c < 0) ↔
      CycleFree (activeColumns A v) := by
  rw [← downhill_concentrations_iff_cycleFree _ mu0 hrt]
  simp_rw [gibbs_eq_potential]
  simp only [activeColumns, dotProduct_smul, smul_eq_mul, Subtype.forall]

/-- In a linear pathway each column is the next chemical state minus the
previous one. All intermediate potential contributions cancel. -/
theorem linearPath_energy (state : ℕ → I → ℝ) (mu : I → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, mu ⬝ᵥ (state (i + 1) - state i) =
      mu ⬝ᵥ (state n - state 0) := by
  simpa only [dotProduct_sub] using Finset.sum_range_sub (fun i => mu ⬝ᵥ state i) n

/-- Flux times driving force, summed over reversible reaction coordinates. -/
def dissipation (v g : J → ℝ) : ℝ := ∑ j, v j * (-g j)

/-- Under weak sign feasibility, zero dissipation means every reaction is
stalled or has zero affinity. Excluding off-equilibrium stalls gives equilibrium. -/
theorem dissipation_zero_criterion {v g : J → ℝ} (h : ∀ j, 0 ≤ v j * (-g j)) :
    0 ≤ dissipation v g ∧ (dissipation v g = 0 ↔ ∀ j, v j = 0 ∨ g j = 0) ∧
    ((∀ j, v j = 0 → g j = 0) → (dissipation v g = 0 ↔ g = 0)) := by
  have he : dissipation v g = 0 ↔ ∀ j, v j = 0 ∨ g j = 0 := by
    rw [dissipation, Finset.sum_eq_zero_iff_of_nonneg (fun j _ => h j)]
    simp only [Finset.mem_univ, forall_const, mul_eq_zero, neg_eq_zero]
  refine ⟨Finset.sum_nonneg (fun j _ => h j), he, fun hs => ⟨fun hz => funext fun j => ((he.mp hz) j).elim (hs j) id, ?_⟩⟩
  rintro rfl
  simp [dissipation]

/-- For positive reversible one-way rates obeying local detailed balance, the
net flux is their difference and the Gibbs change is RT log(reverse/forward).
Zero dissipation is then equivalent to equilibrium of every reaction. -/
theorem reversible_dissipation {fwd rev : J → ℝ} (hf : IsPos fwd) (hr : IsPos rev)
    {rt : ℝ} (hrt : 0 < rt) :
    let g := fun j => rt * Real.log (rev j / fwd j)
    0 ≤ dissipation (fwd - rev) g ∧ (dissipation (fwd - rev) g = 0 ↔ g = 0) := by
  intro g
  have hsign (j : J) : 0 ≤ (fwd - rev) j * (-g j) := by
    change 0 ≤ (fwd j - rev j) * (-(rt * Real.log (rev j / fwd j)))
    rw [Real.log_div (hr j).ne' (hf j).ne']
    rcases le_total (rev j) (fwd j) with h | h
    · exact mul_nonneg (sub_nonneg.mpr h) (neg_nonneg.mpr
        (mul_nonpos_of_nonneg_of_nonpos hrt.le (sub_nonpos.mpr (Real.log_le_log (hr j) h))))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (neg_nonpos.mpr
        (mul_nonneg hrt.le (sub_nonneg.mpr (Real.log_le_log (hf j) h))))
  have h := dissipation_zero_criterion hsign
  refine ⟨h.1, h.2.2 (fun j hj => ?_)⟩
  have he : fwd j = rev j := sub_eq_zero.mp hj
  simp [g, he, (hr j).ne']

theorem stalled_counterexample :
    ∃ v g : Unit → ℝ, v = 0 ∧ (∀ j, 0 ≤ v j * (-g j)) ∧ dissipation v g = 0 ∧ g ≠ 0 := by
  exact ⟨0, 1, rfl, by simp, by simp [dissipation], one_ne_zero⟩

/-- Two opposite active columns obey every energy loop sum yet cannot both descend. -/
theorem zeroLoopEnergy_counterexample :
    ∃ A : Bool → Unit → ℝ, (∀ mu : Unit → ℝ, ∑ j, mu ⬝ᵥ A j = 0) ∧ ¬ CycleFree A := by
  let A : Bool → Unit → ℝ := fun j => if j then 1 else -1
  refine ⟨A, fun mu => ?_, fun h => ?_⟩
  · simp [A, dotProduct]
  · have he := h 1 (fun _ => zero_le_one) (by
      change (∑ j, (1 : ℝ) • A j) = 0
      simp [A])
    exact one_ne_zero he

/-- Driving force as an affine function of log activity. -/
def force (A : J → I → ℝ) (g0 : J → ℝ) (rt : ℝ) (x : I → ℝ) (j : J) : ℝ :=
  -(g0 j + rt * (A j ⬝ᵥ x))

omit [Fintype J] in
/-- A positive concentration box and all margin inequalities transform exactly
to a closed log box and simultaneous affine inequalities. -/
theorem concentrationWindow_iff (A : J → I → ℝ) (g0 : J → ℝ) (rt m : ℝ)
    {lo hi : I → ℝ} (hl : IsPos lo) (hbox : lo ≤ hi) :
    (∃ c ∈ Set.Icc lo hi, ∀ j, m ≤ -gibbs (A j) (g0 j) rt c) ↔
    ∃ x ∈ Set.Icc (Real.log ∘ lo) (Real.log ∘ hi), ∀ j, m ≤ force A g0 rt x j := by
  constructor
  · rintro ⟨c, hc, hm⟩
    refine ⟨Real.log ∘ c, ⟨fun i => ?_, fun i => ?_⟩, hm⟩
    · exact Real.log_le_log (hl i) (hc.1 i)
    · exact Real.log_le_log ((hl i).trans_le (hc.1 i)) (hc.2 i)
  · rintro ⟨x, hx, hm⟩
    refine ⟨Real.exp ∘ x, ⟨fun i => ?_, fun i => ?_⟩, fun j => ?_⟩
    · simpa [Function.comp_def, Real.exp_log (hl i)] using Real.exp_le_exp.mpr (hx.1 i)
    · simpa [Function.comp_def, Real.exp_log ((hl i).trans_le (hbox i))] using
        Real.exp_le_exp.mpr (hx.2 i)
    · simpa [gibbs, force, Function.comp_def] using hm j

variable [Nonempty J]

/-- Minimum over the active reactions at a specified log concentration. -/
def bottleneck (A : J → I → ℝ) (g0 : J → ℝ) (rt : ℝ) (x : I → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (force A g0 rt x)

/-- Maximum minimum driving force over a closed coordinatewise log box. -/
def mdf (A : J → I → ℝ) (g0 : J → ℝ) (rt : ℝ) (l u : I → ℝ) : ℝ :=
  sSup (bottleneck A g0 rt '' Set.Icc l u)

theorem mdf_attained (A : J → I → ℝ) (g0 : J → ℝ) (rt : ℝ)
    {l u : I → ℝ} (hlu : l ≤ u) :
    IsGreatest (bottleneck A g0 rt '' Set.Icc l u) (mdf A g0 rt l u) := by
  have hc : Continuous (bottleneck A g0 rt) := by
    apply Continuous.finset_inf'_apply
    intro j _
    unfold force dotProduct
    fun_prop
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hlu) hc.continuousOn
  have hg : IsGreatest _ (bottleneck A g0 rt x) :=
    ⟨Set.mem_image_of_mem _ hx, by rintro _ ⟨y, hy, rfl⟩; exact isMaxOn_iff.mp hmax y hy⟩
  simpa only [mdf, hg.csSup_eq] using hg

/-- A threshold is feasible in the physical concentration window iff it is at most the MDF. -/
theorem concentrationMargin_iff_le_mdf (A : J → I → ℝ) (g0 : J → ℝ) (rt m : ℝ)
    {lo hi : I → ℝ} (hl : IsPos lo) (hbox : lo ≤ hi) :
    (∃ c ∈ Set.Icc lo hi, ∀ j, m ≤ -gibbs (A j) (g0 j) rt c) ↔
      m ≤ mdf A g0 rt (Real.log ∘ lo) (Real.log ∘ hi) := by
  rw [concentrationWindow_iff A g0 rt m hl hbox]
  have hg := mdf_attained A g0 rt (l := Real.log ∘ lo) (u := Real.log ∘ hi)
    (fun i => Real.log_le_log (hl i) (hbox i))
  constructor
  · rintro ⟨x, hx, hm⟩
    exact ((Finset.le_inf'_iff _ _).mpr (fun j _ => hm j)).trans
      (hg.2 (Set.mem_image_of_mem _ hx))
  · obtain ⟨x, hx, he⟩ := hg.1
    exact fun h => ⟨x, hx, fun j => (Finset.le_inf'_iff _ _).mp (he ▸ h) j (Finset.mem_univ j)⟩

/-- A normalized nonnegative pathway weighting bounds the MDF by any uniform
upper bound on its weighted driving force throughout the window. -/
private theorem mdf_le_of_weighted_bound (A : J → I → ℝ) (g0 : J → ℝ) (rt : ℝ)
    {l u : I → ℝ} (hlu : l ≤ u) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hs : ∑ j, w j = 1) {B : ℝ} (hB : ∀ x ∈ Set.Icc l u, ∑ j, w j * force A g0 rt x j ≤ B) :
    mdf A g0 rt l u ≤ B := by
  obtain ⟨x, hx, he⟩ := (mdf_attained A g0 rt hlu).1
  rw [← he]
  calc
    _ = (∑ j, w j) * bottleneck A g0 rt x := by rw [hs, one_mul]
    _ = ∑ j, w j * bottleneck A g0 rt x := Finset.sum_mul ..
    _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (Finset.inf'_le _ (Finset.mem_univ j)) (hw j)
    _ ≤ B := hB x hx

/-- A normalized pathway weighting gives an explicit bottleneck bound. For
its net conversion, choose the lower log limit at positive stoichiometric
coefficients and the upper at negative ones. Internal balanced species cancel. -/
theorem mdf_weighted_bound (A : J → I → ℝ) (g0 : J → ℝ) {rt : ℝ} (hrt : 0 ≤ rt)
    {l u : I → ℝ} (hlu : l ≤ u) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1) :
    let net := columnMap A w
    let best := fun i => if 0 ≤ net i then l i else u i
    mdf A g0 rt l u ≤ -((∑ j, w j * g0 j) + rt * (best ⬝ᵥ net)) := by
  intro net best
  apply mdf_le_of_weighted_bound A g0 rt hlu w hw hs
  intro x hx
  have hmin : best ⬝ᵥ net ≤ x ⬝ᵥ net := by
    apply Finset.sum_le_sum
    intro i _
    dsimp only [best]
    split
    · exact mul_le_mul_of_nonneg_right (hx.1 i) ‹_›
    · exact mul_le_mul_of_nonpos_right (hx.2 i) (le_of_not_ge ‹_›)
  have hstep (j : J) : w j * force A g0 rt x j =
      -(w j * g0 j + rt * (w j * (x ⬝ᵥ A j))) := by
    rw [force, dotProduct_comm (A j)]
    ring
  simp only [hstep, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    netConversion_energy]
  exact neg_le_neg (add_le_add_right (mul_le_mul_of_nonneg_left hmin hrt) _)

/-- Independent physical inputs for feasibility in a positive bounded window. -/
structure ModelAssumptions (I J : Type*) [Fintype I] [Fintype J] where
  columns : J → I → ℝ
  standardPotential : I → ℝ
  rt : ℝ
  rt_pos : 0 < rt
  lower : I → ℝ
  upper : I → ℝ
  lower_pos : IsPos lower
  ordered : lower ≤ upper

omit [Nonempty J] in
theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions I J) :=
  ⟨⟨0, 0, 1, zero_lt_one, 1, 1, fun _ => zero_lt_one, le_rfl⟩⟩

theorem modelAssumptions_bridge (M : ModelAssumptions I J) (m : ℝ) :
    let g0 := fun j => M.standardPotential ⬝ᵥ M.columns j
    ((∃ c : I → ℝ, IsPos c ∧ ∀ j, gibbs (M.columns j) (g0 j) M.rt c < 0) ↔
      CycleFree M.columns) ∧
    ((∃ c ∈ Set.Icc M.lower M.upper, ∀ j, m ≤ -gibbs (M.columns j) (g0 j) M.rt c) ↔
      m ≤ mdf M.columns g0 M.rt (Real.log ∘ M.lower) (Real.log ∘ M.upper)) :=
  ⟨downhill_concentrations_iff_cycleFree _ _ M.rt_pos,
    concentrationMargin_iff_le_mdf _ _ _ _ M.lower_pos M.ordered⟩

end

theorem modelAssumptions_nonempty_witness : Nonempty (ModelAssumptions Unit Unit) :=
  modelAssumptions_nonempty

end ChemPaperLib.Biochemistry.PathwayThermodynamicFeasibility
