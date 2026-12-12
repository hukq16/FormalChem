import ChemPaperLib.Kinetics.MassAction
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Reversible catalytic cycles at steady state

Edge i goes from site i to its cyclic successor. Fixed reservoir activities give
first-order effective rates on the catalyst states. One completed forward cycle
counts as one turnover. The extensive rate is the site loading times the TOF.
There is no catalyst exchange, deactivation or non-ideal activity correction.

For the two-step formulas, a and b are the forward and reverse constants of
step one; c and d are those of step two. The signed rate changes direction at
detailed balance. Its magnitude is positive on both sides.

Reference: I. Chorkendorff and J. W. Niemantsverdriet, Concepts of Modern
Catalysis and Kinetics (2003), Wiley-VCH, Ch. 5.
-/

namespace ChemPaperLib.SurfaceAndCatalysis.CatalyticCycle

open scoped BigOperators
open ChemPaperLib.Kinetics (Rates PosRates IsPos)

noncomputable section

variable {n : Nat}

abbrev Sites (n : Nat) := Fin (n + 1)

/-- Net mass-action flux along one cyclic edge. -/
def edgeFlux (f b x : Rates (Sites n)) (i : Sites n) : ℝ :=
  f i * x i - b i * x (finRotate _ i)

/-- Site inventory after a given net extent on each edge. -/
def inventory (x extent : Rates (Sites n)) (i : Sites n) : ℝ :=
  x i + extent ((finRotate _).symm i) - extent i

theorem loading_conserved (x extent : Rates (Sites n)) :
    ∑ i, inventory x extent i = ∑ i, x i := by
  simp only [inventory, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [(finRotate _).symm.sum_comp extent]
  ring

/-- Zero accumulation at each site propagates one flux around the whole ring. -/
theorem steady_flux_and_loading {f b initial extent : Rates (Sites n)} {L : ℝ}
    (hL : ∑ i, initial i = L)
    (h : ∀ i, edgeFlux f b (inventory initial extent) i -
      edgeFlux f b (inventory initial extent) (finRotate _ i) = 0) :
    (∃ r, ∀ i, edgeFlux f b (inventory initial extent) i = r) ∧
      ∑ i, inventory initial extent i = L := by
  refine ⟨⟨edgeFlux f b (inventory initial extent) 0, ?_⟩, (loading_conserved ..).trans hL⟩
  intro i
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have he := (sub_eq_zero.mp (h i.castSucc)).symm
    rw [show finRotate _ i.castSucc = i.succ from finRotate_of_lt i.isLt] at he
    exact he.trans ih

/-- Total relaxation rate of the two-state catalyst. -/
def rateSum (a b c d : ℝ) := a + b + c + d

/-- Signed two-step turnover frequency per catalyst site. -/
def tof (a b c d : ℝ) := (a * c - b * d) / rateSum a b c d

/-- Equal step fluxes and the inventory equation for two catalyst states. -/
def Steady (a b c d L x y : ℝ) : Prop :=
  x + y = L ∧ a * x - b * y = c * y - d * x

theorem steady_coverages_iff {a b c d L x y : ℝ} (h : rateSum a b c d ≠ 0) :
    Steady a b c d L x y ↔
      x = L * (b + c) / rateSum a b c d ∧ y = L * (a + d) / rateSum a b c d := by
  simp only [Steady, eq_div_iff h]
  unfold rateSum
  constructor
  · rintro ⟨rfl, he⟩
    constructor <;> linarith only [he]
  · rintro ⟨hx, hy⟩
    have hs : (x + y - L) * rateSum a b c d = 0 := by
      unfold rateSum
      linarith only [hx, hy]
    have hl := sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_right h)
    exact ⟨hl, by rw [← hl] at hx; linarith only [hx]⟩

theorem steady_rate_formula {a b c d L x y : ℝ} (h : rateSum a b c d ≠ 0)
    (hs : Steady a b c d L x y) :
    a * x - b * y = L * tof a b c d ∧ c * y - d * x = L * tof a b c d := by
  obtain ⟨hx, hy⟩ := (steady_coverages_iff h).mp hs
  rw [hx, hy, tof]
  constructor <;> field_simp <;> ring

theorem existsUnique_steady_rate {a b c d L : ℝ} (h : rateSum a b c d ≠ 0) :
    ∃! r, ∃ x y, Steady a b c d L x y ∧ a * x - b * y = r := by
  have hs := (steady_coverages_iff (L := L) h).mpr ⟨rfl, rfl⟩
  refine ⟨L * tof a b c d, ⟨_, _, hs, (steady_rate_formula h hs).1⟩, ?_⟩
  rintro r ⟨x, y, hxy, rfl⟩
  exact (steady_rate_formula h hxy).1

theorem turnover_direction {a b c d : ℝ} (h : 0 < rateSum a b c d) :
    (0 < tof a b c d ↔ b * d < a * c) ∧ (tof a b c d < 0 ↔ a * c < b * d) ∧
    (0 < |tof a b c d| ↔ a * c ≠ b * d) := by
  simp [tof, h.ne', lt_div_iff₀ h, div_lt_iff₀ h, abs_pos, sub_ne_zero]

theorem zero_iff_detailed_balance {a b c d L x y : ℝ} (h : rateSum a b c d ≠ 0)
    (hL : 0 < L) (hs : Steady a b c d L x y) :
    (tof a b c d = 0 ↔ a * c = b * d) ∧
    (a * x = b * y ∧ c * y = d * x ↔ tof a b c d = 0) := by
  obtain ⟨h₁, h₂⟩ := steady_rate_formula h hs
  simp only [← sub_eq_zero (a := a * x), ← sub_eq_zero (a := c * y), h₁, h₂,
    mul_eq_zero, hL.ne', false_or, and_self, iff_self, and_true]
  simp [tof, h, sub_eq_zero]

/-- Standard equilibrium constant for a sum of step free energies in units of RT. -/
def equilibriumConstant {ι : Type*} [Fintype ι] (g : ι → ℝ) : ℝ :=
  Real.exp (-(∑ i, g i))

/-- Local thermodynamic consistency yields closure at standard activities. -/
theorem equilibrium_constant_product {ι : Type*} [Fintype ι] {kf kr g : ι → ℝ}
    (h : ∀ i, kf i / kr i = Real.exp (-g i)) :
    (∏ i, kf i) / (∏ i, kr i) = equilibriumConstant g := by
  simp only [← Finset.prod_div_distrib, h, equilibriumConstant, ← Real.exp_sum,
    Finset.sum_neg_distrib]

/-- Including reactant and product activities turns the standard ratio into K / Q. -/
theorem operating_product_ratio {ι : Type*} [Fintype ι] {kf kr g : ι → ℝ}
    (react prodAct : ι → ℝ) (h : ∀ i, kf i / kr i = Real.exp (-g i)) :
    (∏ i, kf i * react i) / (∏ i, kr i * prodAct i) =
      equilibriumConstant g / ((∏ i, prodAct i) / (∏ i, react i)) := by
  rw [← equilibrium_constant_product h, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- The operating ratio is K / Q. Products of coverages cancel around the ring. -/
theorem cycle_flux_direction {f b x : Rates (Sites n)} {r : ℝ}
    (hf : PosRates f) (hb : PosRates b) (hx : IsPos x) (hs : ∀ i, edgeFlux f b x i = r) :
    let ratio := (∏ i, f i) / (∏ i, b i)
    (0 < r ↔ 1 < ratio) ∧ (r = 0 ↔ ratio = 1) ∧ (r < 0 ↔ ratio < 1) := by
  dsimp only
  have hB := Finset.prod_pos (s := Finset.univ) (fun i _ => hb i)
  have hX := Finset.prod_pos (s := Finset.univ) (fun i _ => hx i)
  rw [lt_div_iff₀ hB, div_eq_iff hB.ne', div_lt_iff₀ hB, one_mul]
  have rot := Equiv.prod_comp (finRotate (n + 1)) x
  unfold edgeFlux at hs
  rcases lt_trichotomy r 0 with hr | hr | hr
  · have hp := Finset.prod_lt_prod_of_nonempty₀ (fun i _ => mul_pos (hf i) (hx i))
        (fun i _ => show f i * x i < b i * x (finRotate _ i) by linarith [hs i])
        Finset.univ_nonempty
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, rot] at hp
    have hlt := lt_of_mul_lt_mul_right hp hX.le
    simp [hr, hr.ne, hr.not_gt, hlt, hlt.ne, hlt.not_gt]
  · have hp := Finset.prod_congr rfl (fun i (_ : i ∈ Finset.univ) =>
        show f i * x i = b i * x (finRotate _ i) by linarith [hs i])
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, rot] at hp
    have heq := mul_right_cancel₀ hX.ne' hp
    simp [hr, heq]
  · have hp := Finset.prod_lt_prod_of_nonempty₀ (fun i _ => mul_pos (hb i) (hx (finRotate _ i)))
        (fun i _ => show b i * x (finRotate _ i) < f i * x i by linarith [hs i])
        Finset.univ_nonempty
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, rot] at hp
    have hlt := lt_of_mul_lt_mul_right hp hX.le
    simp [hr, hr.ne', hr.not_gt, hlt, hlt.ne', hlt.not_gt]

/-- Each step multiplier changes its two rate constants together, fixing their ratio.
Coverages have unit loading, so the common flux is a TOF. -/
def RealizesTOF (f b scale : Rates (Sites n)) (r : ℝ) : Prop :=
  ∃ x : Rates (Sites n), IsPos x ∧ (∑ i, x i) = 1 ∧
    ∀ i, scale i * edgeFlux f b x i = r

/-- At unit multipliers this normalized partial derivative is the logarithmic
sensitivity of the absolute rate to the multiplier of one reversible step. -/
def rateControl {ι : Type*} [Fintype ι] [DecidableEq ι] (F : (ι → ℝ) → ℝ) (i : ι) : ℝ :=
  fderiv ℝ F 1 (Pi.single i 1) / F 1

/-- Euler's identity, obtained by differentiating simultaneous scaling at one. -/
theorem campbell_sum_of_homogeneous {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hd : DifferentiableAt ℝ F 1) (hn : F 1 ≠ 0)
    (hscale : ∀ t : ℝ, 0 < t → F (fun _ => t) = t * F 1) :
    ∑ i, rateControl F i = 1 := by
  have hline : HasDerivAt (fun t : ℝ => fun _ : ι => t) (1 : ι → ℝ) 1 :=
    hasDerivAt_pi.mpr (fun _ => hasDerivAt_id 1)
  have hcomp := HasFDerivAt.comp_hasDerivAt (l := F) 1 hd.hasFDerivAt hline
  have heq : (fun t : ℝ => F (fun _ => t)) =ᶠ[nhds 1] (fun t => t * F 1) :=
    Filter.eventually_of_mem (Ioi_mem_nhds zero_lt_one) hscale
  have heuler : fderiv ℝ F 1 (1 : ι → ℝ) = F 1 := by
    simpa using (hcomp.congr_of_eventuallyEq heq.symm).unique ((hasDerivAt_id 1).mul_const (F 1))
  have hone : (∑ i : ι, Pi.single i (1 : ℝ)) = (1 : ι → ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  simp only [rateControl, ← Finset.sum_div, ← map_sum, hone, heuler, div_self hn]

/-- A strictly larger common flux would force a strict coverage deficit to
propagate around the ring, contradicting equal total site loading. -/
theorem steady_rate_unique {f b scale : Rates (Sites n)} {r q : ℝ}
    (hf : PosRates f) (hb : PosRates b) (hp : PosRates scale)
    (hr : RealizesTOF f b scale r) (hq : RealizesTOF f b scale q) : r = q := by
  suffices le : ∀ {u v}, RealizesTOF f b scale u → RealizesTOF f b scale v → u ≤ v by
    exact le_antisymm (le hr hq) (le hq hr)
  intro u v hu hv
  by_contra! hlt
  obtain ⟨x, _, hX, hxr⟩ := hu
  obtain ⟨y, _, hY, hyq⟩ := hv
  let rot := finRotate (n + 1)
  have propagate (i : Sites n) (hi : x i ≤ y i) : x (rot i) < y (rot i) := by
    have he : edgeFlux f b y i < edgeFlux f b x i :=
      (mul_lt_mul_iff_right₀ (hp i)).mp (by rwa [hyq, hxr])
    unfold edgeFlux at he
    apply (mul_lt_mul_iff_right₀ (hb i)).mp
    linarith only [he, mul_le_mul_of_nonneg_left hi (hf i).le]
  obtain ⟨i, hi⟩ : ∃ i, x i ≤ y i := by
    by_contra! h
    have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun k _ => h k)
    linarith only [this, hX, hY]
  let j := rot i
  have along (m : Nat) : x ((rot : Sites n → Sites n)^[m] j) < y ((rot : Sites n → Sites n)^[m] j) := by
    induction m with
    | zero => exact propagate i hi
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact propagate _ ih.le
  have hall (k : Sites n) : x k < y k := by
    have h := along (k - j).val
    change x (((finRotate (n + 1)) : Sites n → Sites n)^[(k - j).val] j) < _ at h
    simpa [rot, ← finCycle_eq_finRotate_iterate, finCycle_apply] using h
  have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun k _ => hall k)
  linarith only [this, hX, hY]

/-- For a differentiable steady TOF response, the edge balances enforce
homogeneity. Different steady inventories cannot give different net rates. -/
theorem cycle_campbell_sum {f b : Rates (Sites n)} {F : Rates (Sites n) → ℝ}
    (hf : PosRates f) (hb : PosRates b) (hd : DifferentiableAt ℝ F 1) (hn : F 1 ≠ 0)
    (hs : ∀ scale, PosRates scale → RealizesTOF f b scale (F scale)) :
    ∑ i, rateControl F i = 1 := by
  apply campbell_sum_of_homogeneous hd hn
  intro t ht
  apply steady_rate_unique hf hb (fun _ => ht) (hs _ (fun _ => ht))
  obtain ⟨x, hx, hL, hflux⟩ := hs 1 (fun _ => zero_lt_one)
  refine ⟨x, hx, hL, fun i => ?_⟩
  simpa using congrArg (t * ·) (hflux i)

/-- Independent step multipliers at fixed thermodynamic driving force. -/
def twoStepResponse (a b c d : ℝ) (s : Fin 2 → ℝ) : ℝ :=
  tof (s 0 * a) (s 0 * b) (s 1 * c) (s 1 * d)

theorem twoStep_scaling (a b c d t : ℝ) :
    twoStepResponse a b c d (fun _ => t) = t * tof a b c d := by
  unfold twoStepResponse tof rateSum
  by_cases ht : t = 0
  · simp [ht]
  rw [show t * a + t * b + t * c + t * d = t * (a + b + c + d) by ring,
    show t * a * (t * c) - t * b * (t * d) = t * (t * (a * c - b * d)) by ring,
    mul_div_mul_left _ _ ht, mul_div_assoc]

theorem twoStep_campbell_sum {a b c d : ℝ} (h : rateSum a b c d ≠ 0)
    (hn : a * c ≠ b * d) : ∑ i, rateControl (twoStepResponse a b c d) i = 1 := by
  have hbase : twoStepResponse a b c d 1 = tof a b c d := by simp [twoStepResponse]
  apply campbell_sum_of_homogeneous
  · unfold twoStepResponse tof rateSum
    simp only [div_eq_mul_inv]
    fun_prop (disch := simpa [rateSum] using h)
  · simp [hbase, tof, h, sub_ne_zero.mpr hn]
  · intro t _
    rw [hbase, twoStep_scaling]

structure ModelAssumptions where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  loading : ℝ
  x : ℝ
  y : ℝ
  forwardOne_pos : 0 < a
  reverseOne_pos : 0 < b
  forwardTwo_pos : 0 < c
  reverseTwo_pos : 0 < d
  loading_pos : 0 < loading
  siteBalance : x + y = loading
  fluxBalance : a * x - b * y = c * y - d * x

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    0 < M.x ∧ 0 < M.y ∧
    M.a * M.x - M.b * M.y = M.loading * tof M.a M.b M.c M.d ∧
    (tof M.a M.b M.c M.d = 0 ↔ M.a * M.c = M.b * M.d) ∧
    (M.a * M.c ≠ M.b * M.d → ∑ i, rateControl (twoStepResponse M.a M.b M.c M.d) i = 1) := by
  have h₁ := M.forwardOne_pos
  have h₂ := M.reverseOne_pos
  have h₃ := M.forwardTwo_pos
  have h₄ := M.reverseTwo_pos
  have hL := M.loading_pos
  have hD : 0 < rateSum M.a M.b M.c M.d := by unfold rateSum; positivity
  have hs : Steady M.a M.b M.c M.d M.loading M.x M.y := ⟨M.siteBalance, M.fluxBalance⟩
  obtain ⟨hx, hy⟩ := (steady_coverages_iff hD.ne').mp hs
  exact ⟨hx ▸ div_pos (mul_pos hL (add_pos h₂ h₃)) hD,
    hy ▸ div_pos (mul_pos hL (add_pos h₁ h₄)) hD, (steady_rate_formula hD.ne' hs).1,
    (zero_iff_detailed_balance hD.ne' hL hs).1, twoStep_campbell_sum hD.ne'⟩

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions := by
  exact ⟨{
    a := 2
    b := 1
    c := 2
    d := 1
    loading := 2
    x := 1
    y := 1
    forwardOne_pos := by norm_num
    reverseOne_pos := one_pos
    forwardTwo_pos := by norm_num
    reverseTwo_pos := one_pos
    loading_pos := by norm_num
    siteBalance := by norm_num
    fluxBalance := rfl }⟩

end

end ChemPaperLib.SurfaceAndCatalysis.CatalyticCycle
