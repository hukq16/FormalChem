import ChemPaperLib.Electrochemistry.NernstPlanck
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Liquid junction potential (Bard and Faulkner, 2nd ed., Chapter 2)

The potential difference is right minus left, and ionic valences are signed.
The solution is dilute and isothermal, with constant diffusivities and no flow.
Local electroneutrality is compatible with the derivation; at zero fluid velocity
the convective current vanishes for every composition. Henderson's approximation
is linear interpolation of the concentrations. The individual transport numbers
can vary along this path even when its total conductivity is constant.
-/

namespace ChemPaperLib.Electrochemistry.LiquidJunction

open NernstPlanck Set Filter
open scoped BigOperators Interval Topology

noncomputable section

variable {ι : Type*} [Fintype ι]

structure ModelAssumptions (ι : Type*) where
  z : ι → ℝ
  D : ι → ℝ
  R : ℝ
  T : ℝ
  F : ℝ
  charged : ∀ i, z i ≠ 0
  diff_pos : ∀ i, 0 < D i
  gas_pos : 0 < R
  temperature_pos : 0 < T
  faraday_pos : 0 < F

variable (M : ModelAssumptions ι)

/-- Conductivity with the common dimensional factor F²/(RT) removed. -/
def strength (c : ι → ℝ) : ℝ := ∑ i, weight (M.z i) (M.D i) (c i)

def diffusionSum (g : ι → ℝ) : ℝ := ∑ i, M.z i * M.D i * g i

def weightedSlope (c g : ι → ℝ) : ℝ :=
  ∑ i, transportNumber M.z M.D c i / M.z i * (g i / c i)

theorem strength_pos [Nonempty ι] {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    0 < strength M c :=
  Finset.sum_pos (fun i _ => mul_pos (mul_pos (sq_pos_of_ne_zero (M.charged i))
    (M.diff_pos i)) (hc i)) Finset.univ_nonempty

theorem transport_pos_sum [Nonempty ι] {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    (∀ i, 0 < transportNumber M.z M.D c i) ∧ ∑ i, transportNumber M.z M.D c i = 1 := by
  have h := strength_pos M hc
  exact ⟨fun i => div_pos (mul_pos (mul_pos (sq_pos_of_ne_zero (M.charged i))
    (M.diff_pos i)) (hc i)) h, transportNumbers_sum _ _ _ h.ne'⟩

theorem weightedSlope_eq {c : ι → ℝ} (hc : ∀ i, 0 < c i) (g : ι → ℝ) :
    weightedSlope M c g = diffusionSum M g / strength M c := by
  unfold weightedSlope diffusionSum
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  change (M.z i ^ 2 * M.D i * c i / strength M c) / M.z i * (g i / c i) = _
  simp only [div_eq_mul_inv]
  field_simp [M.charged i, (hc i).ne']

theorem gradient_of_zero_current [Nonempty ι] {c g : ι → ℝ} {p : ℝ}
    (hc : ∀ i, 0 < c i)
    (hI : ∑ i, M.z i * flux (M.D i) (M.z i * M.F / (M.R * M.T)) (c i) (g i) p 0 = 0) :
    p = -(M.R * M.T / M.F) * weightedSlope M c g := by
  have h :
      ∑ i, M.z i * flux (M.D i) (M.z i * M.F / (M.R * M.T)) (c i) (g i) p 0 =
      - diffusionSum M g - strength M c * (M.F / (M.R * M.T) * p) := by
    unfold diffusionSum strength
    rw [← Finset.sum_neg_distrib, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold flux weight; ring
  rw [h] at hI
  rw [weightedSlope_eq M hc]
  field_simp [M.gas_pos.ne', M.temperature_pos.ne'] at hI
  field_simp [M.faraday_pos.ne', (strength_pos M hc).ne']
  linarith only [hI]

/-- The signed junction integral along the given concentration profile. -/
def junction (c : ι → ℝ → ℝ) (a b : ℝ) : ℝ :=
  -(M.R * M.T / M.F) * ∫ x in a..b,
    weightedSlope M (fun i => c i x) (fun i => deriv (c i) x)

theorem local_log_gradient [Nonempty ι] {c : ι → ℝ → ℝ} {phi : ℝ → ℝ} {x : ℝ}
    (hc : ∀ i, 0 < c i x) (hd : ∀ i, DifferentiableAt ℝ (c i) x)
    (hp : DifferentiableAt ℝ phi x)
    (hI : ∑ i, M.z i * flux (M.D i) (M.z i * M.F / (M.R * M.T))
      (c i x) (deriv (c i) x) (deriv phi x) 0 = 0) :
    HasDerivAt phi (-(M.R * M.T / M.F) * ∑ i, transportNumber M.z M.D (fun j => c j x) i /
      M.z i * deriv (fun y => Real.log (c i y)) x) x := by
  simpa only [((hd _).hasDerivAt.log (hc _).ne').deriv, weightedSlope] using
    hp.hasDerivAt.congr_deriv (gradient_of_zero_current M hc hI)

theorem potential_difference [Nonempty ι] {c : ι → ℝ → ℝ} {phi : ℝ → ℝ} {a b : ℝ}
    (hc : ∀ x ∈ uIcc a b, ∀ i, 0 < c i x)
    (hp : ∀ x ∈ uIcc a b, DifferentiableAt ℝ phi x)
    (hd : ∀ x ∈ uIcc a b, ∀ i, DifferentiableAt ℝ (c i) x)
    (hi : IntervalIntegrable (deriv phi) MeasureTheory.volume a b)
    (hI : ∀ x ∈ uIcc a b, ∑ i, M.z i * flux (M.D i) (M.z i * M.F / (M.R * M.T))
      (c i x) (deriv (c i) x) (deriv phi x) 0 = 0) :
    phi b - phi a = junction M c a b := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => (hp x hx).hasDerivAt) hi,
    junction, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  simpa only [weightedSlope, ((hd x hx _).hasDerivAt.log (hc x hx _).ne').deriv] using
    (local_log_gradient M (hc x hx) (hd x hx) (hp x hx) (hI x hx)).deriv

theorem junction_uniform (c : ι → ℝ) (a b : ℝ) :
    junction M (fun i _ => c i) a b = 0 := by simp [junction, weightedSlope]

theorem junction_reverse_orientation (c : ι → ℝ → ℝ) (a b : ℝ) :
    junction M c b a = -junction M c a b := by
  unfold junction
  rw [intervalIntegral.integral_symm a b]
  ring

theorem junction_reverse_path {c : ι → ℝ → ℝ} {L : ℝ}
    (hd : ∀ x ∈ uIcc 0 L, ∀ i, DifferentiableAt ℝ (c i) x) :
    junction M (fun i x => c i (L - x)) 0 L = -junction M c 0 L := by
  let f := fun x => weightedSlope M (fun i => c i x) (fun i => deriv (c i) x)
  have href x (hx : x ∈ uIcc 0 L) : L - x ∈ uIcc 0 L := by
    rcases le_total 0 L with h | h <;> simp_all [uIcc_of_le, uIcc_of_ge]
  have he x (hx : x ∈ uIcc 0 L) :
      weightedSlope M (fun i => c i (L-x)) (fun i => deriv (fun y => c i (L-y)) x) =
        -f (L-x) := by
    have hr i := ((hd (L-x) (href x hx) i).hasDerivAt.comp x
      ((hasDerivAt_id x).const_sub L)).deriv
    simp only [Function.comp_def] at hr
    simp [f, weightedSlope, hr, neg_div, ← Finset.sum_neg_distrib]
  unfold junction
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_sub_left f]
  simp [f]

/-- The affine mixing coordinate is dimensionless and runs from zero to one. -/
def mix (a b x : ℝ) : ℝ := a + x * (b-a)

private theorem mix_pos {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ uIcc 0 1) :
    0 < mix a b x := by
  rw [uIcc_of_le zero_le_one] at hx
  rcases le_total a b with h | h
  · exact add_pos_of_pos_of_nonneg ha (mul_nonneg hx.1 (sub_nonneg.mpr h))
  · have := mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr h)
    unfold mix
    linarith

private theorem mix_deriv (a b x : ℝ) : HasDerivAt (mix a b) (b-a) x := by
  unfold mix
  simpa only [id_eq, one_mul] using (((hasDerivAt_id x).mul_const (b-a)).const_add a)

theorem mix_electroneutral {a b : ι → ℝ}
    (ha : ∑ i, M.z i * a i = 0) (hb : ∑ i, M.z i * b i = 0) (x : ℝ) :
    ∑ i, M.z i * mix (a i) (b i) x = 0 := by
  have e i : M.z i * mix (a i) (b i) x =
      M.z i * a i + x * (M.z i * b i - M.z i * a i) := by unfold mix; ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ha, hb]
  ring

private theorem strength_mix (a b : ι → ℝ) (x : ℝ) :
    strength M (fun i => mix (a i) (b i) x) = mix (strength M a) (strength M b) x := by
  unfold strength mix
  simp only [weight, mul_add, mul_sub]
  simp_rw [show ∀ w v : ℝ, w * (x*v) = x*(w*v) by intros; ring]
  simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Divided logarithm with its removable singularity filled in. -/
def logFactor (a b : ℝ) : ℝ := if b = a then 1/a else Real.log (b/a) / (b-a)

theorem integral_affine_reciprocal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A : ℝ) :
    (∫ x in (0:ℝ)..1, A / mix a b x) = A * logFactor a b := by
  by_cases h : b = a
  · subst b
    simp [mix, logFactor, div_eq_mul_inv]
  have hm : Continuous (mix a b) := continuous_const.add (continuous_id.mul continuous_const)
  have hi : ContinuousOn (fun x => A / mix a b x) (uIcc 0 1) :=
    continuousOn_const.div hm.continuousOn fun x hx => (mix_pos ha hb hx).ne'
  have hd x (hx : x ∈ uIcc 0 1) :
      HasDerivAt (fun y => A / (b-a) * Real.log (mix a b y)) (A / mix a b x) x := by
    apply (((mix_deriv a b x).log (mix_pos ha hb hx).ne').const_mul _).congr_deriv
    field_simp [sub_ne_zero.mpr h]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi.intervalIntegrable]
  simp [mix, logFactor, h, Real.log_div hb.ne' ha.ne']
  ring

theorem logFactor_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun b => Real.log (b/a) / (b-a)) (𝓝[≠] a) (𝓝 (1/a)) := by
  have hd := ((hasDerivAt_id a).div_const a).log (show id a / a ≠ 0 by simp [ha.ne'])
  simpa [slope_fun_def_field, ha.ne', id_def] using hd.tendsto_slope

def henderson (a b : ι → ℝ) : ℝ :=
  -(M.R * M.T / M.F) * diffusionSum M (fun i => b i - a i) *
    logFactor (strength M a) (strength M b)

theorem junction_mix_eq_henderson [Nonempty ι] {a b : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    junction M (fun i => mix (a i) (b i)) 0 1 = henderson M a b := by
  unfold junction henderson
  rw [mul_assoc, ← integral_affine_reciprocal (strength_pos M ha) (strength_pos M hb)]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp only
  rw [weightedSlope_eq M (fun i => mix_pos (ha i) (hb i) hx), strength_mix]
  simp only [(mix_deriv _ _ _).deriv]

private theorem strength_sub (a b : ι → ℝ) :
    strength M b - strength M a = strength M (fun i => b i - a i) := by
  simp [strength, weight, mul_sub, Finset.sum_sub_distrib]

theorem henderson_unequal {a b : ι → ℝ} (h : strength M b ≠ strength M a) :
    henderson M a b = -(M.R * M.T / M.F) * (diffusionSum M (fun i => b i - a i) /
      strength M (fun i => b i - a i)) * Real.log (strength M b / strength M a) := by
  simp only [henderson, logFactor, ite_eq_right h, strength_sub]
  ring

theorem henderson_equal {a b : ι → ℝ} (h : strength M b = strength M a) :
    henderson M a b = -(M.R * M.T / M.F) * (diffusionSum M (fun i => b i - a i) /
      strength M a) := by
  simp [henderson, logFactor, h, div_eq_mul_inv, mul_assoc]

omit [Fintype ι] in
theorem henderson_limit {s : ℝ} (hs : 0 < s) (A : ℝ) :
    Tendsto (fun b => -(M.R * M.T / M.F) * A * (Real.log (b/s) / (b-s)))
      (𝓝[≠] s) (𝓝 (-(M.R * M.T / M.F) * (A/s))) := by
  simpa [div_eq_mul_inv, mul_assoc] using
    (logFactor_limit hs).const_mul (-(M.R * M.T / M.F) * A)

theorem henderson_identical (a : ι → ℝ) : henderson M a a = 0 := by
  simp [henderson, diffusionSum]

theorem henderson_swap [Nonempty ι] {a b : ι → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    henderson M b a = -henderson M a b := by
  rw [← junction_mix_eq_henderson M ha hb, ← junction_mix_eq_henderson M hb ha]
  have e : (fun i => mix (b i) (a i)) = (fun i x => mix (a i) (b i) (1-x)) := by
    funext i x
    unfold mix
    ring
  rw [e]
  exact junction_reverse_path M fun x _ i => (mix_deriv _ _ x).differentiableAt

/-- With constant transport numbers, integrating each logarithmic derivative
gives an endpoint formula even for nonlinear concentration profiles. -/
theorem junction_constant_transport {c : ι → ℝ → ℝ} {a b : ℝ} {t : ι → ℝ}
    (hc : ∀ x ∈ uIcc a b, ∀ i, 0 < c i x) (hd : ∀ i, ContDiff ℝ 1 (c i))
    (ht : ∀ x ∈ uIcc a b, ∀ i, transportNumber M.z M.D (fun j => c j x) i = t i) :
    junction M c a b = -(M.R * M.T / M.F) *
      ∑ i, t i / M.z i * Real.log (c i b / c i a) := by
  let f := fun x => ∑ i, t i / M.z i * Real.log (c i x)
  let g := fun x => ∑ i, t i / M.z i * (deriv (c i) x / c i x)
  have hf x (hx : x ∈ uIcc a b) : HasDerivAt f (g x) x := by
    apply HasDerivAt.fun_sum
    intro i _
    exact (((hd i).differentiable one_ne_zero x).hasDerivAt.log (hc x hx i).ne').const_mul _
  have hg : ContinuousOn g (uIcc a b) := by
    apply continuousOn_finsetSum
    intro i _
    exact continuousOn_const.mul ((hd i).continuous_deriv_one.continuousOn.div
      (hd i).continuous.continuousOn fun x hx => (hc x hx i).ne')
  unfold junction
  congr 1
  calc
    _ = ∫ x in a..b, g x := intervalIntegral.integral_congr fun x hx => by
      simp only [weightedSlope, ht x hx, g]
    _ = f b - f a := intervalIntegral.integral_eq_sub_of_hasDerivAt hf hg.intervalIntegrable
    _ = _ := by simp only [f, Real.log_div (hc b right_mem_uIcc _).ne'
                  (hc a left_mem_uIcc _).ne', mul_sub, Finset.sum_sub_distrib]

theorem junction_identical_of_constant_transport {c : ι → ℝ → ℝ} {a b : ℝ} {t : ι → ℝ}
    (hc : ∀ x ∈ uIcc a b, ∀ i, 0 < c i x) (hd : ∀ i, ContDiff ℝ 1 (c i))
    (ht : ∀ x ∈ uIcc a b, ∀ i, transportNumber M.z M.D (fun j => c j x) i = t i)
    (he : ∀ i, c i b = c i a) : junction M c a b = 0 := by
  rw [junction_constant_transport M hc hd ht]
  simp [he, (hc a left_mem_uIcc _).ne']

/-- On a ray of fixed stoichiometry all conductivity fractions stay constant. -/
theorem transport_scaled (n : ι → ℝ) {s : ℝ} (hs : 0 < s) (i : ι) :
    transportNumber M.z M.D (fun j => n j * s) i = transportNumber M.z M.D n i := by
  simp only [transportNumber, weight, ← mul_assoc, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ hs.ne'

theorem junction_fixed_stoichiometry {n : ι → ℝ} (hn : ∀ i, 0 < n i)
    {s : ℝ → ℝ} {a b : ℝ} (hs : ∀ x ∈ uIcc a b, 0 < s x) (hd : ContDiff ℝ 1 s) :
    junction M (fun i x => n i * s x) a b = -(M.R * M.T / M.F) *
      (∑ i, transportNumber M.z M.D n i / M.z i) * Real.log (s b / s a) := by
  rw [junction_constant_transport M (fun x hx i => mul_pos (hn i) (hs x hx))
    (fun i => contDiff_const.mul hd) (fun x hx => transport_scaled M n (hs x hx))]
  simp only [mul_div_mul_left _ _ (hn _).ne', ← Finset.sum_mul, mul_assoc]

/-- Positive stoichiometric factors for signed binary valences. -/
def binaryAmounts (z : Bool → ℝ) (i : Bool) : ℝ := if i then -z false else z true

theorem binary_electroneutral (z : Bool → ℝ) (s : ℝ) :
    ∑ i, z i * (binaryAmounts z i * s) = 0 := by simp [binaryAmounts]; ring

variable (B : ModelAssumptions Bool)

theorem binary_junction (hp : 0 < B.z true) (hm : B.z false < 0)
    {s : ℝ → ℝ} {a b : ℝ} (hs : ∀ x ∈ uIcc a b, 0 < s x) (hd : ContDiff ℝ 1 s) :
    junction B (fun i x => binaryAmounts B.z i * s x) a b = -(B.R * B.T / B.F) *
      (transportNumber B.z B.D (binaryAmounts B.z) true / B.z true +
       transportNumber B.z B.D (binaryAmounts B.z) false / B.z false) * Real.log (s b / s a) := by
  have hn i : 0 < binaryAmounts B.z i := by cases i <;> simp [binaryAmounts, hp, hm]
  simpa [add_comm] using junction_fixed_stoichiometry B hn hs hd

theorem binary_one_one (hp : B.z true = 1) (hm : B.z false = -1)
    {s : ℝ → ℝ} {a b : ℝ} (hs : ∀ x ∈ uIcc a b, 0 < s x) (hd : ContDiff ℝ 1 s) :
    junction B (fun _ => s) a b = -(B.R * B.T / B.F) *
      (transportNumber B.z B.D (fun _ => 1) true -
       transportNumber B.z B.D (fun _ => 1) false) * Real.log (s b / s a) := by
  have hn : binaryAmounts B.z = fun _ => 1 := by funext i; cases i <;> simp [binaryAmounts, hp, hm]
  simpa [hn, hp, hm, sub_eq_add_neg, div_neg] using
    binary_junction B (by rw [hp]; norm_num) (by rw [hm]; norm_num) hs hd

/-- For a 1:1 salt the transport-number difference is the relative
diffusivity difference. -/
theorem binary_one_one_diffusivity (hp : B.z true = 1) (hm : B.z false = -1)
    {s : ℝ → ℝ} {a b : ℝ} (hs : ∀ x ∈ uIcc a b, 0 < s x) (hd : ContDiff ℝ 1 s) :
    junction B (fun _ => s) a b = -(B.R * B.T / B.F) *
      ((B.D true - B.D false) / (B.D true + B.D false)) * Real.log (s b / s a) := by
  rw [binary_one_one B hp hm hs hd]
  simp [transportNumber, weight, hp, hm, sub_div, add_comm]

theorem binary_equal_diffusivities (hp : B.z true = 1) (hm : B.z false = -1)
    (hD : B.D true = B.D false) {s : ℝ → ℝ} {a b : ℝ}
    (hs : ∀ x ∈ uIcc a b, 0 < s x) (hd : ContDiff ℝ 1 s) :
    junction B (fun _ => s) a b = 0 := by
  rw [binary_one_one_diffusivity B hp hm hs hd, hD]
  simp

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions Bool) := by
  exact ⟨{
    z := fun i => if i then 1 else -1
    D := fun i => if i then 2 else 1
    R := 1
    T := 1
    F := 1
    charged := by intro i; cases i <;> norm_num
    diff_pos := by intro i; cases i <;> norm_num
    gas_pos := one_pos
    temperature_pos := one_pos
    faraday_pos := one_pos }⟩

end
end ChemPaperLib.Electrochemistry.LiquidJunction
