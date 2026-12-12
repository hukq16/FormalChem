import ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm

/-!
# Equilibrium binding in Scatchard coordinates

Site conservation and detailed balance determine each class separately. The free
concentration parametrizes both coordinates of the mixture. Three ordered free
concentrations give a chord test in the bound coordinate. For the statistical
calculation the free concentration is exact and the bound reading has additive error.
-/

namespace ChemPaperLib.Biochemistry.ScatchardAnalysis

noncomputable section

open ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm
open scoped BigOperators

/-- Occupied and vacant fractions of one class at equilibrium. -/
structure ModelAssumptions where
  capacity : ℝ
  kd : ℝ
  free : ℝ
  occupied : ℝ
  vacant : ℝ
  capacity_pos : 0 < capacity
  kd_pos : 0 < kd
  free_pos : 0 < free
  conserved : occupied + vacant = 1
  balanced : free * vacant = kd * occupied

/-- Amount bound in a class with dissociation constant k and total capacity c. -/
def bound (c k f : ℝ) : ℝ := c * f / (k + f)

theorem isotherm_of_site_balance {c k f u v : ℝ} (hk : 0 < k) (hf : 0 < f)
    (hs : u + v = 1) (hb : f * v = k * u) : c * u = bound c k f := by
  have hu := coverage_eq_of_site_balance (ka := 1) hk.ne' hs (by simpa using hb)
  rw [hu]
  unfold coverage langmuirK bound
  field_simp [hk.ne', (add_pos hk hf).ne']

theorem bound_range {c k f : ℝ} (hc : 0 < c) (hk : 0 < k) (hf : 0 < f) :
    0 < bound c k f ∧ bound c k f < c := by
  unfold bound
  exact ⟨by positivity, (div_lt_iff₀ (add_pos hk hf)).2 (by nlinarith [mul_pos hc hk])⟩

theorem scatchard_line {c k f : ℝ} (hk : 0 < k) (hf : 0 < f) :
    bound c k f / f = (c - bound c k f) / k := by
  unfold bound
  field_simp [hk.ne', hf.ne', (add_pos hk hf).ne']
  ring

theorem scatchard_secant_slope {c k f g : ℝ} (hk : 0 < k) (hf : 0 < f) (hg : 0 < g)
    (hd : bound c k f ≠ bound c k g) :
    (bound c k g / g - bound c k f / f) / (bound c k g - bound c k f) = -(1 / k) := by
  rw [scatchard_line hk hg, scatchard_line hk hf]
  apply (div_eq_iff (sub_ne_zero.mpr hd.symm)).2
  ring

/-- Intercepts of the extrapolated line, in capacity units on the horizontal axis. -/
theorem scatchard_intercepts {c k : ℝ} (hk : 0 < k) :
    (c - 0) / k = c * (1 / k) ∧ ∀ b : ℝ, (c - b) / k = 0 ↔ b = c := by
  exact ⟨by ring, fun b => by simp [div_eq_zero_iff, hk.ne', sub_eq_zero, eq_comm]⟩

theorem modelAssumptions_bridge (m : ModelAssumptions) :
    0 < m.capacity * m.occupied ∧ m.capacity * m.occupied < m.capacity ∧
    m.capacity * m.occupied / m.free = (m.capacity - m.capacity * m.occupied) / m.kd := by
  rw [isotherm_of_site_balance m.kd_pos m.free_pos m.conserved m.balanced]
  exact ⟨(bound_range m.capacity_pos m.kd_pos m.free_pos).1,
    (bound_range m.capacity_pos m.kd_pos m.free_pos).2, scatchard_line m.kd_pos m.free_pos⟩

variable {n : ℕ}

/-- Independent classes contribute additively to the measured bound amount. -/
def totalBound (c k : Fin n → ℝ) (f : ℝ) : ℝ := ∑ i, bound (c i) (k i) f

theorem totalBound_of_site_balances {c k u v : Fin n → ℝ} {f : ℝ}
    (hk : ∀ i, 0 < k i) (hf : 0 < f) (hs : ∀ i, u i + v i = 1)
    (hb : ∀ i, f * v i = k i * u i) : ∑ i, c i * u i = totalBound c k f := by
  exact Finset.sum_congr rfl fun i _ => isotherm_of_site_balance (hk i) hf (hs i) (hb i)

theorem totalBound_over_free (c k : Fin n → ℝ) {f : ℝ} (hf : 0 < f) :
    totalBound c k f / f = ∑ i, c i / (k i + f) := by
  unfold totalBound bound
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by
    rw [div_right_comm, mul_div_cancel_right₀ _ hf.ne']

theorem totalBound_strictMonoOn [Nonempty (Fin n)] {c k : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hk : ∀ i, 0 < k i) : StrictMonoOn (totalBound c k) (Set.Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro i _
  apply (div_lt_div_iff₀ (add_pos (hk i) hx) (add_pos (hk i) hy)).2
  nlinarith only [mul_pos (mul_pos (hc i) (hk i)) (sub_pos.mpr hxy)]

theorem equal_affinities_line (c : Fin n → ℝ) {k f : ℝ} (hk : 0 < k) (hf : 0 < f) :
    totalBound c (fun _ => k) f / f =
      ((∑ i, c i) - totalBound c (fun _ => k) f) / k := by
  unfold totalBound
  rw [Finset.sum_div, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => scatchard_line hk hf

/-- Distinct constants give positive variance under any strictly positive class weights. -/
private theorem moment_gap {w k : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    {i j : Fin n} (hne : k i ≠ k j) :
    (∑ a, w a * k a) ^ 2 < (∑ a, w a) * ∑ a, w a * k a ^ 2 := by
  let m := (∑ a, w a * k a) / ∑ a, w a
  have hW : 0 < ∑ a, w a := Finset.sum_pos' (fun a _ => (hw a).le) ⟨i, Finset.mem_univ _, hw i⟩
  have hm : m * (∑ a, w a) = ∑ a, w a * k a := div_mul_cancel₀ _ hW.ne'
  have hex : ∃ a, k a ≠ m := by
    by_contra! h
    exact hne ((h i).trans (h j).symm)
  obtain ⟨a, ha⟩ := hex
  have hv : 0 < ∑ b, w b * (k b - m) ^ 2 :=
    Finset.sum_pos' (fun b _ => mul_nonneg (hw b).le (sq_nonneg _))
      ⟨a, Finset.mem_univ _, mul_pos (hw a) (sq_pos_of_ne_zero (sub_ne_zero.mpr ha))⟩
  have expand (b : Fin n) : w b * (k b - m) ^ 2 =
      w b * k b ^ 2 - w b * k b * (2 * m) + w b * m ^ 2 := by ring
  simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul] at hv
  nlinarith only [mul_pos hW hv, congrArg (fun z : ℝ => z ^ 2) hm,
    congrArg (fun z : ℝ => z * (∑ a, w a * k a)) hm]

/-- Finite differences of both measured coordinates in a common three-point weighting. -/
private theorem coordinate_differences {c k w : Fin n → ℝ} {a b t : ℝ}
    (hk : ∀ i, 0 < k i) (ha : 0 < a) (hb : 0 < b)
    (hw : ∀ i, w i * (k i + t) = c i / ((k i + a) * (k i + b))) :
    totalBound c k b - totalBound c k a =
        (b - a) * ((∑ i, w i * k i ^ 2) + t * ∑ i, w i * k i) ∧
    totalBound c k a / a - totalBound c k b / b =
        (b - a) * ((∑ i, w i * k i) + t * ∑ i, w i) := by
  have hden (i : Fin n) := (eq_div_iff (mul_ne_zero (add_pos (hk i) ha).ne'
    (add_pos (hk i) hb).ne')).mp (hw i)
  constructor
  · unfold totalBound bound
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [(add_pos (hk i) ha).ne', (add_pos (hk i) hb).ne']
    linear_combination (a - b) * k i * hden i
  · rw [totalBound_over_free _ _ ha, totalBound_over_free _ _ hb, ← Finset.sum_sub_distrib,
        Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [(add_pos (hk i) ha).ne', (add_pos (hk i) hb).ne']
    linear_combination (a - b) * hden i

/-- At every intermediate bound amount on the curve, the endpoint chord lies strictly above it. -/
theorem heterogeneous_strict_chord {c k : Fin n → ℝ} (hc : ∀ i, 0 < c i) (hk : ∀ i, 0 < k i)
    {i j : Fin n} (hne : k i ≠ k j) {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    let B := totalBound c k
    B y / y < ((B z - B y) * (B x / x) + (B y - B x) * (B z / z)) / (B z - B x) := by
  dsimp only
  -- This denominator works for both adjacent secants. Their determinant reduces
  -- to the weighted variance of the dissociation constants.
  let w := fun a => c a / ((k a + x) * (k a + y) * (k a + z))
  have hy := hx.trans hxy
  have hz := hy.trans hyz
  have hw (a : Fin n) : 0 < w a := div_pos (hc a)
    (mul_pos (mul_pos (add_pos (hk a) hx) (add_pos (hk a) hy)) (add_pos (hk a) hz))
  have left := coordinate_differences (c := c) (w := w) (t := z) hk hx hy (fun a => by
    dsimp [w]
    field_simp [(add_pos (hk a) hx).ne', (add_pos (hk a) hy).ne', (add_pos (hk a) hz).ne'])
  have right := coordinate_differences (c := c) (w := w) (t := x) hk hy hz (fun a => by
    dsimp [w]
    field_simp [(add_pos (hk a) hx).ne', (add_pos (hk a) hy).ne', (add_pos (hk a) hz).ne'])
  have : Nonempty (Fin n) := ⟨i⟩
  apply (lt_div_iff₀ (sub_pos.mpr (totalBound_strictMonoOn hc hk hx hz (hxy.trans hyz)))).2
  have det : 0 < (totalBound c k z - totalBound c k y) *
      (totalBound c k x / x - totalBound c k y / y) -
      (totalBound c k y - totalBound c k x) * (totalBound c k y / y - totalBound c k z / z) := by
    rw [left.1, left.2, right.1, right.2]
    linarith only [show 0 < (y - x) * (z - y) * (z - x) *
      ((∑ a, w a) * (∑ a, w a * k a ^ 2) - (∑ a, w a * k a) ^ 2) from
      mul_pos (mul_pos (mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hyz)) (sub_pos.mpr (hxy.trans hyz)))
        (sub_pos.mpr (moment_gap hw hne))]
  linarith only [det]

private theorem cooperative_ellipse {b c k f : ℝ} (hf : 0 < f)
    (h : f ^ 2 * (c - b) = k * b) : b ^ 2 + k * (b / f) ^ 2 = c * b := by
  field_simp [hf.ne']
  linear_combination -b * h

/-- In an all-or-none pair, mass action uses the square of free ligand.
Every interior equilibrium point lies strictly above the chord in bound coordinates. -/
theorem cooperative_pair_above_chord {c k x y z f g h t : ℝ} (hk : 0 < k)
    (hf : 0 < f) (hg : 0 < g) (hh : 0 < h) (hx : 0 ≤ x) (hxz : x < z)
    (ht : 0 < t) (ht' : t < 1) (hy : y = (1 - t) * x + t * z)
    (h₁ : f ^ 2 * (c - x) = k * x) (h₂ : g ^ 2 * (c - y) = k * y)
    (h₃ : h ^ 2 * (c - z) = k * z) : (1 - t) * (x / f) + t * (z / h) < y / g := by
  let chord := (1 - t) * (x / f) + t * (z / h)
  have gap : k * ((y / g) ^ 2 - chord ^ 2) =
      t * (1 - t) * ((z - x) ^ 2 + k * (z / h - x / f) ^ 2) := by
    dsimp [chord]
    linear_combination cooperative_ellipse hg h₂ - (1 - t) * cooperative_ellipse hf h₁ -
      t * cooperative_ellipse hh h₃ + (c - y - ((1 - t) * x + t * z)) * hy
  have positive := mul_pos (mul_pos ht (sub_pos.mpr ht'))
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr hxz)) (mul_nonneg hk.le (sq_nonneg (z / h - x / f))))
  have hs := (mul_pos_iff_of_pos_left hk).mp (gap.symm ▸ positive)
  have hy' : 0 ≤ y := hy ▸ add_nonneg (mul_nonneg (sub_pos.mpr ht').le hx)
    (mul_nonneg ht.le (hx.trans hxz.le))
  have habs := (sq_lt_sq.mp (sub_pos.mp hs))
  exact lt_of_le_of_lt (le_abs_self chord) (by simpa [abs_of_nonneg (div_nonneg hy' hg.le)] using habs)

private theorem ordinate_error (b e f : ℝ) : (b + e) / f - b / f = e / f := by ring

/-- At fixed free concentration the sample covariance of centered axis errors is positive. -/
theorem axis_error_covariance_pos {f : ℝ} (hf : 0 < f) {e : Fin n → ℝ}
    (hcenter : ∑ i, e i = 0) {j : Fin n} (hj : e j ≠ 0) :
    (∑ i, e i / f) = 0 ∧ 0 < (∑ i, e i * (e i / f)) / n := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_le j.val).trans_lt j.isLt
  constructor
  · rw [← Finset.sum_div, hcenter, zero_div]
  · apply div_pos _ hn
    apply Finset.sum_pos' (fun i _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
    · rw [← mul_div_assoc, ← sq]
      exact div_pos (sq_pos_of_ne_zero hj) hf
    · rw [← mul_div_assoc, ← sq]
      exact div_nonneg (sq_nonneg _) hf.le

/-- Product of centered predictor and residual, summed over equally likely errors +e and -e. -/
theorem paired_residual_score {b f c k mx e : ℝ} (hline : b / f = (c - b) / k) :
    let my := (c - mx) / k
    (b + e - mx) * ((b + e) / f - my + (b + e - mx) / k) +
    (b - e - mx) * ((b - e) / f - my + (b - e - mx) / k) =
    2 * e ^ 2 * (1 / f + 1 / k) := by
  dsimp only
  linear_combination 2 * (b - mx) * hline

/-- Equal-weight mean of two readings at every concentration in the design. -/
def pairedMean (p m : Fin n → ℝ) : ℝ := (∑ i, (p i + m i)) / (2 * n)

/-- Both regression variables are centered at the means of the underlying equilibrium points. -/
theorem paired_means_on_line {c k : ℝ} {f b e : Fin n → ℝ} (hn : 0 < n)
    (hline : ∀ i, b i / f i = (c - b i) / k) :
    let xp := fun i => b i + e i
    let xm := fun i => b i - e i
    let mx := pairedMean xp xm
    mx = (∑ i, b i) / n ∧
      pairedMean (fun i => xp i / f i) (fun i => xm i / f i) = (c - mx) / k := by
  dsimp only
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsum (i : Fin n) : b i + e i + (b i - e i) = 2 * b i := by ring
  have hratio (i : Fin n) : (b i + e i) / f i + (b i - e i) / f i = 2 * ((c - b i) / k) := by
    rw [← hline i]
    linear_combination ordinate_error (b i) (e i) (f i) + ordinate_error (b i) (-e i) (f i)
  unfold pairedMean
  simp only [hsum, hratio, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  constructor <;> field_simp [hn']

/-- Centered cross-product sum for two observables with paired readings. -/
def pairedScatter (xp xm yp ym : Fin n → ℝ) : ℝ :=
  let mx := pairedMean xp xm
  let my := pairedMean yp ym
  ∑ i, ((xp i - mx) * (yp i - my) + (xm i - mx) * (ym i - my))

/-- Population OLS slope with intercept for a uniform finite design and symmetric bound errors.
Its upward displacement persists at the population level for any nonzero error amplitude. -/
theorem paired_ols_slope_bias {c k : ℝ} (hk : 0 < k) {f e : Fin n → ℝ} (hf : ∀ i, 0 < f i)
    {j : Fin n} (he : e j ≠ 0) :
    let b := fun i => bound c k (f i)
    let xp := fun i => b i + e i
    let xm := fun i => b i - e i
    let yp := fun i => xp i / f i
    let ym := fun i => xm i / f i
    (-(1 / k) < pairedScatter xp xm yp ym / pairedScatter xp xm xp xm) := by
  intro b xp xm yp ym
  let mx := pairedMean xp xm
  let my := pairedMean yp ym
  have hn := (Nat.zero_le j.val).trans_lt j.isLt
  have line (i : Fin n) : b i / f i = (c - b i) / k := scatchard_line hk (hf i)
  have hmy : my = (c - mx) / k := (paired_means_on_line (e := e) hn line).2
  have variance : 0 < pairedScatter xp xm xp xm := by
    apply Finset.sum_pos' (fun i _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
      ⟨j, Finset.mem_univ _, ?_⟩
    change 0 < (b j + e j - mx) * (b j + e j - mx) + (b j - e j - mx) * (b j - e j - mx)
    nlinarith only [sq_pos_of_ne_zero he, sq_nonneg (b j - mx)]
  apply (lt_div_iff₀ variance).2
  have score (i : Fin n) :
      ((xp i - mx) * (yp i - my) + (xm i - mx) * (ym i - my)) -
      -(1 / k) * ((xp i - mx) * (xp i - mx) + (xm i - mx) * (xm i - mx)) =
        2 * e i ^ 2 * (1 / f i + 1 / k) := by
    rw [hmy]
    dsimp only [xp, xm, yp, ym]
    linear_combination paired_residual_score (mx := mx) (e := e i) (line i)
  apply sub_pos.mp
  change 0 < (∑ i, ((xp i - mx) * (yp i - my) + (xm i - mx) * (ym i - my))) -
    -(1 / k) * ∑ i, ((xp i - mx) * (xp i - mx) + (xm i - mx) * (xm i - mx))
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [score]
  have factor (i : Fin n) : 0 < 1 / f i + 1 / k := add_pos (one_div_pos.mpr (hf i)) (one_div_pos.mpr hk)
  exact Finset.sum_pos' (fun i _ => mul_nonneg (by positivity) (factor i).le)
    ⟨j, Finset.mem_univ _, mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero he)) (factor j)⟩

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions := by
  exact ⟨⟨1, 1, 1, 1 / 2, 1 / 2, zero_lt_one, zero_lt_one,
    zero_lt_one, by norm_num, rfl⟩⟩

end ChemPaperLib.Biochemistry.ScatchardAnalysis
