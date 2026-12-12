import ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm
import ChemPaperLib.SurfaceAndCatalysis.CompetitiveLangmuir

/-!
# Eley-Rideal kinetics

A occupies a single site in quasi-equilibrium with the gas. An incident gas-phase B
reacts immediately with adsorbed A. Thus the collision rate is proportional to the
B pressure and the occupied fraction. The model excludes precursor-mediated sticking,
adsorption of B and diffusion of A to the impact site. For comparison, the binary
Langmuir-Hinshelwood step requires both adsorbates on competing sites.

Reference: G. C. Bond, Catalysis by Metals (1962), Academic Press, Ch. 3.
-/

namespace ChemPaperLib.SurfaceAndCatalysis.EleyRideal

noncomputable section

open Filter Topology
open LangmuirIsotherm (coverage langmuirK)

/-- Direct-impact rate after A equilibrates with the surface. -/
def rate (k KA pA pB : ℝ) : ℝ := k * coverage KA pA * pB

/-- Local pressure elasticity, evaluated at positive pressure and rate in the order laws. -/
def apparentOrder (r : ℝ → ℝ) (p : ℝ) : ℝ := p * deriv r p / r p

/-- Bimolecular surface reaction rate for a binary competitive Langmuir isotherm. -/
def langmuirHinshelwoodRate (k KA KB pA pB : ℝ) : ℝ :=
  k * CompetitiveLangmuir.coverage1 KA KB pA pB * CompetitiveLangmuir.coverage2 KA KB pA pB

/-- Microscopic rate constants, operating pressures and the equilibrium site balance. -/
structure ModelAssumptions where
  k : ℝ
  ka : ℝ
  kd : ℝ
  pA : ℝ
  pB : ℝ
  theta : ℝ
  vacant : ℝ
  k_pos : 0 < k
  ka_pos : 0 < ka
  kd_pos : 0 < kd
  pA_pos : 0 < pA
  pB_pos : 0 < pB
  site_balance : theta + vacant = 1
  adsorption_balance : ka * pA * vacant = kd * theta

theorem rate_eq (k KA pA pB : ℝ) :
    rate k KA pA pB = k * KA * pA * pB / (1 + KA * pA) := by
  unfold rate coverage
  ring

theorem impact_rate_of_site_balance {k ka kd pA pB theta vacant : ℝ} (hkd : kd ≠ 0)
    (hsite : theta + vacant = 1) (hbal : ka * pA * vacant = kd * theta) :
    k * theta * pB = k * langmuirK ka kd * pA * pB / (1 + langmuirK ka kd * pA) := by
  rw [LangmuirIsotherm.coverage_eq_of_site_balance hkd hsite hbal]
  exact rate_eq ..

/-- A single slope applies at every gas-phase B pressure, including zero. -/
theorem rate_linear_pB (k KA pA : ℝ) :
    rate k KA pA = fun pB => (k * KA * pA / (1 + KA * pA)) * pB := by
  funext pB
  rw [rate_eq]
  ring

theorem rate_strictMono_pB {k KA pA : ℝ} (hk : 0 < k) (hK : 0 < KA) (hp : 0 < pA) :
    StrictMono (rate k KA pA) := by
  intro x y hxy
  exact mul_lt_mul_of_pos_left hxy (mul_pos hk (LangmuirIsotherm.coverage_pos hK hp))

theorem rate_tendsto_atTop_pB {k KA pA : ℝ} (hk : 0 < k) (hK : 0 < KA) (hp : 0 < pA) :
    Tendsto (rate k KA pA) atTop atTop :=
  (tendsto_const_mul_atTop_of_pos (mul_pos hk (LangmuirIsotherm.coverage_pos hK hp))).2 tendsto_id

theorem apparentOrder_pB_eq_one {k KA pA pB : ℝ} (hk : 0 < k) (hK : 0 < KA)
    (hA : 0 < pA) (hB : 0 < pB) :
    apparentOrder (rate k KA pA) pB = 1 := by
  have hd : HasDerivAt (rate k KA pA) (k * coverage KA pA) pB := by
    change HasDerivAt (fun p : ℝ => k * coverage KA pA * p) _ pB
    simpa using (hasDerivAt_id pB).const_mul (k * coverage KA pA)
  rw [apparentOrder, hd.deriv, rate, mul_comm pB]
  exact div_self (mul_pos (mul_pos hk (LangmuirIsotherm.coverage_pos hK hA)) hB).ne'

theorem rate_strictMonoOn_pA {k KA pB : ℝ} (hk : 0 < k) (hK : 0 < KA) (hB : 0 < pB) :
    StrictMonoOn (fun pA => rate k KA pA pB) (Set.Ici 0) := by
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  apply mul_lt_mul_of_pos_right _ hB
  apply mul_lt_mul_of_pos_left _ hk
  unfold coverage
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  linarith only [mul_lt_mul_of_pos_left hxy hK]

theorem rate_lt_saturation {k KA pA pB : ℝ} (hk : 0 < k) (hK : 0 < KA)
    (hA : 0 ≤ pA) (hB : 0 < pB) : rate k KA pA pB < k * pB := by
  apply mul_lt_mul_of_pos_right _ hB
  apply mul_lt_of_lt_one_right hk
  exact (div_lt_one (by positivity : 0 < 1 + KA * pA)).2 (by linarith)

theorem rate_tendsto_saturation {k KA pB : ℝ} (hK : 0 < KA) :
    Tendsto (fun pA => rate k KA pA pB) atTop (𝓝 (k * pB)) := by
  simpa [rate] using ((LangmuirIsotherm.coverage_tendsto_one hK).const_mul k).mul_const pB

theorem rate_hasDerivAt_pA {k KA pA pB : ℝ} (hd : 1 + KA * pA ≠ 0) :
    HasDerivAt (fun p => rate k KA p pB) (k * KA * pB / (1 + KA * pA) ^ 2) pA := by
  have hn : HasDerivAt (fun p : ℝ => KA * p) KA pA := by
    simpa using (hasDerivAt_id pA).const_mul KA
  convert (((hn.div (hn.const_add 1) hd).const_mul k).mul_const pB) using 1
  · rfl
  · ring

theorem apparentOrder_pA_eq {k KA pA pB : ℝ} (hk : 0 < k) (hK : 0 < KA)
    (hA : 0 < pA) (hB : 0 < pB) :
    apparentOrder (fun p => rate k KA p pB) pA = 1 / (1 + KA * pA) := by
  have hd : 1 + KA * pA ≠ 0 := by positivity
  rw [apparentOrder, (rate_hasDerivAt_pA hd).deriv, rate_eq]
  field_simp

theorem apparentOrder_pA_tendsto_one {k KA pB : ℝ} (hk : 0 < k) (hK : 0 < KA)
    (hB : 0 < pB) :
    Tendsto (apparentOrder (fun p => rate k KA p pB)) (𝓝[>] 0) (𝓝 1) := by
  have hc : ContinuousAt (fun p : ℝ => 1 / (1 + KA * p)) 0 := by fun_prop (disch := norm_num)
  apply (show Tendsto (fun p : ℝ => 1 / (1 + KA * p)) (𝓝[>] 0) (𝓝 1) by
    simpa using hc.continuousWithinAt.tendsto).congr'
  filter_upwards [self_mem_nhdsWithin] with p hp using (apparentOrder_pA_eq hk hK hp hB).symm

theorem apparentOrder_pA_tendsto_zero {k KA pB : ℝ} (hk : 0 < k) (hK : 0 < KA)
    (hB : 0 < pB) :
    Tendsto (apparentOrder (fun p => rate k KA p pB)) atTop (𝓝 0) := by
  have hd : Tendsto (fun p : ℝ => 1 + KA * p) atTop atTop :=
    tendsto_atTop_add_const_left _ _ ((tendsto_const_mul_atTop_of_pos hK).2 tendsto_id)
  apply (tendsto_inv_atTop_zero.comp hd).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
  simpa [one_div] using (apparentOrder_pA_eq hk hK hp hB).symm

/-- Competition displaces B at high A pressure. Its coverage bounds the LH rate divided by k. -/
theorem langmuirHinshelwoodRate_tendsto_zero {k KA KB pB : ℝ} (hk : 0 < k)
    (hA : 0 < KA) (hB : 0 < KB) (hp : 0 < pB) :
    Tendsto (fun p => langmuirHinshelwoodRate k KA KB p pB) atTop (𝓝 0) := by
  have hd : Tendsto (fun p : ℝ => 1 + KA * p + KB * pB) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_left _ _
      ((tendsto_const_mul_atTop_of_pos hA).2 tendsto_id))
  have hcov : Tendsto (fun p => CompetitiveLangmuir.coverage2 KA KB p pB) atTop (𝓝 0) := by
    simpa [CompetitiveLangmuir.coverage2, div_eq_mul_inv, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hd).const_mul (KB * pB)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun p => k * CompetitiveLangmuir.coverage2 KA KB p pB) atTop (𝓝 0) by
      simpa using hcov.const_mul k)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p h
    exact (mul_pos (mul_pos hk (CompetitiveLangmuir.coverage1_pos hA hB h hp))
      (CompetitiveLangmuir.coverage2_pos hA hB h hp)).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p h
    have hpos := CompetitiveLangmuir.coverage2_pos hA hB h hp
    apply mul_le_mul_of_nonneg_right _ hpos.le
    apply (mul_lt_of_lt_one_right hk _).le
    linarith [CompetitiveLangmuir.coverage_sum_lt_one hA hB h hp]

/-- The ER rate eventually exceeds the LH rate even for independently fitted constants. -/
theorem eventually_langmuirHinshelwoodRate_lt_rate {kER KER kLH KA KB pB : ℝ}
    (he : 0 < kER) (hE : 0 < KER) (hl : 0 < kLH) (hA : 0 < KA) (hB : 0 < KB)
    (hp : 0 < pB) :
    ∀ᶠ p in atTop, langmuirHinshelwoodRate kLH KA KB p pB < rate kER KER p pB :=
  (langmuirHinshelwoodRate_tendsto_zero hl hA hB hp).eventually_lt
    (rate_tendsto_saturation hE) (mul_pos he hp)

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    let KA := langmuirK M.ka M.kd
    M.k * M.theta * M.pB = M.k * KA * M.pA * M.pB / (1 + KA * M.pA) ∧
      apparentOrder (rate M.k KA M.pA) M.pB = 1 ∧
      apparentOrder (fun p => rate M.k KA p M.pB) M.pA = 1 / (1 + KA * M.pA) := by
  have hK : 0 < langmuirK M.ka M.kd := div_pos M.ka_pos M.kd_pos
  exact ⟨impact_rate_of_site_balance M.kd_pos.ne' M.site_balance M.adsorption_balance,
    apparentOrder_pB_eq_one M.k_pos hK M.pA_pos M.pB_pos,
    apparentOrder_pA_eq M.k_pos hK M.pA_pos M.pB_pos⟩

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions := by
  exact ⟨{
    k := 1
    ka := 1
    kd := 1
    pA := 1
    pB := 1
    theta := 1 / 2
    vacant := 1 / 2
    k_pos := one_pos
    ka_pos := one_pos
    kd_pos := one_pos
    pA_pos := one_pos
    pB_pos := one_pos
    site_balance := by norm_num
    adsorption_balance := by norm_num }⟩

end
end ChemPaperLib.SurfaceAndCatalysis.EleyRideal
