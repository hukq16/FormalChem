import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Adenylate energy charge and thermodynamic coupling

Reference: Nelson and Cox, Lehninger Principles of Biochemistry, 7th ed.
(2017), Ch. 13. The kinase constant uses the direction 2 ADP -> ATP + AMP.
Its mass-action equation extends to the pure pools where the quotient is
undefined. All activities are ideal and dimensionless. Transformed standard
potentials refer to the same temperature, pH and ionic strength; water has
unit activity in the ATP hydrolysis convention. For a common forward extent,
stoichiometries add, so intermediates with zero net production cancel. The
driving criterion concerns the local Gibbs change at the current composition.
-/

namespace ChemPaperLib.Biochemistry.EnergyChargeCoupling

noncomputable section

structure Pool where
  atp : ℝ
  adp : ℝ
  amp : ℝ

private theorem pool_ext {p q : Pool} (ha : p.atp = q.atp) (hd : p.adp = q.adp)
    (hm : p.amp = q.amp) : p = q := by
  cases p
  cases q
  congr

def Pool.total (p : Pool) : ℝ := p.atp + p.adp + p.amp
def Pool.Nonnegative (p : Pool) : Prop := 0 ≤ p.atp ∧ 0 ≤ p.adp ∧ 0 ≤ p.amp
def Pool.charge (p : Pool) : ℝ := (p.atp + p.adp / 2) / p.total
def Pool.fractions (p : Pool) : Pool :=
  ⟨p.atp / p.total, p.adp / p.total, p.amp / p.total⟩

def Pool.AtEquilibrium (p : Pool) (K : ℝ) : Prop := p.atp * p.amp = K * p.adp ^ 2

/-- A unit pool with the specified charge and kinase constant. -/
def Composition (K e : ℝ) (p : Pool) : Prop :=
  p.Nonnegative ∧ p.total = 1 ∧ p.atp + p.adp / 2 = e ∧ p.AtEquilibrium K

theorem charge_mem_unitInterval {p : Pool} (hn : p.Nonnegative) (ht : 0 < p.total) :
    p.charge ∈ Set.Icc 0 1 := by
  obtain ⟨ha, hd, hm⟩ := hn
  refine ⟨div_nonneg (by linarith) ht.le, (div_le_iff₀ ht).2 ?_⟩
  unfold Pool.total
  linarith

theorem charge_eq_zero_iff_pure_amp {p : Pool} (hn : p.Nonnegative) (ht : 0 < p.total) :
    p.charge = 0 ↔ p.atp = 0 ∧ p.adp = 0 := by
  obtain ⟨ha, hd, _⟩ := hn
  rw [Pool.charge, div_eq_iff ht.ne', zero_mul]
  constructor
  · intro h
    constructor <;> linarith
  · rintro ⟨h, h'⟩
    simp [h, h']

theorem charge_eq_one_iff_pure_atp {p : Pool} (hn : p.Nonnegative) (ht : 0 < p.total) :
    p.charge = 1 ↔ p.adp = 0 ∧ p.amp = 0 := by
  obtain ⟨_, hd, hm⟩ := hn
  rw [Pool.charge, div_eq_iff ht.ne', one_mul, Pool.total]
  constructor
  · intro h
    constructor <;> linarith
  · rintro ⟨h, h'⟩
    simp [h, h']

theorem equilibrium_iff_kinase_quotient {p : Pool} {K : ℝ} (hd : p.adp ≠ 0) :
    p.AtEquilibrium K ↔ p.atp * p.amp / p.adp ^ 2 = K :=
  (div_eq_iff (pow_ne_zero 2 hd)).symm

theorem fractions_satisfy_composition {p : Pool} {K : ℝ}
    (hn : p.Nonnegative) (ht : 0 < p.total) (hk : p.AtEquilibrium K) :
    Composition K p.charge p.fractions := by
  obtain ⟨ha, hd, hm⟩ := hn
  refine ⟨⟨div_nonneg ha ht.le, div_nonneg hd ht.le, div_nonneg hm ht.le⟩, ?_, ?_, ?_⟩
  · change p.atp / p.total + p.adp / p.total + p.amp / p.total = 1
    rw [← add_div, ← add_div, ← Pool.total, div_self ht.ne']
  · unfold Pool.charge Pool.fractions
    dsimp
    ring
  · change p.atp / p.total * (p.amp / p.total) = K * (p.adp / p.total) ^ 2
    rw [div_mul_div_comm, div_pow, mul_div_assoc', ← sq, hk]

/-- On the interval of admissible ADP fractions, increasing ADP lowers both
other fractions and strictly increases the right side of mass action. -/
private theorem composition_adp_not_lt {K e : ℝ} {p q : Pool} (hK : 0 < K)
    (hp : Composition K e p) (hq : Composition K e q) : ¬ p.adp < q.adp := by
  obtain ⟨⟨pa, pd, pm⟩, pt, pe, pk⟩ := hp
  obtain ⟨⟨qa, qd, qm⟩, qt, qe, qk⟩ := hq
  unfold Pool.total at pt qt
  unfold Pool.AtEquilibrium at pk qk
  intro h
  have hprod : q.atp * q.amp ≤ p.atp * p.amp :=
    mul_le_mul (by linarith) (by linarith) qm pa
  have hs : p.adp ^ 2 < q.adp ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr h) (by linarith : 0 < q.adp + p.adp)]
  linarith [mul_lt_mul_of_pos_left hs hK]

theorem composition_existsUnique {K e : ℝ} (hK : 0 < K) (he : e ∈ Set.Icc 0 1) :
    ∃! p : Pool, Composition K e p := by
  obtain ⟨he0, he1⟩ := he
  let b := min (2 * e) (2 * (1 - e))
  let f := fun d : ℝ => (e - d / 2) * (1 - e - d / 2) - K * d ^ 2
  have hb : 0 ≤ b := le_min (by linarith) (by linarith)
  have hf0 : 0 ≤ f 0 := by simpa [f] using mul_nonneg he0 (sub_nonneg.mpr he1)
  have hfb : f b ≤ 0 := by
    dsimp [f, b]
    rcases le_total (2 * e) (2 * (1 - e)) with h | h
    · rw [min_eq_left h]
      nlinarith [mul_nonneg hK.le (sq_nonneg (2 * e))]
    · rw [min_eq_right h]
      nlinarith [mul_nonneg hK.le (sq_nonneg (2 * (1 - e)))]
  obtain ⟨d, ⟨hd0, hdb⟩, hd⟩ := intermediate_value_Icc' hb
    (f := f) (by dsimp [f]; fun_prop) (show (0 : ℝ) ∈ Set.Icc (f b) (f 0) from ⟨hfb, hf0⟩)
  let p : Pool := ⟨e - d / 2, d, 1 - e - d / 2⟩
  have hp : Composition K e p := by
    have hda := hdb.trans (min_le_left (2 * e) (2 * (1 - e)))
    have hdm := hdb.trans (min_le_right (2 * e) (2 * (1 - e)))
    exact ⟨⟨by dsimp [p]; linarith, hd0, by dsimp [p]; linarith⟩,
      by dsimp [p, Pool.total]; ring, by dsimp [p]; ring, sub_eq_zero.mp hd⟩
  refine ⟨p, hp, ?_⟩
  intro q hq
  have heq := le_antisymm (le_of_not_gt (composition_adp_not_lt hK hp hq))
    (le_of_not_gt (composition_adp_not_lt hK hq hp))
  obtain ⟨_, pt, pe, _⟩ := hp
  obtain ⟨_, qt, qe, _⟩ := hq
  unfold Pool.total at pt qt
  exact pool_ext (by linarith) heq (by linarith)

theorem fractions_eq_of_charge_eq {p q : Pool} {K : ℝ} (hK : 0 < K)
    (hp : p.Nonnegative) (hq : q.Nonnegative) (hpt : 0 < p.total) (hqt : 0 < q.total)
    (hpk : p.AtEquilibrium K) (hqk : q.AtEquilibrium K) (he : p.charge = q.charge) :
    p.fractions = q.fractions := by
  apply (composition_existsUnique hK (charge_mem_unitInterval hp hpt)).unique
    (fractions_satisfy_composition hp hpt hpk)
  rw [he]
  exact fractions_satisfy_composition hq hqt hqk

theorem pool_eq_of_conserved_total_and_charge {p q : Pool} {K : ℝ} (hK : 0 < K)
    (hp : p.Nonnegative) (hq : q.Nonnegative) (ht : 0 < p.total) (hpool : p.total = q.total)
    (hpk : p.AtEquilibrium K) (hqk : q.AtEquilibrium K) (he : p.charge = q.charge) : p = q := by
  have hf := fractions_eq_of_charge_eq hK hp hq ht (hpool ▸ ht) hpk hqk he
  apply pool_ext
  · apply (div_left_inj₀ ht.ne').mp
    simpa only [Pool.fractions, ← hpool] using congrArg Pool.atp hf
  · apply (div_left_inj₀ ht.ne').mp
    simpa only [Pool.fractions, ← hpool] using congrArg Pool.adp hf
  · apply (div_left_inj₀ ht.ne').mp
    simpa only [Pool.fractions, ← hpool] using congrArg Pool.amp hf

/-- With x = ADP/AMP, the equilibrium weights relative to AMP are K*x^2, x, 1. -/
private def chargeFromADPRatio (K x : ℝ) : ℝ :=
  (K * x ^ 2 + x / 2) / (K * x ^ 2 + x + 1)

def chargeFromRatio (K r : ℝ) : ℝ := chargeFromADPRatio K (Real.sqrt (r / K))

theorem charge_eq_of_atp_amp_ratio {p : Pool} {K : ℝ} (hK : 0 < K)
    (hd : 0 ≤ p.adp) (hm : 0 < p.amp) (hk : p.AtEquilibrium K) :
    p.charge = chargeFromRatio K (p.atp / p.amp) := by
  unfold Pool.AtEquilibrium at hk
  have heq : p.atp / p.amp / K = (p.adp / p.amp) ^ 2 := by
    field_simp
    linear_combination hk
  rw [chargeFromRatio, heq, Real.sqrt_sq (div_nonneg hd hm.le)]
  have ha : K * (p.adp / p.amp) ^ 2 = p.atp / p.amp := by
    linarith [(eq_div_iff hK.ne').mp heq.symm]
  rw [chargeFromADPRatio, ha, Pool.charge, Pool.total]
  rw [← div_div_div_cancel_right₀ hm.ne' (p.atp + p.adp / 2) (p.atp + p.adp + p.amp)]
  simp only [add_div, div_self hm.ne']
  rw [div_right_comm p.adp 2 p.amp]

theorem chargeFromRatio_strictMonoOn {K : ℝ} (hK : 0 < K) :
    StrictMonoOn (chargeFromRatio K) (Set.Ici 0) := by
  intro r hr s _ hrs
  let x := Real.sqrt (r / K)
  let y := Real.sqrt (s / K)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hxy : x < y := (Real.sqrt_lt_sqrt_iff (div_nonneg hr hK.le)).2
    ((div_lt_div_iff_of_pos_right hK).2 hrs)
  change chargeFromADPRatio K x < chargeFromADPRatio K y
  unfold chargeFromADPRatio
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  have hfac : 0 < K * x * y / 2 + K * (x + y) + 1 / 2 := by positivity
  nlinarith only [mul_pos (sub_pos.mpr hxy) hfac]

/-- The ratio orders charges even when the two nonempty pools differ in size. -/
theorem charge_lt_iff_ratio_lt {p q : Pool} {K : ℝ} (hK : 0 < K)
    (hp : p.Nonnegative) (hq : q.Nonnegative) (hm : 0 < p.amp) (hn : 0 < q.amp)
    (hpk : p.AtEquilibrium K) (hqk : q.AtEquilibrium K) :
    p.charge < q.charge ↔ p.atp / p.amp < q.atp / q.amp := by
  rw [charge_eq_of_atp_amp_ratio hK hp.2.1 hm hpk, charge_eq_of_atp_amp_ratio hK hq.2.1 hn hqk]
  exact (chargeFromRatio_strictMonoOn hK).lt_iff_lt
    (div_nonneg hp.1 hm.le) (div_nonneg hq.1 hn.le)

/-- Local Gibbs change per unit extent at the current chemical potentials. -/
def reactionGibbs {S : Type*} [Fintype S] (nu mu : S → ℝ) : ℝ := ∑ s, nu s * mu s

/-- A downhill first-order change for a positive forward extent. -/
def ForwardFeasible (g : ℝ) : Prop := ∃ extent : ℝ, 0 < extent ∧ extent * g < 0

private theorem feasible_iff (g : ℝ) : ForwardFeasible g ↔ g < 0 := by
  constructor
  · rintro ⟨x, hx, hg⟩
    exact lt_of_not_ge fun hn => (not_lt_of_ge (mul_nonneg hx.le hn)) hg
  · intro h
    exact ⟨1, one_pos, by simpa⟩

theorem pathway_gibbs_eq_sum {S I : Type*} [Fintype S] [Fintype I]
    (nu : I → S → ℝ) (mu : S → ℝ) :
    reactionGibbs (fun s => ∑ i, nu i s) mu = ∑ i, reactionGibbs (nu i) mu := by
  simp only [reactionGibbs, Finset.sum_mul]
  exact Finset.sum_comm

theorem pathway_forward_iff {S I : Type*} [Fintype S] [Fintype I]
    (nu : I → S → ℝ) (mu : S → ℝ) :
    ForwardFeasible (reactionGibbs (fun s => ∑ i, nu i s) mu) ↔
      (∑ i, reactionGibbs (nu i) mu) < 0 := by
  rw [feasible_iff, pathway_gibbs_eq_sum]

def transformedPotential (standard RT activity : ℝ) : ℝ := standard + RT * Real.log activity

theorem atp_hydrolysis_gibbs {aATP aADP aPi : ℝ} (hATP : 0 < aATP)
    (hADP : 0 < aADP) (hPi : 0 < aPi) (sATP sADP sPi RT : ℝ) :
    transformedPotential sADP RT aADP + transformedPotential sPi RT aPi -
      transformedPotential sATP RT aATP =
      (sADP + sPi - sATP) + RT * Real.log (aADP * aPi / aATP) := by
  rw [Real.log_div (mul_pos hADP hPi).ne' hATP.ne', Real.log_mul hADP.ne' hPi.ne']
  unfold transformedPotential
  ring

/-- S + ATP -> P + ADP + Pi: ATP hydrolysis must cover the substrate cost. -/
theorem atp_coupled_forward_iff (muS muP muATP muADP muPi : ℝ) :
    (muP + muADP + muPi) - (muS + muATP) = (muP - muS) + (muADP + muPi - muATP) ∧
      (ForwardFeasible ((muP + muADP + muPi) - (muS + muATP)) ↔
        muP - muS < -(muADP + muPi - muATP)) := by
  refine ⟨by ring, ?_⟩
  rw [feasible_iff]
  constructor <;> intro h <;> linarith

structure ModelAssumptions where
  pool : Pool
  conservedTotal : ℝ
  kinaseConstant : ℝ
  nonnegative : pool.Nonnegative
  total_pos : 0 < conservedTotal
  conservation : pool.total = conservedTotal
  kinase_pos : 0 < kinaseConstant
  equilibrium : pool.AtEquilibrium kinaseConstant

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    M.pool.charge ∈ Set.Icc 0 1 ∧
    ∀ q : Pool, q.Nonnegative → q.total = M.conservedTotal →
      q.AtEquilibrium M.kinaseConstant → q.charge = M.pool.charge → q = M.pool := by
  have ht : 0 < M.pool.total := M.conservation.symm ▸ M.total_pos
  refine ⟨charge_mem_unitInterval M.nonnegative ht, ?_⟩
  intro q hq htotal hk he
  exact (pool_eq_of_conserved_total_and_charge M.kinase_pos M.nonnegative hq ht
    (M.conservation.trans htotal.symm) M.equilibrium hk he.symm).symm

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions := by
  refine ⟨⟨⟨1, 1, 1⟩, 3, 1, ?_, by norm_num, ?_, zero_lt_one, ?_⟩⟩
  · norm_num [Pool.Nonnegative]
  · norm_num [Pool.total]
  · norm_num [Pool.AtEquilibrium]

end ChemPaperLib.Biochemistry.EnergyChargeCoupling
