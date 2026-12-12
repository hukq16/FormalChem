import ChemPaperLib.StatisticalMechanics.BoltzmannGibbs
import ChemPaperLib.QuantumChemistry.VariationalPrinciple
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Eyring transition-state theory

Independent reactants and a separable activated complex are in canonical
quasi-equilibrium at a common standard state. Rates use unit transmission
and standard activities (a bimolecular concentration rate needs the
corresponding standard concentration factor). The transverse spectra contain
the internal excitations. E0 contains the difference of energy origins,
including any zero-point offsets. The crossing coordinate contributes one
forward passage per period and has excitation levels n h nu.

The classical prefactor is a limit at h nu / (kB T) tending to zero.
At fixed positive temperature the exact finite-frequency flux with the
above energy origin strictly exceeds that limit. High temperature or a
soft mode gives the classical regime. The Eyring straight line uses
temperature-independent activation enthalpy and entropy.
For differentiable positive transverse partition ratio Q, the bare-barrier
identity Ea = E0 + kB T holds at T exactly when Q'(T) = 0. A single
reactant level and two activated levels of gap one give a strict
counterexample even for a unimolecular step. All logarithms use numerical
values in fixed units.
-/

noncomputable section

namespace ChemPaperLib.SurfaceAndCatalysis.EyringTST

open ChemPaperLib.StatisticalMechanics.BoltzmannGibbs (Z boltz Z_pos)
open ChemPaperLib.QuantumChemistry.VariationalPrinciple (groundEnergy rayleigh rayleigh_ge_groundEnergy)
open Filter
open scoped Topology

variable {A B S : Type*} [Fintype A] [Fintype B] [Fintype S]

/-- Canonical populations summed over the two sectors of one ensemble. -/
def populationRatio (beta E0 : ℝ) (a : A → ℝ) (b : B → ℝ) (s : S → ℝ) : ℝ :=
  let energy : S ⊕ (A × B) → ℝ := Sum.elim (fun i => E0 + s i) (fun p => a p.1 + b p.2)
  (∑ i : S, boltz beta energy (.inl i)) / (∑ p : A × B, boltz beta energy (.inr p))

/-- Dimensionless ratio with the crossing coordinate and energy origins removed. -/
def transverseRatio (beta : ℝ) (a : A → ℝ) (b : B → ℝ) (s : S → ℝ) : ℝ :=
  Z beta s / (Z beta a * Z beta b)

theorem quasiEquilibrium_partitionRatio [Nonempty S] {beta : ℝ} (hb : 0 < beta)
    (E0 : ℝ) (a : A → ℝ) (b : B → ℝ) (s : S → ℝ) :
    populationRatio beta E0 a b s = transverseRatio beta a b s * Real.exp (-(beta * E0)) := by
  unfold populationRatio boltz
  simp only [Sum.elim_inl, Sum.elim_inr, ← Finset.sum_div]
  rw [div_div_div_cancel_right₀ (Z_pos _ _ hb).ne']
  simp only [mul_add, neg_add, Real.exp_add, Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, transverseRatio, Z]
  ring

/-- Excitation partition sum with the zero-point offset in the barrier. -/
def oscillatorPartition (x : ℝ) : ℝ := ∑' n : ℕ, Real.exp (n * (-x))

theorem oscillatorPartition_eq {x : ℝ} (hx : 0 < x) :
    oscillatorPartition x = (1 - Real.exp (-x))⁻¹ := by
  simp only [oscillatorPartition, Real.exp_nat_mul]
  exact (hasSum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))).tsum_eq

/-- Forward passages per unit population, with thermal energy u = kB T. -/
def modeFlux (u h nu : ℝ) : ℝ := nu * oscillatorPartition (h / u * nu)

theorem softMode_flux_limit {u h : ℝ} (hu : 0 < u) (hh : 0 < h) :
    Tendsto (modeFlux u h) (𝓝[>] 0) (𝓝 (u / h)) := by
  let c := h / u
  have hc : 0 < c := div_pos hh hu
  have hd : HasDerivAt (fun v : ℝ => 1 - Real.exp (-(c * v))) c 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul c).neg.exp.const_sub 1)
  have hs := hd.tendsto_slope_zero_right.inv₀ hc.ne'
  rw [show u / h = c⁻¹ by simp [c]]
  apply hs.congr'
  filter_upwards [self_mem_nhdsWithin] with v (hv : 0 < v)
  rw [modeFlux, oscillatorPartition_eq (mul_pos hc hv)]
  simp [c, mul_comm]

theorem finiteFrequency_flux_gt {u h nu : ℝ} (hu : 0 < u) (hh : 0 < h) (hn : 0 < nu) :
    u / h < modeFlux u h nu := by
  have hx := mul_pos (div_pos hh hu) hn
  have hden := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
  have hgap := Real.add_one_lt_exp (neg_ne_zero.mpr hx.ne')
  rw [modeFlux, oscillatorPartition_eq hx, ← div_eq_mul_inv, div_lt_div_iff₀ hh hden]
  have hl := mul_lt_mul_of_pos_left (show 1 - Real.exp (-(h / u * nu)) < h / u * nu by linarith) hu
  convert hl using 1
  field_simp

/-- At high frequency the oscillator approaches its lowest excitation level. -/
theorem highFrequency_flux_asymptote {u h : ℝ} (hu : 0 < u) (hh : 0 < h) :
    Tendsto (fun nu => modeFlux u h nu / nu) atTop (𝓝 1) := by
  have hc := div_pos hh hu
  have he : Tendsto (fun nu : ℝ => Real.exp (-(h / u * nu))) atTop (𝓝 0) := by
    simpa [Function.comp_def, neg_mul] using
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
  have hd := ((tendsto_const_nhds.sub he).inv₀ (show (1 : ℝ) - 0 ≠ 0 by norm_num))
  simp only [sub_zero, inv_one] at hd
  apply hd.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with nu hn
  simp [modeFlux, oscillatorPartition_eq (mul_pos hc hn), hn.ne']

/-- Classical rate from the canonical population and the oscillator flux. -/
theorem eyringPolanyi_limit [Nonempty S] {kB T h : ℝ} (hk : 0 < kB) (ht : 0 < T)
    (hh : 0 < h) (E0 : ℝ) (a : A → ℝ) (b : B → ℝ) (s : S → ℝ) :
    Tendsto (fun nu => modeFlux (kB * T) h nu * populationRatio (1 / (kB * T)) E0 a b s)
      (𝓝[>] 0) (𝓝 (kB * T / h * transverseRatio (1 / (kB * T)) a b s * Real.exp (-E0 / (kB * T)))) := by
  rw [quasiEquilibrium_partitionRatio (one_div_pos.mpr (mul_pos hk ht))]
  rw [mul_assoc (kB * T / h), show -E0 / (kB * T) = -(1 / (kB * T) * E0) by ring]
  exact (softMode_flux_limit (mul_pos hk ht) hh).mul_const _

/-- Molar activation free energy for a dimensionless equilibrium ratio. -/
def activationGibbs (R T K : ℝ) : ℝ := -(R * T) * Real.log K

/-- Eyring rate in terms of a molar free-energy difference. -/
def gibbsRate (kB h R T G : ℝ) : ℝ := kB * T / h * Real.exp (-G / (R * T))

private theorem populationRatio_pos [Nonempty A] [Nonempty B] [Nonempty S]
    {beta : ℝ} (hb : 0 < beta) (E0 : ℝ) (a : A → ℝ) (b : B → ℝ) (s : S → ℝ) :
    0 < populationRatio beta E0 a b s := by
  rw [quasiEquilibrium_partitionRatio hb]
  exact mul_pos (div_pos (Z_pos _ _ hb) (mul_pos (Z_pos _ _ hb) (Z_pos _ _ hb))) (Real.exp_pos _)

theorem eyring_gibbs [Nonempty A] [Nonempty B] [Nonempty S] {kB h R T : ℝ}
    (hk : 0 < kB) (hh : 0 < h) (hr : 0 < R) (ht : 0 < T)
    (E0 : ℝ) (a : A → ℝ) (b : B → ℝ) (s : S → ℝ) :
    let K := populationRatio (1 / (kB * T)) E0 a b s
    Tendsto (fun nu => modeFlux (kB * T) h nu * K) (𝓝[>] 0)
      (𝓝 (gibbsRate kB h R T (activationGibbs R T K))) := by
  dsimp only
  have hK := populationRatio_pos (one_div_pos.mpr (mul_pos hk ht)) E0 a b s
  simp only [gibbsRate, activationGibbs, neg_mul, neg_neg, mul_div_cancel_left₀ _
    (mul_ne_zero hr.ne' ht.ne'), Real.exp_log hK]
  exact (softMode_flux_limit (mul_pos hk ht) hh).mul_const _

theorem eyring_plot {kB h R T : ℝ} (hk : 0 < kB) (hh : 0 < h) (hR : 0 < R) (ht : 0 < T)
    (H Sact : ℝ) :
    Real.log (gibbsRate kB h R T (H - T * Sact) / T) =
      Real.log (kB / h) + Sact / R - H / R * (1 / T) := by
  have he : gibbsRate kB h R T (H - T * Sact) / T =
      kB / h * Real.exp (-(H - T * Sact) / (R * T)) := by unfold gibbsRate; field_simp
  rw [he, Real.log_mul (div_ne_zero hk.ne' hh.ne') (Real.exp_pos _).ne', Real.log_exp]
  field_simp
  ring

/-- A rate with prefactor C * T, thermal energy c * T, and transverse partition ratio Q. -/
def partitionRate (C c E0 : ℝ) (Q : ℝ → ℝ) (T : ℝ) : ℝ :=
  C * T * Q T * Real.exp (-E0 / (c * T))

/-- Local Arrhenius energy in the equivalent temperature-derivative form. -/
def apparentEnergy (c : ℝ) (k : ℝ → ℝ) (T : ℝ) : ℝ :=
  c * T ^ 2 * deriv (fun t => Real.log (k t)) T

theorem apparentEnergy_partition {C c E0 T q' : ℝ} {Q : ℝ → ℝ}
    (hC : 0 < C) (hc : 0 < c) (ht : 0 < T) (hq : 0 < Q T) (hd : HasDerivAt Q q' T) :
    apparentEnergy c (partitionRate C c E0 Q) T = E0 + c * T + c * T ^ 2 * q' / Q T := by
  have hct := (hasDerivAt_id T).const_mul c
  have he := ((hasDerivAt_const T (-E0)).div hct (mul_ne_zero hc.ne' ht.ne')).exp
  have hp := ((((hasDerivAt_id T).const_mul C).mul hd).mul he)
  have hl := hp.log (show C * T * Q T * Real.exp (-E0 / (c * T)) ≠ 0 by positivity)
  unfold apparentEnergy
  rw [show deriv (fun t => Real.log (partitionRate C c E0 Q t)) T = _ from hl.deriv]
  dsimp
  field_simp [hc.ne', ht.ne', hC.ne', hq.ne', (Real.exp_pos _).ne']
  ring

theorem apparentEnergy_eq_bare_iff {C c E0 T : ℝ} {Q : ℝ → ℝ}
    (hC : 0 < C) (hc : 0 < c) (ht : 0 < T) (hq : 0 < Q T) (hd : DifferentiableAt ℝ Q T) :
    apparentEnergy c (partitionRate C c E0 Q) T = E0 + c * T ↔ deriv Q T = 0 := by
  rw [apparentEnergy_partition hC hc ht hq hd.hasDerivAt]
  simp [hc.ne', ht.ne', hq.ne']

/-- A unit degeneracy reactant and activated levels 0,1 in units kB=h=T=1. -/
theorem twoLevel_apparentEnergy_gt (E0 : ℝ) :
    E0 + 1 < apparentEnergy 1 (partitionRate 1 1 E0 (fun t =>
      Z (1 / t) (![0, 1] : Fin 2 → ℝ) / Z (1 / t) (fun _ : Unit => 0))) 1 := by
  simp only [Z, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, neg_zero, Real.exp_zero, mul_one, Fintype.sum_unique, div_one]
  simp only [← neg_div]
  have hd : HasDerivAt (fun t : ℝ => 1 + Real.exp (-1 / t)) (Real.exp (-1)) 1 := by
    simpa using (((hasDerivAt_const (1 : ℝ) (-1 : ℝ)).div (hasDerivAt_id 1) one_ne_zero).exp.const_add 1)
  rw [apparentEnergy_partition one_pos one_pos one_pos (by positivity) hd]
  simp only [one_mul, one_pow]
  exact lt_add_of_pos_right _ (by positivity)

theorem apparentEnergy_enthalpy {kB h R T : ℝ} (hk : 0 < kB) (hh : 0 < h) (hr : 0 < R)
    (ht : 0 < T) (H Sact : ℝ) :
    apparentEnergy R (fun t => gibbsRate kB h R t (H - t * Sact)) T = H + R * T := by
  have heq : (fun t => gibbsRate kB h R t (H - t * Sact)) =ᶠ[𝓝 T]
      partitionRate (kB / h) R H (fun _ => Real.exp (Sact / R)) := by
    filter_upwards [lt_mem_nhds ht] with t (hpos : 0 < t)
    unfold gibbsRate partitionRate
    rw [mul_assoc (_ * t), ← Real.exp_add]
    congr 1
    · ring
    · congr 1
      field_simp
      ring
  unfold apparentEnergy
  rw [show deriv (fun t => Real.log (gibbsRate kB h R t (H - t * Sact))) T = _ from
    (heq.fun_comp Real.log).deriv_eq]
  exact (apparentEnergy_partition (E0 := H) (Q := fun _ => Real.exp (Sact / R))
    (div_pos hk hh) hr ht (Real.exp_pos _) (hasDerivAt_const T (Real.exp (Sact / R)))).trans (by ring)

theorem isotope_rate_ratio {kB h T R : ℝ} (hk : 0 < kB) (hh : 0 < h) (ht : 0 < T)
    (hr : 0 < R) (light heavy : ℝ) :
    (gibbsRate kB h R T light / gibbsRate kB h R T heavy =
      Real.exp ((heavy - light) / (R * T))) ∧
      (1 < gibbsRate kB h R T light / gibbsRate kB h R T heavy ↔ light < heavy) := by
  suffices he : gibbsRate kB h R T light / gibbsRate kB h R T heavy =
      Real.exp ((heavy - light) / (R * T)) by
    refine ⟨he, ?_⟩
    rw [he, Real.one_lt_exp_iff, div_pos_iff_of_pos_right (mul_pos hr ht), sub_pos]
  unfold gibbsRate
  rw [mul_div_mul_left _ _ (div_ne_zero (mul_ne_zero hk.ne' ht.ne') hh.ne'), ← Real.exp_sub]
  congr 1
  ring

theorem detailed_balance {kB h T R : ℝ} (hk : 0 < kB) (hh : 0 < h) (ht : 0 < T)
    (hr : 0 < R) (saddle reactant product : ℝ) :
    gibbsRate kB h R T (saddle - reactant) / gibbsRate kB h R T (saddle - product) =
      Real.exp (-(product - reactant) / (R * T)) := by
  rw [(isotope_rate_ratio hk hh ht hr _ _).1]
  congr 1
  ring

/-- Vary only the electronic energy of the activated complex, at fixed
reactant reference and transverse factor. A trial state bounds the rate from below. -/
theorem variational_rate_bound {n : ℕ} [Nonempty (Fin n)] (H : Matrix (Fin n) (Fin n) ℂ)
    (hH : H.IsHermitian) (psi : EuclideanSpace ℂ (Fin n)) (hp : psi ≠ 0)
    {C c T : ℝ} {Q : ℝ → ℝ} (hC : 0 < C) (hc : 0 < c) (ht : 0 < T)
    (hq : 0 < Q T) (reference : ℝ) :
    partitionRate C c (rayleigh H psi - reference) Q T ≤
      partitionRate C c (groundEnergy H hH - reference) Q T := by
  apply mul_le_mul_of_nonneg_left _ (mul_pos (mul_pos hC ht) hq).le
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (neg_le_neg (sub_le_sub_right (rayleigh_ge_groundEnergy H hH psi hp) _)) (mul_pos hc ht).le)

/-- Transverse spectra are relative to their sector origins. Unit transmission
and independent reactants are encoded in the flux and product state space. -/
structure ModelAssumptions (A B S : Type*) where
  kB : ℝ
  h : ℝ
  T : ℝ
  E0 : ℝ
  reactantA : A → ℝ
  reactantB : B → ℝ
  activated : S → ℝ
  kB_pos : 0 < kB
  h_pos : 0 < h
  T_pos : 0 < T

private theorem modelAssumptions_nonempty (A B S : Type*) : Nonempty (ModelAssumptions A B S) :=
  ⟨⟨1, 1, 1, 0, fun _ => 0, fun _ => 0, fun _ => 0, one_pos, one_pos, one_pos⟩⟩

theorem modelAssumptions_bridge [Nonempty A] [Nonempty B] [Nonempty S] (m : ModelAssumptions A B S) :
    let u := m.kB * m.T
    let K := populationRatio (1 / u) m.E0 m.reactantA m.reactantB m.activated
    0 < K ∧ Tendsto (fun nu => modeFlux u m.h nu * K) (𝓝[>] 0)
      (𝓝 (u / m.h * transverseRatio (1 / u) m.reactantA m.reactantB m.activated *
        Real.exp (-m.E0 / u))) := by
  dsimp only
  refine ⟨?_, eyringPolanyi_limit m.kB_pos m.T_pos m.h_pos _ _ _ _⟩
  exact populationRatio_pos (one_div_pos.mpr (mul_pos m.kB_pos m.T_pos)) _ _ _ _

end ChemPaperLib.SurfaceAndCatalysis.EyringTST

end

namespace ChemPaperLib.SurfaceAndCatalysis.EyringTST

theorem modelAssumptions_nonempty_witness : Nonempty (ModelAssumptions Unit Unit Unit) :=
  modelAssumptions_nonempty Unit Unit Unit

end ChemPaperLib.SurfaceAndCatalysis.EyringTST
