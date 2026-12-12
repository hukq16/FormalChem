import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# First integrals of planar vector fields

The differential of an observable applied to the velocity gives its rate of change.
For the canonical Hamiltonian field the two terms cancel. In the unit harmonic
oscillator, uniqueness and polar coordinates identify the entire energy level with
one orbit. For Lyapunov functions, a strict decrease away from stationary points
rules out nonconstant periodic motions.
-/

namespace ChemPaperLib.Dynamics.FirstIntegrals

open Set Filter Topology
noncomputable section

abbrev Plane := ℝ × ℝ

/-- The orbital derivative of an observable in the direction of the vector field. -/
def lieDerivative (F : Plane → Plane) (H : Plane → ℝ) (z : Plane) : ℝ :=
  fderiv ℝ H z (F z)

/-- An integral curve on a time interval, including one-sided endpoint derivatives. -/
def IsTrajectoryOn (F : Plane → Plane) (x : ℝ → Plane) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, HasDerivWithinAt x (F (x t)) J t

/-- An integral curve defined for every real time. -/
def IsTrajectory (F : Plane → Plane) (x : ℝ → Plane) : Prop :=
  ∀ t, HasDerivAt x (F (x t)) t

/-- A C1 planar field with a C1 global first integral. -/
structure ModelAssumptions where
  field : Plane → Plane
  energy : Plane → ℝ
  fieldC1 : ContDiff ℝ 1 field
  energyC1 : ContDiff ℝ 1 energy
  annihilates : ∀ z, lieDerivative field energy z = 0

variable {F : Plane → Plane} {H : Plane → ℝ} {x y : ℝ → Plane} {J : Set ℝ}

/-- The chain rule along an integral curve at one time. -/
theorem hasDerivAt_along_trajectory {t : ℝ} (hH : DifferentiableAt ℝ H (x t))
    (hx : HasDerivAt x (F (x t)) t) :
    HasDerivAt (H ∘ x) (lieDerivative F H (x t)) t :=
  hH.hasFDerivAt.comp_hasDerivAt t hx

/-- A vanishing orbital derivative gives conservation on every time interval. -/
theorem firstIntegral_constant (hJ : Convex ℝ J) (hx : IsTrajectoryOn F x J)
    (hH : ∀ t ∈ J, DifferentiableAt ℝ H (x t))
    (hzero : ∀ t ∈ J, lieDerivative F H (x t) = 0)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) : H (x t) = H (x s) := by
  have hd (u : ℝ) (hu : u ∈ J) : HasDerivWithinAt (H ∘ x) 0 J u := by
    rw [← hzero u hu]
    exact (hH u hu).hasFDerivAt.comp_hasDerivWithinAt u (hx u hu)
  have hb := hJ.norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun _ _ => (by simp : ‖(0 : ℝ)‖ ≤ 0)) hs ht
  simpa [Function.comp_def, sub_eq_zero] using hb

/-- The trajectory remains in the level through any of its points. -/
theorem trajectory_mapsTo_level (hJ : Convex ℝ J) (hx : IsTrajectoryOn F x J)
    (hH : Differentiable ℝ H) (hzero : ∀ z, lieDerivative F H z = 0)
    {s : ℝ} (hs : s ∈ J) : MapsTo x J {z | H z = H (x s)} :=
  fun _ ht => firstIntegral_constant hJ hx (fun u _ => hH (x u)) (fun u _ => hzero (x u)) hs ht

/-- Canonical Hamilton equations in position and momentum coordinates. -/
def hamiltonianField (H : Plane → ℝ) (z : Plane) : Plane :=
  (fderiv ℝ H z (0, 1), -fderiv ℝ H z (1, 0))

/-- The canonical field pairs to zero with the energy differential. -/
theorem hamiltonian_lieDerivative_zero (H : Plane → ℝ) (z : Plane) :
    lieDerivative (hamiltonianField H) H z = 0 := by
  let d := fderiv ℝ H z
  change d (d (0, 1), -d (1, 0)) = 0
  have he : (d (0, 1), -d (1, 0)) =
      d (0, 1) • ((1, 0) : Plane) + (-d (1, 0)) • ((0, 1) : Plane) := by
    ext <;> simp
  rw [he, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring

/-- Energy conservation on a Hamiltonian trajectory. -/
theorem hamiltonian_energy_conserved (hH : Differentiable ℝ H) (hJ : Convex ℝ J)
    (hx : IsTrajectoryOn (hamiltonianField H) x J) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    H (x t) = H (x s) :=
  trajectory_mapsTo_level hJ hx hH (hamiltonian_lieDerivative_zero H) hs ht

/-- A limit of a Hamiltonian trajectory must have its initial energy. -/
theorem hamiltonian_energy_at_limit (hH : Differentiable ℝ H) (hJ : Convex ℝ J)
    (h0 : 0 ∈ J) (hx : IsTrajectoryOn (hamiltonianField H) x J)
    {l : Filter ℝ} [NeBot l] (ht : J ∈ l) {a : Plane} (ha : Tendsto x l (𝓝 a)) :
    H a = H (x 0) :=
  tendsto_nhds_unique_of_eventuallyEq (hH.continuous.continuousAt.tendsto.comp ha)
    tendsto_const_nhds (Filter.mem_of_superset ht fun _ hu => hamiltonian_energy_conserved hH hJ hx h0 hu)

/-- Some trajectory starting from each nearby point converges in the given time direction. -/
def HasConvergentNeighborhood (F : Plane → Plane) (a : Plane) (J : Set ℝ) (l : Filter ℝ) : Prop :=
  ∀ᶠ z in 𝓝 a, ∃ x, x 0 = z ∧ IsTrajectoryOn F x J ∧ Tendsto x l (𝓝 a)

/-- A strict local energy extremum has neither an attracting nor a repelling neighborhood. -/
theorem hamiltonian_strict_extremum_no_attraction_or_repulsion (hH : Differentiable ℝ H)
    {a : Plane} (hext : (∀ᶠ z in 𝓝[≠] a, H a < H z) ∨ (∀ᶠ z in 𝓝[≠] a, H z < H a)) :
    ¬ HasConvergentNeighborhood (hamiltonianField H) a (Ici 0) atTop ∧
    ¬ HasConvergentNeighborhood (hamiltonianField H) a (Iic 0) atBot := by
  have hne : ∀ᶠ z in 𝓝[≠] a, H a ≠ H z :=
    hext.elim (fun h => h.mono fun _ hz => hz.ne) (fun h => h.mono fun _ hz => hz.ne')
  have exclude {K : Set ℝ} {l : Filter ℝ} [NeBot l] (hK : Convex ℝ K) (h0 : 0 ∈ K)
      (ht : K ∈ l) : ¬ HasConvergentNeighborhood (hamiltonianField H) a K l := by
    intro hb
    obtain ⟨z, hn, u, hu, htraj, hlim⟩ := (hne.and (hb.filter_mono nhdsWithin_le_nhds)).exists
    exact hn (hu ▸ hamiltonian_energy_at_limit hH hK h0 htraj ht hlim)
  exact ⟨exclude (convex_Ici 0) (by simp) (Ici_mem_atTop 0),
    exclude (convex_Iic 0) (by simp) (Iic_mem_atBot 0)⟩

/-- Unit mass and unit spring constant, with coordinates (position, momentum). -/
def oscillatorField (z : Plane) : Plane := (z.2, -z.1)

/-- Sum of the spring potential and kinetic energies. -/
def oscillatorEnergy (z : Plane) : ℝ := (z.1 ^ 2 + z.2 ^ 2) / 2

/-- The oscillator ODE conserves the sum of the two quadratic energies. -/
theorem oscillator_energy_conserved (hx : IsTrajectory oscillatorField x) (s t : ℝ) :
    oscillatorEnergy (x t) = oscillatorEnergy (x s) := by
  have hd (u : ℝ) : HasDerivAt (oscillatorEnergy ∘ x) 0 u := by
    have hq : HasDerivAt (fun v => (x v).1) (x u).2 u :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := x u)).comp_hasDerivAt u (hx u)
    have hp : HasDerivAt (fun v => (x v).2) (-(x u).1) u :=
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := x u)).comp_hasDerivAt u (hx u)
    convert (((hq.pow 2).add (hp.pow 2)).div_const 2) using 1
    · rfl
    · ring
  exact is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) t s

/-- A circle parametrized by radius, initial phase and time. -/
def oscillatorCircle (r a t : ℝ) : Plane := (r * Real.cos (a + t), -(r * Real.sin (a + t)))

/-- Uniform circular motion satisfies the oscillator ODE. -/
theorem oscillatorCircle_isTrajectory (r a : ℝ) : IsTrajectory oscillatorField (oscillatorCircle r a) := by
  intro t
  unfold oscillatorCircle oscillatorField
  have hd := (hasDerivAt_id t).const_add a
  simpa [mul_neg] using
    (HasDerivAt.prodMk (hd.cos.const_mul r) (hd.sin.const_mul r).neg)

/-- Two oscillator solutions with the same initial state agree for all time. -/
theorem oscillator_trajectory_unique (hx : IsTrajectory oscillatorField x)
    (hy : IsTrajectory oscillatorField y) (h0 : x 0 = y 0) : x = y := by
  have hd : IsTrajectory oscillatorField (x - y) := by
    intro t
    convert (hx t).sub (hy t) using 1
    ext <;> simp [oscillatorField]
    ring
  funext t
  have he := oscillator_energy_conserved hd 0 t
  simp [oscillatorEnergy, h0] at he
  apply Prod.ext <;> nlinarith [sq_nonneg ((x t).1 - (y t).1), sq_nonneg ((x t).2 - (y t).2)]

private def phasePoint (z : Plane) : ℂ := ⟨z.1, -z.2⟩

private theorem circle_phasePoint (z : Plane) :
    oscillatorCircle ‖phasePoint z‖ (phasePoint z).arg 0 = z := by
  ext <;> simp [oscillatorCircle, phasePoint]

private theorem radius_sq (z : Plane) : ‖phasePoint z‖ ^ 2 = 2 * oscillatorEnergy z := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [phasePoint, oscillatorEnergy]
  ring

/-- The range of every complete orbit is exactly its energy level, including energy zero. -/
theorem oscillator_orbit_eq_level (hx : IsTrajectory oscillatorField x) :
    range x = {z | oscillatorEnergy z = oscillatorEnergy (x 0)} := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact oscillator_energy_conserved hx 0 t
  · intro hz
    change oscillatorEnergy z = oscillatorEnergy (x 0) at hz
    have hr : ‖phasePoint z‖ = ‖phasePoint (x 0)‖ := by
      nlinarith [radius_sq z, radius_sq (x 0), norm_nonneg (phasePoint z), norm_nonneg (phasePoint (x 0))]
    have hsol := oscillator_trajectory_unique hx
      (oscillatorCircle_isTrajectory ‖phasePoint (x 0)‖ (phasePoint (x 0)).arg) (circle_phasePoint _).symm
    refine ⟨(phasePoint z).arg - (phasePoint (x 0)).arg, ?_⟩
    rw [congrFun hsol, ← hr]
    simpa [oscillatorCircle] using circle_phasePoint z

/-- Every complete oscillator solution has period two pi. -/
private theorem oscillator_periodic (hx : IsTrajectory oscillatorField x) : Function.Periodic x (2 * Real.pi) := by
  have hsol := oscillator_trajectory_unique hx
    (oscillatorCircle_isTrajectory ‖phasePoint (x 0)‖ (phasePoint (x 0)).arg) (circle_phasePoint _).symm
  refine hsol.symm ▸ ?_
  intro t
  simp [oscillatorCircle, ← add_assoc]

/-- Hamilton equations for mass m and angular frequency w, with spring constant m*w^2. -/
def massSpringField (m w : ℝ) (z : Plane) : Plane := (z.2 / m, -(m * w ^ 2 * z.1))

/-- The physical energy in position and momentum coordinates. -/
def massSpringEnergy (m w : ℝ) (z : Plane) : ℝ := m * w ^ 2 * z.1 ^ 2 / 2 + z.2 ^ 2 / (2 * m)

/-- With positive mass and frequency the physical orbit fills its energy level in one period. -/
theorem massSpring_orbit_eq_level_and_periodic {m w : ℝ} (hm : 0 < m) (hw : 0 < w)
    (hx : IsTrajectory (massSpringField m w) x) :
    range x = {z | massSpringEnergy m w z = massSpringEnergy m w (x 0)} ∧
      Function.Periodic x (2 * Real.pi / w) := by
  let scale (z : Plane) : Plane := (z.1, z.2 / (m * w))
  let u (s : ℝ) := scale (x (s / w))
  have hinj : Function.Injective scale := by
    intro a b hab
    have hq := congrArg Prod.fst hab
    have hp := congrArg Prod.snd hab
    exact Prod.ext hq ((div_left_inj₀ (mul_ne_zero hm.ne' hw.ne')).mp hp)
  have hu : IsTrajectory oscillatorField u := by
    intro s
    have hd := (hasDerivAt_id s).div_const w
    have hq := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := x (s / w))).comp_hasDerivAt
      (s / w) (hx (s / w))
    have hp := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := x (s / w))).comp_hasDerivAt
      (s / w) (hx (s / w))
    apply HasDerivAt.prodMk
    · convert hq.comp s hd using 1
      · rfl
      change (x (s / w)).2 / (m * w) = (x (s / w)).2 / m * (1 / w)
      ring
    · convert ((hp.comp s hd).div_const (m * w)) using 1
      · rfl
      change -(x (s / w)).1 = -(m * w ^ 2 * (x (s / w)).1) * (1 / w) / (m * w)
      field_simp
  have henergy (z : Plane) : massSpringEnergy m w z = m * w ^ 2 * oscillatorEnergy (scale z) := by
    dsimp [massSpringEnergy, oscillatorEnergy, scale]
    field_simp
  have htime (t : ℝ) : u (t * w) = scale (x t) := by simp [u, hw.ne']
  have hzero : u 0 = scale (x 0) := by simp [u]
  constructor
  · ext z
    constructor
    · rintro ⟨t, rfl⟩
      change massSpringEnergy m w (x t) = massSpringEnergy m w (x 0)
      rw [henergy, henergy, ← htime, ← hzero, oscillator_energy_conserved hu 0 (t * w)]
    · intro hz
      change massSpringEnergy m w z = massSpringEnergy m w (x 0) at hz
      rw [henergy, henergy, mul_right_inj' (mul_ne_zero hm.ne' (pow_ne_zero _ hw.ne')), ← hzero] at hz
      obtain ⟨s, hs⟩ := (oscillator_orbit_eq_level hu).ge hz
      exact ⟨s / w, hinj hs⟩
  · intro t
    apply hinj
    rw [← htime, ← htime, add_mul, div_mul_cancel₀ _ hw.ne']
    exact oscillator_periodic hu (t * w)

variable {V : Plane → ℝ} {D : Set Plane}

/-- A nonpositive Lie derivative makes the Lyapunov value nonincreasing along the orbit. -/
theorem lyapunov_antitone (hx : IsTrajectory F x) (hD : ∀ t, x t ∈ D)
    (hV : ∀ z ∈ D, DifferentiableAt ℝ V z) (hdec : ∀ z ∈ D, lieDerivative F V z ≤ 0) :
    Antitone (V ∘ x) :=
  antitone_of_hasDerivAt_nonpos (fun t => hasDerivAt_along_trajectory (hV _ (hD t)) (hx t))
    (fun t => hdec _ (hD t))

/-- Under strict Lyapunov descent away from equilibria, a periodic orbit has zero velocity. -/
theorem lyapunov_periodic_stationary (hx : IsTrajectory F x) (hD : ∀ t, x t ∈ D)
    (hV : ∀ z ∈ D, DifferentiableAt ℝ V z)
    (hstrict : ∀ z ∈ D, F z ≠ 0 → lieDerivative F V z < 0)
    {P : ℝ} (hP : 0 < P) (hp : Function.Periodic x P) (t : ℝ) : F (x t) = 0 := by
  have hanti := lyapunov_antitone hx hD hV (fun z hz => by
    by_cases he : F z = 0
    · simp [lieDerivative, he]
    · exact (hstrict z hz he).le)
  have hmin : IsLocalMin (V ∘ x) t := by
    filter_upwards [gt_mem_nhds (show t < t + P by linarith)] with s hs
    simpa [Function.comp_def, hp t] using hanti hs.le
  by_contra he
  exact (hstrict _ (hD t) he).ne
    (hmin.hasDerivAt_eq_zero (hasDerivAt_along_trajectory (hV _ (hD t)) (hx t)))

/-- A nonconstant trajectory in the strict descent region cannot have a positive period. -/
theorem lyapunov_no_nonconstant_periodic (hx : IsTrajectory F x) (hD : ∀ t, x t ∈ D)
    (hV : ∀ z ∈ D, DifferentiableAt ℝ V z)
    (hstrict : ∀ z ∈ D, F z ≠ 0 → lieDerivative F V z < 0)
    (hnc : ∃ s t, x s ≠ x t) : ¬ ∃ P > 0, Function.Periodic x P := by
  rintro ⟨P, hP, hp⟩
  obtain ⟨s, t, hst⟩ := hnc
  exact hst (is_const_of_deriv_eq_zero (fun u => (hx u).differentiableAt)
    (fun u => (hx u).deriv.trans (lyapunov_periodic_stationary hx hD hV hstrict hP hp u)) s t)

/-- A C1 field gives C2 trajectories, and the first integral confines each to its initial level. -/
theorem modelAssumptions_bridge (M : ModelAssumptions) (hx : IsTrajectory M.field x) :
    ContDiff ℝ 2 x ∧ ∀ t, M.energy (x t) = M.energy (x 0) := by
  have hd : Differentiable ℝ x := fun t => (hx t).differentiableAt
  have he : deriv x = M.field ∘ x := funext fun t => (hx t).deriv
  have hC1 := contDiff_one_iff_deriv.mpr ⟨hd, he ▸ M.fieldC1.continuous.comp hd.continuous⟩
  constructor
  · exact (contDiff_succ_iff_deriv (n := 1)).mpr ⟨hd, by simp, he ▸ M.fieldC1.comp hC1⟩
  · intro t
    exact trajectory_mapsTo_level convex_univ (fun u _ => (hx u).hasDerivWithinAt)
      (M.energyC1.differentiable one_ne_zero) M.annihilates (mem_univ 0) (mem_univ t)

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨fun _ => 0, fun _ => 0, contDiff_const, contDiff_const, fun _ => by simp [lieDerivative]⟩⟩

end ChemPaperLib.Dynamics.FirstIntegrals
