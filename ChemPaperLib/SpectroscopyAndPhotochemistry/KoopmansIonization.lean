import Mathlib.Tactic

/-!
# Koopmans' theorem: ionization energies from Hartree-Fock orbital energies

A closed-shell single-determinant Hartree-Fock wavefunction over the orbital labels `Fin m` with
occupied set `S` has the total electronic energy

  `E(S) = sum_{i in S} h i + (1/2) sum_{i in S} sum_{j in S} (J i j - K i j)`,

built only from the one-electron core integrals `h i` (kinetic energy plus nuclear attraction) and
the two-electron Coulomb and exchange integrals `J i j` and `K i j`. The diagonal of the
Coulomb minus exchange matrix vanishes, so no electron repels itself, and the prefactor one half
counts each unordered pair of distinct occupied spin-orbitals exactly once.

The orbital energy `eps k = h k + sum_{j in S} (J k j - K k j)` is the diagonal of the Fock matrix
in the orbital label basis. Removing the electron in an occupied orbital `k` while freezing every
other orbital is performed by deleting the label `k` from `S`. Because `k` carries no self
interaction and every remaining coupling of `k` is counted once in either determinant, the energy
difference is `E(S) - E(S.erase k) = eps k`, hence the frozen-orbital ionization energy
`I_k = E(S.erase k) - E(S)` equals `-eps k`. Placing an extra electron in a virtual label `a`
outside `S`, that is, occupying `insert a S`, gives `E(N) - E(N+1) = -eps a` by the same expansion.

Summing the orbital energies counts every pair twice, since each occupied label is summed as a
row and as a column: `sum_k eps k = sum_k h k + 2 V`, where `V` is the repulsion energy. The total
energy therefore equals the sum of occupied orbital energies minus the repulsion energy, that is,
the repulsion is counted once instead of twice. Since the ionization energy of an occupied orbital
is minus its orbital energy, comparing orbital energies reverses the order of ionization energies,
and the highest occupied orbital energy carries the smallest ionization energy within the
approximation.

The variational statement is internal to the frozen-orbital model. Over a set of admissible cation
trial states equipped with an energy functional, the relaxed cation state is taken to be a
variational minimizer, and the frozen determinant of the ion is one admissible trial state whose
energy equals the frozen-orbital cation energy. The relaxed cation energy therefore lies below the
frozen one, and the relaxed-cation ionization energy, measured against the same neutral
Hartree-Fock reference energy `E(S)`, is at most the Koopmans value `-eps k`. This is a bound on the
ionization energy of the relaxed cation relative to one fixed neutral reference energy only. It is
not a bound on the exact many-body ionization energy: the difference between the correlation
energies of the neutral and of the cation enters with indefinite sign, and relaxation of the
neutral is discarded, so the exact ionization energy may lie on either side of the frozen-orbital
value. Electron correlation and orbital relaxation are outside the model of this file; the
identities below concern the frozen-orbital approximate energies only.
-/

namespace ChemPaperLib.SpectroscopyAndPhotochemistry.KoopmansIonization

noncomputable section

open Finset

variable {m : ℕ}

/-- One-electron core energy of the occupied set: kinetic energy plus nuclear attraction. -/
def coreEnergy (h : Fin m → ℝ) (S : Finset (Fin m)) : ℝ := ∑ i ∈ S, h i

/-- Two-electron repulsion energy of a determinant. The Coulomb matrix `J` and the exchange
matrix `K` are indexed by orbital labels; the one-half prefactor and the vanishing diagonal of
`J - K` give one contribution per unordered pair of distinct occupied spin-orbitals. -/
def repulsionEnergy (J K : Fin m → Fin m → ℝ) (S : Finset (Fin m)) : ℝ :=
  (1 / 2) * ∑ i ∈ S, ∑ j ∈ S, (J i j - K i j)

/-- Energy of the closed-shell Hartree-Fock determinant whose occupied set is `S`. -/
def determinantEnergy (h : Fin m → ℝ) (J K : Fin m → Fin m → ℝ) (S : Finset (Fin m)) : ℝ :=
  coreEnergy h S + repulsionEnergy J K S

/-- Hartree-Fock orbital energy of the label `k` in the field of the occupied set `S`, the
diagonal entry of the Fock matrix in the orbital label basis. -/
def orbitalEnergy (h : Fin m → ℝ) (J K : Fin m → Fin m → ℝ) (S : Finset (Fin m))
    (k : Fin m) : ℝ :=
  h k + ∑ j ∈ S, (J k j - K k j)

/-- Energy of the cation determinant obtained by removing the electron in orbital `k` while
leaving every other occupied orbital frozen. -/
def cationEnergy (h : Fin m → ℝ) (J K : Fin m → Fin m → ℝ) (S : Finset (Fin m))
    (k : Fin m) : ℝ :=
  determinantEnergy h J K (S.erase k)

/-- Frozen-orbital ionization energy of the electron in orbital `k`, the cation minus the neutral
energy. -/
def ionizationEnergy (h : Fin m → ℝ) (J K : Fin m → Fin m → ℝ) (S : Finset (Fin m))
    (k : Fin m) : ℝ :=
  cationEnergy h J K S k - determinantEnergy h J K S

/-- Energy of the anion determinant obtained by placing one extra electron in the virtual label
`a`, so that the occupied set becomes `insert a S`. -/
def anionEnergy (h : Fin m → ℝ) (J K : Fin m → Fin m → ℝ) (S : Finset (Fin m))
    (a : Fin m) : ℝ :=
  determinantEnergy h J K (insert a S)

/-- Frozen-orbital electron attachment energy: the neutral energy minus the anion energy. -/
def attachmentEnergy (h : Fin m → ℝ) (J K : Fin m → Fin m → ℝ) (S : Finset (Fin m))
    (a : Fin m) : ℝ :=
  determinantEnergy h J K S - anionEnergy h J K S a

/-- Koopmans ionization energy of an occupied orbital: the negative of its orbital energy. -/
def koopmansIonizationEnergy (h : Fin m → ℝ) (J K : Fin m → Fin m → ℝ) (S : Finset (Fin m))
    (k : Fin m) : ℝ :=
  -orbitalEnergy h J K S k

/-- Splitting the double sum of the repulsion over `S` at the kept label `k` isolates the two
cross terms that involve `k`; symmetry and the vanishing diagonal turn them into twice the single
sum over `S.erase k`. -/
private theorem doubleSum_erase_difference (J K : Fin m → Fin m → ℝ)
    (hJ : ∀ i j, J i j = J j i) (hK : ∀ i j, K i j = K j i)
    (hself : ∀ i, J i i - K i i = 0) {S : Finset (Fin m)} {k : Fin m} (hk : k ∈ S) :
    (∑ i ∈ S, ∑ j ∈ S, (J i j - K i j)) -
        (∑ i ∈ S.erase k, ∑ j ∈ S.erase k, (J i j - K i j)) =
      2 * ∑ j ∈ S.erase k, (J k j - K k j) := by
  have hrow : ∀ i : Fin m, (∑ j ∈ S, (J i j - K i j)) =
      (J i k - K i k) + ∑ j ∈ S.erase k, (J i j - K i j) :=
    fun i => (Finset.add_sum_erase S (fun j => J i j - K i j) hk).symm
  have hD : (∑ i ∈ S, ∑ j ∈ S, (J i j - K i j)) =
      (∑ i ∈ S.erase k, (J i k - K i k)) +
        ((∑ j ∈ S.erase k, (J k j - K k j)) +
          ∑ i ∈ S.erase k, ∑ j ∈ S.erase k, (J i j - K i j)) := by
    rw [Finset.sum_congr rfl fun i _ => hrow i, Finset.sum_add_distrib,
      ← Finset.add_sum_erase S (fun i => J i k - K i k) hk, hself k, zero_add,
      ← Finset.add_sum_erase S (fun i => ∑ j ∈ S.erase k, (J i j - K i j)) hk]
  have hsym : (∑ i ∈ S.erase k, (J i k - K i k)) =
      ∑ j ∈ S.erase k, (J k j - K k j) :=
    Finset.sum_congr rfl fun i _ => by rw [hJ i k, hK i k]
  rw [hD, hsym]
  ring

/-- Removing the electron in orbital `k` lowers the determinant energy by the orbital energy of
`k`, because the core term of `k` disappears and its couplings to the frozen orbitals are counted
once in either determinant. -/
private theorem determinantEnergy_erase_difference (h : Fin m → ℝ) (J K : Fin m → Fin m → ℝ)
    (hJ : ∀ i j, J i j = J j i) (hK : ∀ i j, K i j = K j i)
    (hself : ∀ i, J i i - K i i = 0) {S : Finset (Fin m)} {k : Fin m} (hk : k ∈ S) :
    determinantEnergy h J K S - determinantEnergy h J K (S.erase k) = orbitalEnergy h J K S k := by
  have hcore : coreEnergy h (S.erase k) + h k = coreEnergy h S := by
    unfold coreEnergy
    rw [Finset.sum_erase_add S (fun i => h i) hk]
  have hV : repulsionEnergy J K S - repulsionEnergy J K (S.erase k) =
      ∑ j ∈ S.erase k, (J k j - K k j) := by
    unfold repulsionEnergy
    rw [← mul_sub, doubleSum_erase_difference J K hJ hK hself hk]
    ring
  unfold determinantEnergy orbitalEnergy
  rw [← Finset.sum_erase (s := S) (f := fun j => J k j - K k j) (a := k) (hself k)]
  linarith

/-- The Fock diagonal separates into the one-electron core integral and the sum of Coulomb minus
exchange interactions with the occupied labels. -/
theorem orbitalEnergy_eq_core_add_coulombSubExchange (h : Fin m → ℝ)
    (J K : Fin m → Fin m → ℝ) (S : Finset (Fin m)) (k : Fin m) :
    orbitalEnergy h J K S k = h k + (∑ j ∈ S, J k j) - ∑ j ∈ S, K k j := by
  unfold orbitalEnergy
  rw [Finset.sum_sub_distrib]
  ring

/-- Without a self interaction the Fock diagonal may be summed over the occupied labels with the
label `k` itself removed. -/
theorem orbitalEnergy_excluding_self (h : Fin m → ℝ) (J K : Fin m → Fin m → ℝ)
    (hself : ∀ i, J i i - K i i = 0) (S : Finset (Fin m)) {k : Fin m} (hk : k ∈ S) :
    orbitalEnergy h J K S k = h k + ∑ j ∈ S.erase k, (J k j - K k j) := by
  unfold orbitalEnergy
  rw [← Finset.sum_erase_add S (fun j => J k j - K k j) hk, hself k, add_zero]

/-- Summing the occupied orbital energies counts every pair of occupied electrons twice, once as
a row and once as a column of the double sum. -/
theorem sum_orbitalEnergy_eq_core_add_two_mul_repulsion (h : Fin m → ℝ)
    (J K : Fin m → Fin m → ℝ) (S : Finset (Fin m)) :
    ∑ k ∈ S, orbitalEnergy h J K S k = coreEnergy h S + 2 * repulsionEnergy J K S := by
  unfold orbitalEnergy coreEnergy repulsionEnergy
  rw [Finset.sum_add_distrib]
  ring

/-- The sum of the occupied orbital energies exceeds the total electronic energy by the
repulsion energy: the double counting of the electron-electron interaction. -/
theorem sum_orbitalEnergy_eq_determinantEnergy_add_repulsion (h : Fin m → ℝ)
    (J K : Fin m → Fin m → ℝ) (S : Finset (Fin m)) :
    ∑ k ∈ S, orbitalEnergy h J K S k = determinantEnergy h J K S + repulsionEnergy J K S := by
  rw [sum_orbitalEnergy_eq_core_add_two_mul_repulsion]
  unfold determinantEnergy
  ring

/-- The total electronic energy is the sum of the occupied orbital energies with the
electron-electron repulsion removed once, because the orbital energies contain it twice. -/
theorem determinantEnergy_eq_sum_orbitalEnergy_sub_repulsion (h : Fin m → ℝ)
    (J K : Fin m → Fin m → ℝ) (S : Finset (Fin m)) :
    determinantEnergy h J K S = ∑ k ∈ S, orbitalEnergy h J K S k - repulsionEnergy J K S := by
  rw [sum_orbitalEnergy_eq_determinantEnergy_add_repulsion]
  ring

/-- Koopmans' theorem in the frozen-orbital approximation: the ionization energy of the electron in
an occupied orbital is the negative of its Hartree-Fock orbital energy. -/
theorem ionizationEnergy_eq_neg_orbitalEnergy (h : Fin m → ℝ) (J K : Fin m → Fin m → ℝ)
    (hJ : ∀ i j, J i j = J j i) (hK : ∀ i j, K i j = K j i)
    (hself : ∀ i, J i i - K i i = 0) (S : Finset (Fin m)) {k : Fin m} (hk : k ∈ S) :
    ionizationEnergy h J K S k = -orbitalEnergy h J K S k := by
  have hdiff := determinantEnergy_erase_difference h J K hJ hK hself hk
  unfold ionizationEnergy cationEnergy
  linarith

/-- The Koopmans ionization energy coincides with the registered Koopmans expression for an
occupied orbital. -/
private theorem ionizationEnergy_eq_koopmansIonizationEnergy (h : Fin m → ℝ)
    (J K : Fin m → Fin m → ℝ) (hJ : ∀ i j, J i j = J j i) (hK : ∀ i j, K i j = K j i)
    (hself : ∀ i, J i i - K i i = 0) (S : Finset (Fin m)) {k : Fin m} (hk : k ∈ S) :
    ionizationEnergy h J K S k = koopmansIonizationEnergy h J K S k := by
  rw [ionizationEnergy_eq_neg_orbitalEnergy h J K hJ hK hself S hk]
  unfold koopmansIonizationEnergy
  ring

/-- Electron attachment in the frozen-orbital approximation: adding an electron to the virtual
label `a` changes the energy by the orbital energy of `a`, so the neutral minus the anion energy
is `-eps a`. -/
theorem attachmentEnergy_eq_neg_orbitalEnergy (h : Fin m → ℝ) (J K : Fin m → Fin m → ℝ)
    (hJ : ∀ i j, J i j = J j i) (hK : ∀ i j, K i j = K j i)
    (hself : ∀ i, J i i - K i i = 0) (S : Finset (Fin m)) {a : Fin m} (ha : a ∉ S) :
    attachmentEnergy h J K S a = -orbitalEnergy h J K S a := by
  have hrem := determinantEnergy_erase_difference h J K hJ hK hself
    (S := insert a S) (k := a) (Finset.mem_insert_self a S)
  rw [Finset.erase_insert ha] at hrem
  have hshift : orbitalEnergy h J K (insert a S) a = orbitalEnergy h J K S a := by
    unfold orbitalEnergy
    rw [Finset.sum_insert ha, hself a, zero_add]
  rw [hshift] at hrem
  unfold attachmentEnergy anionEnergy
  linarith

/-- Adding one electron in the virtual label `a` raises the repulsion energy by the couplings of
`a` to the already occupied labels, each counted once. -/
theorem repulsionEnergy_insert (J K : Fin m → Fin m → ℝ) (hJ : ∀ i j, J i j = J j i)
    (hK : ∀ i j, K i j = K j i) (hself : ∀ i, J i i - K i i = 0) (S : Finset (Fin m))
    {k : Fin m} (hk : k ∉ S) :
    repulsionEnergy J K (insert k S) = repulsionEnergy J K S + ∑ j ∈ S, (J k j - K k j) := by
  have hdiff := doubleSum_erase_difference J K hJ hK hself
    (S := insert k S) (k := k) (Finset.mem_insert_self k S)
  rw [Finset.erase_insert hk] at hdiff
  have hD : (∑ i ∈ insert k S, ∑ j ∈ insert k S, (J i j - K i j)) =
      (∑ i ∈ S, ∑ j ∈ S, (J i j - K i j)) + 2 * ∑ j ∈ S, (J k j - K k j) := by
    linarith
  unfold repulsionEnergy
  rw [hD]
  ring

/-- Comparing orbital energies reverses the order of the frozen-orbital ionization energies: a
larger orbital energy gives a smaller ionization energy. -/
theorem ionizationEnergy_anti (h : Fin m → ℝ) (J K : Fin m → Fin m → ℝ)
    (hJ : ∀ i j, J i j = J j i) (hK : ∀ i j, K i j = K j i)
    (hself : ∀ i, J i i - K i i = 0) (S : Finset (Fin m)) {k k' : Fin m} (hk : k ∈ S)
    (hk' : k' ∈ S) (hε : orbitalEnergy h J K S k ≤ orbitalEnergy h J K S k') :
    ionizationEnergy h J K S k' ≤ ionizationEnergy h J K S k := by
  rw [ionizationEnergy_eq_neg_orbitalEnergy h J K hJ hK hself S hk',
    ionizationEnergy_eq_neg_orbitalEnergy h J K hJ hK hself S hk]
  linarith

/-- The order reversal is strict: a strictly larger orbital energy gives a strictly smaller
frozen-orbital ionization energy. -/
theorem ionizationEnergy_strictAnti (h : Fin m → ℝ) (J K : Fin m → Fin m → ℝ)
    (hJ : ∀ i j, J i j = J j i) (hK : ∀ i j, K i j = K j i)
    (hself : ∀ i, J i i - K i i = 0) (S : Finset (Fin m)) {k k' : Fin m} (hk : k ∈ S)
    (hk' : k' ∈ S) (hε : orbitalEnergy h J K S k < orbitalEnergy h J K S k') :
    ionizationEnergy h J K S k' < ionizationEnergy h J K S k := by
  rw [ionizationEnergy_eq_neg_orbitalEnergy h J K hJ hK hself S hk',
    ionizationEnergy_eq_neg_orbitalEnergy h J K hJ hK hself S hk]
  linarith

/-- The highest occupied orbital energy carries the smallest frozen-orbital ionization energy, so
the ordering of orbital energies reproduces the ordering of ionization energies. -/
theorem ionizationEnergy_homo_le_occupied (h : Fin m → ℝ) (J K : Fin m → Fin m → ℝ)
    (hJ : ∀ i j, J i j = J j i) (hK : ∀ i j, K i j = K j i)
    (hself : ∀ i, J i i - K i i = 0) (S : Finset (Fin m)) {homo : Fin m} (hhom : homo ∈ S)
    (hmax : ∀ k ∈ S, orbitalEnergy h J K S k ≤ orbitalEnergy h J K S homo) {k : Fin m}
    (hk : k ∈ S) : ionizationEnergy h J K S homo ≤ ionizationEnergy h J K S k := by
  rw [ionizationEnergy_eq_neg_orbitalEnergy h J K hJ hK hself S hhom,
    ionizationEnergy_eq_neg_orbitalEnergy h J K hJ hK hself S hk]
  linarith [hmax k hk]

/-- Variational direction of orbital relaxation, derived from a variational principle rather than
assumed. The admissible set collects the cation trial states of the model and `E` is their energy
functional. The frozen determinant of the cation is admissible and its energy is the
frozen-orbital cation energy, and the relaxed cation state minimizes `E` over the admissible set.
Hence the relaxed cation energy is at most the frozen one, and the relaxed-cation ionization
energy, measured against the same neutral energy `E(S)`, is at most the Koopmans value `-eps k`. -/
theorem ionizationEnergy_relaxed_le_koopmans {α : Type*} (h : Fin m → ℝ)
    (J K : Fin m → Fin m → ℝ) (hJ : ∀ i j, J i j = J j i) (hK : ∀ i j, K i j = K j i)
    (hself : ∀ i, J i i - K i i = 0) (S : Finset (Fin m)) {k : Fin m} (hk : k ∈ S)
    (admissible : Set α) (E : α → ℝ) (frozen relaxed : α) (hfrozen : frozen ∈ admissible)
    (hfrozen_energy : E frozen = cationEnergy h J K S k)
    (hmin : ∀ ψ ∈ admissible, E relaxed ≤ E ψ) :
    E relaxed - determinantEnergy h J K S ≤ -orbitalEnergy h J K S k := by
  have hle : E relaxed ≤ cationEnergy h J K S k := by
    rw [← hfrozen_energy]
    exact hmin frozen hfrozen
  have hdiff := determinantEnergy_erase_difference h J K hJ hK hself hk
  unfold cationEnergy at hle
  linarith

/-- The empty occupied set carries no electrons and therefore no energy. -/
theorem determinantEnergy_empty (h : Fin m → ℝ) (J K : Fin m → Fin m → ℝ) :
    determinantEnergy h J K ∅ = 0 := by
  unfold determinantEnergy coreEnergy repulsionEnergy
  simp

/-- A single occupied orbital carries only its core integral: the electron does not repel itself,
so no repulsion term survives. -/
theorem determinantEnergy_singleton (h : Fin m → ℝ) (J K : Fin m → Fin m → ℝ)
    (hself : ∀ i, J i i - K i i = 0) (k : Fin m) :
    determinantEnergy h J K {k} = h k := by
  unfold determinantEnergy coreEnergy repulsionEnergy
  rw [Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton, hself k]
  ring

/-- Two distinct occupied orbitals carry their two core integrals and one Coulomb minus exchange
interaction, the pair contribution being counted once. -/
theorem determinantEnergy_pair (h : Fin m → ℝ) (J K : Fin m → Fin m → ℝ)
    (hJ : ∀ i j, J i j = J j i) (hK : ∀ i j, K i j = K j i)
    (hself : ∀ i, J i i - K i i = 0) {i j : Fin m} (hij : i ≠ j) :
    determinantEnergy h J K {i, j} = h i + h j + (J i j - K i j) := by
  unfold determinantEnergy coreEnergy repulsionEnergy
  simp only [Finset.sum_pair hij]
  rw [hself i, hself j, ← hJ i j, ← hK i j]
  ring

/-- The closed-shell single-determinant model as a data structure, specialized to the canonical
molecular orbital basis, in which the Fock matrix is diagonal and its diagonal entries are the
orbital energies used below, and to a closed-shell determinant. The Coulomb and exchange matrices
are symmetric and agree on the diagonal, so the diagonal of their difference cancels and no
spin-orbital interacts with itself, while the diagonal entries `J i i = K i i` themselves may be
positive. The occupied set is distinguished from the virtual labels by the highest occupied label
`homo` and the lowest virtual label `virtual`. -/
structure ModelAssumptions (m : ℕ) where
  /-- One-electron core integrals of the orbital labels. -/
  h : Fin m → ℝ
  /-- Coulomb integrals. -/
  J : Fin m → Fin m → ℝ
  /-- Exchange integrals. -/
  K : Fin m → Fin m → ℝ
  /-- Coulomb integrals are symmetric in the orbital labels. -/
  J_symm : ∀ i j, J i j = J j i
  /-- Exchange integrals are symmetric in the orbital labels. -/
  K_symm : ∀ i j, K i j = K j i
  /-- The Coulomb and exchange matrices agree on the diagonal, so the self-interaction of an
  electron vanishes although `J i i = K i i` need not be zero. -/
  JK_self : ∀ i, J i i = K i i
  /-- The occupied orbital set of the closed-shell determinant. -/
  S : Finset (Fin m)
  /-- The highest occupied orbital label. -/
  homo : Fin m
  /-- The highest occupied label is occupied. -/
  homo_mem : homo ∈ S
  /-- The highest occupied label carries the largest occupied orbital energy. -/
  homo_max : ∀ k ∈ S,
    orbitalEnergy h J K S k ≤ orbitalEnergy h J K S homo
  /-- The lowest unoccupied (virtual) orbital label. -/
  virtual : Fin m
  /-- The lowest virtual label is not occupied. -/
  virtual_not_mem : virtual ∉ S

/-- The model data reproduce the Koopmans identities: the ionization energy of the highest
occupied orbital and the attachment energy of the lowest unoccupied orbital are the negated
orbital energies, the total energy is the orbital-energy sum minus the repulsion, and the highest
occupied orbital carries the smallest ionization energy. -/
theorem modelAssumptions_bridge (M : ModelAssumptions m) :
    ionizationEnergy M.h M.J M.K M.S M.homo
        = -orbitalEnergy M.h M.J M.K M.S M.homo ∧
      attachmentEnergy M.h M.J M.K M.S M.virtual
        = -orbitalEnergy M.h M.J M.K M.S M.virtual ∧
      determinantEnergy M.h M.J M.K M.S
        = ∑ k ∈ M.S, orbitalEnergy M.h M.J M.K M.S k - repulsionEnergy M.J M.K M.S ∧
      ∀ k ∈ M.S, ionizationEnergy M.h M.J M.K M.S M.homo
        ≤ ionizationEnergy M.h M.J M.K M.S k := by
  have hself : ∀ i, M.J i i - M.K i i = 0 := fun i => by
    rw [M.JK_self i, sub_self]
  exact ⟨ionizationEnergy_eq_neg_orbitalEnergy M.h M.J M.K M.J_symm M.K_symm hself M.S
      M.homo_mem,
    attachmentEnergy_eq_neg_orbitalEnergy M.h M.J M.K M.J_symm M.K_symm hself M.S
      M.virtual_not_mem,
    determinantEnergy_eq_sum_orbitalEnergy_sub_repulsion M.h M.J M.K M.S,
    fun k hk =>
      ionizationEnergy_homo_le_occupied M.h M.J M.K M.J_symm M.K_symm hself M.S M.homo_mem
        M.homo_max hk⟩

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions 2) := by
  refine ⟨{
    h := fun _ => 0
    J := fun _ _ => 0
    K := fun _ _ => 0
    J_symm := fun _ _ => rfl
    K_symm := fun _ _ => rfl
    JK_self := fun _ => rfl
    S := {0}
    homo := 0
    homo_mem := by simp
    homo_max := ?_
    virtual := 1
    virtual_not_mem := by decide }⟩
  intro k hk
  exact (Finset.mem_singleton.mp hk) ▸ le_rfl

end ChemPaperLib.SpectroscopyAndPhotochemistry.KoopmansIonization
