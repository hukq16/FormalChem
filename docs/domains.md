# Domain Catalogue

> 中文版： [`zh-CN/domains.md`](zh-CN/domains.md)。英文页为准；两页在同一次提交内维护。

The 22 registered domains—19 scientific plus the `Composition` interface domain, `Megatheorems` and `Meta`—define where chemistry lives in the repository. This page records what is verified in each, the assumptions the results are conditioned on, and the state of the foundation catalog, which is now closed. Every count and entry below is computed directly from [`formalization.yaml`](../formalization.yaml) and [`catalog/domains/`](../catalog/README.md); [`PROOFS.md`](../PROOFS.md) is the authoritative per-theorem index, and [`PAPERS.md`](../PAPERS.md) indexes the 12 companion papers (314 pp., Zenodo DOIs) and 13 `DERIVATION.md` guides.

For how statuses and axiom profiles are defined, see [`architecture.md`](architecture.md). For the audit that produces them, see [`verification.md`](verification.md).

## Status summary

- **All 20 catalog domains carry kernel-verified modules**—all 19 scientific domains plus the `Composition` interface domain—alongside `Meta` and `Megatheorems`. The registry ([`formalization.yaml`](../formalization.yaml)) holds **532 entries**: **524 `proved` entries** with **10,736 `standard_only` zero-`sorry` theorems**, plus **8 `statement_audited` entries** carrying **18 audited declarations** (7 `ComparatorChallenges` + `CONJ-SquareLatticeSAW`). Twenty-one of the 22 registered namespaces have entries; `Megatheorems` holds no registered axiom.
- **By entry kind:** `core_library` **9,693** theorems (503 proved modules), `conjecture` **966** theorems (14 proved + 1 `statement_audited`), `paper` **76** theorems (6 proved suites), `comparator` **1** theorem (1 proved + 7 `statement_audited`).
- **By layer:** layer totals include `Meta` in Layer 1 and add to the registry total exactly.
  - Layer 1 (Mathematical & Systems Foundations): **66 proved entries / 1,232 theorems**;
  - Layer 2 (Core Physical & Theoretical Chemistry): **189 proved + 5 audited entries / 4,545 theorems / 10 audited decls**;
  - Layer 3 (Chemical Subdisciplines & Computation): **126 proved entries / 1,996 theorems**;
  - Layer 4 (Materials, Interfaces & Applied Chemistry): **143 proved + 3 audited entries / 2,963 theorems / 8 audited decls**.
- **Foundation Catalog:** the Version 1 catalog is **closed**. **455** of the original **458** modules have graduated into `ChemPaperLib/`, and the three that did not—one-group neutron diffusion and criticality, point kinetics with delayed neutrons and the inhour equation, and isotope separation factors and cascade enrichment—are marked **out of scope** for an open chemistry foundation catalog. No active module targets remain in any of the 20 catalog domains; see [`catalog/README.md`](../catalog/README.md).
- **`Megatheorems`** is empty, so every registered proved theorem uses the `standard_only` profile (`propext`, `Classical.choice`, `Quot.sound`).

## Domain matrix (22 registered namespaces)

| Domain | Layer | Proved entries | Audited entries | Verified theorems | Audited decls | Catalog remaining | Key theorems |
|---|:---:|---:|---:|---:|---:|---:|---:|
| `Foundations` | 1 | 25 | 0 | 362 | 0 | 0 | 0 |
| `Dynamics` | 1 | 22 | 0 | 429 | 0 | 0 | 0 |
| `Composition` | 1 | 18 | 0 | 439 | 0 | 0 | 0 |
| `Megatheorems` | 1 | 0 | 0 | 0 | 0 | — | — |
| `Meta` | 1 | 1 | 0 | 2 | 0 | — | — |
| `Structure` | 2 | 30 | 1 | 789 | 2 | 0 | 0 |
| `QuantumChemistry` | 2 | 33 | 1 | 968 | 2 | 0 | 0 |
| `Thermodynamics` | 2 | 34 | 1 | 710 | 2 | 0 | 0 |
| `StatisticalMechanics` | 2 | 30 | 1 | 729 | 2 | 0 | 0 |
| `Kinetics` | 2 | 36 | 1 | 739 | 2 | 0 | 0 |
| `SpectroscopyAndPhotochemistry` | 2 | 26 | 0 | 610 | 0 | 0 | 0 |
| `OrganicAndInorganic` | 3 | 27 | 0 | 470 | 0 | 0 | 0 |
| `AnalyticalChemistry` | 3 | 25 | 0 | 403 | 0 | 0 | 0 |
| `Biochemistry` | 3 | 26 | 0 | 402 | 0 | 0 | 0 |
| `NuclearAndRadiochemistry` | 3 | 21 | 0 | 326 | 0 | 0 | 0 |
| `ComputationalChemistry` | 3 | 27 | 0 | 395 | 0 | 0 | 0 |
| `SurfaceAndCatalysis` | 4 | 23 | 0 | 376 | 0 | 0 | 0 |
| `Electrochemistry` | 4 | 27 | 1 | 760 | 2 | 0 | 0 |
| `MaterialsAndSolidState` | 4 | 23 | 0 | 413 | 0 | 0 | 0 |
| `PolymerAndSoftMatter` | 4 | 23 | 2 | 520 | 6 | 0 | 0 |
| `ChemicalEngineering` | 4 | 24 | 0 | 455 | 0 | 0 | 0 |
| `EnvironmentalAndGeochemistry` | 4 | 23 | 0 | 439 | 0 | 0 | 0 |
| **Total** | | **524** | **8** | **10,736** | **18** | **0** | **0** |

---

## 1. Mathematical & Systems Foundations

### `Foundations` — 25 proved entries, 362 theorems, 0 remaining catalog


| Entry | Module | Theorems | Content |
|---|---|---|---|
| `CORE-FOUND-01` | `Foundations/Units.lean` | 16 | Typed dimensions and quantities, derived thermodynamic and electrochemical dimensions, exact 2019 SI defining constants ($N_A$, $k_B$, $e$, $h$) with positivity, and $R = N_A k_B$, $F = N_A e$ defined as products |
| `M2-Stoichiometry` | `Foundations/Stoichiometry.lean` | 15 | Integer/rational/real stoichiometry matrices, element and charge balance $ES = 0$, conservation subspaces, rank–nullity, compatibility classes, open-system block conservation |
| `M2-Farkas` | `Foundations/Farkas.lean` | 8 | Finitely generated cone closure, matrix Farkas equality and inequality alternatives, rational and natural positive kernel lifting, integer Gordan and Stiemke alternatives |
| `M2-ReactionBalancing` | `Foundations/ReactionBalancing.lean` | 10 | Nontrivial and strictly positive natural-number balancing criteria with impossibility certificates; network steady-state flux criteria |
| `M4-W2-JensenConvexity` | `Foundations/JensenConvexity.lean` | 15 | Jensen's inequality, the second-derivative characterization of convexity, local minima of convex functions are global with strict-convexity uniqueness, closure of convexity under sums, addition of linear terms and pointwise maxima, and convexity of nonnegative quadratic potentials |
| `M4-W5-CauchyBinet` | `Foundations/CauchyBinet.lean` | 15 | Cauchy-Binet formula and Gram determinant volumes |
| `M4-W5-Gershgorin` | `Foundations/Gershgorin.lean` | 15 | Gershgorin circle theorem and eigenvalue localization |
| `M4-W7-BirkhoffVonNeumann` | `Foundations/BirkhoffVonNeumann.lean` | 15 | Birkhoff-von Neumann theorem on doubly stochastic matrices |
| `M4-W7-LatticeClosureIteration` | `Foundations/LatticeClosureIteration.lean` | 15 | Finite-height lattice fixed-point iteration and chemical closure operators |
| `M4-W7-SylvesterInertia` | `Foundations/SylvesterInertia.lean` | 15 | Sylvester law of inertia and quadratic form classification |
| `M4-W9-CourantFischer` | `Foundations/CourantFischer.lean` | 15 | Courant-Fischer min-max principle and eigenvalue interlacing |
| `M4-W13-KKTDuality` | `Foundations/KKTDuality.lean` | 15 | Karush-Kuhn-Tucker conditions and Lagrangian duality |
| `M4-W13-Majorization` | `Foundations/Majorization.lean` | 15 | Karamata majorization inequality and Schur convexity |
| `M4-W13-MatrixInversionUpdate` | `Foundations/MatrixInversionUpdate.lean` | 15 | Sherman-Morrison-Woodbury rank-one update identities |
| `M4-W9-MatrixTree` | `Foundations/MatrixTree.lean` | 15 | Matrix-tree theorem and spanning-tree enumeration |
| `M4-W9-PerronFrobenius` | `Foundations/PerronFrobenius.lean` | 15 | Perron-Frobenius theorem for nonnegative matrices |
| `M4-W13-SchurComplement` | `Foundations/SchurComplement.lean` | 15 | Schur complement criterion for block positive semidefiniteness |
| `M4-W13-SeparationAndTangent` | `Foundations/SeparationAndTangent.lean` | 15 | Separating hyperplane theorem and Gibbs tangent construction |
| `M4-W4-DimensionalAnalysis` | `Foundations/DimensionalAnalysis.lean` | 15 | Dimensional analysis and the Buckingham pi theorem |
| `M4-W15-MotzkinTransposition` | `Foundations/MotzkinTransposition.lean` | 15 | Motzkin transposition theorem and strict polyhedral alternatives |
| `M5-W20-WeylInequalities` | `Foundations/WeylInequalities.lean` | 14 | Weyl inequalities for Hermitian eigenvalue perturbation |
| `M5-W22-CollatzWielandt` | `Foundations/CollatzWielandt.lean` | 9 | Collatz-Wielandt formula and spectral radius bounds |
| `M5-W22-AlgebraicConnectivity` | `Foundations/AlgebraicConnectivity.lean` | 22 | Algebraic connectivity and Fiedler inequality |
| `M5-W24-LogarithmicNorm` | `Foundations/LogarithmicNorm.lean` | 17 | Logarithmic norm bounds for linear evolution |
| `M5-W29-HoffmanWielandt` | `Foundations/HoffmanWielandt.lean` | 11 | Hoffman-Wielandt perturbation bound for eigenvalues |

*Assumptions.* Stoichiometry is exact integer arithmetic with no thermodynamic content. The underlying cone and alternative results are stated over a linearly ordered field; the public balancing criteria use integer element matrices with natural-number coefficients and real separating certificates. Nothing here assumes a rate law.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into `ChemPaperLib/`; the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../catalog/README.md)). Future depth beyond Version 1 is tracked in [`ROADMAP.md`](../ROADMAP.md).

### `Dynamics` — 22 proved entries, 429 theorems, 0 remaining catalog


| Entry | Module | Theorems | Content |
|---|---|---|---|
| `M1-Flow` | `Dynamics/Flow.lean` | 2 | Global forward-solution characterization on `Ici 0`, and non-negativity of the Horn–Jackson pseudo-Helmholtz free energy |
| `M4-W2-LogisticGrowth` | `Dynamics/LogisticGrowth.lean` | 15 | The logistic equation's closed-form solution with positivity and carrying-capacity bounds, strict monotonicity, convergence to capacity, the zero and capacity equilibria, and uniqueness of the positive forward solution |
| `M4-W5-FirstIntegrals` | `Dynamics/FirstIntegrals.lean` | 15 | First integrals and conservative planar systems |
| `M4-W5-LinearSystems` | `Dynamics/LinearSystems.lean` | 15 | Linear systems, matrix exponential and stability trichotomy |
| `M4-W5-ScalarFlows` | `Dynamics/ScalarFlows.lean` | 15 | Classification of equilibria in scalar autonomous flows |
| `M4-W4-Gronwall` | `Dynamics/Gronwall.lean` | 15 | Integral Gronwall and Bihari-LaSalle comparison bounds for chemical ODEs |
| `M4-W12-NagumoTangency` | `Dynamics/NagumoTangency.lean` | 15 | Nagumo tangent condition and positive invariance of regions |
| `M5-W19-DetailedBalance` | `Dynamics/DetailedBalance.lean` | 18 | Detailed balance and convergence of continuous-time Markov chains |
| `M5-W20-LaSalle` | `Dynamics/LaSalle.lean` | 17 | Lyapunov functions and the LaSalle invariance principle |
| `M5-W20-BendixsonDulac` | `Dynamics/BendixsonDulac.lean` | 16 | Bendixson-Dulac negative criterion for planar flows |
| `M5-W20-KamkeComparison` | `Dynamics/KamkeComparison.lean` | 14 | Kamke comparison theorem for cooperative systems |
| `M5-W21-HartmanGrobman` | `Dynamics/HartmanGrobman.lean` | 19 | Hartman-Grobman linearization theorem |
| `M5-W22-Brusselator` | `Dynamics/Brusselator.lean` | 19 | Brusselator steady-state stability and Hopf onset |
| `M5-W22-SaddleNodeBifurcation` | `Dynamics/SaddleNodeBifurcation.lean` | 17 | Saddle-node bifurcation normal form |
| `M5-W22-LotkaVolterra` | `Dynamics/LotkaVolterra.lean` | 21 | Lotka-Volterra planar system: first integral and center |
| `M5-W24-TikhonovReduction` | `Dynamics/TikhonovReduction.lean` | 20 | Tikhonov singular perturbation and boundary layers |
| `M5-W30-PoincareBendixson` | `Dynamics/PoincareBendixson.lean` | 41 | Poincare-Bendixson theorem for planar flows |
| `M5-W30-GlobalAttractor` | `Dynamics/GlobalAttractor.lean` | 16 | Existence of the global attractor for dissipative semiflows |
| `M5-W30-GenericConvergence` | `Dynamics/GenericConvergence.lean` | 28 | Hirsch generic convergence for irreducible cooperative systems |
| `M5-W32-StableManifold` | `Dynamics/StableManifold.lean` | 17 | Stable and unstable manifold theorem |
| `M5-W36-CenterManifold` | `Dynamics/CenterManifold.lean` | 36 | Center manifold reduction and its approximation |
| `M5-W38-HopfBifurcation` | `Dynamics/HopfBifurcation.lean` | 38 | Hopf bifurcation theorem for a simple imaginary pair |

*Assumptions.* The forward-solution predicate is stated for an autonomous vector field with a prescribed initial state; no smoothness is built in, because downstream results supply it as a hypothesis. The Horn–Jackson energy is a finite-dimensional construction on the positive orthant. The logistic results assume a positive intrinsic growth rate and a positive carrying capacity, and hold on that regime.

*Note.* `Dynamics/Flow.lean` is small by design: it holds the shared trajectory vocabulary that kinetics, catalysis and box models reuse, rather than results specific to one domain. `LogisticGrowth` is the first concrete single-species growth model placed here.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into `ChemPaperLib/`; the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../catalog/README.md)). Future depth beyond Version 1 is tracked in [`ROADMAP.md`](../ROADMAP.md).
### `Composition` — 18 proved entries, 439 theorems, 0 remaining catalog


| Entry | Module | Theorems | Content |
|---|---|---|---|
| `M4-W3-StoichiometricMonoid` | `Composition/StoichiometricMonoid.lean` | 15 | Stoichiometry as an injective monoid homomorphism on free commutative monoids: element and reaction balance as column balance, composition of reactions, and the net-complex and monomial maps |
| `M4-W5-PetriNet` | `Composition/PetriNet.lean` | 15 | Petri net semantics for reaction networks: markings and firing |
| `M4-W5-WiringDiagrams` | `Composition/WiringDiagrams.lean` | 15 | Wiring diagrams and operadic interconnection |
| `M4-W9-OpenNetworks` | `Composition/OpenNetworks.lean` | 15 | Open reaction networks as cospans of finite sets |
| `M5-W19-SymmetricMonoidalNetworks` | `Composition/SymmetricMonoidalNetworks.lean` | 27 | Symmetric monoidal category of open reaction networks |
| `M5-W19-PlaceInvariants` | `Composition/PlaceInvariants.lean` | 13 | Place invariants and conserved species pools |
| `M5-W20-TInvariants` | `Composition/TInvariants.lean` | 11 | State equation and T-invariants of a Petri net |
| `M5-W20-SignalFlowGraphs` | `Composition/SignalFlowGraphs.lean` | 38 | Signal flow graphs and the categories-in-control framework |
| `M5-W22-DecoratedCospans` | `Composition/DecoratedCospans.lean` | 17 | Decorated cospans as a syntax for open systems |
| `M5-W27-HypergraphCategory` | `Composition/HypergraphCategory.lean` | 11 | Hypergraph categories and Frobenius interconnection |
| `M5-W27-GraphicalLinearAlgebra` | `Composition/GraphicalLinearAlgebra.lean` | 37 | Graphical linear algebra and interacting Hopf algebras |
| `M5-W27-StochasticPetri` | `Composition/StochasticPetri.lean` | 21 | Stochastic Petri nets and mass-action Markov generators |
| `M5-W28-Lumpability` | `Composition/Lumpability.lean` | 19 | Lumpability and exact aggregation of Markov chains |
| `M5-W30-BlackBoxing` | `Composition/BlackBoxing.lean` | 27 | Black-boxing functor and compositional rate laws |
| `M5-W30-NetworkMorphisms` | `Composition/NetworkMorphisms.lean` | 18 | Network morphisms and functoriality of steady-state sets |
| `M5-W34-RuleSchemes` | `Composition/RuleSchemes.lean` | 28 | Rule-based reaction schemes as sites and rule algebras |
| `M5-W34-MarkovComposition` | `Composition/MarkovComposition.lean` | 31 | Compositional semantics of Markov processes and detailed balance |
| `M5-W34-PassiveNetworks` | `Composition/PassiveNetworks.lean` | 81 | Passive linear networks, Dirichlet forms and black-boxing |

*Assumptions.* The results concern the combinatorial bookkeeping of balanced reactions on free commutative monoids; they carry no thermodynamic content and assume no rate law.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into `ChemPaperLib/`; the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../catalog/README.md)). Future depth beyond Version 1 is tracked in [`ROADMAP.md`](../ROADMAP.md).
### `Megatheorems` — 0 registered axioms


Admission criteria, schema and discharge workflow are in [`ChemPaperLib/Megatheorems/README.md`](../ChemPaperLib/Megatheorems/README.md) and are not restated here. The registry is empty, so every registered theorem carries the `standard_only` profile.

---

### `Meta` — 1 proved entry, 2 theorems (`CORE-META-01`)


`ChemPaperLib/Meta/Status.lean` defines the typed taxonomy: `Domain`, `EntryKind`, `ProofStatus`, `AxiomProfile`, the `FormalizationMeta` record, and the `isKernelVerified` predicate with its two theorems. These are the Lean-side mirror of `formalization.yaml`; a domain that exists only in prose is a defect.

---

## 2. Core Physical & Theoretical Chemistry

### `Structure` — 30 proved entries (+ 1 `statement_audited`), 789 theorems, 0 remaining catalog

| Entry | Module | Theorems | Content |
|---|---|---|---|
| `M3-MolecularGraph` | `Structure/MolecularGraph.lean` | 11 | Finite σ-skeleton graph with bond-order excess, hydrogen counting on a tetravalent carbon skeleton, and parity classes of alternant hydrocarbons |
| `M3-Stereochemistry` | `Structure/Stereochemistry.lean` | 12 | Handedness from the oriented volume of four ligand positions, permutation parity effects, and orbits of a finite point group acting on the four sites |
| `Conjecture-Mohar-MedianEigenvalues` | `Conjectures/Mohar` | 64 | Mohar's median eigenvalue conjecture $\lvert\lambda_h\rvert, \lvert\lambda_\ell\rvert \le \sqrt{d-1}$ for every maximum degree $d \ge 2$; disproofs of the average-degree relaxation, disconnected and connected; strict gaps below $\sqrt{6}$, $\sqrt{10}$ and $\sqrt{3}$; structural bounds and a moment no-go theorem toward the $\pm\sqrt{2}$ threshold |
| `CMP-CoulsonRushbrooke` | `ComparatorChallenges/CoulsonRushbrooke.lean` | — | `statement_audited`. Coulson–Rushbrooke pairing: for a bipartite Hückel matrix with zero diagonal blocks and nonnegative inter-part bond orders, $P(-\lambda) = (-1)^{p+q}P(\lambda)$, and every eigenvalue $\lambda$ is mirrored by $-\lambda$; 2 audited statements |
| `M4-W2-BurnsideOrbits` | `Structure/BurnsideOrbits.lean` | 15 | The Burnside orbit-counting lemma expressing orbits as the average fixed-point count, orbit–stabilizer divisibility, behaviour under product actions, and enumeration of the binary two-site molecular substitution patterns |
| `Conjecture-LJ8-GlobalOptimality` | `Conjectures/LJ8GlobalMin` | 78 | Conditional global-uniqueness assembly for the 3D untruncated eight-particle Lennard-Jones cluster, with certificate-soundness, separation, sparse-graph exclusion and local-rigidity lemmas |
| `Conjecture-2DLJ5to7-GlobalOptimality` | `Conjectures/MorseAnd2DLJ` | 106 | Conditional global-optimality assembly and rigidity/separation lemmas for planar untruncated Lennard-Jones clusters ($N = 5, 6, 7$) and Morse clusters ($N = 4, 8$) |
| `M4-W5-DegreeSequences` | `Structure/DegreeSequences.lean` | 15 | Erdos-Gallai degree sequence characterization |
| `M4-W8-CayleyPrufer` | `Structure/CayleyPrufer.lean` | 15 | Cayley formula and Prufer sequences for trees |
| `M4-W8-WienerIndex` | `Structure/WienerIndex.lean` | 15 | Wiener index of trees and extremal values |
| `M4-W9-PolyaEnumeration` | `Structure/PolyaEnumeration.lean` | 15 | Polya enumeration theorem and cycle index polynomials |
| `M4-W4-AutomorphismActions` | `Structure/AutomorphismActions.lean` | 15 | Automorphism groups, orbit-stabilizer and molecular orbits |
| `M4-W18-Planarity` | `Structure/Planarity.lean` | 15 | Combinatorial planarity: Euler bounds, subdivision obstructions and straight-line drawings |
| `M5-W19-AdjacencySpectrum` | `Structure/AdjacencySpectrum.lean` | 21 | Spectral radius bounds for molecular adjacency matrices |
| `M5-W19-PointGroupOperations` | `Structure/PointGroupOperations.lean` | 26 | Point-group operations as orthogonal transformations |
| `M5-W21-CanonicalLabelling` | `Structure/CanonicalLabelling.lean` | 14 | Canonical labelling and the Morgan algorithm |
| `M5-W21-AlkaneIsomers` | `Structure/AlkaneIsomers.lean` | 18 | Counting alkane constitutional isomers by cycle index |
| `M5-W22-ValenceConstraints` | `Structure/ValenceConstraints.lean` | 17 | Coordination number, degree bounds and molecular formula constraints |
| `M5-W23-MolecularSpanningTrees` | `Structure/MolecularSpanningTrees.lean` | 23 | Matrix-tree theorem for molecular skeletons |
| `M5-W23-ConnectivityIndex` | `Structure/ConnectivityIndex.lean` | 16 | Randic connectivity index and its bounds |
| `M5-W26-SachsTheorem` | `Structure/SachsTheorem.lean` | 41 | Sachs theorem on the characteristic polynomial of a graph |
| `M5-W28-CharacterTables` | `Structure/CharacterTables.lean` | 39 | Character tables and projection operators |
| `M5-W28-ChiralityCriterion` | `Structure/ChiralityCriterion.lean` | 20 | Chirality criterion and improper rotation absence |
| `M5-W28-McClelland` | `Structure/McClelland.lean` | 13 | McClelland bounds for total pi-electron energy |
| `M5-W32-DegreeBoundedTrees` | `Structure/DegreeBoundedTrees.lean` | 15 | Unlabelled trees with maximum degree four |
| `M5-W32-ColourRefinement` | `Structure/ColourRefinement.lean` | 15 | Colour refinement and one-dimensional Weisfeiler-Leman stability |
| `M5-W34-MatchingPolynomial` | `Structure/MatchingPolynomial.lean` | 20 | Matching and acyclic polynomials of molecular graphs |
| `M5-W34-CoulsonFormula` | `Structure/CoulsonFormula.lean` | 35 | Coulson integral formula for total pi-electron energy |
| `M5-W35-StereoisomerCounting` | `Structure/StereoisomerCounting.lean` | 29 | Enumeration of tetrahedral and octahedral stereoisomers |
| `M5-W36-TreeIsomorphism` | `Structure/TreeIsomorphism.lean` | 30 | Linear-time tree isomorphism and canonical forms |
| `M5-W37-HosoyaIndex` | `Structure/HosoyaIndex.lean` | 21 | Hosoya index and matching counts of paths |

*Assumptions.* Molecular graphs are finite simple graphs with one edge per bonded pair; bond-order excess counts one unit per additional π bond; hydrogen counts model a single-bonded tetravalent carbon skeleton with degree at most four. The $\mathbb{Z}/2$ labels on alternant hydrocarbons are the two bipartite classes of the conjugated skeleton's vertices. Stereochemistry fixes four ligand positions in Cartesian coordinates and reads handedness from the sign of the oriented volume for a noncoplanar configuration under the given ligand order; a spatial transformation acts with determinant $-1$ and is not assumed orthogonal; a finite point group acts on the four sites and must preserve ligand labels, with no classification of molecular point groups assumed.

*Assumptions (Mohar suite).* Graphs are finite, simple and nonempty; median eigenvalues are taken at the middle indices of the adjacency spectrum, for even order the two median indices differ while the eigenvalues themselves may coincide. The general result is unconditional in the maximum degree $d \ge 2$; the $d = 11$ gap is conditional on `¬ HasProjectivePlane 10`, an explicit hypothesis restating the Lam–Thiel–Swiercz non-existence result rather than an axiom. The moment theorem uses a stored moment tuple that the companion manuscript reports for a $78$-vertex graph of girth six: for each tail $x > \sqrt{2}$ or $x < -\sqrt{2}$ there is a positive rational matching measure supported in $(-4,4]$ with tail mass above $1/2$—ten rational support points, matching normalized moments of orders $0$–$8$, and mass $1/78$ at $4$—and consequently every real polynomial of degree at most eight that majorizes the chosen tail's indicator on those rational points has moment-weighted value above $1/2$. It is not a claim that the $\pm\sqrt{2}$ threshold is false. The suite is `kind: conjecture`, a conjecture-track entry, and its status is `proved`: a verified proof of the registered statement. The registry does not record whether the target was open when it was first registered. Its statement files are **not** covered by `scripts/statement_hashes.json`: the lock's four patterns are `Conjectures/*.lean`, `Conjectures/*/Statement.lean`, `ComparatorChallenges/*.lean` and `Papers/*/Statement.lean`, none of which matches a file under `Conjectures/Mohar/`.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into `ChemPaperLib/`; the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../catalog/README.md)). In the Mohar suite, the Conjecture 6.2 threshold at girth 6 remains open beyond the degree-≤8 obstruction. See also [`Conjectures/README.md`](../Conjectures/README.md).

---

### `QuantumChemistry` — 33 proved entries (+ 1 `statement_audited`), 968 theorems, 0 remaining catalog

| Entry | Module | Theorems | Content |
|---|---|---|---|
| `M3-VariationalPrinciple` | `QuantumChemistry/VariationalPrinciple.lean` | 8 | Rayleigh–Ritz variational principle, a lower bound on the excited-state Rayleigh quotient, the two-state secular equation with normalized complex coefficients, and the Hellmann–Feynman theorem for an affine perturbation family |
| `M3-HohenbergKohnAndHuckel` | `QuantumChemistry/HohenbergKohnAndHuckel.lean` | 16 | Discrete Hohenberg–Kohn theorems on a finite lattice, and Hückel spectra for cyclic and open chains |
| `CMP-BrillouinStationarity` | `ComparatorChallenges/BrillouinStationarity.lean` | — | `statement_audited`. For symmetric $F$ and an orthogonal occupied projector $P$, stationarity under every skew-symmetric rotation generator implies the block $(1-P)FP$ of the Fock matrix vanishes; 2 audited statements |
| `M4-W1-SpinHalf` | `QuantumChemistry/SpinHalf.lean` | 15 | Pauli spin-half algebra, directional spectra and the Bloch-sphere bijection |
| `M4-W3-DeterminantExpansion` | `QuantumChemistry/DeterminantExpansion.lean` | 15 | Slater determinants as Laplace permutation expansions with antisymmetry, sign flips under transposition, vanishing on duplicate or linearly dependent orbitals, and row and cofactor expansion |
| `Conjecture-PerdewSun-ExactExchangeBound` | `Conjectures/PerdewSunFx` | 61 | Perdew–Sun exact-exchange conjecture: a kernel-checked $F_x < 1.20$ bound and an exact two-electron radial transfer theorem |
| `Conjecture-Muller-AtomicQ2-PowerThreshold` | `Conjectures/MullerQ2Atomic` | 149 | Conditional Müller lower-bound counterexample at physical spin $q=2$ (neon-like atom) under explicit continuum-model and interval-endpoint hypotheses, the two-sided CHF disproof, and the sharp power-functional exponent $\alpha_c = 1/2$ for two-electron helium-like atoms |
| `Conjecture-Be-IonizationBound` | `Conjectures/BeIonization` | 23 | Beryllium ionization bound $N_c(4) \le 6$, conditional on `AtomicSpectralModel`, via constant-screen quadratic removal, an 11-leaf Bernstein screen certificate and four rational Riccati supersolutions |
| `Conjecture-UniversalIonization` | `Conjectures/UniversalIonization` | 62 | Cosine sum-of-squares certificates for radial excess charge and conditional non-asymptotic ionization bounds |
| `M4-W5-AngularMomentum` | `QuantumChemistry/AngularMomentum.lean` | 15 | Angular momentum algebra and ladder operators |
| `M4-W5-SlaterDeterminant` | `QuantumChemistry/SlaterDeterminant.lean` | 15 | Slater determinants and antisymmetry of many-electron states |
| `M4-W16-KramersDegeneracy` | `QuantumChemistry/KramersDegeneracy.lean` | 15 | Kramers degeneracy from time-reversal symmetry |
| `M5-W19-PerturbationSeries` | `QuantumChemistry/PerturbationSeries.lean` | 20 | Nondegenerate Rayleigh-Schrodinger perturbation series |
| `M5-W19-BrillouinTheorem` | `QuantumChemistry/BrillouinTheorem.lean` | 16 | Brillouin theorem for the Hartree-Fock reference |
| `M5-W20-LowdinOrthogonalization` | `QuantumChemistry/LowdinOrthogonalization.lean` | 23 | Lowdin symmetric orthogonalization of nonorthogonal orbitals |
| `M5-W20-GaussianIntegrals` | `QuantumChemistry/GaussianIntegrals.lean` | 25 | Gaussian product theorem and Boys integral evaluation |
| `M5-W21-SlaterCondonRules` | `QuantumChemistry/SlaterCondonRules.lean` | 17 | Slater-Condon rules for matrix elements between determinants |
| `M5-W22-ClebschGordan` | `QuantumChemistry/ClebschGordan.lean` | 28 | Clebsch-Gordan series and addition of angular momenta |
| `M5-W23-AdditionTheorem` | `QuantumChemistry/AdditionTheorem.lean` | 20 | Spherical harmonic addition theorem and Unsold theorem |
| `M5-W27-VirialTheorem` | `QuantumChemistry/VirialTheorem.lean` | 23 | Virial theorem for Coulombic eigenstates |
| `M5-W27-MollerPlesset` | `QuantumChemistry/MollerPlesset.lean` | 25 | Moller-Plesset second-order correlation energy |
| `M5-W28-DegeneratePerturbation` | `QuantumChemistry/DegeneratePerturbation.lean` | 14 | Degenerate perturbation theory and secular equations |
| `M5-W28-HylleraasUndheimMacDonald` | `QuantumChemistry/HylleraasUndheimMacDonald.lean` | 13 | Hylleraas-Undheim-MacDonald interlacing theorem |
| `M5-W29-Koopmans` | `QuantumChemistry/Koopmans.lean` | 14 | Koopmans theorem for ionization potentials |
| `M5-W29-PulayForces` | `QuantumChemistry/PulayForces.lean` | 11 | Pulay forces and analytic gradients in finite basis sets |
| `M5-W29-RoothaanHall` | `QuantumChemistry/RoothaanHall.lean` | 17 | Roothaan-Hall self-consistent field equations |
| `M5-W29-FermiGoldenRule` | `QuantumChemistry/FermiGoldenRule.lean` | 17 | Fermi golden rule from time-dependent perturbation theory |
| `M5-W32-SecondQuantization` | `QuantumChemistry/SecondQuantization.lean` | 26 | Second quantization, anticommutation and Wick theorem |
| `M5-W32-WignerEckart` | `QuantumChemistry/WignerEckart.lean` | 12 | Wigner-Eckart theorem for spherical tensor operators |
| `M5-W33-CoordinateScaling` | `QuantumChemistry/CoordinateScaling.lean` | 44 | Coordinate scaling and the virial relation for density functionals |
| `M5-W35-JahnTeller` | `QuantumChemistry/JahnTeller.lean` | 98 | Jahn-Teller theorem for orbitally degenerate states |
| `M5-W36-CoupledCluster` | `QuantumChemistry/CoupledCluster.lean` | 31 | Coupled-cluster exponential ansatz and correlation energy |
| `M5-W37-ThomasFermi` | `QuantumChemistry/ThomasFermi.lean` | 35 | Thomas-Fermi kinetic functional and its virial |
| `M5-W38-UniformElectronGas` | `QuantumChemistry/UniformElectronGas.lean` | 45 | Uniform electron gas and Dirac exchange energy |

*Assumptions.* The one-particle Hamiltonian has a real symmetric kinetic matrix and a diagonal external potential on a finite lattice; states have real amplitudes and unit squared norm. The first density theorem assumes a variational ground state whose ground eigenspace for the first potential is one-dimensional, and recovery of the potential difference uses a shared eigenstate with full support. The constrained search ranges over representable densities of total mass one. The Hückel ring (at least three sites) and open chain use orthonormal site orbitals, a common site energy and nearest-neighbour hopping for independent π electrons; the two-site model uses a real hopping amplitude, taken positive in the explicit construction.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into `ChemPaperLib/`; the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../catalog/README.md)). Future depth beyond Version 1 is tracked in [`ROADMAP.md`](../ROADMAP.md).

### `Thermodynamics` — 34 proved entries (+ 1 `statement_audited`), 710 theorems, 0 remaining catalog


| Entry | Module | Theorems | Content |
|---|---|---|---|
| `M2-LiebYngvason` | `Thermodynamics/LiebYngvason.lean` | 18 | Manifold-free Lieb–Yngvason adiabatic order and scaling for one system and its finite positively scaled products; existence, additivity, extensivity and affine uniqueness of entropy (Lieb–Yngvason §II, Theorem 2.2) |
| `M2-LegendreStability` | `Thermodynamics/LegendreStability.lean` | 10 | Partial Legendre–Fenchel transforms giving $F$ and $G$, biconjugate recovery, concavity in $(T,p)$, convexity in $(V,n)$, $C_V \ge 0$, strict pressure monotonicity, $\kappa_T > 0$ with local inversion |
| `M2-GibbsDuhem` | `Thermodynamics/GibbsDuhem.lean` | 7 | Euler homogeneity on open cones, Fréchet derivatives of internal energy, bilinear and differential Gibbs–Duhem relations, open-system free-energy derivative adapter |
| `M2-GibbsPhaseRule` | `Thermodynamics/GibbsPhaseRule.lean` | 17 | Implicit-function parametrization of the coexistence manifold; reacting phase rule $F + P + r = N + 2$, nonreactive $F = N - P + 2$, triple-point invariance, Gibbs–Duhem phase specialization |
| `M1-A3` | `Thermodynamics/OpenThermodynamics.lean` | 8 | Non-negativity and vanishing characterization of entropy production, cycle affinities, Wegscheider closed-loop identities, entropy and free-energy balances |
| `M2-ThermoBridge` | `Thermodynamics/StoichiometryBridge.lean` | 6 | Internal, reservoir and electron-exchange blocks connected to `Foundations.Stoichiometry`; block-flux identities, full-system element conservation, closed-system reduction |
| `CMP-OnsagerReciprocity` | `ComparatorChallenges/OnsagerReciprocity.lean` | — | `statement_audited`. At a detailed-balanced equilibrium the linearised mass-action Jacobian is symmetric up to a positive diagonal weighting, so the Onsager matrix $L = -J\,\mathrm{diag}(c)$ is symmetric; 2 audited statements |
| `M4-W1-IdealSolutionMixing` | `Thermodynamics/IdealSolutionMixing.lean` | 25 | Ideal-solution mixing Gibbs energy and entropy, and Raoult-law properties |
| `M4-W3-LeverRule` | `Thermodynamics/LeverRule.lean` | 15 | Two-phase mass balance: lever fractions that sum to one, lie in the unit interval and recover the phase amounts, with the overall composition inside the phase-composition interval |
| `Conjecture-PhaseEq-NRTL-Wilson` | `Conjectures/PhaseEqThermo` | 106 | A strict convexity criterion for the general $n$-component NRTL Gibbs energy, with Wilson, Tsuboka–Katayama and regular-solution companions |
| `M4-W5-ClausiusInequality` | `Thermodynamics/ClausiusInequality.lean` | 15 | Clausius inequality and entropy increase in isolated systems |
| `M4-W5-MaxwellRelations` | `Thermodynamics/MaxwellRelations.lean` | 15 | Maxwell relations from exactness of thermodynamic differentials |
| `M4-W6-FirstLawCycle` | `Thermodynamics/FirstLawCycle.lean` | 15 | First law, cyclic processes and path independence of internal energy |
| `M4-W8-Thermochemistry` | `Thermodynamics/Thermochemistry.lean` | 15 | Hess's law and Kirchhoff's law for reaction enthalpies |
| `M4-W9-ActivityCoefficients` | `Thermodynamics/ActivityCoefficients.lean` | 15 | Activities, activity coefficients and Henry's law in non-ideal mixtures |
| `M4-W9-VanDerWaals` | `Thermodynamics/VanDerWaals.lean` | 15 | Van der Waals equation, critical point and corresponding states |
| `M5-W19-HeatCapacityRelations` | `Thermodynamics/HeatCapacityRelations.lean` | 17 | Heat capacity relations and the isothermal compressibility identity |
| `M5-W20-GibbsHelmholtz` | `Thermodynamics/GibbsHelmholtz.lean` | 12 | Gibbs-Helmholtz equations for the Helmholtz and Gibbs potentials |
| `M5-W21-CarnotTheorems` | `Thermodynamics/CarnotTheorems.lean` | 23 | Carnot bound for cyclic heat engines with arbitrary working substance |
| `M5-W21-ColligativeProperties` | `Thermodynamics/ColligativeProperties.lean` | 25 | Colligative properties from equality of solvent chemical potential |
| `M5-W22-EntropyProduction` | `Thermodynamics/EntropyProduction.lean` | 31 | Local entropy production and the minimum entropy production principle |
| `M5-W24-MaxwellConstruction` | `Thermodynamics/MaxwellConstruction.lean` | 23 | Maxwell equal-area construction and coexistence of liquid and vapour |
| `M5-W24-VirialExpansion` | `Thermodynamics/VirialExpansion.lean` | 24 | Virial equation of state and the second virial coefficient |
| `M5-W24-JouleThomson` | `Thermodynamics/JouleThomson.lean` | 19 | Joule-Thomson expansion and the inversion curve |
| `M5-W25-CaratheodoryIntegrability` | `Thermodynamics/CaratheodoryIntegrability.lean` | 47 | Caratheodory integrability and the existence of entropy and absolute temperature |
| `M5-W25-GibbsAdsorption` | `Thermodynamics/GibbsAdsorption.lean` | 18 | Gibbs adsorption isotherm and surface excess |
| `M5-W26-ChemicalEquilibrium` | `Thermodynamics/ChemicalEquilibrium.lean` | 32 | Chemical equilibrium, reaction quotient and standard Gibbs energy |
| `M5-W27-LeChatelierBraun` | `Thermodynamics/LeChatelierBraun.lean` | 20 | Le Chatelier-Braun response of stable equilibria |
| `M5-W29-ThirdLawNernst` | `Thermodynamics/ThirdLawNernst.lean` | 19 | Nernst heat theorem, third law and unattainability of absolute zero |
| `M5-W31-OsmoticVirial` | `Thermodynamics/OsmoticVirial.lean` | 16 | Osmotic virial expansion and the McMillan-Mayer second coefficient |
| `M5-W31-OnsagerReciprocity` | `Thermodynamics/OnsagerReciprocity.lean` | 18 | Onsager reciprocal relations from microscopic reversibility |
| `M5-W31-MaximumWork` | `Thermodynamics/MaximumWork.lean` | 21 | Maximum work theorem, availability and exergy |
| `M5-W34-VanTHoffEquation` | `Thermodynamics/VanTHoffEquation.lean` | 12 | Van 't Hoff equation and the temperature response of equilibrium |
| `M5-W34-ClapeyronEquation` | `Thermodynamics/ClapeyronEquation.lean` | 15 | Clapeyron and Clausius-Clapeyron equations for phase coexistence |
| `M5-W34-DeDonderAffinity` | `Thermodynamics/DeDonderAffinity.lean` | 16 | De Donder affinity and entropy production of chemical reactions |

*Assumptions.* The Lieb–Yngvason development is axiomatic: comparability and scaling are hypotheses, not consequences of a manifold model. `LegendreStability` needs convexity and lower semicontinuity for biconjugate recovery and smoothness for classical second-order statements. `GibbsPhaseRule` assumes a strictly differentiable residual whose joint derivative is surjective, which is what makes the implicit-function parametrization—and therefore the phase rule—local rather than global. `M1-A3` assumes a finite reaction network with positive rates and an entropy-production functional.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into `ChemPaperLib/`; the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../catalog/README.md)). Future depth beyond Version 1 is tracked in [`ROADMAP.md`](../ROADMAP.md).

### `StatisticalMechanics` — 30 proved entries (+ 1 `statement_audited`), 729 theorems, 0 remaining catalog

| Entry | Module | Theorems | Content |
|---|---|---|---|
| `M3-BoltzmannGibbs` | `StatisticalMechanics/BoltzmannGibbs.lean` | 18 | Finite canonical ensemble, Boltzmann probabilities, Gibbs inequality and fluctuation–dissipation identities |
| `M3-IdealGasAndEnsembles` | `StatisticalMechanics/IdealGasAndEnsembles.lean` | 10 | Sackur–Tetrode entropy, the Gibbs paradox, adiabatic paths with the Carnot bound, and finite grand canonical ensembles |
| `CMP-OneDIsingCorrelation` | `ComparatorChallenges/OneDIsingCorrelation.lean` | — | `statement_audited`. On a finite open Ising chain with at least one bond, uniform nearest-neighbour coupling $J$, zero external field and $\beta > 0$, the two-point correlations equal $\tanh(\beta J)^{j-i}$ for $i \le j$; 2 audited statements |
| `M4-W1-Equipartition` | `StatisticalMechanics/Equipartition.lean` | 15 | Classical equipartition, with ideal-gas and harmonic-oscillator heat capacities |
| `M4-W3-RigidRotor` | `StatisticalMechanics/RigidRotor.lean` | 15 | The quantum rigid-rotor level ladder and partition function, its classical limit, the equipartition energy, and a rotational heat capacity tending to R at high temperature and to zero at low temperature, with the symmetry-number entropy shift |
| `Conjecture-FancherHorowitz-TUR` | `Conjectures/FancherHorowitz` | 63 | Sharp state-count and graph-minor thresholds for the Fancher–Horowitz nonequilibrium response conjectures, minimal positive-rate counterexamples, adjoint duality for the fixed-$(W,d)$ sensitivity bound, and a $Q_3$ minimal-sensitivity erratum |
| `M4-W5-MicrocanonicalEnsemble` | `StatisticalMechanics/MicrocanonicalEnsemble.lean` | 15 | Microcanonical ensemble, equal a priori probability and Boltzmann entropy |
| `M4-W6-RandomWalkDiffusion` | `StatisticalMechanics/RandomWalkDiffusion.lean` | 15 | Random walk, Gaussian diffusion limit and the diffusion equation |
| `M4-W8-DensityOfStates` | `StatisticalMechanics/DensityOfStates.lean` | 15 | Density of states and the Laplace transform relation to the partition function |
| `M4-W8-KineticTheory` | `StatisticalMechanics/KineticTheory.lean` | 15 | Kinetic theory, Maxwell velocity distribution and collision frequency |
| `M4-W14-ChemicalEquilibriumStatMech` | `StatisticalMechanics/ChemicalEquilibriumStatMech.lean` | 15 | Statistical mechanics of chemical equilibrium from molecular partition functions |
| `M5-W19-IsingChain` | `StatisticalMechanics/IsingChain.lean` | 18 | One-dimensional Ising model, transfer matrix and absence of a transition |
| `M5-W19-BrownianLangevin` | `StatisticalMechanics/BrownianLangevin.lean` | 17 | Langevin dynamics, Einstein relation and the Stokes-Einstein diffusivity |
| `M5-W20-EinsteinSolid` | `StatisticalMechanics/EinsteinSolid.lean` | 14 | Einstein solid, harmonic partition function and Dulong-Petit limit |
| `M5-W21-PlanckRadiation` | `StatisticalMechanics/PlanckRadiation.lean` | 29 | Photon gas, Planck spectrum and the Stefan-Boltzmann law |
| `M5-W21-StructureFactor` | `StatisticalMechanics/StructureFactor.lean` | 27 | Pair distribution function, structure factor and the compressibility sum rule |
| `M5-W23-TwoLevelSystem` | `StatisticalMechanics/TwoLevelSystem.lean` | 35 | Two-level system, Schottky anomaly and negative temperature |
| `M5-W23-EnsembleEquivalence` | `StatisticalMechanics/EnsembleEquivalence.lean` | 32 | Equivalence of microcanonical and canonical ensembles |
| `M5-W23-FreeEnergyPerturbation` | `StatisticalMechanics/FreeEnergyPerturbation.lean` | 19 | Free energy perturbation and thermodynamic integration |
| `M5-W25-FermiGas` | `StatisticalMechanics/FermiGas.lean` | 31 | Ideal Fermi gas, Fermi energy and Sommerfeld heat capacity |
| `M5-W26-MeanFieldMagnetization` | `StatisticalMechanics/MeanFieldMagnetization.lean` | 30 | Mean-field magnetization, critical temperature and susceptibility divergence |
| `M5-W27-DebyeModel` | `StatisticalMechanics/DebyeModel.lean` | 18 | Debye model, phonon density of states and the low-temperature T-cubed law |
| `M5-W27-TransferMatrix` | `StatisticalMechanics/TransferMatrix.lean` | 21 | Transfer matrix method and the Perron-Frobenius free energy density |
| `M5-W28-KuboLinearResponse` | `StatisticalMechanics/KuboLinearResponse.lean` | 33 | Kubo linear response and equilibrium correlation functions |
| `M5-W30-FokkerPlanck` | `StatisticalMechanics/FokkerPlanck.lean` | 29 | Fokker-Planck equation, Kramers-Moyal truncation and stationary solutions |
| `M5-W31-BoseEinsteinCondensation` | `StatisticalMechanics/BoseEinsteinCondensation.lean` | 34 | Bose-Einstein condensation of the ideal Bose gas |
| `M5-W31-HardSphereFluid` | `StatisticalMechanics/HardSphereFluid.lean` | 22 | Hard-sphere fluid, Percus-Yevick contact value and Carnahan-Starling equation |
| `M5-W33-BlockSpinRG` | `StatisticalMechanics/BlockSpinRG.lean` | 26 | Block-spin renormalization, fixed points and scaling exponents |
| `M5-W33-LandauTheory` | `StatisticalMechanics/LandauTheory.lean` | 28 | Landau free energy expansion and second-order phase transitions |
| `M5-W34-LatticeGas` | `StatisticalMechanics/LatticeGas.lean` | 26 | Lattice gas, Langmuir isotherm and Ising correspondence |
| `M5-W35-NonequilibriumWork` | `StatisticalMechanics/NonequilibriumWork.lean` | 44 | Jarzynski equality, Crooks theorem and nonequilibrium work relations |

*Assumptions.* The canonical ensemble has finitely many microstates with at least one state; energies are fixed real numbers and degeneracy is allowed; temperature is positive and **volume is fixed**, in units where $k_B = 1$ and $\beta = 1/T$. The Gibbs inequality compares a probability distribution, which may vanish on some states, with a strictly positive one. The gas is classical, monatomic, nonrelativistic and noninteracting with at least one particle; the corrected entropy uses the Stirling approximation in the thermodynamic limit, and the algebra holds exactly for that formula at each positive argument. The adiabatic path is quasistatic with a constant heat-capacity ratio greater than one. The Carnot bound is a separate hypothesis set: it assumes the Clausius inequality with positive heat input and ordered positive reservoir temperatures. The grand ensemble has positive inverse temperature, fixed real energies, and one state for each particle count from zero through a finite cutoff.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into `ChemPaperLib/`; the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../catalog/README.md)). Future depth beyond Version 1 is tracked in [`ROADMAP.md`](../ROADMAP.md).

### `Kinetics` — 36 proved entries (+ 1 `statement_audited`), 739 theorems, 0 remaining catalog


| Entry | Module | Theorems | Content |
|---|---|---|---|
| `M1-Network` | `Kinetics/Network.lean` | 8 | Finite reaction networks, complexes, linkage classes, deficiency $\delta = n - \ell - s$ |
| `M1-MassAction` | `Kinetics/MassAction.lean` | 4 | Mass-action vector field, positive rates, complex balance, stoichiometric compatibility classes |
| `M2-KineticsBridge` | `Kinetics/StoichiometryBridge.lean` | 7 | Integer net-stoichiometry mapping into `Foundations.Stoichiometry`; stoichiometric-subspace and rank equality, compatibility-class conservation, rank–nullity |
| `M4-A5` | `Papers/NonIdealCRNT` | 24 | Non-ideal complex-balanced networks: activities as ideal monomials times a lateral-interaction Boltzmann factor, a generalized Horn–Jackson free energy and dissipation, at most one positive non-ideal complex-balanced state per positive compatibility class for positive rates and symmetric positive semidefinite interactions, a Frumkin-monostability bridge under positive semidefinite interactions, and a non-weakly-reversible network with a positive equilibrium and a positive trajectory in the same class tending to zero |
| `M1-B1` | `Papers/DeficiencyTheory` | 8 | Feinberg deficiency zero and deficiency one theorems: absence of positive equilibria and periodic orbits without weak reversibility, existence and uniqueness per compatibility class, local asymptotic stability, at-most-one and weakly reversible uniqueness statements |
| `M1-B2` | `Papers/ComplexBalancedGAC` | 4 | Complex-balanced global attractor theorem: single linkage class (Anderson 2011), Wiuf (2026) main theorem and local boundary exclusion, and the general complex-balanced case |
| `M1-GAC-Conjecture` | `Conjectures/ComplexBalancedGAC.lean` | 1 | Formal statement of the global attractor conjecture for finite mass-action networks, discharged through the adapter. The independent semantic review record for this proved entry is 待核定; see [`AI-POLICY.md`](../AI-POLICY.md) |
| `M1-GAC-Comparator` | `ComparatorChallenges/ComplexBalancedGAC.lean` | 1 | Minimal-import self-contained interface for the same claim, generated without `ChemPaperLib` |
| `CMP-GaleNikaidoInjectivity` | `ComparatorChallenges/GaleNikaidoInjectivity.lean` | — | `statement_audited`. With strictly positive rate constants, if the Jacobian of a mass-action velocity field is a P-matrix at every point of the positive orthant, the field is injective there; 2 audited statements |
| `M4-W1-ArrheniusLaw` | `Kinetics/ArrheniusLaw.lean` | 23 | Arrhenius rate law: monotonicity, curvature inflection and two-temperature inversion |
| `M4-W3-CollisionTheory` | `Kinetics/CollisionTheory.lean` | 15 | Reduced mass and mean relative speed of hard-sphere collisions, the collision frequency as a density- and velocity-scaled flux, and the threshold rate coefficient with a steric factor bounded by the cross-section |
| `Conjecture-LowerEndotacticPersistence` | `Conjectures/LowerEndotacticPersistence` | 14 | Uniform persistence of bounded positive trajectories in lower-endotactic reaction networks of arbitrary positive dimension |
| `Conjecture-CatalysisHopf-ERK` | `Conjectures/CatalysisHopfERK` | 102 | Catalytic reverse-step deletion counterexamples to the Feliu–Kaihnsa Hopf conjecture, and sharp ERK steady-state bounds |
| `M4-W5-FirstOrderRateLaws` | `Kinetics/FirstOrderRateLaws.lean` | 15 | First-order rate laws, half-life and exponential decay |
| `M4-W10-DiffusionControlled` | `Kinetics/DiffusionControlled.lean` | 15 | Diffusion-controlled reaction rates and the Smoluchowski encounter rate |
| `M4-W13-AcidBaseCatalysis` | `Kinetics/AcidBaseCatalysis.lean` | 15 | General acid-base catalysis and the Bronsted relation |
| `M4-W13-RadicalPolymerization` | `Kinetics/RadicalPolymerization.lean` | 15 | Radical polymerization kinetics and kinetic chain length |
| `M4-W16-TransitionStateTheory` | `Kinetics/TransitionStateTheory.lean` | 15 | Eyring transition state theory and activation parameters |
| `M5-W19-LindemannFalloff` | `Kinetics/LindemannFalloff.lean` | 25 | Lindemann-Hinshelwood falloff of unimolecular reactions |
| `M5-W19-ReversibleFirstOrder` | `Kinetics/ReversibleFirstOrder.lean` | 12 | Reversible first-order reaction and approach to equilibrium |
| `M5-W20-EnzymeInhibition` | `Kinetics/EnzymeInhibition.lean` | 23 | Competitive and noncompetitive enzyme inhibition |
| `M5-W21-StochasticSimulation` | `Kinetics/StochasticSimulation.lean` | 41 | Gillespie stochastic simulation algorithm and the chemical master equation |
| `M5-W22-ParallelReactions` | `Kinetics/ParallelReactions.lean` | 15 | Parallel competing reactions and product branching selectivity |
| `M5-W22-SecondOrderRateLaws` | `Kinetics/SecondOrderRateLaws.lean` | 23 | Second-order rate laws and inverse-concentration linearity |
| `M5-W23-SurfaceCatalysis` | `Kinetics/SurfaceCatalysis.lean` | 17 | Campbell degree of rate control and microkinetic sensitivity summation |
| `M5-W23-KineticIsotopeEffect` | `Kinetics/KineticIsotopeEffect.lean` | 19 | Bigeleisen kinetic isotope effect theory from transition-state partition functions |
| `M5-W23-ActivationVolume` | `Kinetics/ActivationVolume.lean` | 12 | Activation volume and the pressure dependence of rate constants |
| `M5-W24-KramersEscape` | `Kinetics/KramersEscape.lean` | 27 | Kramers escape rate and the friction turnover |
| `M5-W27-EquilibriumFromKinetics` | `Kinetics/EquilibriumFromKinetics.lean` | 11 | Equilibrium constants from forward and reverse rate constants |
| `M5-W28-RelaxationStability` | `Kinetics/RelaxationStability.lean` | 23 | Linear stability and relaxation of reaction network steady states |
| `M5-W29-RRKMRate` | `Kinetics/RRKMRate.lean` | 19 | RRKM microcanonical rate and its thermal average |
| `M5-W29-ChainBranching` | `Kinetics/ChainBranching.lean` | 27 | Chain branching, degenerate branching and explosion limits |
| `M5-W32-MeanFieldLimit` | `Kinetics/MeanFieldLimit.lean` | 38 | Mean-field limit and the law of large numbers for mass-action kinetics |
| `M5-W33-DetailedBalance` | `Kinetics/DetailedBalance.lean` | 19 | Detailed balance, Wegscheider conditions and thermodynamic consistency |
| `M5-W35-Autocatalysis` | `Kinetics/Autocatalysis.lean` | 38 | Autocatalysis, bistability and ignition-extinction hysteresis |
| `M5-W35-SensitivityControl` | `Kinetics/SensitivityControl.lean` | 23 | Metabolic control analysis, control coefficients and summation theorems |
| `M5-W37-OscillatoryInstability` | `Kinetics/OscillatoryInstability.lean` | 41 | Oscillatory instability and Hopf bifurcation in the Brusselator |

*Assumptions.* Mass-action kinetics with positive rate constants on a finite network; `HasDistinctComplexes` for the classical reaction-graph convention, because the core permits distinct vertex labels with equal complex vectors. The three GAC statements have different hypothesis sets. The general one assumes only positive rates, a positive complex-balanced witness and a positive initial state, deriving weak reversibility and persistence inside the proof. The Wiuf theorem states siphon and diamond hypotheses explicitly, and the local boundary-exclusion statement assumes a global forward solution with positive states and an eventual limit on the complement of the siphon.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into `ChemPaperLib/`; the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../catalog/README.md)). Persistence beyond weakly reversible mass-action networks and general multistationarity and Hopf thresholds remain open research questions, tracked in [`Conjectures/README.md`](../Conjectures/README.md).

### `SpectroscopyAndPhotochemistry` — 26 proved entries, 610 theorems, 0 remaining catalog


| Entry | Module | Theorems | Content |
|---|---|---|---|
| `M3-SelectionRules` | `SpectroscopyAndPhotochemistry/SelectionRules.lean` | 30 | Rule of mutual exclusion for groups with a central involution: with the IR operator anticommuting and the Raman operator commuting with inversion, the two transition matrix elements for the *same pair of inversion eigenstates* cannot both be non-zero; Morse oscillator with finitely many bound levels and the Birge–Sponer dissociation sum |
| `M3-Photophysics` | `SpectroscopyAndPhotochemistry/Photophysics.lean` | 21 | Jablonski quantum-yield conservation and Stern–Volmer quenching; Lorentzian lineshape from a single damped coherence with $\mathrm{FWHM} = 2/T_2$; weak-excitation Bloch steady-state absorption and dispersion |
| `M4-W2-RotationalSpectrum` | `SpectroscopyAndPhotochemistry/RotationalSpectrum.lean` | 15 | Rigid-rotor rotational energy levels, equally spaced line positions with constant spacing, and the thermal intensity envelope with its peak rotational quantum number and monotonic rise and fall |
| `M4-W5-ChemicalShift` | `SpectroscopyAndPhotochemistry/ChemicalShift.lean` | 15 | Nuclear shielding, chemical shift and field-independent ppm scale |
| `M4-W5-KoopmansIonization` | `SpectroscopyAndPhotochemistry/KoopmansIonization.lean` | 15 | Koopmans' theorem and ionization energies from orbital energies |
| `M4-W10-DopplerBroadening` | `SpectroscopyAndPhotochemistry/DopplerBroadening.lean` | 15 | Doppler broadening, Gaussian line shape and the Voigt profile |
| `M4-W9-EinsteinCoefficients` | `SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean` | 15 | Einstein coefficients, stimulated emission and the Planck law |
| `M4-W9-VibrationalNormalModes` | `SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean` | 15 | Normal modes of polyatomic molecules and the GF eigenvalue problem |
| `M4-W14-StarkEffect` | `SpectroscopyAndPhotochemistry/StarkEffect.lean` | 15 | Stark effect of rigid rotors and polar molecules |
| `M5-W21-TermSymbols` | `SpectroscopyAndPhotochemistry/TermSymbols.lean` | 20 | Atomic term symbols, Russell-Saunders coupling and Hund's rules |
| `M5-W21-FluorescenceAnisotropy` | `SpectroscopyAndPhotochemistry/FluorescenceAnisotropy.lean` | 24 | Steady-state fluorescence anisotropy and the Perrin equation |
| `M5-W21-RamanScattering` | `SpectroscopyAndPhotochemistry/RamanScattering.lean` | 26 | Raman scattering, Stokes-anti-Stokes ratio and polarizability selection rule |
| `M5-W21-FranckCondon` | `SpectroscopyAndPhotochemistry/FranckCondon.lean` | 23 | Franck-Condon factors, vertical transitions and the reflection principle |
| `M5-W21-TwoLevelRabi` | `SpectroscopyAndPhotochemistry/TwoLevelRabi.lean` | 21 | Two-level Rabi oscillation and the rotating wave approximation |
| `M5-W23-CircularDichroism` | `SpectroscopyAndPhotochemistry/CircularDichroism.lean` | 18 | Circular dichroism, rotational strength and the Kuhn dissymmetry factor |
| `M5-W25-LaserGain` | `SpectroscopyAndPhotochemistry/LaserGain.lean` | 33 | Laser gain, population inversion and the threshold condition |
| `M5-W25-SpinEcho` | `SpectroscopyAndPhotochemistry/SpinEcho.lean` | 34 | Spin echo, refocusing of static dephasing and transverse relaxation |
| `M5-W25-MoessbauerEffect` | `SpectroscopyAndPhotochemistry/MoessbauerEffect.lean` | 42 | Moessbauer effect, recoilless fraction and isomer shift |
| `M5-W25-LineShapeTheory` | `SpectroscopyAndPhotochemistry/LineShapeTheory.lean` | 24 | Kubo lineshape theory, correlation functions and motional narrowing |
| `M5-W31-FermiGoldenRule` | `SpectroscopyAndPhotochemistry/FermiGoldenRule.lean` | 15 | Fermi golden rule and the regime of exponential decay |
| `M5-W31-ZeemanEffect` | `SpectroscopyAndPhotochemistry/ZeemanEffect.lean` | 26 | Zeeman effect, Lande g-factor and magnetic sublevel splitting |
| `M5-W31-ResonanceEnergyTransfer` | `SpectroscopyAndPhotochemistry/ResonanceEnergyTransfer.lean` | 38 | Foerster resonance energy transfer and the sixth-power distance law |
| `M5-W31-ExcitonCoupling` | `SpectroscopyAndPhotochemistry/ExcitonCoupling.lean` | 21 | Kasha exciton coupling, Davydov splitting and dimer selection rules |
| `M5-W31-RamanDepolarization` | `SpectroscopyAndPhotochemistry/RamanDepolarization.lean` | 35 | Raman depolarization ratios and vibrational symmetry classification |
| `M5-W36-HyperfineStructure` | `SpectroscopyAndPhotochemistry/HyperfineStructure.lean` | 26 | Hyperfine structure from nuclear spin coupling |
| `M5-W36-TwoPhotonAbsorption` | `SpectroscopyAndPhotochemistry/TwoPhotonAbsorption.lean` | 28 | Two-photon absorption and its quadratic intensity dependence |

*Assumptions.* The selection-rule development is representation-theoretic and deliberately abstract: a group with a central involution acting linearly over a field of characteristic $\ne 2$, with a group-invariant bilinear form that may be degenerate or nonsymmetric. A state with mixed parity is explicitly excluded—the docstring gives the counterexample—so the theorem is about inversion eigenstates. The Morse model requires positive harmonic frequency and anharmonicity below one for a bound ground state. Photophysics assumes a stationary excited population, first-order radiative decay, nonnegative nonradiative and quenching rates, no excimer formation, a single homogeneous $T_2$ with no Doppler or instrumental broadening, and the rotating-wave approximation for Bloch.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into `ChemPaperLib/`; the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../catalog/README.md)). Future depth beyond Version 1 is tracked in [`ROADMAP.md`](../ROADMAP.md).

---

## 3. Chemical Subdisciplines & Computation

### `OrganicAndInorganic` — 27 proved entries, 470 theorems, 0 remaining catalog

| Entry | Module | Theorems | Content |
|---|---|---|---|
| `M3-AromaticityAndPericyclic` | `OrganicAndInorganic/AromaticityAndPericyclic.lean` | 10 | Hückel $4n+2$ aromaticity rule for annulenes and Woodward–Hoffmann electrocyclic selection rules |
| `M3-CoordinationChemistry` | `OrganicAndInorganic/CoordinationChemistry.lean` | 14 | Octahedral and tetrahedral crystal-field splitting, high-spin filling, spin crossover and the 18-electron rule |
| `M4-W2-HammettEquation` | `OrganicAndInorganic/HammettEquation.lean` | 15 | The Hammett linear free-energy relation between substituent constants and rate ratios, its equivalence to the activation free-energy-difference relation with a sign condition for barrier lowering, and substituent-constant properties read off a reference equilibrium ratio (sign, swap antisymmetry and log-difference form) |
| `Conjecture-Clar-ZZ-Unimodality` | `Conjectures/ZZUnimodality` | 86 | The Clar (ZZ) polynomial of benzenoid systems: a block-graph identity for catacondensed systems, unbounded log-concavity failure, a Darroch mode bound, and infinite pericondensed families |
| `M4-W7-AlkaneConformationalAnalysis` | `OrganicAndInorganic/AlkaneConformationalAnalysis.lean` | 15 | Torsional potentials and Boltzmann populations of alkane rotamers |
| `M4-W8-BensonGroupAdditivity` | `OrganicAndInorganic/BensonGroupAdditivity.lean` | 15 | Benson group additivity for ideal-gas thermochemistry |
| `M4-W8-CarbocationHyperconjugationStability` | `OrganicAndInorganic/CarbocationHyperconjugationStability.lean` | 15 | Carbocation stability, hyperconjugation and substituent ordering |
| `M4-W8-VSEPRGeometryPrediction` | `OrganicAndInorganic/VSEPRGeometryPrediction.lean` | 15 | Valence-shell electron-pair repulsion: steric-number classification and lone-pair ordering |
| `M4-W4-CurtinHammettPrinciple` | `OrganicAndInorganic/CurtinHammettPrinciple.lean` | 15 | Curtin-Hammett principle: conformational pre-equilibrium and product ratio |
| `M4-W14-CyclohexaneConformersAndAValues` | `OrganicAndInorganic/CyclohexaneConformersAndAValues.lean` | 15 | Cyclohexane conformers, ring flip and axial-equatorial free-energy differences |
| `M4-W14-ProchiralityAndStereotopicFaces` | `OrganicAndInorganic/ProchiralityAndStereotopicFaces.lean` | 15 | Stereotopic relationships and prochirality by the replacement test |
| `M4-W14-SN2WaldenInversion` | `OrganicAndInorganic/SN2WaldenInversion.lean` | 15 | Bimolecular nucleophilic substitution: backside attack and Walden inversion |
| `M4-W14-E2AntiPeriplanarElimination` | `OrganicAndInorganic/E2AntiPeriplanarElimination.lean` | 15 | Stereoelectronic requirement for anti-periplanar E2 elimination |
| `M4-W14-GrunwaldWinsteinSolventScale` | `OrganicAndInorganic/GrunwaldWinsteinSolventScale.lean` | 15 | Grunwald-Winstein solvolysis correlation and solvent ionising power |
| `M4-W14-BellEvansPolanyiRelation` | `OrganicAndInorganic/BellEvansPolanyiRelation.lean` | 15 | Bell-Evans-Polanyi local linear free-energy relation |
| `M4-W14-RadicalHalogenationSelectivity` | `OrganicAndInorganic/RadicalHalogenationSelectivity.lean` | 15 | Radical halogenation selectivity and the Hammond postulate |
| `M4-W14-ChelateEffect` | `OrganicAndInorganic/ChelateEffect.lean` | 15 | Chelate and macrocyclic effects as translational-entropy effects |
| `M4-W14-LigandSubstitutionMechanisms` | `OrganicAndInorganic/LigandSubstitutionMechanisms.lean` | 15 | Ligand substitution mechanisms and the trans effect in square-planar platinum(II) |
| `M4-W15-HundsRulesTermSymbols` | `OrganicAndInorganic/HundsRulesTermSymbols.lean` | 15 | Hund's rules and term symbols from microstate counting |
| `M4-W16-KineticIsotopeEffect` | `OrganicAndInorganic/KineticIsotopeEffect.lean` | 15 | Primary kinetic isotope effects from zero-point energy differences |
| `M4-W16-HSABHardness` | `OrganicAndInorganic/HSABHardness.lean` | 15 | Absolute hardness, electrophilicity and the Parr-Pearson charge-transfer model |
| `M4-W16-WadeMingosClusterRules` | `OrganicAndInorganic/WadeMingosClusterRules.lean` | 15 | Wade-Mingos rules for polyhedral boranes and carboranes |
| `M4-W16-IrvingWilliamsSeries` | `OrganicAndInorganic/IrvingWilliamsSeries.lean` | 15 | Irving-Williams series: the double-humped 3d stability trend |
| `M4-W17-FrontierOrbitalPerturbation` | `OrganicAndInorganic/FrontierOrbitalPerturbation.lean` | 15 | Frontier-orbital perturbation theory: gap, charge and electron-transfer control |
| `M4-W17-JahnTellerTheorem` | `OrganicAndInorganic/JahnTellerTheorem.lean` | 15 | Jahn-Teller theorem: spontaneous symmetry breaking of orbitally degenerate states |
| `M4-W18-CycloadditionSigmatropicRules` | `OrganicAndInorganic/CycloadditionSigmatropicRules.lean` | 15 | Woodward-Hoffmann rules for cycloadditions and sigmatropic shifts |
| `M4-W18-OrganometallicCatalyticCycle` | `OrganicAndInorganic/OrganometallicCatalyticCycle.lean` | 15 | Catalytic-cycle mass balance, turnover frequency and thermodynamic consistency |

*Assumptions.* The annulene ring is planar and rigid with independent electrons, uniform nearest-neighbour coupling and no Jahn–Teller distortion; the closed-form Hückel spectrum is model data with the chemical convention $\beta < 0$, two electrons per spatial orbital, and degeneracy alone not selecting a many-electron configuration. The pericyclic analysis assumes parallel terminal $p_z$ axes, a conrotatory $C_2$ axis in the molecular plane and a disrotatory mirror plane perpendicular to it, each bisecting the forming or breaking bond; positive terminal overlap defines bonding, thermal selection uses the HOMO, and the photochemical case promotes one electron to the next orbital. Crystal field: an ideal field splits the five $d$ orbitals into a triply and a doubly degenerate set; the octahedral and tetrahedral splitting parameters are independent; the shell holds at most ten electrons, electrons fill distinct orbitals within a degenerate set before pairing, and each pair costs the same in either spin configuration. The 18-electron count uses a ligand model in which each ligand donates two electrons and the metal contributes its $d$ electrons.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into `ChemPaperLib/`; the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../catalog/README.md)). Future depth beyond Version 1 is tracked in [`ROADMAP.md`](../ROADMAP.md).

---

### `AnalyticalChemistry` — 25 proved entries, 403 theorems, 0 remaining catalog


| Entry | Module | Theorems | Content |
|---|---|---|---|
| `M3-AcidBase` | `AnalyticalChemistry/AcidBase.lean` | 25 | Monoprotic charge balance and monotone titration curves under the full charge balance; Van Slyke buffer capacity for the acid pair, with its unique maximum at $\mathrm{pH} = \mathrm{p}K_a$. The full aqueous capacity is positive, but its derivative at that point is not generally zero and it diverges at both ends |
| `M3-BeerLambert` | `AnalyticalChemistry/BeerLambert.lean` | 12 | Multi-component absorbance additivity, full-rank identifiability of concentration inversion, operator-norm perturbation bounds, Gauss–Markov optimality of least-squares calibration |
| `M3-Chromatography` | `AnalyticalChemistry/Chromatography.lean` | 18 | van Deemter plate height with unique minimum $A + 2\sqrt{BC}$ at $u_{\mathrm{opt}} = \sqrt{B/C}$; Purnell resolution monotonicity |
| `M4-W1-SolubilityProductPrecipitation` | `AnalyticalChemistry/SolubilityProductPrecipitation.lean` | 22 | Solubility-product equilibria, common-ion convexity and selective precipitation criteria |
| `M4-W3-UncertaintyPropagation` | `AnalyticalChemistry/UncertaintyPropagation.lean` | 15 | First-order uncertainty propagation: the derived variance as a sum of squared partial-derivative terms, monotone in the input uncertainties, with product and quotient relative-error forms |
| `M4-W6-ConductometricTitration` | `AnalyticalChemistry/ConductometricTitration.lean` | 15 | Conductometric titration and breakpoint identification |
| `M4-W6-DetectionLimitsFiguresOfMerit` | `AnalyticalChemistry/DetectionLimitsFiguresOfMerit.lean` | 15 | Detection limits and figures of merit for a linear calibration |
| `M4-W6-KineticMethodsOfAnalysis` | `AnalyticalChemistry/KineticMethodsOfAnalysis.lean` | 15 | Kinetic methods of analysis: initial-rate and fixed-time determinations |
| `M4-W7-QualityControlCharts` | `AnalyticalChemistry/QualityControlCharts.lean` | 15 | Statistical quality control charts for analytical measurement |
| `M4-W7-RedoxIndicatorTransition` | `AnalyticalChemistry/RedoxIndicatorTransition.lean` | 15 | Redox indicator transition ranges and end-point detection |
| `M4-W10-MethodValidationStatistics` | `AnalyticalChemistry/MethodValidationStatistics.lean` | 15 | Statistical comparison of analytical methods: bias, precision and outliers |
| `M4-W10-PhotometricErrorPropagation` | `AnalyticalChemistry/PhotometricErrorPropagation.lean` | 15 | Photometric error propagation and the optimum transmittance |
| `M4-W10-StandardAdditionAndInternalStandard` | `AnalyticalChemistry/StandardAdditionAndInternalStandard.lean` | 15 | Standard addition and internal standardization |
| `M4-W10-WeightedCalibrationRegression` | `AnalyticalChemistry/WeightedCalibrationRegression.lean` | 15 | Weighted least squares for heteroscedastic calibration |
| `M4-W11-ComplexometricAndRedoxTitration` | `AnalyticalChemistry/ComplexometricAndRedoxTitration.lean` | 15 | Complexometric and redox titration feasibility |
| `M4-W11-IonSelectiveElectrodeSelectivity` | `AnalyticalChemistry/IonSelectiveElectrodeSelectivity.lean` | 15 | Ion-selective electrode response and Nikolsky-Eisenman selectivity |
| `M4-W11-SolventExtractionDistribution` | `AnalyticalChemistry/SolventExtractionDistribution.lean` | 15 | Solvent extraction, distribution ratios and multiple-stage extraction |
| `M4-W11-IsotopeDilutionMassSpectrometry` | `AnalyticalChemistry/IsotopeDilutionMassSpectrometry.lean` | 15 | Isotope dilution mass spectrometry and optimum blend isotope ratio |
| `M4-W11-SignalAveragingAndFiltering` | `AnalyticalChemistry/SignalAveragingAndFiltering.lean` | 15 | Signal averaging, filtering and the matched filter |
| `M4-W11-CoulometricAnalysis` | `AnalyticalChemistry/CoulometricAnalysis.lean` | 15 | Coulometric analysis and Faraday's law |
| `M4-W15-PolyproticSpeciationAndTitration` | `AnalyticalChemistry/PolyproticSpeciationAndTitration.lean` | 15 | Polyprotic acid speciation, charge balance and titration curves |
| `M4-W15-IsotopePatternMassSpectrometry` | `AnalyticalChemistry/IsotopePatternMassSpectrometry.lean` | 15 | Isotope patterns in mass spectrometry |
| `M4-W16-FourierTransformInstrumentation` | `AnalyticalChemistry/FourierTransformInstrumentation.lean` | 15 | Fourier-transform instrumentation: sampling, resolution and apodization |
| `M4-W16-PrincipalComponentCalibration` | `AnalyticalChemistry/PrincipalComponentCalibration.lean` | 15 | Principal-component calibration and low-rank approximation |
| `M5-W24-ActivityCoefficientsDebyeHuckel` | `AnalyticalChemistry/ActivityCoefficientsDebyeHuckel.lean` | 26 | Extended Debye-Huckel finite-ion-size activity corrections |

*Assumptions.* Concentrations stand for activities in an ideal dilute solution on a fixed standard scale; the analytical acid concentration is held constant as pH varies, so no titrant dilution is modelled, and the charge balance includes free hydrogen. Beer–Lambert assumes no interaction, fluorescence or scattering, with strictly positive path length. Chromatography assumes $A \ge 0$, $B, C > 0$ and $u > 0$.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into `ChemPaperLib/`; the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../catalog/README.md)). Future depth beyond Version 1 is tracked in [`ROADMAP.md`](../ROADMAP.md).

### `Biochemistry` — 26 proved entries, 402 theorems, 0 remaining catalog


| Entry | Module | Theorems | Content |
|---|---|---|---|
| `M2-FluxCone` | `Biochemistry/FluxCone.lean` | 10 | Pointed irreversible steady-state flux cones, support-minimal elementary flux modes, uniqueness up to positive scaling, equivalence with extreme rays, conic-span decomposition, reversible splitting |
| `M2-FBA` | `Biochemistry/FBA.lean` | 10 | Bounded steady-state flux polytope compactness, primal attainment, weak and strong LP duality, complementary slackness, conserved metabolite pool invariants and species upper bounds |
| `M3-QSSA` | `Biochemistry/QSSA.lean` | 24 | Michaelis–Menten conservation, and Segel–Slemrod non-asymptotic error bounds for the quasi-steady-state approximation: an interval comparison estimate on the deviation from the complex nullcline bounds transient and forced components without taking a singular limit |
| `M4-W1-HaldaneRelationReversibleKinetics` | `Biochemistry/HaldaneRelationReversibleKinetics.lean` | 22 | Reversible enzyme kinetics, detailed balance and the Haldane relation |
| `M4-W3-TwoStateProteinFolding` | `Biochemistry/TwoStateProteinFolding.lean` | 15 | Two-state folding: the folded fraction from the equilibrium constant, decreasing in folding free energy and denaturant with a midpoint at zero free energy, and a van 't Hoff slope that equals the calorimetric enthalpy |
| `M4-W6-DegreeOfReductionBalance` | `Biochemistry/DegreeOfReductionBalance.lean` | 15 | Degree of reduction and theoretical biomass yields |
| `M4-W6-OsmoticVirial` | `Biochemistry/OsmoticVirial.lean` | 15 | Osmotic virial expansion for protein solutions |
| `M4-W7-ProteinChargeIsoelectricPoint` | `Biochemistry/ProteinChargeIsoelectricPoint.lean` | 15 | Net protein charge, buffering and the isoelectric point |
| `M4-W6-ScatchardAnalysis` | `Biochemistry/ScatchardAnalysis.lean` | 15 | Scatchard transformation and its statistical limitations |
| `M4-W11-ProteinLigandBindingAdair` | `Biochemistry/ProteinLigandBindingAdair.lean` | 15 | Binding polynomials, Adair equation and the Hill coefficient |
| `M4-W11-EnergyChargeCoupling` | `Biochemistry/EnergyChargeCoupling.lean` | 15 | Adenylate energy charge and thermodynamic coupling |
| `M4-W11-NucleicAcidMelting` | `Biochemistry/NucleicAcidMelting.lean` | 15 | Nucleic acid melting, nearest-neighbour additivity and hybridisation |
| `M4-W11-ProtonMotiveForce` | `Biochemistry/ProtonMotiveForce.lean` | 15 | Chemiosmotic coupling and the proton motive force |
| `M4-W11-SequenceAlignmentOptimality` | `Biochemistry/SequenceAlignmentOptimality.lean` | 15 | Optimality of dynamic programming for sequence alignment |
| `M4-W11-EnzymeTemperatureOptimum` | `Biochemistry/EnzymeTemperatureOptimum.lean` | 15 | Enzyme temperature optima from Arrhenius activation and thermal inactivation |
| `M4-W11-PhotosyntheticQuantumRequirement` | `Biochemistry/PhotosyntheticQuantumRequirement.lean` | 15 | Z-scheme stoichiometry and the thermodynamic photon requirement of photosynthesis |
| `M4-W11-PHRateProfile` | `Biochemistry/PHRateProfile.lean` | 15 | pH-rate profiles and active-site ionisation |
| `M4-W15-AllostericMWCModel` | `Biochemistry/AllostericMWCModel.lean` | 15 | The Monod-Wyman-Changeux two-state allosteric model |
| `M4-W15-MetabolicControlAnalysis` | `Biochemistry/MetabolicControlAnalysis.lean` | 15 | Metabolic control analysis: summation and connectivity theorems |
| `M4-W15-MembranePotentialGHK` | `Biochemistry/MembranePotentialGHK.lean` | 15 | Electrochemical potentials and the Goldman-Hodgkin-Katz equation |
| `M4-W15-ZeroOrderUltrasensitivity` | `Biochemistry/ZeroOrderUltrasensitivity.lean` | 15 | Zero-order ultrasensitivity in covalent modification cycles |
| `M4-W15-WymanLinkage` | `Biochemistry/WymanLinkage.lean` | 15 | Wyman linkage relations between ligand and effector binding |
| `M4-W15-KineticProofreading` | `Biochemistry/KineticProofreading.lean` | 15 | Kinetic proofreading and the energetic cost of fidelity |
| `M4-W16-BisubstrateKinetics` | `Biochemistry/BisubstrateKinetics.lean` | 15 | Bisubstrate kinetics and mechanism discrimination |
| `M4-W16-PathwayThermodynamicFeasibility` | `Biochemistry/PathwayThermodynamicFeasibility.lean` | 15 | Thermodynamic feasibility of steady-state pathway fluxes |
| `M5-W28-EnzymeInhibitionKinetics` | `Biochemistry/EnzymeInhibitionKinetics.lean` | 21 | Uncompetitive, mixed enzyme inhibition and Dixon-plot diagnostics |

*Assumptions.* Steady-state flux analysis assumes a fixed stoichiometric matrix with finite flux bounds; irreversibility is what makes the flux cone pointed (salient), and thermodynamic loop-law filtering remains open. QSSA carries explicit rate and initial-condition positivity with no assumption of a small parameter.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into `ChemPaperLib/`; the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../catalog/README.md)). Future depth beyond Version 1 is tracked in [`ROADMAP.md`](../ROADMAP.md).

### `NuclearAndRadiochemistry` — 21 proved entries, 326 theorems, 0 remaining catalog


| Entry | Module | Theorems | Content |
|---|---|---|---|
| `M3-DecayChains` | `NuclearAndRadiochemistry/DecayChains.lean` | 23 | Explicit Bateman solutions for a parent, one radioactive daughter and the stable terminal daughter (distinct and equal rate cases), non-negativity, total-nuclide conservation for the serial chain, daughter peak and activity-ratio results, transient and secular equilibrium limits |
| `M3-IsotopeAndStability` | `NuclearAndRadiochemistry/IsotopeAndStability.lean` | 18 | Bethe–Weizsäcker isobaric mass as a strictly convex quadratic in $Z$ with a unique most-stable charge; Rayleigh fractionation $R/R_0 = f^{\alpha-1}$ with sign-governed monotonicity; harmonic zero-point kinetic isotope effect $k_H/k_D > 1$ with high-temperature limit $\omega_H/\omega_D$ |
| `M4-W2-RadiocarbonDating` | `NuclearAndRadiochemistry/RadiocarbonDating.lean` | 15 | Radiocarbon activity decay, age recovered as the mean life times a log activity-ratio with the half-life special case, the calibration-curve plateau that breaks injectivity, and linear propagation of age uncertainty |
| `M4-W7-PositronAnnihilationPairProduction` | `NuclearAndRadiochemistry/PositronAnnihilationPairProduction.lean` | 15 | Positron annihilation and pair production thresholds |
| `M4-W7-RadiationAttenuation` | `NuclearAndRadiochemistry/RadiationAttenuation.lean` | 15 | Exponential attenuation, half-value layers and mean free path |
| `M4-W7-RadiationDoseShielding` | `NuclearAndRadiochemistry/RadiationDoseShielding.lean` | 15 | Radiation dose quantities and shielding estimators |
| `M4-W7-RadiochemicalYield` | `NuclearAndRadiochemistry/RadiochemicalYield.lean` | 15 | Radiochemical yield, carrier and specific activity |
| `M4-W13-BetaDecayEnergetics` | `NuclearAndRadiochemistry/BetaDecayEnergetics.lean` | 15 | Beta-decay energetics and the competition with electron capture |
| `M4-W13-ComptonScatteringKinematics` | `NuclearAndRadiochemistry/ComptonScatteringKinematics.lean` | 15 | Compton scattering kinematics and energy transfer |
| `M4-W13-NuclearFissionEnergetics` | `NuclearAndRadiochemistry/NuclearFissionEnergetics.lean` | 15 | Fission energetics and the fissility parameter |
| `M4-W13-RadioactiveCountingStatistics` | `NuclearAndRadiochemistry/RadioactiveCountingStatistics.lean` | 15 | Counting statistics and dead-time models in radioactivity measurement |
| `M4-W4-ReactionQValueThreshold` | `NuclearAndRadiochemistry/ReactionQValueThreshold.lean` | 15 | Reaction Q values, thresholds and centre-of-mass energy |
| `M4-W14-NeutronActivationAnalysis` | `NuclearAndRadiochemistry/NeutronActivationAnalysis.lean` | 15 | Neutron activation analysis and saturation factors |
| `M4-W14-IsochronDating` | `NuclearAndRadiochemistry/IsochronDating.lean` | 15 | Isochron dating and age extraction from isotope ratios |
| `M4-W14-DecayHeat` | `NuclearAndRadiochemistry/DecayHeat.lean` | 15 | Decay heat after shutdown and the Way-Wigner approximation |
| `M4-W14-FissionProductYields` | `NuclearAndRadiochemistry/FissionProductYields.lean` | 15 | Fission product yields: normalisation and mass distribution |
| `M4-W15-BetheWeizsackerMassFormula` | `NuclearAndRadiochemistry/BetheWeizsackerMassFormula.lean` | 15 | The Bethe-Weizsacker semi-empirical mass formula and beta stability |
| `M4-W18-AlphaDecayGamowTheory` | `NuclearAndRadiochemistry/AlphaDecayGamowTheory.lean` | 15 | Alpha decay and the Gamow tunnelling theory |
| `M4-W18-DeuteronBoundState` | `NuclearAndRadiochemistry/DeuteronBoundState.lean` | 15 | The deuteron as a square-well bound state |
| `M4-W18-NuclearShellModel` | `NuclearAndRadiochemistry/NuclearShellModel.lean` | 15 | Nuclear shell model and the magic numbers |
| `M4-W18-MossbauerRecoilFreeFraction` | `NuclearAndRadiochemistry/MossbauerRecoilFreeFraction.lean` | 15 | Recoil energy and the Mossbauer recoilless fraction |

*Assumptions.* Each decay is first-order with a constant positive rate and produces exactly one nucleus of the next species; the chain is closed, with no activation or external source. The mass formula is the smooth spherical liquid drop with pairing deliberately omitted. The uniqueness statements quantify over real $Z$, where the minimizer is unique; an accompanying integer result locates the integral minimum at the floor or ceiling of that charge, so adjacent integers may tie. Rayleigh fractionation assumes instantaneous equilibrium and a constant positive fractionation factor. The KIE result uses the full single-mode harmonic partition function including zero-point energy, with spectator modes cancelling.

*Remaining catalog targets.* **None.** The three remaining Version 1 targets in this domain—one-group neutron diffusion and criticality, point kinetics with delayed neutrons and the inhour equation, and isotope separation factors and cascade enrichment—concern nuclear reactor criticality and isotope-cascade enrichment. They are marked **out of scope** for the open chemistry foundation catalog, which is why [`catalog/domains/NuclearAndRadiochemistry.yaml`](../catalog/domains/NuclearAndRadiochemistry.yaml) carries no active entries. With that the Version 1 catalog is closed across all 20 domains (see [`catalog/README.md`](../catalog/README.md)).

### `ComputationalChemistry` — 27 proved entries, 395 theorems, 0 remaining catalog


| Entry | Module | Theorems | Content |
|---|---|---|---|
| `M3-Equivariance` | `ComputationalChemistry/Equivariance.lean` | 7 | For a translation- and $O(3)$-invariant potential energy surface, the conservative force field is $O(3)$-equivariant with zero net force $\sum_i F_i = 0$ and zero net torque $\sum_i r_i \times F_i = 0$ |
| `M3-MolecularDynamics` | `ComputationalChemistry/MolecularDynamics.lean` | 13 | Velocity Verlet kick–drift–kick factorization: exact time reversal, symplecticity $D\Phi^\top J D\Phi = J$, unit Jacobian (Liouville volume preservation), and—for the harmonic oscillator under the step-size condition $h^2 k < 4m$—a conserved shadow energy with an all-time bounded energy error |
| `M4-W2-ConformationalAveraging` | `ComputationalChemistry/ConformationalAveraging.lean` | 15 | Boltzmann conformational weights that are positive and normalized, bounds on ensemble averages and the partition function, free-energy bounds and additive behaviour under a uniform energy shift, and decay of high-energy contributions |
| `M4-W6-MolecularMechanicsForceField` | `ComputationalChemistry/MolecularMechanicsForceField.lean` | 15 | Molecular-mechanics force fields and bonded topology |
| `M4-W9-PopulationAnalysis` | `ComputationalChemistry/PopulationAnalysis.lean` | 15 | Population analysis and charge partitioning |
| `M4-W12-GeometryOptimization` | `ComputationalChemistry/GeometryOptimization.lean` | 15 | Potential-energy-surface optimisation and Hessian classification |
| `M4-W12-NormalModesThermochemistry` | `ComputationalChemistry/NormalModesThermochemistry.lean` | 15 | Normal modes, zero-point energy and harmonic thermochemistry |
| `M4-W12-MetropolisMonteCarlo` | `ComputationalChemistry/MetropolisMonteCarlo.lean` | 15 | Metropolis Monte Carlo sampling and detailed balance |
| `M4-W12-KernelMachineLearningPotentials` | `ComputationalChemistry/KernelMachineLearningPotentials.lean` | 15 | Kernel regression and machine-learned potential-energy surfaces |
| `M4-W12-ImplicitSolvationContinuum` | `ComputationalChemistry/ImplicitSolvationContinuum.lean` | 15 | Continuum implicit solvation: Born and generalised Born models |
| `M4-W12-GraphCanonicalization` | `ComputationalChemistry/GraphCanonicalization.lean` | 15 | Molecular graph canonicalisation and colour refinement |
| `M4-W12-DistanceGeometryEmbedding` | `ComputationalChemistry/DistanceGeometryEmbedding.lean` | 15 | Distance geometry and bound smoothing for conformer generation |
| `M4-W12-BasisSetSuperpositionError` | `ComputationalChemistry/BasisSetSuperpositionError.lean` | 15 | Basis-set superposition error and counterpoise correction |
| `M4-W12-NudgedElasticBand` | `ComputationalChemistry/NudgedElasticBand.lean` | 15 | Nudged elastic band and climbing-image transition-state search |
| `M4-W12-QMMMEnergyPartitioning` | `ComputationalChemistry/QMMMEnergyPartitioning.lean` | 15 | Quantum-mechanics/molecular-mechanics energy partitioning |
| `M4-W15-GaussianIntegrals` | `ComputationalChemistry/GaussianIntegrals.lean` | 15 | Gaussian basis functions and analytic integral evaluation |
| `M4-W17-HartreeFockSCF` | `ComputationalChemistry/HartreeFockSCF.lean` | 15 | Hartree-Fock theory and the Roothaan-Hall self-consistent field equations |
| `M4-W17-ConfigurationInteraction` | `ComputationalChemistry/ConfigurationInteraction.lean` | 15 | Configuration interaction and the variational determinant expansion |
| `M4-W17-MollerPlessetPerturbation` | `ComputationalChemistry/MollerPlessetPerturbation.lean` | 15 | Second-order Moller-Plesset perturbation theory |
| `M4-W17-CoupledClusterExponential` | `ComputationalChemistry/CoupledClusterExponential.lean` | 15 | Coupled-cluster theory and the exponential ansatz |
| `M4-W17-KohnShamDensityFunctional` | `ComputationalChemistry/KohnShamDensityFunctional.lean` | 15 | Kohn-Sham density functional theory and Janak's theorem |
| `M4-W17-AlchemicalFreeEnergy` | `ComputationalChemistry/AlchemicalFreeEnergy.lean` | 15 | Alchemical free-energy estimators: perturbation, integration and Jarzynski |
| `M4-W17-UmbrellaSamplingWHAM` | `ComputationalChemistry/UmbrellaSamplingWHAM.lean` | 15 | Umbrella sampling, weighted histogram analysis and optimal reweighting |
| `M4-W17-PeriodicBoundaryEwald` | `ComputationalChemistry/PeriodicBoundaryEwald.lean` | 15 | Periodic boundary conditions and Ewald summation |
| `M4-W17-ThermostatsAndBarostats` | `ComputationalChemistry/ThermostatsAndBarostats.lean` | 15 | Thermostats, barostats and canonical sampling |
| `M4-W17-VariationalQuantumMonteCarlo` | `ComputationalChemistry/VariationalQuantumMonteCarlo.lean` | 15 | Variational and diffusion quantum Monte Carlo |
| `M4-W17-TensorNetworkDMRG` | `ComputationalChemistry/TensorNetworkDMRG.lean` | 15 | Matrix product states and the density matrix renormalisation group |

*Assumptions.* Equivariance requires differentiability of the surface and its invariance under the full Euclidean group. Molecular dynamics uses the standard separable Hamiltonian with per-particle masses subject to a positivity structure, and the symplecticity statement is about the map, not a numerical trajectory on a finite grid.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into `ChemPaperLib/`; the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../catalog/README.md)). Future depth beyond Version 1 is tracked in [`ROADMAP.md`](../ROADMAP.md).

---

## 4. Materials, Interfaces & Applied Chemistry

### `SurfaceAndCatalysis` — 23 proved entries, 376 theorems, 0 remaining catalog


| Entry | Module | Theorems | Content |
|---|---|---|---|
| `M1-Simplex` | `SurfaceAndCatalysis/Simplex.lean` | 5 | Positive-orthant and closed/open simplex coordinate equivalences; site-conservation identities $\sum_i \theta_i + \theta_* = 1$ |
| `M1-A2` | `Papers/FrumkinMultistationarity` | 11 | Non-mass-action Frumkin/Temkin lateral-interaction networks: monostability characterization, global convergence, two-intermediate Jacobian derivation, cycle affinity $\log 9 + \eta$, monostability threshold $a \le 4$, a certified window of $\eta$ with exactly three steady states for $a > 4$ (two stable nodes around a saddle, with nondegenerate saddle-node bifurcations at the window ends), and an explicit $a = 6, \eta = 0$ witness |
| `M4-W1-LangmuirIsotherm` | `SurfaceAndCatalysis/LangmuirIsotherm.lean` | 24 | Langmuir isotherm, its concavity, the Lineweaver–Burk linearization and capacity recovery |
| `M4-W3-CompetitiveLangmuir` | `SurfaceAndCatalysis/CompetitiveLangmuir.lean` | 15 | Competitive Langmuir adsorption of two species from the site balance, coverages monotone in a species' own pressure and decreasing in its competitor, and separation selectivity expressed through the Henry ratio |
| `M4-W5-ArrheniusLaw` | `SurfaceAndCatalysis/ArrheniusLaw.lean` | 15 | Apparent catalytic activation energy and temperature sensitivity ratios |
| `M4-W8-AdsorptionRelaxation` | `SurfaceAndCatalysis/AdsorptionRelaxation.lean` | 15 | Adsorption-desorption relaxation kinetics |
| `M4-W8-AdsorptionVanHoff` | `SurfaceAndCatalysis/AdsorptionVanHoff.lean` | 15 | van 't Hoff temperature dependence of adsorption equilibrium |
| `M4-W10-CatalyticCycle` | `SurfaceAndCatalysis/CatalyticCycle.lean` | 15 | Steady-state catalytic cycles and detailed balance |
| `M4-W8-Deactivation` | `SurfaceAndCatalysis/Deactivation.lean` | 15 | First-order catalyst deactivation and time on stream |
| `M4-W10-EleyRideal` | `SurfaceAndCatalysis/EleyRideal.lean` | 15 | Eley-Rideal kinetics between adsorbed and gas-phase species |
| `M4-W10-LangmuirHinshelwood` | `SurfaceAndCatalysis/LangmuirHinshelwood.lean` | 15 | Langmuir-Hinshelwood bimolecular surface kinetics |
| `M4-W8-SiteBlocking` | `SurfaceAndCatalysis/SiteBlocking.lean` | 15 | Site blocking by poisons and promoters |
| `M4-W15-DissociativeAdsorption` | `SurfaceAndCatalysis/DissociativeAdsorption.lean` | 15 | Dissociative Langmuir adsorption of diatomic molecules |
| `M4-W15-TemkinIsotherm` | `SurfaceAndCatalysis/TemkinIsotherm.lean` | 15 | Temkin isotherm for energetically heterogeneous surfaces |
| `M4-W15-MarsVanKrevelen` | `SurfaceAndCatalysis/MarsVanKrevelen.lean` | 15 | Mars-van Krevelen lattice-oxygen redox kinetics |
| `M4-W15-MetalDispersion` | `SurfaceAndCatalysis/MetalDispersion.lean` | 15 | Metal dispersion and crystallite size |
| `M4-W16-BETIsotherm` | `SurfaceAndCatalysis/BETIsotherm.lean` | 15 | BET multilayer adsorption and monolayer capacity |
| `M4-W16-FowlerGuggenheim` | `SurfaceAndCatalysis/FowlerGuggenheim.lean` | 15 | Fowler-Guggenheim mean-field lattice-gas isotherm |
| `M4-W16-EyringTST` | `SurfaceAndCatalysis/EyringTST.lean` | 15 | Eyring transition-state theory rate expression |
| `M5-W21-BellEvansPolanyi` | `SurfaceAndCatalysis/BellEvansPolanyi.lean` | 16 | Bell-Evans-Polanyi linear free-energy relation |
| `M5-W23-SurfaceDiffusion` | `SurfaceAndCatalysis/SurfaceDiffusion.lean` | 19 | Surface diffusion as a random walk |
| `M5-W25-ThermalDesorption` | `SurfaceAndCatalysis/ThermalDesorption.lean` | 39 | Thermal desorption peak analysis |
| `M5-W31-SabatierOptimum` | `SurfaceAndCatalysis/SabatierOptimum.lean` | 22 | Sabatier optimum for a two-step catalytic cycle |

*Assumptions.* Mean-field lateral interactions with a symmetric interaction matrix; site conservation holds exactly, so the state space is a simplex rather than the positive orthant. The three-steady-state window is an interval statement about a fold function, with the middle branch a saddle and the outer two stable nodes—bistability, not tristability—and it is not a numeric approximation. The convergence statements concern the steady-state current, not a quantity constant along each trajectory.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into `ChemPaperLib/`; the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../catalog/README.md)). Future depth beyond Version 1 is tracked in [`ROADMAP.md`](../ROADMAP.md).

### `Electrochemistry` — 27 proved entries (+ 1 `statement_audited`), 760 theorems, 0 remaining catalog


| Entry | Module | Theorems | Content |
|---|---|---|---|
| `M1-ButlerVolmer` | `Electrochemistry/ButlerVolmer.lean` | 4 | Potential-coupled elementary electron-transfer rates, positivity, thermodynamic ratio identities |
| `M3-Marcus` | `Electrochemistry/Marcus.lean` | 25 | Diabatic parabolas with equal force constant, reorganization energy $\lambda$, crossing-point barrier $\Delta G^\ddagger = \frac{(\lambda + \Delta G^\circ)^2}{4\lambda}$, inverted-region monotonicity, and the cross relation (Marcus, Rev. Mod. Phys. 65 (1993) 599–610) |
| `M1-A1` | `Papers/ElectrocatalysisHER_OER` | 8 | Volmer–Heyrovsky–Tafel HER and four-step OER surface networks: 2D-to-1D reduction, unique NESS with exponential convergence, and—for nonzero overpotential and a thermodynamically consistent parameter set—nonzero current with positive entropy production; a zero-current non-Wegscheider counterexample; polarization strict monotonicity for HER; OER monotonicity, or negative differential conductance, depending on whether transfer coefficients lie in $[0,1]$ |
| `M4-A4` | `Papers/ElectrocatalysisScalingWall` | 21 | Thermodynamic scaling wall for the four-electron OER/ORR cycle: the linear scaling relation plus cycle closure pin two disjoint pairs of step energies, their means bound the limiting step and hence the theoretical overpotential, an explicit family attains the bound, and the wall vanishes exactly at a critical scaling intercept |
| `CMP-NernstPlanckEquilibrium` | `ComparatorChallenges/NernstPlanckEquilibrium.lean` | — | `statement_audited`. For one species in a one-dimensional cell, the zero-flux ODE implies the Boltzmann profile $c(x) = c(0)\,e^{-\kappa z(\phi(x)-\phi(0))}$; 2 audited declarations, one general target and one witness |
| `M4-W1-NernstEquation` | `Electrochemistry/NernstEquation.lean` | 22 | Nernst equation, its relation to the equilibrium constant, and Gibbs temperature–pressure coefficients |
| `M4-W3-TafelKinetics` | `Electrochemistry/TafelKinetics.lean` | 15 | Tafel asymptotics of electrode kinetics: the net anodic current as a forward-scaled current with a negligible reverse branch, an affine Tafel log whose slope is set by the transfer coefficient, and a constant decade shift of the Tafel line |
| `Electrochemistry-TafelIdentifiability` | `Electrochemistry/TafelIdentifiability/` | 239 | Mechanistic non-uniqueness of Tafel slopes: the local Tafel slope as a decade voltage over an apparent transfer coefficient, an explicit assumption ledger across five kinetic model families, identifiability-breaking observables and evidence bounds, with a bilingual survey |
| `Conjecture-ElectrocatalysisGlobalLimits` | `Conjectures/ElectrocatalysisGlobalLimits` | 51 | Strict global kinetic–thermodynamic limits in nonequilibrium multi-step electrocatalysis |
| `M4-W5-ElectrochemicalPotential` | `Electrochemistry/ElectrochemicalPotential.lean` | 15 | Electrochemical potential and phase equilibria |
| `M4-W6-CellEfficiency` | `Electrochemistry/CellEfficiency.lean` | 15 | Voltage, faradaic and energy efficiency of electrochemical cells |
| `M4-W6-FaradayLaws` | `Electrochemistry/FaradayLaws.lean` | 15 | Faraday's laws of electrolysis |
| `M4-W9-DebyeHuckelActivity` | `Electrochemistry/DebyeHuckelActivity.lean` | 15 | Debye-Huckel activity coefficients and ionic strength |
| `M4-W12-OverpotentialDecomposition` | `Electrochemistry/OverpotentialDecomposition.lean` | 15 | Decomposition of cell overpotential |
| `M4-W12-BatteryThermodynamics` | `Electrochemistry/BatteryThermodynamics.lean` | 15 | Open-circuit voltage and entropy of electrochemical cells |
| `M4-W12-CorrosionMixedPotential` | `Electrochemistry/CorrosionMixedPotential.lean` | 15 | Mixed-potential theory of corrosion |
| `M4-W16-RandlesSevcik` | `Electrochemistry/RandlesSevcik.lean` | 15 | Randles-Sevcik peak current for reversible voltammetry |
| `M5-W19-NernstPlanck` | `Electrochemistry/NernstPlanck.lean` | 24 | Nernst-Planck transport and transport numbers |
| `M5-W19-GouyChapman` | `Electrochemistry/GouyChapman.lean` | 23 | Gouy-Chapman diffuse layer and Grahame equation |
| `M5-W22-DonnanEquilibrium` | `Electrochemistry/DonnanEquilibrium.lean` | 21 | Donnan membrane equilibrium |
| `M5-W24-KohlrauschConductivity` | `Electrochemistry/KohlrauschConductivity.lean` | 18 | Kohlrausch law and the Debye-Huckel-Onsager limiting law |
| `M5-W24-WarburgImpedance` | `Electrochemistry/WarburgImpedance.lean` | 20 | Warburg impedance of semi-infinite diffusion |
| `M5-W26-LimitingCurrent` | `Electrochemistry/LimitingCurrent.lean` | 25 | Diffusion-limited current and the mass-transfer coefficient |
| `M5-W28-LiquidJunction` | `Electrochemistry/LiquidJunction.lean` | 27 | Liquid junction potential and the Henderson approximation |
| `M5-W30-PorousElectrodeImpedance` | `Electrochemistry/PorousElectrodeImpedance.lean` | 29 | de Levie transmission-line impedance of porous electrodes |
| `M5-W33-CottrellResponse` | `Electrochemistry/CottrellResponse.lean` | 23 | Cottrell current for a potential step |
| `M5-W33-RotatingDisk` | `Electrochemistry/RotatingDisk.lean` | 23 | Rotating disk electrode and the Levich equation |
| `M5-W37-SandEquation` | `Electrochemistry/SandEquation.lean` | 22 | Sand equation for chronopotentiometry |

*Assumptions.* Marcus uses the zero-coupling diabatic approximation with a common positive force constant and an arithmetic-mean reorganization energy; the cross relation additionally assumes a geometric-mean prefactor. HER assumes an inward-flux rate condition and site conservation; the nonzero-current result additionally assumes $\eta \ne 0$ and `p.ThermodynamicallyConsistent`. OER assumes positive rate constants on the four-step cycle, with the monotonicity dichotomy controlled by the transfer coefficients $\alpha_i$. The scaling-wall suite assumes the linear relation $\Delta G_{\mathrm{OOH}} = \Delta G_{\mathrm{OH}} + c$ along the four-electron cycle at equilibrium potential $U$; its bounds concern limiting-step energies and theoretical overpotentials, and a parameter family attains them.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into `ChemPaperLib/`; the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../catalog/README.md)). Future depth beyond Version 1 is tracked in [`ROADMAP.md`](../ROADMAP.md).

### `MaterialsAndSolidState` — 23 proved entries, 413 theorems, 0 remaining catalog

| Entry | Module | Theorems | Content |
|---|---|---|---|
| `M3-Crystallography` | `MaterialsAndSolidState/Crystallography.lean` | 9 | Reciprocal lattice biorthogonality, the Laue condition and Bragg diffraction geometry |
| `M3-BandTheory` | `MaterialsAndSolidState/BandTheory.lean` | 16 | One-dimensional tight-binding dispersion, group velocity, effective mass and the SSH Peierls gap |
| `M4-W2-CrystalPacking` | `MaterialsAndSolidState/CrystalPacking.lean` | 15 | Atomic packing fractions of the simple-cubic, body-centred-cubic and face-centred-cubic structures from their contact conditions, and the strict ordering simple < body-centred < face-centred < 1 |
| `M4-W5-DulongPetit` | `MaterialsAndSolidState/DulongPetit.lean` | 15 | Dulong-Petit law and its classical limit |
| `M4-W5-LeverRule` | `MaterialsAndSolidState/LeverRule.lean` | 15 | Binary alloy eutectic and proeutectic microconstituent fractions |
| `M4-W10-AvramiKinetics` | `MaterialsAndSolidState/AvramiKinetics.lean` | 15 | Johnson-Mehl-Avrami-Kolmogorov transformation kinetics |
| `M4-W10-BornLandeLattice` | `MaterialsAndSolidState/BornLandeLattice.lean` | 15 | Born-Lande lattice energy and bulk modulus |
| `M4-W13-CurieWeiss` | `MaterialsAndSolidState/CurieWeiss.lean` | 15 | Curie-Weiss law and mean-field ferromagnetism |
| `M4-W9-EinsteinHeatCapacity` | `MaterialsAndSolidState/EinsteinHeatCapacity.lean` | 15 | Einstein model of lattice heat capacity |
| `M4-W13-GriffithFracture` | `MaterialsAndSolidState/GriffithFracture.lean` | 15 | Griffith criterion for brittle fracture |
| `M4-W13-VoigtReussBounds` | `MaterialsAndSolidState/VoigtReussBounds.lean` | 15 | Voigt and Reuss bounds for elastic composites |
| `M4-W17-WulffConstruction` | `MaterialsAndSolidState/WulffConstruction.lean` | 15 | Wulff construction for equilibrium crystal shape |
| `M4-W17-SommerfeldGas` | `MaterialsAndSolidState/SommerfeldGas.lean` | 15 | Sommerfeld free electron gas |
| `M4-W17-BlochTheorem` | `MaterialsAndSolidState/BlochTheorem.lean` | 15 | Bloch theorem for periodic potentials |
| `M5-W20-SolidStateDiffusion` | `MaterialsAndSolidState/SolidStateDiffusion.lean` | 17 | Fick's laws and diffusivity in solids |
| `M5-W23-PointDefects` | `MaterialsAndSolidState/PointDefects.lean` | 20 | Point defect equilibria in crystals |
| `M5-W23-ScheilSolidification` | `MaterialsAndSolidState/ScheilSolidification.lean` | 21 | Scheil solidification and solute segregation |
| `M5-W24-MadelungLattice` | `MaterialsAndSolidState/MadelungLattice.lean` | 23 | Madelung sums and ionic lattice stability |
| `M5-W24-ClassicalNucleation` | `MaterialsAndSolidState/ClassicalNucleation.lean` | 26 | Classical nucleation theory and the critical nucleus |
| `M5-W27-DrudeConductivity` | `MaterialsAndSolidState/DrudeConductivity.lean` | 29 | Drude model and metallic conduction |
| `M5-W33-SemiconductorCarriers` | `MaterialsAndSolidState/SemiconductorCarriers.lean` | 25 | Carrier statistics and the mass-action law in semiconductors |
| `M5-W33-DebyeHeatCapacity` | `MaterialsAndSolidState/DebyeHeatCapacity.lean` | 19 | Debye temperature scaling, monotonicity and sound-velocity bounds in solids |
| `M5-W37-GruneisenExpansion` | `MaterialsAndSolidState/GruneisenExpansion.lean` | 28 | Gruneisen relation between thermal expansion and heat capacity |

*Assumptions.* The rows of a real matrix are the three primitive basis vectors of a periodic lattice in Cartesian coordinates; a physical cell has nonzero determinant and its volume is oriented; the reciprocal basis uses the physicists' convention with a factor of $2\pi$; Miller indices and direct lattice coordinates are integers; plane spacing uses the Euclidean norm on $\mathbb{R}^3$. The Bragg relation describes geometric diffraction with positive wavelength, plane spacing and diffraction order, and omits structure factors, atomic form factors, absorption, superlattices, aperiodic structures and space-group chirality. The chain has one orbital per site, real nearest-neighbour hopping and no interactions or spin–orbit coupling; in the monatomic chain the lattice constant and the hopping are positive, and group velocity and effective mass are read as $E'/\hbar$ and $\hbar^2/E''$ wherever the curvature is nonzero. The SSH chain has two sites per unit cell with alternating real hoppings and a dimerization prescribed independently of lattice energetics; its direct gap compares the two branch energies at the same wave vector.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into `ChemPaperLib/`; the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../catalog/README.md)). Future depth beyond Version 1 is tracked in [`ROADMAP.md`](../ROADMAP.md).

---

### `PolymerAndSoftMatter` — 23 proved entries (+ 2 `statement_audited`), 520 theorems, 0 remaining catalog


| Entry | Module | Theorems | Content |
|---|---|---|---|
| `M3-StepGrowth` | `PolymerAndSoftMatter/StepGrowth.lean` | 30 | Carothers relation, Schulz–Flory distributions with dispersity $Đ = 1 + p$, Flory–Stockmayer gelation threshold $p_c = 1/(f-1)$ with diverging weight-average degree of polymerization, tree-cluster branching model |
| `M3-FloryHuggins` | `PolymerAndSoftMatter/FloryHuggins.lean` | 24 | Incompressible binary lattice mixing free energy, spinodal curve, unique critical consolute point $(\phi_c, \chi_c)$ for degree of polymerization $N \ge 1$ |
| `CMP-FloryHugginsSpinodal` | `ComparatorChallenges/FloryHugginsSpinodal.lean` | — | `statement_audited`. Multi-component Flory–Huggins spinodal criterion: stationarity on the simplex plus a positive-definite Hessian on its tangent space is sufficient for a strict local minimum; 2 audited statements |
| `CONJ-SquareLatticeSAW` | `Conjectures/SquareLatticeSAW.lean` | — | `statement_audited`. Nienhuis scaling conjecture for self-avoiding walks on the square lattice, stated with real exponents and a strong asymptotic form, plus three sanity lemmas on the walk counts at $n = 0, 1, 2$; 4 audited declarations |
| `M4-W1-StokesEinstein` | `PolymerAndSoftMatter/StokesEinstein.lean` | 22 | Einstein relation, Stokes–Einstein diffusivity and three-dimensional mean-square displacement |
| `M4-W2-SedimentationEquilibrium` | `PolymerAndSoftMatter/SedimentationEquilibrium.lean` | 15 | The barometric sedimentation concentration profile and how its scale height depends on buoyant mass and temperature, the vanishing drift–diffusion flux at equilibrium, and the discrete free-energy-minimum characterization |
| `M4-W10-OsmoticVirial` | `PolymerAndSoftMatter/OsmoticVirial.lean` | 15 | Osmotic pressure and second virial coefficient of polymer solutions |
| `M4-W10-SmoluchowskiCoagulation` | `PolymerAndSoftMatter/SmoluchowskiCoagulation.lean` | 15 | Smoluchowski coagulation of Brownian particles |
| `M4-W10-WettingCapillarity` | `PolymerAndSoftMatter/WettingCapillarity.lean` | 15 | Young equation and capillary pressure |
| `M4-W9-FreelyJointedChain` | `PolymerAndSoftMatter/FreelyJointedChain.lean` | 15 | Freely jointed chain statistics |
| `M4-W16-MaierSaupeNematic` | `PolymerAndSoftMatter/MaierSaupeNematic.lean` | 15 | Maier-Saupe theory of the nematic transition |
| `M5-W19-GaussianChainSpring` | `PolymerAndSoftMatter/GaussianChainSpring.lean` | 18 | Entropic elasticity of a Gaussian chain |
| `M5-W20-RadiusOfGyration` | `PolymerAndSoftMatter/RadiusOfGyration.lean` | 12 | Radius of gyration of an ideal chain |
| `M5-W23-PersistenceLength` | `PolymerAndSoftMatter/PersistenceLength.lean` | 17 | Persistence length of a worm-like chain |
| `M5-W23-DepletionInteraction` | `PolymerAndSoftMatter/DepletionInteraction.lean` | 19 | Depletion interaction in colloid-polymer mixtures |
| `M5-W25-DLVOColloids` | `PolymerAndSoftMatter/DLVOColloids.lean` | 25 | Derjaguin-Landau-Verwey-Overbeek colloid stability |
| `M5-W25-OnsagerNematic` | `PolymerAndSoftMatter/OnsagerNematic.lean` | 27 | Onsager theory of the isotropic-nematic transition |
| `M5-W25-ManningCondensation` | `PolymerAndSoftMatter/ManningCondensation.lean` | 32 | Manning counterion condensation on polyelectrolytes |
| `M5-W26-RouseDynamics` | `PolymerAndSoftMatter/RouseDynamics.lean` | 31 | Rouse model of unentangled polymer dynamics |
| `M5-W27-RubberElasticity` | `PolymerAndSoftMatter/RubberElasticity.lean` | 28 | Affine network model of rubber elasticity |
| `M5-W28-MarkHouwink` | `PolymerAndSoftMatter/MarkHouwink.lean` | 23 | Mark-Houwink intrinsic viscosity scaling |
| `M5-W29-FloryExponent` | `PolymerAndSoftMatter/FloryExponent.lean` | 18 | Flory exponent from excluded-volume balance |
| `M5-W33-FloryRehnerSwelling` | `PolymerAndSoftMatter/FloryRehnerSwelling.lean` | 25 | Flory-Rehner swelling equilibrium of polymer networks |
| `M5-W33-ReptationDynamics` | `PolymerAndSoftMatter/ReptationDynamics.lean` | 37 | Reptation model of entangled polymer melts |
| `M5-W33-ZimmDynamics` | `PolymerAndSoftMatter/ZimmDynamics.lean` | 42 | Zimm model with hydrodynamic interactions |

*Assumptions.* Ideal step-growth with conversion $p$ and initial functional-group ratio $r$; the branching model describes tree-like clusters strictly below the gel point, so post-gel connectivity is outside its scope. Flory–Huggins assumes an incompressible lattice with a site per solvent molecule and $N$ sites per chain, differentiating at fixed $\chi$.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into `ChemPaperLib/`; the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../catalog/README.md)). Future depth beyond Version 1 is tracked in [`ROADMAP.md`](../ROADMAP.md).

### `ChemicalEngineering` — 24 proved entries, 455 theorems, 0 remaining catalog


| Entry | Module | Theorems | Content |
|---|---|---|---|
| `M3-Reactors` | `ChemicalEngineering/Reactors.lean` | 14 | PFR versus CSTR residence-time dominance for strictly increasing positive rate laws, $N$-CSTR cascade monotonicity, first-order tank series; Semenov steady states with the critical Frank-Kamenetskii tangency $\psi_c = 1/e$ |
| `M3-Transport` | `ChemicalEngineering/Transport.lean` | 12 | Thiele modulus and internal effectiveness factor for slab $(\tanh\phi)/\phi$ and sphere geometries: bounds, strict decrease, small- and large-modulus asymptotics |
| `M3-Separations` | `ChemicalEngineering/Separations.lean` | 21 | Fenske minimum stages at total reflux, Kremser absorption recovery for a finite stage count, atom economy and E-factor material-efficiency bounds |
| `M4-W1-HeatExchangerLMTD` | `ChemicalEngineering/HeatExchangerLMTD.lean` | 23 | Logarithmic-mean temperature-difference bounds, monotonicity and exchanger-area identities |
| `M4-W3-HagenPoiseuille` | `ChemicalEngineering/HagenPoiseuille.lean` | 15 | The parabolic Hagen–Poiseuille velocity profile as the unique radial-ODE solution with no-slip walls, the quartic radius dependence of flow rate, the mean velocity, and wall shear |
| `M4-W5-FickDiffusion` | `ChemicalEngineering/FickDiffusion.lean` | 15 | Fick's law and steady one-dimensional diffusion |
| `M4-W5-HenryLaw` | `ChemicalEngineering/HenryLaw.lean` | 15 | Henry's law and phase distribution coefficients |
| `M4-W5-ReactionEnthalpy` | `ChemicalEngineering/ReactionEnthalpy.lean` | 15 | Kirchhoff law and Hess law for reaction enthalpies |
| `M4-W6-ConversionSelectivity` | `ChemicalEngineering/ConversionSelectivity.lean` | 15 | Conversion, yield and selectivity relations |
| `M4-W9-ResidenceTimeDistribution` | `ChemicalEngineering/ResidenceTimeDistribution.lean` | 15 | Residence time distributions of ideal reactors |
| `M4-W11-EffectivenessNTU` | `ChemicalEngineering/EffectivenessNTU.lean` | 15 | Effectiveness-NTU relations for heat exchangers |
| `M4-W11-ErgunPackedBed` | `ChemicalEngineering/ErgunPackedBed.lean` | 15 | Ergun equation for flow through packed beds |
| `M4-W12-ConsecutiveReactions` | `ChemicalEngineering/ConsecutiveReactions.lean` | 15 | Optimal time in consecutive first-order reactions |
| `M4-W12-EquilibriumConversion` | `ChemicalEngineering/EquilibriumConversion.lean` | 15 | Equilibrium conversion for reversible reactions |
| `M4-W16-PinchAnalysis` | `ChemicalEngineering/PinchAnalysis.lean` | 15 | Pinch analysis targets for heat exchanger networks |
| `M5-W19-BubbleDewPoint` | `ChemicalEngineering/BubbleDewPoint.lean` | 17 | Bubble and dew points of ideal mixtures |
| `M5-W22-FilmTheory` | `ChemicalEngineering/FilmTheory.lean` | 17 | Two-film theory and overall mass-transfer coefficients |
| `M5-W22-DryingKinetics` | `ChemicalEngineering/DryingKinetics.lean` | 23 | Constant-rate and falling-rate drying periods |
| `M5-W24-AdiabaticReactor` | `ChemicalEngineering/AdiabaticReactor.lean` | 15 | Adiabatic energy balance and steady-state multiplicity |
| `M5-W24-AxialDispersion` | `ChemicalEngineering/AxialDispersion.lean` | 20 | Axial dispersion model and its residence time variance |
| `M5-W24-MembraneSeparation` | `ChemicalEngineering/MembraneSeparation.lean` | 23 | Solution-diffusion model of membrane gas separation |
| `M5-W26-McCabeThiele` | `ChemicalEngineering/McCabeThiele.lean` | 56 | McCabe-Thiele stage construction |
| `M5-W27-FlashCalculation` | `ChemicalEngineering/FlashCalculation.lean` | 21 | Rachford-Rice flash equation |
| `M5-W33-UnderwoodReflux` | `ChemicalEngineering/UnderwoodReflux.lean` | 28 | Underwood equations for minimum reflux |

*Assumptions.* Reactors assume constant volumetric flow, no pressure drop or temperature gradient, ideal plug flow or complete mixing, and a positive strictly increasing consumption rate on the operating interval. The Semenov model uses a lumped heat capacity, one zero-order Arrhenius source, linear Newton cooling and the Frank-Kamenetskii linearization in the exponent. Transport assumes isothermal first-order reaction with constant diffusivity, Fickian quasi-steady diffusion, no external mass-transfer resistance, and a strictly positive Thiele modulus. Separations assume ideal stages and constant molar flow. Fenske additionally assumes constant relative volatility $\alpha > 1$ and total reflux; Kremser works at a finite positive absorption factor $A = L/(mV)$ with a dilute solute, a linear equilibrium relation and a solute-free entering solvent, or concentrations measured relative to inlet equilibrium.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into `ChemPaperLib/`; the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../catalog/README.md)). Future depth beyond Version 1 is tracked in [`ROADMAP.md`](../ROADMAP.md).

---

### `EnvironmentalAndGeochemistry` — 23 proved entries, 439 theorems, 0 remaining catalog


| Entry | Module | Theorems | Content |
|---|---|---|---|
| `M3-AquaticAndPourbaix` | `EnvironmentalAndGeochemistry/AquaticAndPourbaix.lean` | 21 | Pourbaix predominance domains as intersections of affine half-spaces with continuity and overlap structure, water stability window with the shared Nernst slope, carbonate Bjerrum speciation simplex with alkalinity conservation and Revelle buffer factor |
| `M3-AtmosphericAndBoxModels` | `EnvironmentalAndGeochemistry/AtmosphericAndBoxModels.lean` | 23 | Leighton $\mathrm{NO}_x$–$\mathrm{O}_3$ photostationary state, Chapman ozone balance with exact quadratic and square-root approximation plus a neglect criterion, and open linear Metzler box models with unique steady state and residence-time identity $\tau = \mathbf{1}^\top M^*/F_{\mathrm{in}}$ |
| `M4-W2-IsotopeMixing` | `EnvironmentalAndGeochemistry/IsotopeMixing.lean` | 15 | Delta-notation isotope ratios as an affine map, two-endmember mass balance conserving total amount, the exact isotopic composition of a mixture, and recovery of the mixing fraction from a measured delta |
| `M4-W5-DarcyFlow` | `EnvironmentalAndGeochemistry/DarcyFlow.lean` | 15 | Darcy's law and one-dimensional groundwater flow |
| `M4-W7-SolubilityProduct` | `EnvironmentalAndGeochemistry/SolubilityProduct.lean` | 15 | Solubility product and common-ion precipitation |
| `M4-W10-PhotolysisRate` | `EnvironmentalAndGeochemistry/PhotolysisRate.lean` | 15 | Photolysis rates from actinic flux and quantum yields |
| `M4-W10-RadiativeForcing` | `EnvironmentalAndGeochemistry/RadiativeForcing.lean` | 15 | Logarithmic radiative forcing by greenhouse gases |
| `M4-W9-GeothermalConduction` | `EnvironmentalAndGeochemistry/GeothermalConduction.lean` | 15 | Steady geothermal heat conduction |
| `M4-W13-LiebigMinimum` | `EnvironmentalAndGeochemistry/LiebigMinimum.lean` | 15 | Liebig's law of the minimum |
| `M4-W9-MetalSpeciation` | `EnvironmentalAndGeochemistry/MetalSpeciation.lean` | 15 | Metal-ligand speciation and conditional formation constants |
| `M4-W13-PhaseBoundaryClapeyron` | `EnvironmentalAndGeochemistry/PhaseBoundaryClapeyron.lean` | 15 | Clapeyron equation for phase boundaries |
| `M5-W20-ContaminantTransport` | `EnvironmentalAndGeochemistry/ContaminantTransport.lean` | 22 | Retardation of contaminants in advective-dispersive transport |
| `M5-W20-MineralDissolution` | `EnvironmentalAndGeochemistry/MineralDissolution.lean` | 24 | Transition-state theory of mineral dissolution |
| `M5-W20-FugacityModel` | `EnvironmentalAndGeochemistry/FugacityModel.lean` | 17 | Equilibrium fugacity partitioning among environmental compartments |
| `M5-W21-TransientDiffusion` | `EnvironmentalAndGeochemistry/TransientDiffusion.lean` | 24 | Transient diffusion from a finite source |
| `M5-W22-DepositionVelocity` | `EnvironmentalAndGeochemistry/DepositionVelocity.lean` | 17 | Dry deposition velocity and pollutant removal |
| `M5-W22-GasParticlePartitioning` | `EnvironmentalAndGeochemistry/GasParticlePartitioning.lean` | 22 | Gas-particle partitioning of semivolatile organics |
| `M5-W24-KohlerActivation` | `EnvironmentalAndGeochemistry/KohlerActivation.lean` | 18 | Kohler theory of cloud droplet activation |
| `M5-W28-Bioaccumulation` | `EnvironmentalAndGeochemistry/Bioaccumulation.lean` | 19 | Bioaccumulation and biomagnification factors |
| `M5-W29-SurfaceComplexation` | `EnvironmentalAndGeochemistry/SurfaceComplexation.lean` | 28 | Surface complexation and pH-dependent surface charge |
| `M5-W29-StreeterPhelps` | `EnvironmentalAndGeochemistry/StreeterPhelps.lean` | 28 | Streeter-Phelps oxygen sag in rivers |
| `M5-W29-SilicateWeathering` | `EnvironmentalAndGeochemistry/SilicateWeathering.lean` | 27 | Silicate weathering thermostat |
| `M5-W31-GaussianPlume` | `EnvironmentalAndGeochemistry/GaussianPlume.lean` | 14 | Gaussian plume dispersion from a continuous source |

*Assumptions.* Pourbaix coordinates are $(E_h, \mathrm{pH})$; at fixed oxidation and coordination state each species has affine free energy, equilibrium is the global minimum over a finite species family, and kinetic metastability is ignored, so a domain may be empty or unbounded. At unit activities the hydrogen and oxygen boundaries share the slope $-RT\ln 10/F$. The carbonate system is closed and dilute with unit activity coefficients and positive dissociation constants. Atmospheric models use steady photochemical balance, ideal gases, uniform temperature and photolysis rates, negligible transport; the Leighton balance absorbs the $\mathrm{O} + \mathrm{NO}_2 \to \mathrm{NO} + \mathrm{O}_2$ branch. Box models are well mixed with constant nonnegative sources, first-order exchange and outflow, time-independent coefficients, no chemistry, and outflow reachability from every compartment.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into `ChemPaperLib/`; the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../catalog/README.md)). Future depth beyond Version 1 is tracked in [`ROADMAP.md`](../ROADMAP.md).

