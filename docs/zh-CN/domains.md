# 域目录

> 中文译本，对应英文 [`docs/domains.md`](../domains.md)，以英文版为准。
> 同步标记：与英文页同提交维护。

22 个登记域——19 个科学域加 `Composition` 接口域、`Megatheorems` 与 `Meta`——界定了化学在仓库中的位置。本页记录每个域已验证的内容、结论所依赖的假设，以及地基目录的结项状态。本页全部计数与条目列表均直接依据 [`formalization.yaml`](../../formalization.yaml) 与 [`catalog/domains/`](../../catalog/README.md) 核算；逐定理索引见 [`PROOFS.md`](../../PROOFS.md)，12 篇伴随论文（314 页、永久 Zenodo DOI）与 13 份 `DERIVATION.md` 推导导读见 [`PAPERS.zh-CN.md`](../../PAPERS.zh-CN.md)。

状态与公理配置的定义见 [`architecture.md`](architecture.md)，产出它们的审计见 [`verification.md`](verification.md)。

## 状态总览

- **20 个目录域全部拥有内核验证模块**——19 个科学域加 `Composition` 接口域——另有 `Meta` 与 `Megatheorems` 两个基础设施命名空间。登记簿（[`formalization.yaml`](../../formalization.yaml)）共登记 **532 个条目**：**524 条 `proved` 条目**共 **10,736 条 `standard_only` 零 `sorry` 定理**，另有 **8 个 `statement_audited` 条目**含 **18 个已审声明**（7 个 `ComparatorChallenges` + `CONJ-SquareLatticeSAW`）。22 个登记命名空间中 21 个已有内容，`Megatheorems` 未登记任何公理。
- **按条目类型：** `core_library` **9,693** 条（503 个已证模块）、`conjecture` **966** 条（14 条已证 + 1 条 `statement_audited`）、`paper` **76** 条（6 套已证论文模块）、`comparator` **1** 条（1 条已证 + 7 条 `statement_audited`）。
- **按层：** 第 1 层计入 `Meta`，各层合计与登记簿总数完全一致。
  - 第 1 层（数学与系统底座）：**66 条已证 / 1,232 定理**；
  - 第 2 层（核心物理与理论化学）：**189 条已证 + 5 条已审 / 4,545 定理 / 10 个已审声明**；
  - 第 3 层（化学分支与计算）：**126 条已证 / 1,996 定理**；
  - 第 4 层（材料、界面与应用化学）：**143 条已证 + 3 条已审 / 2,963 定理 / 8 个已审声明**。
- **地基目录：** 第一版地基目录已经**结项**。初始 **458** 个模块中有 **455** 个毕业进入 `ChemPaperLib/`；未毕业的 3 个模块——单群中子扩散与临界、含缓发中子的点堆动力学与 inhour 方程、同位素分离因子与级联浓缩——已标记为**超出本开源基础化学目录范围**。20 个目录域中已无活跃模块目标，详见 [`catalog/README.md`](../../catalog/README.md)。
- **`Megatheorems`** 当前为空，因此全部已证定理均处于 `standard_only` 公理配置（`propext`、`Classical.choice`、`Quot.sound`）。

## 域总览矩阵（22 个登记命名空间）

| 学科域 | 层 | 已证条目 | 已审条目 | 已证定理 | 已审声明 | 地基目录剩余 | 核心定理目标 |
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
| **合计** | | **524** | **8** | **10,736** | **18** | **0** | **0** |

---

## 数学与系统底座

### `Foundations` —— 25 个已证条目，362 条定理，地基目录剩余 0 个模块


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `CORE-FOUND-01` | `Foundations/Units.lean` | 16 | 类型化维度与量、导出的热力学与电化学维度、2019 SI 定义常数的精确值（$N_A$、$k_B$、$e$、$h$）及其正性，$R = N_A k_B$、$F = N_A e$ 以乘积定义 |
| `M2-Stoichiometry` | `Foundations/Stoichiometry.lean` | 15 | 整数/有理/实化学计量矩阵、元素与电荷守恒 $ES = 0$、守恒子空间、秩-零化度、相容类、开放系统分块守恒 |
| `M2-Farkas` | `Foundations/Farkas.lean` | 8 | 有限生成锥闭包、矩阵 Farkas 等式与不等式择一定理、有理与自然数正核提升、整数 Gordan 与 Stiemke 择一 |
| `M2-ReactionBalancing` | `Foundations/ReactionBalancing.lean` | 10 | 单反应非平凡与严格正自然数配平判据及不可能性证书；网络稳态通量判据 |
| `M4-W2-JensenConvexity` | `Foundations/JensenConvexity.lean` | 15 | Jensen 不等式、凸性的二阶导数判据、凸函数的局部极小即全局极小及严格凸下的唯一性、凸性在求和、加线性项与逐点取最大下的封闭性，以及非负二次势的凸性 |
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

*假设。* 化学计量是无热力学内容的精确整数算术。底层锥与择一定理在有序域上表述；公开的配平判据使用整数元素矩阵、自然数系数与实数分离证书。此处不假设任何速率律。

*地基目录剩余目标。* **无。** 本域全部第一版地基模块均已毕业进入 `ChemPaperLib/`；20 个目录域的第一版地基目录均已结项（见 [`catalog/README.md`](../../catalog/README.md)）。第一版之后的深度扩展见 [`ROADMAP.zh-CN.md`](../../ROADMAP.zh-CN.md)。

### `Dynamics` —— 22 个已证条目，429 条定理，地基目录剩余 0 个模块


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M1-Flow` | `Dynamics/Flow.lean` | 2 | `Ici 0` 上的全局前向解刻画；Horn–Jackson 赝 Helmholtz 自由能的非负性 |
| `M4-W2-LogisticGrowth` | `Dynamics/LogisticGrowth.lean` | 15 | Logistic 方程的闭式解及其正性与承载容量上下界、严格单调性、向承载容量的收敛、零解与容量两个平衡点，以及正前向解的唯一性 |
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

*假设。* 前向解谓词针对给定初态的自治向量场；不内建光滑性，因为下游结论会把光滑性作为假设传入。Horn–Jackson 能量是正卦限上的有限维构造。Logistic 相关结论假设内禀增长率为正、承载容量为正，并在该区制下成立。

*说明。* `Dynamics/Flow.lean` 刻意保持精简：它承载动力学、催化与箱室模型复用的轨迹词汇，而不是某一域的专属结论。`LogisticGrowth` 是置于此处的第一个具体单物种增长模型。


*地基目录剩余目标。* **无。** 本域全部第一版地基模块均已毕业进入 `ChemPaperLib/`；20 个目录域的第一版地基目录均已结项（见 [`catalog/README.md`](../../catalog/README.md)）。第一版之后的深度扩展见 [`ROADMAP.zh-CN.md`](../../ROADMAP.zh-CN.md)。
---

### `Composition` —— 18 个已证条目，439 条定理，地基目录剩余 0 个模块


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M4-W3-StoichiometricMonoid` | `Composition/StoichiometricMonoid.lean` | 15 | 化学计量作为自由交换幺半群上的单射幺半群同态：元素与反应守恒化为列守恒、反应复合，以及净络合与单项式映射 |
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

*假设。* 相关结论是关于自由交换幺半群上配平反应的组合记账；不含热力学内容，也不假设任何速率律。

*地基目录剩余目标。* **无。** 本域全部第一版地基模块均已毕业进入 `ChemPaperLib/`；20 个目录域的第一版地基目录均已结项（见 [`catalog/README.md`](../../catalog/README.md)）。第一版之后的深度扩展见 [`ROADMAP.zh-CN.md`](../../ROADMAP.zh-CN.md)。
### `Megatheorems` —— 0 条登记公理


准入条件、schema 与消解流程见 [`ChemPaperLib/Megatheorems/README.zh-CN.md`](../../ChemPaperLib/Megatheorems/README.zh-CN.md)，本页不再复述。注册表为空，因此每个登记定理都使用 `standard_only` 配置。

---

### `Meta` —— 1 个已证条目，2 条定理（`CORE-META-01`）


`ChemPaperLib/Meta/Status.lean` 定义类型化分类：`Domain`、`EntryKind`、`ProofStatus`、`AxiomProfile`、`FormalizationMeta` 记录，以及 `isKernelVerified` 谓词及其两条定理。它们是 `formalization.yaml` 在 Lean 侧的镜像；只存在于散文里的域是缺陷。

---

## 核心物理与理论化学

### `Structure` —— 30 个已证条目（另含 1 条 `statement_audited`），789 条定理，地基目录剩余 0 个模块

| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M3-MolecularGraph` | `Structure/MolecularGraph.lean` | 11 | 有限 $\sigma$ 骨架图与键级余量、四价碳骨架上的氢计数、交替烃的宇称类 |
| `M3-Stereochemistry` | `Structure/Stereochemistry.lean` | 12 | 由四个配体位置的有向体积判定手性、置换奇偶的作用，以及有限点群在四个位点上的轨道 |
| `Conjecture-Mohar-MedianEigenvalues` | `Conjectures/Mohar` | 64 | 对所有最大度 $d \ge 2$ 的 Mohar 中位特征值猜想 $\lvert\lambda_h\rvert, \lvert\lambda_\ell\rvert \le \sqrt{d-1}$；平均度松弛版本的连通与非连通反例；$\sqrt{6}$、$\sqrt{10}$、$\sqrt{3}$ 之下的一致间隙；面向 $\pm\sqrt{2}$ 阈值的结构界与矩不可行定理 |
| `CMP-CoulsonRushbrooke` | `ComparatorChallenges/CoulsonRushbrooke.lean` | — | `statement_audited`。Coulson–Rushbrooke 配对：对对角块为零、跨部键级非负的二分 Hückel 矩阵，$P(-\lambda) = (-1)^{p+q}P(\lambda)$，且每个特征值 $\lambda$ 都有 $-\lambda$ 与之镜像；2 条已审陈述 |
| `M4-W2-BurnsideOrbits` | `Structure/BurnsideOrbits.lean` | 15 | Burnside 轨道计数引理（轨道数等于平均不动点数）、轨道–稳定化子整除关系、乘积作用下的行为，以及双位点分子二元取代模式的计数 |
| `Conjecture-LJ8-GlobalOptimality` | `Conjectures/LJ8GlobalMin` | 78 | 三维未截断八粒子 Lennard-Jones 团簇全局唯一性的条件化组装，附证书可靠性、分离、稀疏图排除与局部刚性引理 |
| `Conjecture-2DLJ5to7-GlobalOptimality` | `Conjectures/MorseAnd2DLJ` | 106 | 平面未截断 Lennard-Jones 团簇（$N = 5, 6, 7$）与 Morse 团簇（$N = 4, 8$）全局最优性的条件化组装及刚性/分离引理 |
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

*假设。* 分子图是每对成键顶点一条边的有限简单图；键级余量每多一个 π 键计一单位；氢计数针对单键四价碳骨架，每个顶点度数不超过四。交替烃上的 $\mathbb{Z}/2$ 标号是共轭骨架顶点的两个二分图类。立体化学把四个配体位置固定在笛卡尔坐标中，对**非共面构型**按给定配体顺序用有向体积的符号判定手性；空间变换行列式为 $-1$，不要求正交；有限点群作用于四个位点且须保持配体标签，不假设任何分子点群分类。

*假设（Mohar 套件）。* 图有限、简单且非空；中位特征值取邻接谱的中间指标，偶数阶时两个中位指标不同，但特征值可以相等，例如两个孤立顶点给出两个零特征值。一般结论对最大度 $d \ge 2$ 无条件成立；$d = 11$ 的间隙以 `¬ HasProjectivePlane 10` 为显式前提，那是 Lam–Thiel–Swiercz 非存在定理的重述，不是公理。矩定理使用一组存储的矩，配套手稿将其归于一个含 $78$ 个顶点、围长为 $6$ 的图：对 $x > \sqrt{2}$ 或 $x < -\sqrt{2}$ 的每个尾部，存在支在 $(-4,4]$ 内、尾部质量大于 $1/2$ 的正有理匹配测度，该测度有十个有理支撑点，匹配零至八阶归一化矩，并在 $4$ 处赋予 $1/78$ 的质量；因此，在这些有理点上逐点支配该尾部指示函数的任意至多八次实系数多项式，其谱矩加权值均大于 $1/2$。这不是宣称 $\pm\sqrt{2}$ 阈值不成立。该条目 `kind: conjecture`，属猜想路线；状态为 `proved`，即登记的陈述已有经验证的证明。登记簿不记录该目标首次登记时是否仍属开放。其陈述文件**不在** `scripts/statement_hashes.json` 的覆盖范围内：锁的四条模式是 `Conjectures/*.lean`、`Conjectures/*/Statement.lean`、`ComparatorChallenges/*.lean` 与 `Papers/*/Statement.lean`，均不匹配 `Conjectures/Mohar/` 下的文件。

*地基目录剩余目标。* **无。** 本域全部第一版地基模块均已毕业进入 `ChemPaperLib/`；20 个目录域的第一版地基目录均已结项（见 [`catalog/README.md`](../../catalog/README.md)）。Mohar 套件中围长 6 的猜想 6.2 阈值在至多八次多项式的矩障碍结论之外仍未解决。相关开放问题见 [`Conjectures/README.zh-CN.md`](../../Conjectures/README.zh-CN.md)。

---

### `QuantumChemistry` —— 33 个已证条目（另含 1 条 `statement_audited`），968 条定理，地基目录剩余 0 个模块

| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M3-VariationalPrinciple` | `QuantumChemistry/VariationalPrinciple.lean` | 8 | Rayleigh–Ritz 变分原理、激发态 Rayleigh 商的下界、归一化复系数下的二态久期方程结果，以及仿射参数族的 Hellmann–Feynman 定理 |
| `M3-HohenbergKohnAndHuckel` | `QuantumChemistry/HohenbergKohnAndHuckel.lean` | 16 | 有限格点上的离散 Hohenberg–Kohn 定理，以及环状与开链的 Hückel 谱 |
| `CMP-BrillouinStationarity` | `ComparatorChallenges/BrillouinStationarity.lean` | — | `statement_audited`。对对称的 $F$ 与正交占据投影 $P$，在任意反对称旋转生成元下的驻值性推出 Fock 矩阵的 $(1-P)FP$ 块为零；2 条已审陈述 |
| `M4-W1-SpinHalf` | `QuantumChemistry/SpinHalf.lean` | 15 | Pauli 自旋半代数、方向谱与 Bloch 球双射 |
| `M4-W3-DeterminantExpansion` | `QuantumChemistry/DeterminantExpansion.lean` | 15 | Slater 行列式按 Laplace 展开的置换表达式及其反对称性、换位变号、重复或线性相关轨道时为零，以及按行与余子式展开 |
| `Conjecture-PerdewSun-ExactExchangeBound` | `Conjectures/PerdewSunFx` | 61 | Perdew–Sun 精确交换猜想：经内核核验的 $F_x < 1.20$ 界与两电子径向转移精确定理 |
| `Conjecture-Muller-AtomicQ2-PowerThreshold` | `Conjectures/MullerQ2Atomic` | 149 | 物理自旋 $q=2$（类氖原子）下 Müller 下界的条件化反例（显式连续模型与区间端点假设）、双侧 CHF 反驳，以及两电子类氦原子的锐幂泛函指数 $\alpha_c = 1/2$ |
| `Conjecture-Be-IonizationBound` | `Conjectures/BeIonization` | 23 | 铍电离上界 $N_c(4) \le 6$（以 `AtomicSpectralModel` 为条件），经恒定屏蔽二次移除、11 叶 Bernstein 屏蔽证书与四个有理 Riccati 超解 |
| `Conjecture-UniversalIonization` | `Conjectures/UniversalIonization` | 62 | 径向过剩电荷的余弦平方和证书与条件化非渐近电离界 |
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

*假设。* 单粒子 Hamilton 量在有限格点上取实对称动能矩阵与对角外势；态的振幅为实数且平方范数为 1。第一密度定理要求存在变分基态，且第一个势的基态本征空间是一维；势差恢复使用支撑为全集的共同本征态。约束搜索在总质量为一的可表示密度上进行。Hückel 环（至少三个位点）与开链使用正交位点轨道、共同位点能与最近邻跃迁，对应独立的 π 电子；双位点模型使用实跃迁振幅，在显式构造中取正。

*地基目录剩余目标。* **无。** 本域全部第一版地基模块均已毕业进入 `ChemPaperLib/`；20 个目录域的第一版地基目录均已结项（见 [`catalog/README.md`](../../catalog/README.md)）。第一版之后的深度扩展见 [`ROADMAP.zh-CN.md`](../../ROADMAP.zh-CN.md)。

### `Thermodynamics` —— 34 个已证条目（另含 1 条 `statement_audited`），710 条定理，地基目录剩余 0 个模块


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M2-LiebYngvason` | `Thermodynamics/LiebYngvason.lean` | 18 | 无流形假定的 Lieb–Yngvason 绝热序与缩放，覆盖单系统及其有限正缩放乘积；熵的存在性、可加性、广延性与仿射唯一性（Lieb–Yngvason §II, Theorem 2.2） |
| `M2-LegendreStability` | `Thermodynamics/LegendreStability.lean` | 10 | 部分 Legendre–Fenchel 变换给出 $F$ 与 $G$、双共轭恢复、在 $(T,p)$ 上的凹性与在 $(V,n)$ 上的凸性、$C_V \ge 0$、压力严格单调、$\kappa_T > 0$ 及局部可逆 |
| `M2-GibbsDuhem` | `Thermodynamics/GibbsDuhem.lean` | 7 | 开锥上的 Euler 齐次性、内能的 Fréchet 导数、双线性与微分 Gibbs–Duhem 关系、开放系统自由能导数适配器 |
| `M2-GibbsPhaseRule` | `Thermodynamics/GibbsPhaseRule.lean` | 17 | 共存流形的隐函数参数化；反应相律 $F + P + r = N + 2$、非反应 $F = N - P + 2$、三相点不变性、Gibbs–Duhem 相导数特化 |
| `M1-A3` | `Thermodynamics/OpenThermodynamics.lean` | 8 | 熵产生的非负性与取零刻画、循环亲和势、Wegscheider 闭环恒等式、熵与自由能平衡 |
| `M2-ThermoBridge` | `Thermodynamics/StoichiometryBridge.lean` | 6 | 内部、储库与电子交换块接入 `Foundations.Stoichiometry`；分块通量恒等式、全系统元素守恒、闭系统归约 |
| `CMP-OnsagerReciprocity` | `ComparatorChallenges/OnsagerReciprocity.lean` | — | `statement_audited`。细致平衡处，线性化质量作用 Jacobian 经正对角加权后对称，即 Onsager 矩阵 $L = -J\,\mathrm{diag}(c)$ 对称；2 条已审陈述 |
| `M4-W1-IdealSolutionMixing` | `Thermodynamics/IdealSolutionMixing.lean` | 25 | 理想溶液混合 Gibbs 能与熵，以及 Raoult 定律性质 |
| `M4-W3-LeverRule` | `Thermodynamics/LeverRule.lean` | 15 | 两相质量平衡：杠杆分数之和为一、落在单位区间内并可还原相的量，且总组成落在相组成区间内 |
| `Conjecture-PhaseEq-NRTL-Wilson` | `Conjectures/PhaseEqThermo` | 106 | 一般 $n$ 组分 NRTL 吉布斯能的严格凸性判据，附 Wilson、Tsuboka–Katayama 与正规溶液配套结论 |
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

*假设。* Lieb–Yngvason 部分是公理化展开：可比较性与缩放是假设，不是流形模型的推论。`LegendreStability` 需要凸性与下半连续性才能做双共轭恢复，经典二阶陈述需要光滑性。`GibbsPhaseRule` 要求严格可微的残差且联合导数满射，这正是相律"局部而非全局"的原因。`M1-A3` 假设有限反应网络、正速率与一个熵产生泛函。

*地基目录剩余目标。* **无。** 本域全部第一版地基模块均已毕业进入 `ChemPaperLib/`；20 个目录域的第一版地基目录均已结项（见 [`catalog/README.md`](../../catalog/README.md)）。第一版之后的深度扩展见 [`ROADMAP.zh-CN.md`](../../ROADMAP.zh-CN.md)。

### `StatisticalMechanics` —— 30 个已证条目（另含 1 条 `statement_audited`），729 条定理，地基目录剩余 0 个模块

| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M3-BoltzmannGibbs` | `StatisticalMechanics/BoltzmannGibbs.lean` | 18 | 有限正则系综、Boltzmann 概率、Gibbs 不等式与涨落-耗散恒等式 |
| `M3-IdealGasAndEnsembles` | `StatisticalMechanics/IdealGasAndEnsembles.lean` | 10 | Sackur–Tetrode 熵、Gibbs 佯谬、绝热路径与 Carnot 界，以及有限巨正则系综 |
| `CMP-OneDIsingCorrelation` | `ComparatorChallenges/OneDIsingCorrelation.lean` | — | `statement_audited`。有限开边界 Ising 链、至少一条键、均匀近邻耦合 $J$、外场为零且 $\beta > 0$ 时，对 $i \le j$ 两点关联等于 $\tanh(\beta J)^{j-i}$；2 条已审陈述 |
| `M4-W1-Equipartition` | `StatisticalMechanics/Equipartition.lean` | 15 | 经典能量均分定理，含理想气体与简谐振子热容 |
| `M4-W3-RigidRotor` | `StatisticalMechanics/RigidRotor.lean` | 15 | 量子刚性转子能级阶梯与配分函数、其经典极限、能量均分值，以及高温趋于 R、低温趋于零的转动热容与对称数带来的熵平移 |
| `Conjecture-FancherHorowitz-TUR` | `Conjectures/FancherHorowitz` | 63 | Fancher–Horowitz 非平衡响应猜想的锐态数与图子阈值、最小正速率反例、固定 $(W,d)$ 灵敏度界的伴随对偶，以及 $Q_3$ 最小灵敏度勘误 |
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

*假设。* 正则系综有有限多个微观态且至少一个；能量为固定实数并允许简并；温度为正、**体积固定**，单位取 $k_B = 1$、$\beta = 1/T$。Gibbs 不等式比较一个概率分布（可在某些态上为零）与一个严格正分布。气体为经典、单原子、非相对论且无相互作用，粒子数至少为一；修正熵在热力学极限下使用 Stirling 近似，而代数结论对每个正参数上的该公式精确成立。绝热路径为准静态，热容比大于一且恒定。Carnot 界是另一组假设：它要求 Clausius 不等式、正的吸热以及有序的正热源温度。巨正则系综有正逆温度、固定实能量，并对从零到有限截断的每个粒子数各取一个态。

*地基目录剩余目标。* **无。** 本域全部第一版地基模块均已毕业进入 `ChemPaperLib/`；20 个目录域的第一版地基目录均已结项（见 [`catalog/README.md`](../../catalog/README.md)）。第一版之后的深度扩展见 [`ROADMAP.zh-CN.md`](../../ROADMAP.zh-CN.md)。

### `Kinetics` —— 36 个已证条目（另含 1 条 `statement_audited`），739 条定理，地基目录剩余 0 个模块


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M1-Network` | `Kinetics/Network.lean` | 8 | 有限反应网络、复合物、连接类、亏度 $\delta = n - \ell - s$ |
| `M1-MassAction` | `Kinetics/MassAction.lean` | 4 | 质量作用向量场、正速率、复平衡、化学计量相容类 |
| `M2-KineticsBridge` | `Kinetics/StoichiometryBridge.lean` | 7 | 整数净化学计量矩阵映射进 `Foundations.Stoichiometry`；化学计量子空间与秩相等、相容类守恒、秩-零化度 |
| `M4-A5` | `Papers/NonIdealCRNT` | 24 | 非理想复平衡网络：活度为理想单项式乘以侧向相互作用的 Boltzmann 因子，给出广义 Horn–Jackson 自由能与耗散、正速率与对称正半定相互作用下每个正相容类至多有一个正的非理想复平衡态、正半定相互作用下的 Frumkin 单稳桥，以及一个非弱可逆网络，其正平衡态所在的相容类内有一条趋于零的正轨迹 |
| `M1-B1` | `Papers/DeficiencyTheory` | 8 | Feinberg 亏零与亏一定理：无弱可逆时不存在正平衡与正周期轨道；正相容类内的存在唯一性；局部渐近稳定性；至多一个与弱可逆唯一性陈述 |
| `M1-B2` | `Papers/ComplexBalancedGAC` | 4 | 复平衡全局吸引子定理：单连接类（Anderson 2011）、Wiuf（2026）主定理与局部排边界、以及一般复平衡情形 |
| `M1-GAC-Conjecture` | `Conjectures/ComplexBalancedGAC.lean` | 1 | 有限质量作用网络上全局吸引子猜想的正式陈述，经适配器消解。本已证条目的独立语义审查记录待核定，见 [`AI-POLICY.md`](../../AI-POLICY.zh-CN.md) |
| `M1-GAC-Comparator` | `ComparatorChallenges/ComplexBalancedGAC.lean` | 1 | 同一断言的最小导入自包含接口，不依赖 `ChemPaperLib` |
| `CMP-GaleNikaidoInjectivity` | `ComparatorChallenges/GaleNikaidoInjectivity.lean` | — | `statement_audited`。速率常数严格为正时，若质量作用速度场的 Jacobian 在正卦限的每一点上都是 P-矩阵，则该场在正卦限上单射；2 条已审陈述 |
| `M4-W1-ArrheniusLaw` | `Kinetics/ArrheniusLaw.lean` | 23 | Arrhenius 速率定律：单调性、曲率拐点与双温度反转 |
| `M4-W3-CollisionTheory` | `Kinetics/CollisionTheory.lean` | 15 | 硬球碰撞的折合质量与平均相对速率、碰撞频率作为按密度与速率缩放的流量，以及带立体因子（受截面约束）的阈值速率系数 |
| `Conjecture-LowerEndotacticPersistence` | `Conjectures/LowerEndotacticPersistence` | 14 | 任意正维数下 lower-endotactic 反应网络中有界正轨迹的一致持久性 |
| `Conjecture-CatalysisHopf-ERK` | `Conjectures/CatalysisHopfERK` | 102 | 对 Feliu–Kaihnsa Hopf 猜想的催化逆步删除反例，以及锐 ERK 稳态界 |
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

*假设。* 有限网络上的质量作用动力学与正常数速率；经典反应图约定要求 `HasDistinctComplexes`，因为核心允许不同顶点标签具有相同复合物向量。三个 GAC 陈述的假设集不同：一般定理只假设正速率、正复平衡见证与正初态，弱可逆与 persistence 在证明内部导出；Wiuf 定理把 siphon 与 diamond 条件作为前提；局部排边界则假设带正状态的全局前向解及补集上的极限。

*地基目录剩余目标。* **无。** 本域全部第一版地基模块均已毕业进入 `ChemPaperLib/`；20 个目录域的第一版地基目录均已结项（见 [`catalog/README.md`](../../catalog/README.md)）。弱可逆质量作用网络之外的持久性，以及一般多稳态与 Hopf 阈值，仍是开放研究问题，见 [`Conjectures/README.zh-CN.md`](../../Conjectures/README.zh-CN.md)。

### `SpectroscopyAndPhotochemistry` —— 26 个已证条目，610 条定理，地基目录剩余 0 个模块


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M3-SelectionRules` | `SpectroscopyAndPhotochemistry/SelectionRules.lean` | 30 | 含中心对合的群上的互斥定则：红外算符与反演反对易、拉曼算符与之对易，因此**同一对反演本征态**上的两个跃迁矩阵元不能同时非零；Morse 振子有限束缚能级与 Birge–Sponer 解离求和 |
| `M3-Photophysics` | `SpectroscopyAndPhotochemistry/Photophysics.lean` | 21 | Jablonski 量子产率守恒与 Stern–Volmer 猝灭；单一阻尼相干给出的 Lorentz 线型及 $\mathrm{FWHM} = 2/T_2$；弱激发 Bloch 稳态吸收与色散 |
| `M4-W2-RotationalSpectrum` | `SpectroscopyAndPhotochemistry/RotationalSpectrum.lean` | 15 | 刚性转子的转动能级、等间距谱线位置与恒定间距，以及带峰值转动量子数、单调上升再下降的热强度包络 |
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

*假设。* 选择定则是表示论式的、刻意抽象：特征 $\ne 2$ 的域上带中心对合的群线性作用，配以可能退化或非对称的群不变双线性型。混合宇称态被明确排除——文档字符串给出了反例——因此定理针对反演本征态。Morse 模型要求正谐振频率与小于 1 的非谐性才能保证基态束缚。光物理假设激发态布居稳态、辐射衰减一阶、非辐射与猝灭速率非负、无激基缔合物、单一均匀 $T_2$ 且无多普勒与仪器展宽，Bloch 部分采用旋转波近似。

*地基目录剩余目标。* **无。** 本域全部第一版地基模块均已毕业进入 `ChemPaperLib/`；20 个目录域的第一版地基目录均已结项（见 [`catalog/README.md`](../../catalog/README.md)）。第一版之后的深度扩展见 [`ROADMAP.zh-CN.md`](../../ROADMAP.zh-CN.md)。

---

## 化学分支与计算

### `OrganicAndInorganic` —— 27 个已证条目，470 条定理，地基目录剩余 0 个模块

| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M3-AromaticityAndPericyclic` | `OrganicAndInorganic/AromaticityAndPericyclic.lean` | 10 | 轮烯的 Hückel $4n+2$ 芳香性规则与 Woodward–Hoffmann 电环化选择定则 |
| `M3-CoordinationChemistry` | `OrganicAndInorganic/CoordinationChemistry.lean` | 14 | 八面体与四面体晶体场分裂、高自旋填充、自旋交叉与 18 电子规则 |
| `M4-W2-HammettEquation` | `OrganicAndInorganic/HammettEquation.lean` | 15 | Hammett 取代基常数与速率比之间的线性自由能关系、它与活化自由能差关系的等价及能垒降低的符号判据，以及由参考平衡常数比定义取代基常数的性质（符号判据、对换反号与对数差分解） |
| `Conjecture-Clar-ZZ-Unimodality` | `Conjectures/ZZUnimodality` | 86 | benzenoid 系统的 Clar（ZZ）多项式：catacondensed 系统的块图恒等式、对数凹性的无界失效、Darroch 众数界，以及无穷 pericondensed 族 |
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

*假设。* 轮烯环平面且刚性，电子独立，最近邻耦合均匀，无 Jahn–Teller 畸变；闭式 Hückel 谱是模型数据，采用化学惯例 $\beta < 0$，每个空间轨道容纳两个电子，简并本身不选定某个多电子组态。电环化分析假设端基 $p_z$ 轴平行、同旋 $C_2$ 轴位于分子平面内、异旋镜面与之垂直，且这些对称操作都平分成键或断键的键；正端基重叠定义成键，热反应取 HOMO，光化学情形把一电子提升到下一轨道。晶体场：理想场把五个 $d$ 轨道劈裂为**三重简并与二重简并的两组轨道**；八面体与四面体分裂参量相互独立；壳层至多容纳十个电子，同一简并组内电子先占据不同轨道再配对，任一种自旋构型下每对电子的配对代价相同。18 电子计数采用每个配体提供两个电子、金属贡献其 $d$ 电子的模型。

*地基目录剩余目标。* **无。** 本域全部第一版地基模块均已毕业进入 `ChemPaperLib/`；20 个目录域的第一版地基目录均已结项（见 [`catalog/README.md`](../../catalog/README.md)）。第一版之后的深度扩展见 [`ROADMAP.zh-CN.md`](../../ROADMAP.zh-CN.md)。

### `AnalyticalChemistry` —— 25 个已证条目，403 条定理，地基目录剩余 0 个模块


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M3-AcidBase` | `AnalyticalChemistry/AcidBase.lean` | 25 | 完整电荷平衡下的单元酸平衡与单调滴定曲线；酸对模型的 Van Slyke 缓冲容量在 $\mathrm{pH} = \mathrm{p}K_a$ 取唯一最大值。完整水溶液容量为正，但在该点的导数一般不取零，且两端发散 |
| `M3-BeerLambert` | `AnalyticalChemistry/BeerLambert.lean` | 12 | 多组分吸光度可加性、浓度反演满秩可辨识性、算子范数扰动界、最小二乘标定的 Gauss–Markov 最优性 |
| `M3-Chromatography` | `AnalyticalChemistry/Chromatography.lean` | 18 | van Deemter 板高在 $u_{\mathrm{opt}} = \sqrt{B/C}$ 取唯一最小 $A + 2\sqrt{BC}$；Purnell 分辨率的单调性 |
| `M4-W1-SolubilityProductPrecipitation` | `AnalyticalChemistry/SolubilityProductPrecipitation.lean` | 22 | 溶度积平衡、同离子凸性与选择性沉淀判据 |
| `M4-W3-UncertaintyPropagation` | `AnalyticalChemistry/UncertaintyPropagation.lean` | 15 | 一阶不确定度传播：导出方差为偏导平方项之和、对输入不确定度单调，以及乘积与商形式的相对误差 |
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

*假设。* 浓度代表固定标准尺度下理想稀溶液中的活度；分析酸浓度在 pH 变化时保持不变，因此不建模滴定剂稀释，电荷平衡含自由氢离子。Beer–Lambert 假设无相互作用、无荧光、无散射，光程严格为正。色谱假设 $A \ge 0$、$B, C > 0$、$u > 0$。

*地基目录剩余目标。* **无。** 本域全部第一版地基模块均已毕业进入 `ChemPaperLib/`；20 个目录域的第一版地基目录均已结项（见 [`catalog/README.md`](../../catalog/README.md)）。第一版之后的深度扩展见 [`ROADMAP.zh-CN.md`](../../ROADMAP.zh-CN.md)。

### `Biochemistry` —— 26 个已证条目，402 条定理，地基目录剩余 0 个模块


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M2-FluxCone` | `Biochemistry/FluxCone.lean` | 10 | 尖不可逆稳态通量锥、支撑极小基本通量模式、正缩放下的唯一性、与极射线等价、锥张成分解、可逆拆分 |
| `M2-FBA` | `Biochemistry/FBA.lean` | 10 | 有界稳态通量多面体的紧性、原问题可达、弱强 LP 对偶、互补松弛、守恒代谢池不变量与物种上界 |
| `M3-QSSA` | `Biochemistry/QSSA.lean` | 24 | Michaelis–Menten 守恒与 Segel–Slemrod 非渐近误差界：以复合物浓度相对准稳态曲线 $c = c_{\mathrm{QSS}}(s)$ 的偏差（该曲线上复合物生成速率为零）为对象，用区间比较估计界定瞬态与强制分量，不取奇异极限 |
| `M4-W1-HaldaneRelationReversibleKinetics` | `Biochemistry/HaldaneRelationReversibleKinetics.lean` | 22 | 可逆酶动力学、细致平衡与 Haldane 关系 |
| `M4-W3-TwoStateProteinFolding` | `Biochemistry/TwoStateProteinFolding.lean` | 15 | 两态折叠：由平衡常数给出折叠分数，随折叠自由能与变性剂递减且中点在自由能为零处，van 't Hoff 斜率等于量热焓 |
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

*假设。* 稳态通量分析假设固定化学计量矩阵与有限通量界；不可逆性正是通量锥为尖的条件，热力学环路律过滤仍是开放项。QSSA 带显式速率与初值正性，不假设小参数。

*地基目录剩余目标。* **无。** 本域全部第一版地基模块均已毕业进入 `ChemPaperLib/`；20 个目录域的第一版地基目录均已结项（见 [`catalog/README.md`](../../catalog/README.md)）。第一版之后的深度扩展见 [`ROADMAP.zh-CN.md`](../../ROADMAP.zh-CN.md)。

### `NuclearAndRadiochemistry` —— 21 个已证条目，326 条定理，地基目录剩余 0 个模块


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M3-DecayChains` | `NuclearAndRadiochemistry/DecayChains.lean` | 23 | 母体、一个放射性子体与稳定终端子体的显式 Bateman 解（异速率与等速率两种情形）、非负性、串级链总核素守恒、子体峰值与活度比、暂态与长期平衡极限 |
| `M3-IsotopeAndStability` | `NuclearAndRadiochemistry/IsotopeAndStability.lean` | 18 | Bethe–Weizsäcker 同量异位质量作为 $Z$ 的严格凸二次型与唯一最稳电荷；Rayleigh 分馏 $R/R_0 = f^{\alpha-1}$ 及由符号决定的单调性；谐振零点动力学同位素效应 $k_H/k_D > 1$ 及高温极限 $\omega_H/\omega_D$ |
| `M4-W2-RadiocarbonDating` | `NuclearAndRadiochemistry/RadiocarbonDating.lean` | 15 | 放射性碳活度的衰减、年龄由平均寿命乘活度比对数给出（含半衰期特例）、破坏单射性的校正曲线平台，以及年龄不确定度的线性传播 |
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

*假设。* 每次衰变为一阶、常数正速率，且恰好产生一个下一物种核；链封闭，无活化或外部源。质量公式为省略对能项的平滑球形液滴；唯一性陈述对实数 $Z$ 量化，配套的整数结果把整数极小定位在该电荷的取下整或上取整，因此相邻整数可能并列。Rayleigh 分馏假设瞬时平衡与常数正分馏因子。KIE 使用含零点能的完整单模谐振配分函数，旁观模式相消。

*地基目录剩余目标。* **无。** 本域最后三个第一版目标——单群中子扩散与临界、含缓发中子的点堆动力学与 inhour 方程、同位素分离因子与级联浓缩——涉及核反应堆临界与同位素级联浓缩，已标记为**超出本开源基础化学目录范围**，因此 [`catalog/domains/NuclearAndRadiochemistry.yaml`](../../catalog/domains/NuclearAndRadiochemistry.yaml) 不再留有活跃条目。至此 20 个目录域的第一版地基目录均已结项（见 [`catalog/README.md`](../../catalog/README.md)）。

### `ComputationalChemistry` —— 27 个已证条目，395 条定理，地基目录剩余 0 个模块


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M3-Equivariance` | `ComputationalChemistry/Equivariance.lean` | 7 | 对平移与 $O(3)$ 不变的势能面，保守力场 $O(3)$ 等变，且净力 $\sum_i F_i = 0$、净力矩 $\sum_i r_i \times F_i = 0$ |
| `M3-MolecularDynamics` | `ComputationalChemistry/MolecularDynamics.lean` | 13 | Velocity Verlet 的 kick–drift–kick 分解：精确时间可逆、辛性 $D\Phi^\top J D\Phi = J$、Jacobian 行列式为 1（Liouville 保体积），以及在谐振子且步长满足 $h^2 k < 4m$ 时的守恒影子能量与全时能量误差界 |
| `M4-W2-ConformationalAveraging` | `ComputationalChemistry/ConformationalAveraging.lean` | 15 | 正且归一的 Boltzmann 构象权重、系综平均与配分函数的界、自由能界及均匀能量平移下的加性规律，以及高能构象贡献的衰减 |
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

*假设。* 等变性要求势能面可微且对整个欧氏群不变。分子动力学采用标准可分 Hamilton 量与逐粒子质量的正性结构；辛性陈述针对映射，而不是有限网格上的数值轨迹。

*地基目录剩余目标。* **无。** 本域全部第一版地基模块均已毕业进入 `ChemPaperLib/`；20 个目录域的第一版地基目录均已结项（见 [`catalog/README.md`](../../catalog/README.md)）。第一版之后的深度扩展见 [`ROADMAP.zh-CN.md`](../../ROADMAP.zh-CN.md)。

---

## 材料、界面与应用化学

### `SurfaceAndCatalysis` —— 23 个已证条目，376 条定理，地基目录剩余 0 个模块


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M1-Simplex` | `SurfaceAndCatalysis/Simplex.lean` | 5 | 正卦限与闭/开单纯形坐标等价；位点守恒恒等式 $\sum_i \theta_i + \theta_* = 1$ |
| `M1-A2` | `Papers/FrumkinMultistationarity` | 11 | 非质量作用 Frumkin/Temkin 侧向相互作用网络：单稳刻画、全局收敛、两中间体 Jacobian 推导、循环亲和 $\log 9 + \eta$、单稳阈值 $a \le 4$、$a > 4$ 时存在恰好三个稳态的窗口（两个稳定结点夹一个鞍点，窗口两端为非退化鞍结分岔）、以及 $a = 6, \eta = 0$ 的显式见证 |
| `M4-W1-LangmuirIsotherm` | `SurfaceAndCatalysis/LangmuirIsotherm.lean` | 24 | Langmuir 等温线及其凹性、Lineweaver–Burk 线性化与容量回收 |
| `M4-W3-CompetitiveLangmuir` | `SurfaceAndCatalysis/CompetitiveLangmuir.lean` | 15 | 双组分竞争 Langmuir 吸附：由位点平衡给出覆盖度，各组分覆盖度随自身压力单调增、随竞争物递减，分离选择性以 Henry 比值表示 |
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

*假设。* 对称相互作用矩阵下的平均场侧向相互作用；位点守恒精确成立，所以状态空间是单纯形而非正卦限。三稳态窗口是关于折叠函数的区间陈述，中间支为鞍点、外侧两支为稳定结点，即**双稳**而非三稳，且不是数值近似。收敛结论针对稳态电流，不是沿每一条轨迹恒定的量。

*地基目录剩余目标。* **无。** 本域全部第一版地基模块均已毕业进入 `ChemPaperLib/`；20 个目录域的第一版地基目录均已结项（见 [`catalog/README.md`](../../catalog/README.md)）。第一版之后的深度扩展见 [`ROADMAP.zh-CN.md`](../../ROADMAP.zh-CN.md)。

### `Electrochemistry` —— 27 个已证条目（另含 1 条 `statement_audited`），760 条定理，地基目录剩余 0 个模块


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M1-ButlerVolmer` | `Electrochemistry/ButlerVolmer.lean` | 4 | 电位耦合的基元电子转移速率、正性、热力学比值恒等式 |
| `M3-Marcus` | `Electrochemistry/Marcus.lean` | 25 | 等力常数的透热（diabatic）自由能抛物线、重组能 $\lambda$、交叉点势垒 $\Delta G^\ddagger = \frac{(\lambda + \Delta G^\circ)^2}{4\lambda}$、反转区单调性与交叉关系（Marcus, Rev. Mod. Phys. 65 (1993) 599–610） |
| `M1-A1` | `Papers/ElectrocatalysisHER_OER` | 8 | Volmer–Heyrovsky–Tafel 与四步 OER 表面网络：二维到一维归约、唯一 NESS 与指数收敛；在非零过电位且参数组热力学一致时，电流非零、熵产生为正；零电流非 Wegscheider 反例；HER 极化严格单调；OER 依转移系数是否落在 $[0,1]$ 表现为单调或负微分电导 |
| `M4-A4` | `Papers/ElectrocatalysisScalingWall` | 21 | 四电子 OER/ORR 循环的热力学标度墙：线性标度关系与循环闭合固定两组不相交步骤能之和，两组均值中的较大值给出最高步骤自由能的下界、进而界定理论过电位，且有显式参数族取到该界；标度墙在临界标度截距处恰好消失 |
| `CMP-NernstPlanckEquilibrium` | `ComparatorChallenges/NernstPlanckEquilibrium.lean` | — | `statement_audited`。在一维电池中，单一物种的零通量微分方程推出 Boltzmann 浓度分布 $c(x) = c(0)\,e^{-\kappa z(\phi(x)-\phi(0))}$；2 个已审声明，一个一般命题与一个见证 |
| `M4-W1-NernstEquation` | `Electrochemistry/NernstEquation.lean` | 22 | Nernst 方程、与平衡常数的关系，以及 Gibbs 能的温度–压力系数 |
| `M4-W3-TafelKinetics` | `Electrochemistry/TafelKinetics.lean` | 15 | 电极动力学的 Tafel 渐近：净阳极电流为正缩放的电流且反向支可忽略、Tafel 对数仿射且斜率由传递系数决定，以及 Tafel 线的常数十倍频平移 |
| `Electrochemistry-TafelIdentifiability` | `Electrochemistry/TafelIdentifiability/` | 239 | Tafel 斜率的机理非唯一性：局部 Tafel 斜率等于十进电压除以表观传递系数，五类动力学模型的显式假设台账、破坏可辨识性的可观测量与证据界，并附中英双语综述 |
| `Conjecture-ElectrocatalysisGlobalLimits` | `Conjectures/ElectrocatalysisGlobalLimits` | 51 | 非平衡多步电催化中的严格全局动力学–热力学极限 |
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

*假设。* Marcus 使用零电子耦合的透热近似、公共正力常数与算术平均重组能；交叉关系另需几何平均前因子。HER 假设内向通量条件与位点守恒；非零电流结论另需 $\eta \ne 0$ 与 `p.ThermodynamicallyConsistent`。OER 假设四步循环上正速率常数，单调性二分由转移系数 $\alpha_i$ 控制。标度墙套件假设平衡电位 $U$ 下的四电子循环满足线性关系 $\Delta G_{\mathrm{OOH}} = \Delta G_{\mathrm{OH}} + c$；其结论给出最高步骤自由能与理论过电位，并有参数族取到过电位下界。

*地基目录剩余目标。* **无。** 本域全部第一版地基模块均已毕业进入 `ChemPaperLib/`；20 个目录域的第一版地基目录均已结项（见 [`catalog/README.md`](../../catalog/README.md)）。第一版之后的深度扩展见 [`ROADMAP.zh-CN.md`](../../ROADMAP.zh-CN.md)。

### `MaterialsAndSolidState` —— 23 个已证条目，413 条定理，地基目录剩余 0 个模块

| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M3-Crystallography` | `MaterialsAndSolidState/Crystallography.lean` | 9 | 倒易格的双正交性、Laue 条件与 Bragg 衍射几何 |
| `M3-BandTheory` | `MaterialsAndSolidState/BandTheory.lean` | 16 | 一维紧束缚色散、群速度、有效质量与 SSH Peierls 能隙 |
| `M4-W2-CrystalPacking` | `MaterialsAndSolidState/CrystalPacking.lean` | 15 | 简单立方、体心立方与面心立方结构由接触条件给出的原子堆积分数，以及严格序 简单立方 < 体心立方 < 面心立方 < 1 |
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

*假设。* 实矩阵的三行是周期格点在笛卡尔坐标下的三个原胞基矢；物理原胞行列式非零，体积取有向体积；倒易基采用物理学惯例，含 $2\pi$ 因子；Miller 指数与直接格点坐标为整数；面间距使用 $\mathbb{R}^3$ 上的欧氏范数。Bragg 关系描述正波长、正面间距、正级次的几何衍射，不涉及结构因子、原子形状因子、吸收、超晶格、非周期结构与空间群手性。链上每个格点一个轨道，最近邻跃迁为实数，无相互作用与自旋–轨道耦合；单原子链的晶格常数与跃迁均为正，群速度与有效质量在曲率非零处分别取 $E'/\hbar$ 与 $\hbar^2/E''$。SSH 链每原胞两个格点，跃迁交替取实数，二聚化独立于晶格能量学给定；其直接带隙在同一波矢上比较两支能量。

*地基目录剩余目标。* **无。** 本域全部第一版地基模块均已毕业进入 `ChemPaperLib/`；20 个目录域的第一版地基目录均已结项（见 [`catalog/README.md`](../../catalog/README.md)）。第一版之后的深度扩展见 [`ROADMAP.zh-CN.md`](../../ROADMAP.zh-CN.md)。

---

### `PolymerAndSoftMatter` —— 23 个已证条目（另含 2 条 `statement_audited`），520 条定理，地基目录剩余 0 个模块


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M3-StepGrowth` | `PolymerAndSoftMatter/StepGrowth.lean` | 30 | Carothers 关系、Schulz–Flory 分布与分散度 $Đ = 1 + p$、Flory–Stockmayer 凝胶阈值 $p_c = 1/(f-1)$ 与重均聚合度发散、树状簇支化模型 |
| `M3-FloryHuggins` | `PolymerAndSoftMatter/FloryHuggins.lean` | 24 | 不可压缩二元格点混合自由能、旋节线、$N \ge 1$ 时唯一临界会溶点 $(\phi_c, \chi_c)$ |
| `CMP-FloryHugginsSpinodal` | `ComparatorChallenges/FloryHugginsSpinodal.lean` | — | `statement_audited`。多组分 Flory–Huggins 旋节线判据：在单形上驻值且 Hessian 在其切空间上正定，是严格局部极小的充分条件；2 条已审陈述 |
| `CONJ-SquareLatticeSAW` | `Conjectures/SquareLatticeSAW.lean` | — | `statement_audited`。方晶格自回避行走的 Nienhuis 标度猜想，以实指数与强渐近形式陈述，另附 $n = 0, 1, 2$ 处行走计数的三条健全性引理；4 个已审声明 |
| `M4-W1-StokesEinstein` | `PolymerAndSoftMatter/StokesEinstein.lean` | 22 | Einstein 关系、Stokes–Einstein 扩散系数与三维均方位移 |
| `M4-W2-SedimentationEquilibrium` | `PolymerAndSoftMatter/SedimentationEquilibrium.lean` | 15 | 沉降平衡的气压式浓度分布及其标高对浮质量与温度的依赖、平衡时漂移–扩散净通量为零，以及离散自由能极小的刻画 |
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

*假设。* 理想逐步增长，转化率 $p$，初始官能团比 $r$；支化模型描述凝胶点以下的树状簇，因此凝胶后连通性不在其范围内。Flory–Huggins 假设不可压缩格点，每个溶剂分子占一位、每条链占 $N$ 位，求导时 $\chi$ 固定。

*地基目录剩余目标。* **无。** 本域全部第一版地基模块均已毕业进入 `ChemPaperLib/`；20 个目录域的第一版地基目录均已结项（见 [`catalog/README.md`](../../catalog/README.md)）。第一版之后的深度扩展见 [`ROADMAP.zh-CN.md`](../../ROADMAP.zh-CN.md)。

### `ChemicalEngineering` —— 24 个已证条目，455 条定理，地基目录剩余 0 个模块


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M3-Reactors` | `ChemicalEngineering/Reactors.lean` | 14 | 严格递增正速率律下 PFR 相对 CSTR 的停留时间占优、$N$-CSTR 级联单调逼近、一阶串联釜；Semenov 稳态与 Frank-Kamenetskii 临界相切 $\psi_c = 1/e$ |
| `M3-Transport` | `ChemicalEngineering/Transport.lean` | 12 | 平板 $(\tanh\phi)/\phi$ 与球形几何的 Thiele 模数与内有效因子：界、严格递减、小/大模数渐近 |
| `M3-Separations` | `ChemicalEngineering/Separations.lean` | 21 | 全回流下 Fenske 最小理论板数、有限板数 Kremser 吸收回收率、原子经济性与 E-因子物料效率界 |
| `M4-W1-HeatExchangerLMTD` | `ChemicalEngineering/HeatExchangerLMTD.lean` | 23 | 对数平均温差上下界、单调性与换热面积恒等式 |
| `M4-W3-HagenPoiseuille` | `ChemicalEngineering/HagenPoiseuille.lean` | 15 | 抛物型 Hagen–Poiseuille 速度剖面（无滑移壁面下径向 ODE 的唯一解）、流量对半径的四次依赖、平均速度与壁面剪切 |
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

*假设。* 反应器假设体积流量恒定、无压降与温梯、理想平推流或完全混合，且操作区间内消耗速率正、严格递增。Semenov 模型采用集总热容、单一零级 Arrhenius 热源、线性 Newton 冷却，并仅在指数项上做 Frank-Kamenetskii 线性化。输运假设等温一阶反应、常数扩散系数、Fick 准稳态扩散、无外传质阻力、Thiele 模数严格为正。分离假设理想级与恒定摩尔流；Fenske 另需恒定相对挥发度 $\alpha > 1$ 与全回流；Kremser 使用有限正吸收因子 $A = L/(mV)$、稀溶质、线性平衡关系与无溶质入口溶剂（或以入口平衡为基准的浓度）。

*地基目录剩余目标。* **无。** 本域全部第一版地基模块均已毕业进入 `ChemPaperLib/`；20 个目录域的第一版地基目录均已结项（见 [`catalog/README.md`](../../catalog/README.md)）。第一版之后的深度扩展见 [`ROADMAP.zh-CN.md`](../../ROADMAP.zh-CN.md)。

---

### `EnvironmentalAndGeochemistry` —— 23 个已证条目，439 条定理，地基目录剩余 0 个模块


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M3-AquaticAndPourbaix` | `EnvironmentalAndGeochemistry/AquaticAndPourbaix.lean` | 21 | Pourbaix 优势域为仿射半空间之交及其连续性与重叠结构、具有共同 Nernst 斜率的水稳定窗口、碳酸盐 Bjerrum 物种单纯形与碱度守恒及 Revelle 缓冲因子 |
| `M3-AtmosphericAndBoxModels` | `EnvironmentalAndGeochemistry/AtmosphericAndBoxModels.lean` | 23 | Leighton $\mathrm{NO}_x$–$\mathrm{O}_3$ 光稳态、Chapman 臭氧平衡的精确二次式与平方根近似及忽略判据、开放线性 Metzler 箱室模型的唯一稳态与停留时间恒等式 $\tau = \mathbf{1}^\top M^*/F_{\mathrm{in}}$ |
| `M4-W2-IsotopeMixing` | `EnvironmentalAndGeochemistry/IsotopeMixing.lean` | 15 | δ 记号同位素比值作为仿射映射、守恒总量的两端元质量平衡、混合物的精确同位素组成，以及由实测 δ 反推混合分数 |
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

*假设。* Pourbaix 坐标为 $(E_h, \mathrm{pH})$；固定氧化态与配位态时每个物种的自由能为仿射函数，平衡取有限物种族上的全局最小值，忽略动力学亚稳性，因此优势域可能为空或无界。单位活度下氢与氧边界共享斜率 $-RT\ln 10/F$。碳酸盐系统封闭、稀溶液、活度系数为 1、解离常数正。大气模型采用稳态光化学平衡、理想气体、均匀温度与光解速率、忽略输运；Leighton 平衡吸收 $\mathrm{O} + \mathrm{NO}_2 \to \mathrm{NO} + \mathrm{O}_2$ 支路。箱室模型良好混合、源非负恒定、一阶交换与流出、系数时不变、无化学转化，且每个隔室都能到达流出。

*地基目录剩余目标。* **无。** 本域全部第一版地基模块均已毕业进入 `ChemPaperLib/`；20 个目录域的第一版地基目录均已结项（见 [`catalog/README.md`](../../catalog/README.md)）。第一版之后的深度扩展见 [`ROADMAP.zh-CN.md`](../../ROADMAP.zh-CN.md)。

