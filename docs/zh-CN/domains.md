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
| `M4-W5-CauchyBinet` | `Foundations/CauchyBinet.lean` | 15 | Cauchy-Binet 公式与 Gram 行列式体积 |
| `M4-W5-Gershgorin` | `Foundations/Gershgorin.lean` | 15 | Gershgorin 圆盘定理与特征值定位 |
| `M4-W7-BirkhoffVonNeumann` | `Foundations/BirkhoffVonNeumann.lean` | 15 | 双随机矩阵的 Birkhoff-von Neumann 定理 |
| `M4-W7-LatticeClosureIteration` | `Foundations/LatticeClosureIteration.lean` | 15 | 有限高度格的定点迭代与化学闭合算子 |
| `M4-W7-SylvesterInertia` | `Foundations/SylvesterInertia.lean` | 15 | Sylvester 惯性定律与二次型分类 |
| `M4-W9-CourantFischer` | `Foundations/CourantFischer.lean` | 15 | Courant-Fischer 极小极大原理与特征值交错 |
| `M4-W13-KKTDuality` | `Foundations/KKTDuality.lean` | 15 | Karush-Kuhn-Tucker 条件与 Lagrangian 对偶 |
| `M4-W13-Majorization` | `Foundations/Majorization.lean` | 15 | Karamata 控制不等式与 Schur 凸性 |
| `M4-W13-MatrixInversionUpdate` | `Foundations/MatrixInversionUpdate.lean` | 15 | Sherman-Morrison-Woodbury 秩一更新恒等式 |
| `M4-W9-MatrixTree` | `Foundations/MatrixTree.lean` | 15 | 矩阵树定理与生成树计数 |
| `M4-W9-PerronFrobenius` | `Foundations/PerronFrobenius.lean` | 15 | 非负矩阵的 Perron-Frobenius 定理 |
| `M4-W13-SchurComplement` | `Foundations/SchurComplement.lean` | 15 | 分块半正定性的 Schur 补判据 |
| `M4-W13-SeparationAndTangent` | `Foundations/SeparationAndTangent.lean` | 15 | 分离超平面定理与 Gibbs 切线构造 |
| `M4-W4-DimensionalAnalysis` | `Foundations/DimensionalAnalysis.lean` | 15 | 量纲分析与 Buckingham π 定理 |
| `M4-W15-MotzkinTransposition` | `Foundations/MotzkinTransposition.lean` | 15 | Motzkin 转置定理与严格多面体择一定理 |
| `M5-W20-WeylInequalities` | `Foundations/WeylInequalities.lean` | 14 | Hermitian 特征值微扰的 Weyl 不等式 |
| `M5-W22-CollatzWielandt` | `Foundations/CollatzWielandt.lean` | 9 | Collatz-Wielandt 公式与谱半径界 |
| `M5-W22-AlgebraicConnectivity` | `Foundations/AlgebraicConnectivity.lean` | 22 | 代数连通度与 Fiedler 不等式 |
| `M5-W24-LogarithmicNorm` | `Foundations/LogarithmicNorm.lean` | 17 | 线性演化的对数范数界 |
| `M5-W29-HoffmanWielandt` | `Foundations/HoffmanWielandt.lean` | 11 | 特征值的 Hoffman-Wielandt 微扰界 |

*假设。* 化学计量是无热力学内容的精确整数算术。底层锥与择一定理在有序域上表述；公开的配平判据使用整数元素矩阵、自然数系数与实数分离证书。此处不假设任何速率律。

*地基目录剩余目标。* **无。** 本域全部第一版地基模块均已毕业进入 `ChemPaperLib/`；20 个目录域的第一版地基目录均已结项（见 [`catalog/README.md`](../../catalog/README.md)）。第一版之后的深度扩展见 [`ROADMAP.zh-CN.md`](../../ROADMAP.zh-CN.md)。

### `Dynamics` —— 22 个已证条目，429 条定理，地基目录剩余 0 个模块


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M1-Flow` | `Dynamics/Flow.lean` | 2 | `Ici 0` 上的全局前向解刻画；Horn–Jackson 赝 Helmholtz 自由能的非负性 |
| `M4-W2-LogisticGrowth` | `Dynamics/LogisticGrowth.lean` | 15 | Logistic 方程的闭式解及其正性与承载容量上下界、严格单调性、向承载容量的收敛、零解与容量两个平衡点，以及正前向解的唯一性 |
| `M4-W5-FirstIntegrals` | `Dynamics/FirstIntegrals.lean` | 15 | 首次积分与保守平面系统 |
| `M4-W5-LinearSystems` | `Dynamics/LinearSystems.lean` | 15 | 线性系统、矩阵指数与稳定性三分 |
| `M4-W5-ScalarFlows` | `Dynamics/ScalarFlows.lean` | 15 | 标量自治流的平衡点分类 |
| `M4-W4-Gronwall` | `Dynamics/Gronwall.lean` | 15 | 化学常微分方程的积分 Gronwall 与 Bihari-LaSalle 比较界 |
| `M4-W12-NagumoTangency` | `Dynamics/NagumoTangency.lean` | 15 | Nagumo 切条件与区域的正向不变性 |
| `M5-W19-DetailedBalance` | `Dynamics/DetailedBalance.lean` | 18 | 连续时间 Markov 链的细致平衡与收敛性 |
| `M5-W20-LaSalle` | `Dynamics/LaSalle.lean` | 17 | Lyapunov 函数与 LaSalle 不变性原理 |
| `M5-W20-BendixsonDulac` | `Dynamics/BendixsonDulac.lean` | 16 | 平面流的 Bendixson-Dulac 否定判据 |
| `M5-W20-KamkeComparison` | `Dynamics/KamkeComparison.lean` | 14 | 合作系统的 Kamke 比较定理 |
| `M5-W21-HartmanGrobman` | `Dynamics/HartmanGrobman.lean` | 19 | Hartman-Grobman 线性化定理 |
| `M5-W22-Brusselator` | `Dynamics/Brusselator.lean` | 19 | Brusselator 的稳态稳定性与 Hopf 分岔起点 |
| `M5-W22-SaddleNodeBifurcation` | `Dynamics/SaddleNodeBifurcation.lean` | 17 | 鞍结分岔的正规形 |
| `M5-W22-LotkaVolterra` | `Dynamics/LotkaVolterra.lean` | 21 | Lotka-Volterra 平面系统：首次积分与中心 |
| `M5-W24-TikhonovReduction` | `Dynamics/TikhonovReduction.lean` | 20 | Tikhonov 奇异摄动与边界层 |
| `M5-W30-PoincareBendixson` | `Dynamics/PoincareBendixson.lean` | 41 | 平面流的 Poincaré-Bendixson 定理 |
| `M5-W30-GlobalAttractor` | `Dynamics/GlobalAttractor.lean` | 16 | 耗散半流的全局吸引子存在性 |
| `M5-W30-GenericConvergence` | `Dynamics/GenericConvergence.lean` | 28 | 不可约合作系统的 Hirsch 通有收敛性（几乎处处准收敛） |
| `M5-W32-StableManifold` | `Dynamics/StableManifold.lean` | 17 | 稳定流形与不稳定流形定理 |
| `M5-W36-CenterManifold` | `Dynamics/CenterManifold.lean` | 36 | 中心流形约化及其近似 |
| `M5-W38-HopfBifurcation` | `Dynamics/HopfBifurcation.lean` | 38 | 一对简单纯虚特征值情形下的 Hopf 分岔定理 |

*假设。* 前向解谓词针对给定初态的自治向量场；不内建光滑性，因为下游结论会把光滑性作为假设传入。Horn–Jackson 能量是正卦限上的有限维构造。Logistic 相关结论假设内禀增长率为正、承载容量为正，并在该区制下成立。

*说明。* `Dynamics/Flow.lean` 刻意保持精简：它承载动力学、催化与箱室模型复用的轨迹词汇，而不是某一域的专属结论。`LogisticGrowth` 是置于此处的第一个具体单物种增长模型。


*地基目录剩余目标。* **无。** 本域全部第一版地基模块均已毕业进入 `ChemPaperLib/`；20 个目录域的第一版地基目录均已结项（见 [`catalog/README.md`](../../catalog/README.md)）。第一版之后的深度扩展见 [`ROADMAP.zh-CN.md`](../../ROADMAP.zh-CN.md)。
---

### `Composition` —— 18 个已证条目，439 条定理，地基目录剩余 0 个模块


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M4-W3-StoichiometricMonoid` | `Composition/StoichiometricMonoid.lean` | 15 | 化学计量作为自由交换幺半群上的单射幺半群同态：元素与反应守恒化为列守恒、反应复合，以及净络合与单项式映射 |
| `M4-W5-PetriNet` | `Composition/PetriNet.lean` | 15 | 反应网络的 Petri 网语义：标识与激发 |
| `M4-W5-WiringDiagrams` | `Composition/WiringDiagrams.lean` | 15 | 接线图与 operad 互连 |
| `M4-W9-OpenNetworks` | `Composition/OpenNetworks.lean` | 15 | 以有限集的余跨射表示开放反应网络 |
| `M5-W19-SymmetricMonoidalNetworks` | `Composition/SymmetricMonoidalNetworks.lean` | 27 | 开放反应网络的对称幺半范畴 |
| `M5-W19-PlaceInvariants` | `Composition/PlaceInvariants.lean` | 13 | 位置不变量与守恒物种池 |
| `M5-W20-TInvariants` | `Composition/TInvariants.lean` | 11 | Petri 网的状态方程与 T 不变量 |
| `M5-W20-SignalFlowGraphs` | `Composition/SignalFlowGraphs.lean` | 38 | 信号流图与控制范畴框架 |
| `M5-W22-DecoratedCospans` | `Composition/DecoratedCospans.lean` | 17 | 以装饰余跨射表达开放系统的语法 |
| `M5-W27-HypergraphCategory` | `Composition/HypergraphCategory.lean` | 11 | 超图范畴与 Frobenius 互连 |
| `M5-W27-GraphicalLinearAlgebra` | `Composition/GraphicalLinearAlgebra.lean` | 37 | 图解线性代数与相互作用的 Hopf 代数 |
| `M5-W27-StochasticPetri` | `Composition/StochasticPetri.lean` | 21 | 随机 Petri 网与质量作用 Markov 生成元 |
| `M5-W28-Lumpability` | `Composition/Lumpability.lean` | 19 | Markov 链的可集总性与精确聚合 |
| `M5-W30-BlackBoxing` | `Composition/BlackBoxing.lean` | 27 | 黑箱化函子与组合式速率定律 |
| `M5-W30-NetworkMorphisms` | `Composition/NetworkMorphisms.lean` | 18 | 网络态射与稳态集的函子性 |
| `M5-W34-RuleSchemes` | `Composition/RuleSchemes.lean` | 28 | 以位点与规则代数表示的基于规则的反应格式 |
| `M5-W34-MarkovComposition` | `Composition/MarkovComposition.lean` | 31 | Markov 过程的组合语义与细致平衡 |
| `M5-W34-PassiveNetworks` | `Composition/PassiveNetworks.lean` | 81 | 无源线性网络、Dirichlet 型与黑箱化 |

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
| `M4-W5-DegreeSequences` | `Structure/DegreeSequences.lean` | 15 | Erdős-Gallai 度序列刻画 |
| `M4-W8-CayleyPrufer` | `Structure/CayleyPrufer.lean` | 15 | 树的 Cayley 公式与 Prüfer 序列 |
| `M4-W8-WienerIndex` | `Structure/WienerIndex.lean` | 15 | 树的 Wiener 指数与极值 |
| `M4-W9-PolyaEnumeration` | `Structure/PolyaEnumeration.lean` | 15 | Pólya 计数定理与循环指数多项式 |
| `M4-W4-AutomorphismActions` | `Structure/AutomorphismActions.lean` | 15 | 自同构群、轨道-稳定子定理与分子图自同构轨道结构 |
| `M4-W18-Planarity` | `Structure/Planarity.lean` | 15 | 组合平面性：Euler 界、细分障碍与直线嵌入 |
| `M5-W19-AdjacencySpectrum` | `Structure/AdjacencySpectrum.lean` | 21 | 分子邻接矩阵的谱半径界 |
| `M5-W19-PointGroupOperations` | `Structure/PointGroupOperations.lean` | 26 | 作为正交变换的点群操作 |
| `M5-W21-CanonicalLabelling` | `Structure/CanonicalLabelling.lean` | 14 | 规范标号与 Morgan 算法 |
| `M5-W21-AlkaneIsomers` | `Structure/AlkaneIsomers.lean` | 18 | 用循环指数计数烷烃构造异构体 |
| `M5-W22-ValenceConstraints` | `Structure/ValenceConstraints.lean` | 17 | 配位数、度数界与分子式约束 |
| `M5-W23-MolecularSpanningTrees` | `Structure/MolecularSpanningTrees.lean` | 23 | 分子骨架的矩阵树定理 |
| `M5-W23-ConnectivityIndex` | `Structure/ConnectivityIndex.lean` | 16 | Randič 连接性指数及其界 |
| `M5-W26-SachsTheorem` | `Structure/SachsTheorem.lean` | 41 | 图特征多项式的 Sachs 定理 |
| `M5-W28-CharacterTables` | `Structure/CharacterTables.lean` | 39 | 特征标表与投影算符 |
| `M5-W28-ChiralityCriterion` | `Structure/ChiralityCriterion.lean` | 20 | 手性判据与非真旋转操作的缺失 |
| `M5-W28-McClelland` | `Structure/McClelland.lean` | 13 | 总 π 电子能量的 McClelland 界 |
| `M5-W32-DegreeBoundedTrees` | `Structure/DegreeBoundedTrees.lean` | 15 | 最大度为四的无标号树 |
| `M5-W32-ColourRefinement` | `Structure/ColourRefinement.lean` | 15 | 颜色细化与一维 Weisfeiler-Leman 稳定性 |
| `M5-W34-MatchingPolynomial` | `Structure/MatchingPolynomial.lean` | 20 | 分子图的匹配多项式与无环多项式 |
| `M5-W34-CoulsonFormula` | `Structure/CoulsonFormula.lean` | 35 | 总 π 电子能量的 Coulson 积分公式 |
| `M5-W35-StereoisomerCounting` | `Structure/StereoisomerCounting.lean` | 29 | 四面体与八面体立体异构体的计数 |
| `M5-W36-TreeIsomorphism` | `Structure/TreeIsomorphism.lean` | 30 | 线性时间树同构与标准形 |
| `M5-W37-HosoyaIndex` | `Structure/HosoyaIndex.lean` | 21 | Hosoya 指数与路径的匹配计数 |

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
| `M4-W5-AngularMomentum` | `QuantumChemistry/AngularMomentum.lean` | 15 | 角动量代数与升降算符 |
| `M4-W5-SlaterDeterminant` | `QuantumChemistry/SlaterDeterminant.lean` | 15 | Slater 行列式与多电子态的反对称性 |
| `M4-W16-KramersDegeneracy` | `QuantumChemistry/KramersDegeneracy.lean` | 15 | 由时间反演对称性得到的 Kramers 简并 |
| `M5-W19-PerturbationSeries` | `QuantumChemistry/PerturbationSeries.lean` | 20 | 非简并 Rayleigh-Schrödinger 微扰级数 |
| `M5-W19-BrillouinTheorem` | `QuantumChemistry/BrillouinTheorem.lean` | 16 | Hartree-Fock 参考态的 Brillouin 定理 |
| `M5-W20-LowdinOrthogonalization` | `QuantumChemistry/LowdinOrthogonalization.lean` | 23 | 非正交轨道的 Löwdin 对称正交化 |
| `M5-W20-GaussianIntegrals` | `QuantumChemistry/GaussianIntegrals.lean` | 25 | Gaussian 乘积定理与 Boys 积分计算 |
| `M5-W21-SlaterCondonRules` | `QuantumChemistry/SlaterCondonRules.lean` | 17 | 行列式之间矩阵元的 Slater-Condon 规则 |
| `M5-W22-ClebschGordan` | `QuantumChemistry/ClebschGordan.lean` | 28 | Clebsch-Gordan 级数与角动量相加 |
| `M5-W23-AdditionTheorem` | `QuantumChemistry/AdditionTheorem.lean` | 20 | 球谐函数加法定理与 Unsöld 定理 |
| `M5-W27-VirialTheorem` | `QuantumChemistry/VirialTheorem.lean` | 23 | Coulomb 本征态的维里定理 |
| `M5-W27-MollerPlesset` | `QuantumChemistry/MollerPlesset.lean` | 25 | Møller-Plesset 二阶相关能 |
| `M5-W28-DegeneratePerturbation` | `QuantumChemistry/DegeneratePerturbation.lean` | 14 | 简并微扰理论与久期方程 |
| `M5-W28-HylleraasUndheimMacDonald` | `QuantumChemistry/HylleraasUndheimMacDonald.lean` | 13 | Hylleraas-Undheim-MacDonald 特征值交错定理 |
| `M5-W29-Koopmans` | `QuantumChemistry/Koopmans.lean` | 14 | 电离势的 Koopmans 定理 |
| `M5-W29-PulayForces` | `QuantumChemistry/PulayForces.lean` | 11 | 有限基组中的 Pulay 力与解析梯度 |
| `M5-W29-RoothaanHall` | `QuantumChemistry/RoothaanHall.lean` | 17 | Roothaan-Hall 自洽场方程 |
| `M5-W29-FermiGoldenRule` | `QuantumChemistry/FermiGoldenRule.lean` | 17 | 含时微扰理论给出的 Fermi 黄金规则 |
| `M5-W32-SecondQuantization` | `QuantumChemistry/SecondQuantization.lean` | 26 | 二次量子化、反对易关系与 Wick 定理 |
| `M5-W32-WignerEckart` | `QuantumChemistry/WignerEckart.lean` | 12 | 球张量算符的 Wigner-Eckart 定理 |
| `M5-W33-CoordinateScaling` | `QuantumChemistry/CoordinateScaling.lean` | 44 | 密度泛函的坐标标度与维里关系 |
| `M5-W35-JahnTeller` | `QuantumChemistry/JahnTeller.lean` | 98 | 轨道简并态的 Jahn-Teller 定理 |
| `M5-W36-CoupledCluster` | `QuantumChemistry/CoupledCluster.lean` | 31 | 耦合簇指数拟设与相关能 |
| `M5-W37-ThomasFermi` | `QuantumChemistry/ThomasFermi.lean` | 35 | Thomas-Fermi 动能泛函及其维里关系 |
| `M5-W38-UniformElectronGas` | `QuantumChemistry/UniformElectronGas.lean` | 45 | 均匀电子气与 Dirac 交换能 |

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
| `M4-W5-ClausiusInequality` | `Thermodynamics/ClausiusInequality.lean` | 15 | Clausius 不等式与孤立系统的熵增 |
| `M4-W5-MaxwellRelations` | `Thermodynamics/MaxwellRelations.lean` | 15 | 由热力学微分的恰当性得到 Maxwell 关系 |
| `M4-W6-FirstLawCycle` | `Thermodynamics/FirstLawCycle.lean` | 15 | 第一定律、循环过程与内能的路径无关性 |
| `M4-W8-Thermochemistry` | `Thermodynamics/Thermochemistry.lean` | 15 | 反应焓的 Hess 定律与 Kirchhoff 定律 |
| `M4-W9-ActivityCoefficients` | `Thermodynamics/ActivityCoefficients.lean` | 15 | 活度、活度系数与非理想混合物中的 Henry 定律 |
| `M4-W9-VanDerWaals` | `Thermodynamics/VanDerWaals.lean` | 15 | Van der Waals 方程、临界点与对应态原理 |
| `M5-W19-HeatCapacityRelations` | `Thermodynamics/HeatCapacityRelations.lean` | 17 | 热容关系与等温压缩率恒等式 |
| `M5-W20-GibbsHelmholtz` | `Thermodynamics/GibbsHelmholtz.lean` | 12 | Helmholtz 势与 Gibbs 势的 Gibbs-Helmholtz 方程 |
| `M5-W21-CarnotTheorems` | `Thermodynamics/CarnotTheorems.lean` | 23 | 任意工作物质循环热机的 Carnot 上限 |
| `M5-W21-ColligativeProperties` | `Thermodynamics/ColligativeProperties.lean` | 25 | 由溶剂化学势相等推出的依数性 |
| `M5-W22-EntropyProduction` | `Thermodynamics/EntropyProduction.lean` | 31 | 局部熵产生与最小熵产生原理 |
| `M5-W24-MaxwellConstruction` | `Thermodynamics/MaxwellConstruction.lean` | 23 | Maxwell 等面积构造与液汽共存 |
| `M5-W24-VirialExpansion` | `Thermodynamics/VirialExpansion.lean` | 24 | 维里状态方程与第二维里系数 |
| `M5-W24-JouleThomson` | `Thermodynamics/JouleThomson.lean` | 19 | Joule-Thomson 膨胀与反转曲线 |
| `M5-W25-CaratheodoryIntegrability` | `Thermodynamics/CaratheodoryIntegrability.lean` | 47 | Carathéodory 可积性与熵及绝对温度的存在性 |
| `M5-W25-GibbsAdsorption` | `Thermodynamics/GibbsAdsorption.lean` | 18 | Gibbs 吸附等温线与表面过剩 |
| `M5-W26-ChemicalEquilibrium` | `Thermodynamics/ChemicalEquilibrium.lean` | 32 | 化学平衡、反应商与标准 Gibbs 能 |
| `M5-W27-LeChatelierBraun` | `Thermodynamics/LeChatelierBraun.lean` | 20 | 稳定平衡的 Le Chatelier-Braun 响应 |
| `M5-W29-ThirdLawNernst` | `Thermodynamics/ThirdLawNernst.lean` | 19 | Nernst 热定理、热力学第三定律与绝对零度的不可达到性 |
| `M5-W31-OsmoticVirial` | `Thermodynamics/OsmoticVirial.lean` | 16 | 渗透维里展开与 McMillan-Mayer 第二系数 |
| `M5-W31-OnsagerReciprocity` | `Thermodynamics/OnsagerReciprocity.lean` | 18 | 由微观可逆性得到 Onsager 倒易关系 |
| `M5-W31-MaximumWork` | `Thermodynamics/MaximumWork.lean` | 21 | 最大功定理、可用能与火用 |
| `M5-W34-VanTHoffEquation` | `Thermodynamics/VanTHoffEquation.lean` | 12 | Van 't Hoff 方程与平衡的温度响应 |
| `M5-W34-ClapeyronEquation` | `Thermodynamics/ClapeyronEquation.lean` | 15 | 相共存的 Clapeyron 与 Clausius-Clapeyron 方程 |
| `M5-W34-DeDonderAffinity` | `Thermodynamics/DeDonderAffinity.lean` | 16 | De Donder 亲和势与化学反应的熵产生 |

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
| `M4-W5-MicrocanonicalEnsemble` | `StatisticalMechanics/MicrocanonicalEnsemble.lean` | 15 | 微正则系综、等先验概率与 Boltzmann 熵 |
| `M4-W6-RandomWalkDiffusion` | `StatisticalMechanics/RandomWalkDiffusion.lean` | 15 | 随机游走、Gaussian 扩散极限与扩散方程 |
| `M4-W8-DensityOfStates` | `StatisticalMechanics/DensityOfStates.lean` | 15 | 态密度及其与配分函数的 Laplace 变换关系 |
| `M4-W8-KineticTheory` | `StatisticalMechanics/KineticTheory.lean` | 15 | 动理论、Maxwell 速度分布与碰撞频率 |
| `M4-W14-ChemicalEquilibriumStatMech` | `StatisticalMechanics/ChemicalEquilibriumStatMech.lean` | 15 | 由分子配分函数给出的化学平衡统计力学 |
| `M5-W19-IsingChain` | `StatisticalMechanics/IsingChain.lean` | 18 | 一维 Ising 模型、转移矩阵与相变的不存在性 |
| `M5-W19-BrownianLangevin` | `StatisticalMechanics/BrownianLangevin.lean` | 17 | Langevin 动力学、Einstein 关系与 Stokes-Einstein 扩散系数 |
| `M5-W20-EinsteinSolid` | `StatisticalMechanics/EinsteinSolid.lean` | 14 | Einstein 固体、谐振子配分函数与 Dulong-Petit 极限 |
| `M5-W21-PlanckRadiation` | `StatisticalMechanics/PlanckRadiation.lean` | 29 | 光子气体、Planck 谱与 Stefan-Boltzmann 定律 |
| `M5-W21-StructureFactor` | `StatisticalMechanics/StructureFactor.lean` | 27 | 对分布函数、结构因子与压缩率求和规则 |
| `M5-W23-TwoLevelSystem` | `StatisticalMechanics/TwoLevelSystem.lean` | 35 | 两能级系统、Schottky 反常与负温度 |
| `M5-W23-EnsembleEquivalence` | `StatisticalMechanics/EnsembleEquivalence.lean` | 32 | 微正则系综与正则系综的等价性 |
| `M5-W23-FreeEnergyPerturbation` | `StatisticalMechanics/FreeEnergyPerturbation.lean` | 19 | 自由能微扰与热力学积分 |
| `M5-W25-FermiGas` | `StatisticalMechanics/FermiGas.lean` | 31 | 理想 Fermi 气体、Fermi 能与 Sommerfeld 热容 |
| `M5-W26-MeanFieldMagnetization` | `StatisticalMechanics/MeanFieldMagnetization.lean` | 30 | 平均场磁化强度、临界温度与磁化率发散 |
| `M5-W27-DebyeModel` | `StatisticalMechanics/DebyeModel.lean` | 18 | Debye 模型、声子态密度与低温下的 T³ 定律 |
| `M5-W27-TransferMatrix` | `StatisticalMechanics/TransferMatrix.lean` | 21 | 转移矩阵方法与 Perron-Frobenius 自由能密度 |
| `M5-W28-KuboLinearResponse` | `StatisticalMechanics/KuboLinearResponse.lean` | 33 | Kubo 线性响应与平衡相关函数 |
| `M5-W30-FokkerPlanck` | `StatisticalMechanics/FokkerPlanck.lean` | 29 | Fokker-Planck 方程、Kramers-Moyal 截断与稳态解 |
| `M5-W31-BoseEinsteinCondensation` | `StatisticalMechanics/BoseEinsteinCondensation.lean` | 34 | 理想 Bose 气体的 Bose-Einstein 凝聚 |
| `M5-W31-HardSphereFluid` | `StatisticalMechanics/HardSphereFluid.lean` | 22 | 硬球流体、Percus-Yevick 接触值与 Carnahan-Starling 方程 |
| `M5-W33-BlockSpinRG` | `StatisticalMechanics/BlockSpinRG.lean` | 26 | 块自旋重整化、不动点与标度指数 |
| `M5-W33-LandauTheory` | `StatisticalMechanics/LandauTheory.lean` | 28 | Landau 自由能展开与二级相变 |
| `M5-W34-LatticeGas` | `StatisticalMechanics/LatticeGas.lean` | 26 | 格气模型、Langmuir 等温线与 Ising 对应 |
| `M5-W35-NonequilibriumWork` | `StatisticalMechanics/NonequilibriumWork.lean` | 44 | Jarzynski 等式、Crooks 定理与非平衡功关系 |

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
| `M4-W5-FirstOrderRateLaws` | `Kinetics/FirstOrderRateLaws.lean` | 15 | 一级速率定律、半衰期与指数衰减 |
| `M4-W10-DiffusionControlled` | `Kinetics/DiffusionControlled.lean` | 15 | 扩散控制反应速率与 Smoluchowski 遭遇速率 |
| `M4-W13-AcidBaseCatalysis` | `Kinetics/AcidBaseCatalysis.lean` | 15 | 广义酸碱催化与 Brønsted 关系 |
| `M4-W13-RadicalPolymerization` | `Kinetics/RadicalPolymerization.lean` | 15 | 自由基聚合动力学与动力学链长 |
| `M4-W16-TransitionStateTheory` | `Kinetics/TransitionStateTheory.lean` | 15 | Eyring 过渡态理论与活化参数 |
| `M5-W19-LindemannFalloff` | `Kinetics/LindemannFalloff.lean` | 25 | 单分子反应的 Lindemann-Hinshelwood 压力衰减 |
| `M5-W19-ReversibleFirstOrder` | `Kinetics/ReversibleFirstOrder.lean` | 12 | 可逆一级反应及其趋近平衡 |
| `M5-W20-EnzymeInhibition` | `Kinetics/EnzymeInhibition.lean` | 23 | 竞争性与非竞争性酶抑制 |
| `M5-W21-StochasticSimulation` | `Kinetics/StochasticSimulation.lean` | 41 | Gillespie 随机模拟算法与化学主方程 |
| `M5-W22-ParallelReactions` | `Kinetics/ParallelReactions.lean` | 15 | 平行竞争反应与产物支化选择性 |
| `M5-W22-SecondOrderRateLaws` | `Kinetics/SecondOrderRateLaws.lean` | 23 | 二级速率定律与浓度倒数的线性关系 |
| `M5-W23-SurfaceCatalysis` | `Kinetics/SurfaceCatalysis.lean` | 17 | Campbell 速率控制度与微观动力学敏感度加和 |
| `M5-W23-KineticIsotopeEffect` | `Kinetics/KineticIsotopeEffect.lean` | 19 | 由过渡态配分函数给出的 Bigeleisen 动力学同位素效应理论 |
| `M5-W23-ActivationVolume` | `Kinetics/ActivationVolume.lean` | 12 | 活化体积与速率常数的压力依赖 |
| `M5-W24-KramersEscape` | `Kinetics/KramersEscape.lean` | 27 | Kramers 逃逸速率与摩擦转折 |
| `M5-W27-EquilibriumFromKinetics` | `Kinetics/EquilibriumFromKinetics.lean` | 11 | 由正向与逆向速率常数得到平衡常数 |
| `M5-W28-RelaxationStability` | `Kinetics/RelaxationStability.lean` | 23 | 反应网络稳态的线性稳定性与弛豫 |
| `M5-W29-RRKMRate` | `Kinetics/RRKMRate.lean` | 19 | RRKM 微正则速率及其热平均 |
| `M5-W29-ChainBranching` | `Kinetics/ChainBranching.lean` | 27 | 链支化、退化支化与爆炸极限 |
| `M5-W32-MeanFieldLimit` | `Kinetics/MeanFieldLimit.lean` | 38 | 质量作用动力学的平均场极限与大数定律 |
| `M5-W33-DetailedBalance` | `Kinetics/DetailedBalance.lean` | 19 | 细致平衡、Wegscheider 条件与热力学一致性 |
| `M5-W35-Autocatalysis` | `Kinetics/Autocatalysis.lean` | 38 | 自催化、双稳性与着火-熄火滞后 |
| `M5-W35-SensitivityControl` | `Kinetics/SensitivityControl.lean` | 23 | 代谢控制分析、控制系数与加和定理 |
| `M5-W37-OscillatoryInstability` | `Kinetics/OscillatoryInstability.lean` | 41 | Brusselator 中的振荡不稳定性与 Hopf 分岔 |

*假设。* 有限网络上的质量作用动力学与正常数速率；经典反应图约定要求 `HasDistinctComplexes`，因为核心允许不同顶点标签具有相同复合物向量。三个 GAC 陈述的假设集不同：一般定理只假设正速率、正复平衡见证与正初态，弱可逆与 persistence 在证明内部导出；Wiuf 定理把 siphon 与 diamond 条件作为前提；局部排边界则假设带正状态的全局前向解及补集上的极限。

*地基目录剩余目标。* **无。** 本域全部第一版地基模块均已毕业进入 `ChemPaperLib/`；20 个目录域的第一版地基目录均已结项（见 [`catalog/README.md`](../../catalog/README.md)）。弱可逆质量作用网络之外的持久性，以及一般多稳态与 Hopf 阈值，仍是开放研究问题，见 [`Conjectures/README.zh-CN.md`](../../Conjectures/README.zh-CN.md)。

### `SpectroscopyAndPhotochemistry` —— 26 个已证条目，610 条定理，地基目录剩余 0 个模块


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M3-SelectionRules` | `SpectroscopyAndPhotochemistry/SelectionRules.lean` | 30 | 含中心对合的群上的互斥定则：红外算符与反演反对易、拉曼算符与之对易，因此**同一对反演本征态**上的两个跃迁矩阵元不能同时非零；Morse 振子有限束缚能级与 Birge–Sponer 解离求和 |
| `M3-Photophysics` | `SpectroscopyAndPhotochemistry/Photophysics.lean` | 21 | Jablonski 量子产率守恒与 Stern–Volmer 猝灭；单一阻尼相干给出的 Lorentz 线型及 $\mathrm{FWHM} = 2/T_2$；弱激发 Bloch 稳态吸收与色散 |
| `M4-W2-RotationalSpectrum` | `SpectroscopyAndPhotochemistry/RotationalSpectrum.lean` | 15 | 刚性转子的转动能级、等间距谱线位置与恒定间距，以及带峰值转动量子数、单调上升再下降的热强度包络 |
| `M4-W5-ChemicalShift` | `SpectroscopyAndPhotochemistry/ChemicalShift.lean` | 15 | 核屏蔽、化学位移与不依赖外场的 ppm 标度 |
| `M4-W5-KoopmansIonization` | `SpectroscopyAndPhotochemistry/KoopmansIonization.lean` | 15 | Koopmans 定理与由轨道能量给出的电离能 |
| `M4-W10-DopplerBroadening` | `SpectroscopyAndPhotochemistry/DopplerBroadening.lean` | 15 | Doppler 展宽、Gaussian 线型与 Voigt 线型 |
| `M4-W9-EinsteinCoefficients` | `SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean` | 15 | Einstein 系数、受激辐射与 Planck 定律 |
| `M4-W9-VibrationalNormalModes` | `SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean` | 15 | 多原子分子的简正模式与 GF 特征值问题 |
| `M4-W14-StarkEffect` | `SpectroscopyAndPhotochemistry/StarkEffect.lean` | 15 | 刚性转子与极性分子的 Stark 效应 |
| `M5-W21-TermSymbols` | `SpectroscopyAndPhotochemistry/TermSymbols.lean` | 20 | 原子谱项符号、Russell-Saunders 耦合与 Hund 规则 |
| `M5-W21-FluorescenceAnisotropy` | `SpectroscopyAndPhotochemistry/FluorescenceAnisotropy.lean` | 24 | 稳态荧光各向异性与 Perrin 方程 |
| `M5-W21-RamanScattering` | `SpectroscopyAndPhotochemistry/RamanScattering.lean` | 26 | Raman 散射、Stokes-反 Stokes 强度比与极化率选择定则 |
| `M5-W21-FranckCondon` | `SpectroscopyAndPhotochemistry/FranckCondon.lean` | 23 | Franck-Condon 因子、垂直跃迁与反射原理 |
| `M5-W21-TwoLevelRabi` | `SpectroscopyAndPhotochemistry/TwoLevelRabi.lean` | 21 | 两能级 Rabi 振荡与旋转波近似 |
| `M5-W23-CircularDichroism` | `SpectroscopyAndPhotochemistry/CircularDichroism.lean` | 18 | 圆二色性、旋转强度与 Kuhn 不对称因子 |
| `M5-W25-LaserGain` | `SpectroscopyAndPhotochemistry/LaserGain.lean` | 33 | 激光增益、粒子数反转与阈值条件 |
| `M5-W25-SpinEcho` | `SpectroscopyAndPhotochemistry/SpinEcho.lean` | 34 | 自旋回波、静态失相的重聚焦与横向弛豫 |
| `M5-W25-MoessbauerEffect` | `SpectroscopyAndPhotochemistry/MoessbauerEffect.lean` | 42 | Mössbauer 效应、无反冲分数与同质异能移 |
| `M5-W25-LineShapeTheory` | `SpectroscopyAndPhotochemistry/LineShapeTheory.lean` | 24 | Kubo 线型理论、相关函数与运动窄化 |
| `M5-W31-FermiGoldenRule` | `SpectroscopyAndPhotochemistry/FermiGoldenRule.lean` | 15 | Fermi 黄金规则与指数衰减适用的区间 |
| `M5-W31-ZeemanEffect` | `SpectroscopyAndPhotochemistry/ZeemanEffect.lean` | 26 | Zeeman 效应、Lande g 因子与磁子能级分裂 |
| `M5-W31-ResonanceEnergyTransfer` | `SpectroscopyAndPhotochemistry/ResonanceEnergyTransfer.lean` | 38 | Förster 共振能量转移与六次方距离定律 |
| `M5-W31-ExcitonCoupling` | `SpectroscopyAndPhotochemistry/ExcitonCoupling.lean` | 21 | Kasha 激子耦合、Davydov 分裂与二聚体选择定则 |
| `M5-W31-RamanDepolarization` | `SpectroscopyAndPhotochemistry/RamanDepolarization.lean` | 35 | Raman 去偏振比与振动对称性分类 |
| `M5-W36-HyperfineStructure` | `SpectroscopyAndPhotochemistry/HyperfineStructure.lean` | 26 | 核自旋耦合产生的超精细结构 |
| `M5-W36-TwoPhotonAbsorption` | `SpectroscopyAndPhotochemistry/TwoPhotonAbsorption.lean` | 28 | 双光子吸收及其对光强的二次方依赖 |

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
| `M4-W7-AlkaneConformationalAnalysis` | `OrganicAndInorganic/AlkaneConformationalAnalysis.lean` | 15 | 烷烃旋转异构体的扭转势与 Boltzmann 布居 |
| `M4-W8-BensonGroupAdditivity` | `OrganicAndInorganic/BensonGroupAdditivity.lean` | 15 | 理想气体热化学的 Benson 基团加和法 |
| `M4-W8-CarbocationHyperconjugationStability` | `OrganicAndInorganic/CarbocationHyperconjugationStability.lean` | 15 | 碳正离子稳定性、超共轭与取代基排序 |
| `M4-W8-VSEPRGeometryPrediction` | `OrganicAndInorganic/VSEPRGeometryPrediction.lean` | 15 | 价层电子对互斥理论：中心原子电子域数分类与孤对电子排布 |
| `M4-W4-CurtinHammettPrinciple` | `OrganicAndInorganic/CurtinHammettPrinciple.lean` | 15 | Curtin-Hammett 原理：构象预平衡与产物比 |
| `M4-W14-CyclohexaneConformersAndAValues` | `OrganicAndInorganic/CyclohexaneConformersAndAValues.lean` | 15 | 环己烷构象、环翻转与直立-平伏自由能差 |
| `M4-W14-ProchiralityAndStereotopicFaces` | `OrganicAndInorganic/ProchiralityAndStereotopicFaces.lean` | 15 | 立位关系与由取代试验判定的前手性 |
| `M4-W14-SN2WaldenInversion` | `OrganicAndInorganic/SN2WaldenInversion.lean` | 15 | 双分子亲核取代：背面进攻与 Walden 构型翻转 |
| `M4-W14-E2AntiPeriplanarElimination` | `OrganicAndInorganic/E2AntiPeriplanarElimination.lean` | 15 | 反式共平面 E2 消除的立体电子要求 |
| `M4-W14-GrunwaldWinsteinSolventScale` | `OrganicAndInorganic/GrunwaldWinsteinSolventScale.lean` | 15 | Grunwald-Winstein 溶剂解相关关系与溶剂电离能力 |
| `M4-W14-BellEvansPolanyiRelation` | `OrganicAndInorganic/BellEvansPolanyiRelation.lean` | 15 | Bell-Evans-Polanyi 局部线性自由能关系 |
| `M4-W14-RadicalHalogenationSelectivity` | `OrganicAndInorganic/RadicalHalogenationSelectivity.lean` | 15 | 自由基卤代的选择性与 Hammond 假设 |
| `M4-W14-ChelateEffect` | `OrganicAndInorganic/ChelateEffect.lean` | 15 | 作为平动熵效应的螯合效应与大环效应 |
| `M4-W14-LigandSubstitutionMechanisms` | `OrganicAndInorganic/LigandSubstitutionMechanisms.lean` | 15 | 平面四方铂(II) 的配体取代机理与反位效应 |
| `M4-W15-HundsRulesTermSymbols` | `OrganicAndInorganic/HundsRulesTermSymbols.lean` | 15 | 由微观状态计数得到的 Hund 规则与谱项符号 |
| `M4-W16-KineticIsotopeEffect` | `OrganicAndInorganic/KineticIsotopeEffect.lean` | 15 | 由零点能差得到的一级动力学同位素效应 |
| `M4-W16-HSABHardness` | `OrganicAndInorganic/HSABHardness.lean` | 15 | 绝对硬度、亲电性与 Parr-Pearson 电荷转移模型 |
| `M4-W16-WadeMingosClusterRules` | `OrganicAndInorganic/WadeMingosClusterRules.lean` | 15 | 多面体硼烷与碳硼烷的 Wade-Mingos 规则 |
| `M4-W16-IrvingWilliamsSeries` | `OrganicAndInorganic/IrvingWilliamsSeries.lean` | 15 | Irving-Williams 序列：3d 稳定性的双峰趋势 |
| `M4-W17-FrontierOrbitalPerturbation` | `OrganicAndInorganic/FrontierOrbitalPerturbation.lean` | 15 | 前线轨道微扰理论：能隙、电荷与电子转移控制 |
| `M4-W17-JahnTellerTheorem` | `OrganicAndInorganic/JahnTellerTheorem.lean` | 15 | Jahn-Teller 定理：轨道简并态的自发对称破缺 |
| `M4-W18-CycloadditionSigmatropicRules` | `OrganicAndInorganic/CycloadditionSigmatropicRules.lean` | 15 | 环加成与 σ 迁移的 Woodward-Hoffmann 规则 |
| `M4-W18-OrganometallicCatalyticCycle` | `OrganicAndInorganic/OrganometallicCatalyticCycle.lean` | 15 | 催化循环的质量衡算、转换频率与热力学一致性 |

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
| `M4-W6-ConductometricTitration` | `AnalyticalChemistry/ConductometricTitration.lean` | 15 | 电导滴定与折点识别 |
| `M4-W6-DetectionLimitsFiguresOfMerit` | `AnalyticalChemistry/DetectionLimitsFiguresOfMerit.lean` | 15 | 线性校准的检出限与品质因数 |
| `M4-W6-KineticMethodsOfAnalysis` | `AnalyticalChemistry/KineticMethodsOfAnalysis.lean` | 15 | 动力学分析法：初速率法与固定时间法 |
| `M4-W7-QualityControlCharts` | `AnalyticalChemistry/QualityControlCharts.lean` | 15 | 分析测量的统计质量控制图 |
| `M4-W7-RedoxIndicatorTransition` | `AnalyticalChemistry/RedoxIndicatorTransition.lean` | 15 | 氧化还原指示剂的变色范围与终点检测 |
| `M4-W10-MethodValidationStatistics` | `AnalyticalChemistry/MethodValidationStatistics.lean` | 15 | 分析方法的统计比较：偏倚、精密度与离群值 |
| `M4-W10-PhotometricErrorPropagation` | `AnalyticalChemistry/PhotometricErrorPropagation.lean` | 15 | 光度法的误差传播与最佳透射率 |
| `M4-W10-StandardAdditionAndInternalStandard` | `AnalyticalChemistry/StandardAdditionAndInternalStandard.lean` | 15 | 标准加入法与内标法 |
| `M4-W10-WeightedCalibrationRegression` | `AnalyticalChemistry/WeightedCalibrationRegression.lean` | 15 | 异方差校准的加权最小二乘 |
| `M4-W11-ComplexometricAndRedoxTitration` | `AnalyticalChemistry/ComplexometricAndRedoxTitration.lean` | 15 | 配位滴定与氧化还原滴定的可行性 |
| `M4-W11-IonSelectiveElectrodeSelectivity` | `AnalyticalChemistry/IonSelectiveElectrodeSelectivity.lean` | 15 | 离子选择电极响应与 Nikolsky-Eisenman 选择性 |
| `M4-W11-SolventExtractionDistribution` | `AnalyticalChemistry/SolventExtractionDistribution.lean` | 15 | 溶剂萃取、分配比与多级萃取 |
| `M4-W11-IsotopeDilutionMassSpectrometry` | `AnalyticalChemistry/IsotopeDilutionMassSpectrometry.lean` | 15 | 同位素稀释质谱法与最佳混合同位素比 |
| `M4-W11-SignalAveragingAndFiltering` | `AnalyticalChemistry/SignalAveragingAndFiltering.lean` | 15 | 信号平均、滤波与匹配滤波器 |
| `M4-W11-CoulometricAnalysis` | `AnalyticalChemistry/CoulometricAnalysis.lean` | 15 | 库仑分析与 Faraday 定律 |
| `M4-W15-PolyproticSpeciationAndTitration` | `AnalyticalChemistry/PolyproticSpeciationAndTitration.lean` | 15 | 多元酸的物种分布、电荷平衡与滴定曲线 |
| `M4-W15-IsotopePatternMassSpectrometry` | `AnalyticalChemistry/IsotopePatternMassSpectrometry.lean` | 15 | 质谱中的同位素分布模式 |
| `M4-W16-FourierTransformInstrumentation` | `AnalyticalChemistry/FourierTransformInstrumentation.lean` | 15 | Fourier 变换仪器：采样、分辨率与切趾 |
| `M4-W16-PrincipalComponentCalibration` | `AnalyticalChemistry/PrincipalComponentCalibration.lean` | 15 | 主成分校准与低秩近似 |
| `M5-W24-ActivityCoefficientsDebyeHuckel` | `AnalyticalChemistry/ActivityCoefficientsDebyeHuckel.lean` | 26 | 考虑有限离子尺寸的扩展 Debye-Hückel 活度修正 |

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
| `M4-W6-DegreeOfReductionBalance` | `Biochemistry/DegreeOfReductionBalance.lean` | 15 | 还原度与理论生物质产率 |
| `M4-W6-OsmoticVirial` | `Biochemistry/OsmoticVirial.lean` | 15 | 蛋白质溶液的渗透维里展开 |
| `M4-W7-ProteinChargeIsoelectricPoint` | `Biochemistry/ProteinChargeIsoelectricPoint.lean` | 15 | 蛋白质净电荷、缓冲作用与等电点 |
| `M4-W6-ScatchardAnalysis` | `Biochemistry/ScatchardAnalysis.lean` | 15 | Scatchard 变换及其统计局限 |
| `M4-W11-ProteinLigandBindingAdair` | `Biochemistry/ProteinLigandBindingAdair.lean` | 15 | 结合多项式、Adair 方程与 Hill 系数 |
| `M4-W11-EnergyChargeCoupling` | `Biochemistry/EnergyChargeCoupling.lean` | 15 | 腺苷酸能荷与热力学耦合 |
| `M4-W11-NucleicAcidMelting` | `Biochemistry/NucleicAcidMelting.lean` | 15 | 核酸熔解、最近邻加和性与杂交 |
| `M4-W11-ProtonMotiveForce` | `Biochemistry/ProtonMotiveForce.lean` | 15 | 化学渗透耦合与质子动势 |
| `M4-W11-SequenceAlignmentOptimality` | `Biochemistry/SequenceAlignmentOptimality.lean` | 15 | 序列比对中动态规划的最优性 |
| `M4-W11-EnzymeTemperatureOptimum` | `Biochemistry/EnzymeTemperatureOptimum.lean` | 15 | 由 Arrhenius 活化与热失活给出的酶最适温度 |
| `M4-W11-PhotosyntheticQuantumRequirement` | `Biochemistry/PhotosyntheticQuantumRequirement.lean` | 15 | Z 方案的化学计量与光合作用的热力学光子需求 |
| `M4-W11-PHRateProfile` | `Biochemistry/PHRateProfile.lean` | 15 | pH-速率曲线与活性位电离 |
| `M4-W15-AllostericMWCModel` | `Biochemistry/AllostericMWCModel.lean` | 15 | Monod-Wyman-Changeux 两态别构模型 |
| `M4-W15-MetabolicControlAnalysis` | `Biochemistry/MetabolicControlAnalysis.lean` | 15 | 代谢控制分析：加和定理与连接定理 |
| `M4-W15-MembranePotentialGHK` | `Biochemistry/MembranePotentialGHK.lean` | 15 | 电化学势与 Goldman-Hodgkin-Katz 方程 |
| `M4-W15-ZeroOrderUltrasensitivity` | `Biochemistry/ZeroOrderUltrasensitivity.lean` | 15 | 共价修饰循环中的零级超敏感 |
| `M4-W15-WymanLinkage` | `Biochemistry/WymanLinkage.lean` | 15 | 配体结合与效应物结合之间的 Wyman 联系关系 |
| `M4-W15-KineticProofreading` | `Biochemistry/KineticProofreading.lean` | 15 | 动力学校对与保真度的能量代价 |
| `M4-W16-BisubstrateKinetics` | `Biochemistry/BisubstrateKinetics.lean` | 15 | 双底物动力学与机理判别 |
| `M4-W16-PathwayThermodynamicFeasibility` | `Biochemistry/PathwayThermodynamicFeasibility.lean` | 15 | 稳态通路通量的热力学可行性 |
| `M5-W28-EnzymeInhibitionKinetics` | `Biochemistry/EnzymeInhibitionKinetics.lean` | 21 | 反竞争性与混合型酶抑制及 Dixon 图诊断 |

*假设。* 稳态通量分析假设固定化学计量矩阵与有限通量界；不可逆性正是通量锥为尖的条件，热力学环路律过滤仍是开放项。QSSA 带显式速率与初值正性，不假设小参数。

*地基目录剩余目标。* **无。** 本域全部第一版地基模块均已毕业进入 `ChemPaperLib/`；20 个目录域的第一版地基目录均已结项（见 [`catalog/README.md`](../../catalog/README.md)）。第一版之后的深度扩展见 [`ROADMAP.zh-CN.md`](../../ROADMAP.zh-CN.md)。

### `NuclearAndRadiochemistry` —— 21 个已证条目，326 条定理，地基目录剩余 0 个模块


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M3-DecayChains` | `NuclearAndRadiochemistry/DecayChains.lean` | 23 | 母体、一个放射性子体与稳定终端子体的显式 Bateman 解（异速率与等速率两种情形）、非负性、串级链总核素守恒、子体峰值与活度比、暂态与长期平衡极限 |
| `M3-IsotopeAndStability` | `NuclearAndRadiochemistry/IsotopeAndStability.lean` | 18 | Bethe–Weizsäcker 同量异位质量作为 $Z$ 的严格凸二次型与唯一最稳电荷；Rayleigh 分馏 $R/R_0 = f^{\alpha-1}$ 及由符号决定的单调性；谐振零点动力学同位素效应 $k_H/k_D > 1$ 及高温极限 $\omega_H/\omega_D$ |
| `M4-W2-RadiocarbonDating` | `NuclearAndRadiochemistry/RadiocarbonDating.lean` | 15 | 放射性碳活度的衰减、年龄由平均寿命乘活度比对数给出（含半衰期特例）、破坏单射性的校正曲线平台，以及年龄不确定度的线性传播 |
| `M4-W7-PositronAnnihilationPairProduction` | `NuclearAndRadiochemistry/PositronAnnihilationPairProduction.lean` | 15 | 正电子湮没与电子对产生阈值 |
| `M4-W7-RadiationAttenuation` | `NuclearAndRadiochemistry/RadiationAttenuation.lean` | 15 | 指数衰减、半值层与平均自由程 |
| `M4-W7-RadiationDoseShielding` | `NuclearAndRadiochemistry/RadiationDoseShielding.lean` | 15 | 辐射剂量学量与屏蔽效应估算 |
| `M4-W7-RadiochemicalYield` | `NuclearAndRadiochemistry/RadiochemicalYield.lean` | 15 | 放射化学产额、载体与比活度 |
| `M4-W13-BetaDecayEnergetics` | `NuclearAndRadiochemistry/BetaDecayEnergetics.lean` | 15 | β 衰变的能量学及其与电子俘获的竞争 |
| `M4-W13-ComptonScatteringKinematics` | `NuclearAndRadiochemistry/ComptonScatteringKinematics.lean` | 15 | Compton 散射的运动学与能量转移 |
| `M4-W13-NuclearFissionEnergetics` | `NuclearAndRadiochemistry/NuclearFissionEnergetics.lean` | 15 | 裂变能量学与可裂变参数 |
| `M4-W13-RadioactiveCountingStatistics` | `NuclearAndRadiochemistry/RadioactiveCountingStatistics.lean` | 15 | 放射性测量中的计数统计与死时间模型 |
| `M4-W4-ReactionQValueThreshold` | `NuclearAndRadiochemistry/ReactionQValueThreshold.lean` | 15 | 核反应 Q 值、阈能与质心系能量 |
| `M4-W14-NeutronActivationAnalysis` | `NuclearAndRadiochemistry/NeutronActivationAnalysis.lean` | 15 | 中子活化分析与饱和因子 |
| `M4-W14-IsochronDating` | `NuclearAndRadiochemistry/IsochronDating.lean` | 15 | 等时线定年与由同位素比提取年龄 |
| `M4-W14-DecayHeat` | `NuclearAndRadiochemistry/DecayHeat.lean` | 15 | 停堆后的衰变热与 Way-Wigner 近似 |
| `M4-W14-FissionProductYields` | `NuclearAndRadiochemistry/FissionProductYields.lean` | 15 | 裂变产物产额：归一化与质量分布 |
| `M4-W15-BetheWeizsackerMassFormula` | `NuclearAndRadiochemistry/BetheWeizsackerMassFormula.lean` | 15 | Bethe-Weizsäcker 半经验质量公式与 β 稳定性 |
| `M4-W18-AlphaDecayGamowTheory` | `NuclearAndRadiochemistry/AlphaDecayGamowTheory.lean` | 15 | α 衰变与 Gamow 隧穿理论 |
| `M4-W18-DeuteronBoundState` | `NuclearAndRadiochemistry/DeuteronBoundState.lean` | 15 | 作为方势阱束缚态的氘核 |
| `M4-W18-NuclearShellModel` | `NuclearAndRadiochemistry/NuclearShellModel.lean` | 15 | 核壳层模型与幻数 |
| `M4-W18-MossbauerRecoilFreeFraction` | `NuclearAndRadiochemistry/MossbauerRecoilFreeFraction.lean` | 15 | 反冲能与 Mössbauer 无反冲分数 |

*假设。* 每次衰变为一阶、常数正速率，且恰好产生一个下一物种核；链封闭，无活化或外部源。质量公式为省略对能项的平滑球形液滴；唯一性陈述对实数 $Z$ 量化，配套的整数结果把整数极小定位在该电荷的取下整或上取整，因此相邻整数可能并列。Rayleigh 分馏假设瞬时平衡与常数正分馏因子。KIE 使用含零点能的完整单模谐振配分函数，旁观模式相消。

*地基目录剩余目标。* **无。** 本域最后三个第一版目标——单群中子扩散与临界、含缓发中子的点堆动力学与 inhour 方程、同位素分离因子与级联浓缩——涉及核反应堆临界与同位素级联浓缩，已标记为**超出本开源基础化学目录范围**，因此 [`catalog/domains/NuclearAndRadiochemistry.yaml`](../../catalog/domains/NuclearAndRadiochemistry.yaml) 不再留有活跃条目。至此 20 个目录域的第一版地基目录均已结项（见 [`catalog/README.md`](../../catalog/README.md)）。

### `ComputationalChemistry` —— 27 个已证条目，395 条定理，地基目录剩余 0 个模块


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M3-Equivariance` | `ComputationalChemistry/Equivariance.lean` | 7 | 对平移与 $O(3)$ 不变的势能面，保守力场 $O(3)$ 等变，且净力 $\sum_i F_i = 0$、净力矩 $\sum_i r_i \times F_i = 0$ |
| `M3-MolecularDynamics` | `ComputationalChemistry/MolecularDynamics.lean` | 13 | Velocity Verlet 的 kick–drift–kick 分解：精确时间可逆、辛性 $D\Phi^\top J D\Phi = J$、Jacobian 行列式为 1（Liouville 保体积），以及在谐振子且步长满足 $h^2 k < 4m$ 时的守恒影子能量与全时能量误差界 |
| `M4-W2-ConformationalAveraging` | `ComputationalChemistry/ConformationalAveraging.lean` | 15 | 正且归一的 Boltzmann 构象权重、系综平均与配分函数的界、自由能界及均匀能量平移下的加性规律，以及高能构象贡献的衰减 |
| `M4-W6-MolecularMechanicsForceField` | `ComputationalChemistry/MolecularMechanicsForceField.lean` | 15 | 分子力学力场与键合拓扑 |
| `M4-W9-PopulationAnalysis` | `ComputationalChemistry/PopulationAnalysis.lean` | 15 | 布居分析与电荷划分 |
| `M4-W12-GeometryOptimization` | `ComputationalChemistry/GeometryOptimization.lean` | 15 | 势能面优化与 Hessian 分类 |
| `M4-W12-NormalModesThermochemistry` | `ComputationalChemistry/NormalModesThermochemistry.lean` | 15 | 简正模式、零点能与谐振热化学 |
| `M4-W12-MetropolisMonteCarlo` | `ComputationalChemistry/MetropolisMonteCarlo.lean` | 15 | Metropolis Monte Carlo 采样与细致平衡 |
| `M4-W12-KernelMachineLearningPotentials` | `ComputationalChemistry/KernelMachineLearningPotentials.lean` | 15 | 核回归与机器学习势能面 |
| `M4-W12-ImplicitSolvationContinuum` | `ComputationalChemistry/ImplicitSolvationContinuum.lean` | 15 | 连续介质隐式溶剂化：Born 与广义 Born 模型 |
| `M4-W12-GraphCanonicalization` | `ComputationalChemistry/GraphCanonicalization.lean` | 15 | 分子图规范化与颜色细化 |
| `M4-W12-DistanceGeometryEmbedding` | `ComputationalChemistry/DistanceGeometryEmbedding.lean` | 15 | 用于构象生成的距几何方法与界平滑 |
| `M4-W12-BasisSetSuperpositionError` | `ComputationalChemistry/BasisSetSuperpositionError.lean` | 15 | 基组重叠误差与平衡校正（counterpoise） |
| `M4-W12-NudgedElasticBand` | `ComputationalChemistry/NudgedElasticBand.lean` | 15 | 微动弹性带与爬坡镜像过渡态搜索 |
| `M4-W12-QMMMEnergyPartitioning` | `ComputationalChemistry/QMMMEnergyPartitioning.lean` | 15 | 量子力学/分子力学能量划分 |
| `M4-W15-GaussianIntegrals` | `ComputationalChemistry/GaussianIntegrals.lean` | 15 | Gaussian 基函数与解析积分计算 |
| `M4-W17-HartreeFockSCF` | `ComputationalChemistry/HartreeFockSCF.lean` | 15 | Hartree-Fock 理论与 Roothaan-Hall 自洽场方程 |
| `M4-W17-ConfigurationInteraction` | `ComputationalChemistry/ConfigurationInteraction.lean` | 15 | 组态相互作用与变分行列式展开 |
| `M4-W17-MollerPlessetPerturbation` | `ComputationalChemistry/MollerPlessetPerturbation.lean` | 15 | 二阶 Møller-Plesset 微扰理论 |
| `M4-W17-CoupledClusterExponential` | `ComputationalChemistry/CoupledClusterExponential.lean` | 15 | 耦合簇理论与指数拟设 |
| `M4-W17-KohnShamDensityFunctional` | `ComputationalChemistry/KohnShamDensityFunctional.lean` | 15 | Kohn-Sham 密度泛函理论与 Janak 定理 |
| `M4-W17-AlchemicalFreeEnergy` | `ComputationalChemistry/AlchemicalFreeEnergy.lean` | 15 | 炼金术自由能估计量：微扰、热力学积分与 Jarzynski 等式 |
| `M4-W17-UmbrellaSamplingWHAM` | `ComputationalChemistry/UmbrellaSamplingWHAM.lean` | 15 | 伞形采样、加权直方图分析与最优重加权 |
| `M4-W17-PeriodicBoundaryEwald` | `ComputationalChemistry/PeriodicBoundaryEwald.lean` | 15 | 周期性边界条件与 Ewald 求和 |
| `M4-W17-ThermostatsAndBarostats` | `ComputationalChemistry/ThermostatsAndBarostats.lean` | 15 | 恒温器、恒压器与正则采样 |
| `M4-W17-VariationalQuantumMonteCarlo` | `ComputationalChemistry/VariationalQuantumMonteCarlo.lean` | 15 | 变分量子 Monte Carlo 与扩散量子 Monte Carlo |
| `M4-W17-TensorNetworkDMRG` | `ComputationalChemistry/TensorNetworkDMRG.lean` | 15 | 矩阵乘积态与密度矩阵重整化群 |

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
| `M4-W5-ArrheniusLaw` | `SurfaceAndCatalysis/ArrheniusLaw.lean` | 15 | 表观催化活化能与温度敏感度比值 |
| `M4-W8-AdsorptionRelaxation` | `SurfaceAndCatalysis/AdsorptionRelaxation.lean` | 15 | 吸附-脱附弛豫动力学 |
| `M4-W8-AdsorptionVanHoff` | `SurfaceAndCatalysis/AdsorptionVanHoff.lean` | 15 | 吸附平衡的 Van 't Hoff 温度依赖 |
| `M4-W10-CatalyticCycle` | `SurfaceAndCatalysis/CatalyticCycle.lean` | 15 | 稳态催化循环与细致平衡 |
| `M4-W8-Deactivation` | `SurfaceAndCatalysis/Deactivation.lean` | 15 | 一级催化剂失活与运行时间效应 |
| `M4-W10-EleyRideal` | `SurfaceAndCatalysis/EleyRideal.lean` | 15 | 吸附态与气相物种之间的 Eley-Rideal 动力学 |
| `M4-W10-LangmuirHinshelwood` | `SurfaceAndCatalysis/LangmuirHinshelwood.lean` | 15 | Langmuir-Hinshelwood 双分子表面动力学 |
| `M4-W8-SiteBlocking` | `SurfaceAndCatalysis/SiteBlocking.lean` | 15 | 毒物与助剂对活性位的阻塞 |
| `M4-W15-DissociativeAdsorption` | `SurfaceAndCatalysis/DissociativeAdsorption.lean` | 15 | 双原子分子的解离式 Langmuir 吸附 |
| `M4-W15-TemkinIsotherm` | `SurfaceAndCatalysis/TemkinIsotherm.lean` | 15 | 能量非均匀表面的 Temkin 等温线 |
| `M4-W15-MarsVanKrevelen` | `SurfaceAndCatalysis/MarsVanKrevelen.lean` | 15 | Mars-van Krevelen 晶格氧氧化还原动力学 |
| `M4-W15-MetalDispersion` | `SurfaceAndCatalysis/MetalDispersion.lean` | 15 | 金属分散度与晶粒尺寸 |
| `M4-W16-BETIsotherm` | `SurfaceAndCatalysis/BETIsotherm.lean` | 15 | BET 多层吸附与单层容量 |
| `M4-W16-FowlerGuggenheim` | `SurfaceAndCatalysis/FowlerGuggenheim.lean` | 15 | Fowler-Guggenheim 平均场格气等温线 |
| `M4-W16-EyringTST` | `SurfaceAndCatalysis/EyringTST.lean` | 15 | Eyring 过渡态理论速率表达式 |
| `M5-W21-BellEvansPolanyi` | `SurfaceAndCatalysis/BellEvansPolanyi.lean` | 16 | Bell-Evans-Polanyi 线性自由能关系 |
| `M5-W23-SurfaceDiffusion` | `SurfaceAndCatalysis/SurfaceDiffusion.lean` | 19 | 作为随机游走的表面扩散 |
| `M5-W25-ThermalDesorption` | `SurfaceAndCatalysis/ThermalDesorption.lean` | 39 | 热脱附峰分析 |
| `M5-W31-SabatierOptimum` | `SurfaceAndCatalysis/SabatierOptimum.lean` | 22 | 两步催化循环的 Sabatier 最优性 |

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
| `M4-W5-ElectrochemicalPotential` | `Electrochemistry/ElectrochemicalPotential.lean` | 15 | 电化学势与相平衡 |
| `M4-W6-CellEfficiency` | `Electrochemistry/CellEfficiency.lean` | 15 | 电化学电池的电压效率、法拉第效率与能量效率 |
| `M4-W6-FaradayLaws` | `Electrochemistry/FaradayLaws.lean` | 15 | Faraday 电解定律 |
| `M4-W9-DebyeHuckelActivity` | `Electrochemistry/DebyeHuckelActivity.lean` | 15 | Debye-Hückel 活度系数与离子强度 |
| `M4-W12-OverpotentialDecomposition` | `Electrochemistry/OverpotentialDecomposition.lean` | 15 | 电池过电位的分解 |
| `M4-W12-BatteryThermodynamics` | `Electrochemistry/BatteryThermodynamics.lean` | 15 | 电化学电池的开路电压与熵 |
| `M4-W12-CorrosionMixedPotential` | `Electrochemistry/CorrosionMixedPotential.lean` | 15 | 腐蚀的混合电位理论 |
| `M4-W16-RandlesSevcik` | `Electrochemistry/RandlesSevcik.lean` | 15 | 可逆伏安法的 Randles-Ševčík 峰电流 |
| `M5-W19-NernstPlanck` | `Electrochemistry/NernstPlanck.lean` | 24 | Nernst-Planck 输运与迁移数 |
| `M5-W19-GouyChapman` | `Electrochemistry/GouyChapman.lean` | 23 | Gouy-Chapman 扩散层与 Grahame 方程 |
| `M5-W22-DonnanEquilibrium` | `Electrochemistry/DonnanEquilibrium.lean` | 21 | Donnan 膜平衡 |
| `M5-W24-KohlrauschConductivity` | `Electrochemistry/KohlrauschConductivity.lean` | 18 | Kohlrausch 定律与 Debye-Hückel-Onsager 极限定律 |
| `M5-W24-WarburgImpedance` | `Electrochemistry/WarburgImpedance.lean` | 20 | 半无限扩散的 Warburg 阻抗 |
| `M5-W26-LimitingCurrent` | `Electrochemistry/LimitingCurrent.lean` | 25 | 扩散极限电流与传质系数 |
| `M5-W28-LiquidJunction` | `Electrochemistry/LiquidJunction.lean` | 27 | 液接电位与 Henderson 近似 |
| `M5-W30-PorousElectrodeImpedance` | `Electrochemistry/PorousElectrodeImpedance.lean` | 29 | 多孔电极的 de Levie 传输线阻抗 |
| `M5-W33-CottrellResponse` | `Electrochemistry/CottrellResponse.lean` | 23 | 电位阶跃下的 Cottrell 电流 |
| `M5-W33-RotatingDisk` | `Electrochemistry/RotatingDisk.lean` | 23 | 旋转圆盘电极与 Levich 方程 |
| `M5-W37-SandEquation` | `Electrochemistry/SandEquation.lean` | 22 | 计时电位法的 Sand 方程 |

*假设。* Marcus 使用零电子耦合的透热近似、公共正力常数与算术平均重组能；交叉关系另需几何平均前因子。HER 假设内向通量条件与位点守恒；非零电流结论另需 $\eta \ne 0$ 与 `p.ThermodynamicallyConsistent`。OER 假设四步循环上正速率常数，单调性二分由转移系数 $\alpha_i$ 控制。标度墙套件假设平衡电位 $U$ 下的四电子循环满足线性关系 $\Delta G_{\mathrm{OOH}} = \Delta G_{\mathrm{OH}} + c$；其结论给出最高步骤自由能与理论过电位，并有参数族取到过电位下界。

*地基目录剩余目标。* **无。** 本域全部第一版地基模块均已毕业进入 `ChemPaperLib/`；20 个目录域的第一版地基目录均已结项（见 [`catalog/README.md`](../../catalog/README.md)）。第一版之后的深度扩展见 [`ROADMAP.zh-CN.md`](../../ROADMAP.zh-CN.md)。

### `MaterialsAndSolidState` —— 23 个已证条目，413 条定理，地基目录剩余 0 个模块

| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M3-Crystallography` | `MaterialsAndSolidState/Crystallography.lean` | 9 | 倒易格的双正交性、Laue 条件与 Bragg 衍射几何 |
| `M3-BandTheory` | `MaterialsAndSolidState/BandTheory.lean` | 16 | 一维紧束缚色散、群速度、有效质量与 SSH Peierls 能隙 |
| `M4-W2-CrystalPacking` | `MaterialsAndSolidState/CrystalPacking.lean` | 15 | 简单立方、体心立方与面心立方结构由接触条件给出的原子堆积分数，以及严格序 简单立方 < 体心立方 < 面心立方 < 1 |
| `M4-W5-DulongPetit` | `MaterialsAndSolidState/DulongPetit.lean` | 15 | Dulong-Petit 定律及其经典极限 |
| `M4-W5-LeverRule` | `MaterialsAndSolidState/LeverRule.lean` | 15 | 二元合金共晶与先共晶组织组成物的分数 |
| `M4-W10-AvramiKinetics` | `MaterialsAndSolidState/AvramiKinetics.lean` | 15 | Johnson-Mehl-Avrami-Kolmogorov 相变动力学 |
| `M4-W10-BornLandeLattice` | `MaterialsAndSolidState/BornLandeLattice.lean` | 15 | Born-Landé 晶格能与体积模量 |
| `M4-W13-CurieWeiss` | `MaterialsAndSolidState/CurieWeiss.lean` | 15 | Curie-Weiss 定律与平均场铁磁性 |
| `M4-W9-EinsteinHeatCapacity` | `MaterialsAndSolidState/EinsteinHeatCapacity.lean` | 15 | 晶格热容的 Einstein 模型 |
| `M4-W13-GriffithFracture` | `MaterialsAndSolidState/GriffithFracture.lean` | 15 | 脆性断裂的 Griffith 判据 |
| `M4-W13-VoigtReussBounds` | `MaterialsAndSolidState/VoigtReussBounds.lean` | 15 | 弹性复合材料的 Voigt 界与 Reuss 界 |
| `M4-W17-WulffConstruction` | `MaterialsAndSolidState/WulffConstruction.lean` | 15 | 平衡晶体形状的 Wulff 构造 |
| `M4-W17-SommerfeldGas` | `MaterialsAndSolidState/SommerfeldGas.lean` | 15 | Sommerfeld 自由电子气 |
| `M4-W17-BlochTheorem` | `MaterialsAndSolidState/BlochTheorem.lean` | 15 | 周期势的 Bloch 定理 |
| `M5-W20-SolidStateDiffusion` | `MaterialsAndSolidState/SolidStateDiffusion.lean` | 17 | Fick 定律与固体中的扩散系数 |
| `M5-W23-PointDefects` | `MaterialsAndSolidState/PointDefects.lean` | 20 | 晶体中的点缺陷平衡 |
| `M5-W23-ScheilSolidification` | `MaterialsAndSolidState/ScheilSolidification.lean` | 21 | Scheil 凝固与溶质偏析 |
| `M5-W24-MadelungLattice` | `MaterialsAndSolidState/MadelungLattice.lean` | 23 | Madelung 求和与离子晶格稳定性 |
| `M5-W24-ClassicalNucleation` | `MaterialsAndSolidState/ClassicalNucleation.lean` | 26 | 经典成核理论与临界晶核 |
| `M5-W27-DrudeConductivity` | `MaterialsAndSolidState/DrudeConductivity.lean` | 29 | Drude 模型与金属导电 |
| `M5-W33-SemiconductorCarriers` | `MaterialsAndSolidState/SemiconductorCarriers.lean` | 25 | 载流子统计与半导体中的质量作用定律 |
| `M5-W33-DebyeHeatCapacity` | `MaterialsAndSolidState/DebyeHeatCapacity.lean` | 19 | 固体的 Debye 温度标度、单调性与声速界 |
| `M5-W37-GruneisenExpansion` | `MaterialsAndSolidState/GruneisenExpansion.lean` | 28 | 热膨胀与热容之间的 Grüneisen 关系 |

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
| `M4-W10-OsmoticVirial` | `PolymerAndSoftMatter/OsmoticVirial.lean` | 15 | 聚合物溶液的渗透压与第二维里系数 |
| `M4-W10-SmoluchowskiCoagulation` | `PolymerAndSoftMatter/SmoluchowskiCoagulation.lean` | 15 | Brown 粒子的 Smoluchowski 聚沉 |
| `M4-W10-WettingCapillarity` | `PolymerAndSoftMatter/WettingCapillarity.lean` | 15 | Young 方程与毛细压力 |
| `M4-W9-FreelyJointedChain` | `PolymerAndSoftMatter/FreelyJointedChain.lean` | 15 | 自由连接链的统计描述 |
| `M4-W16-MaierSaupeNematic` | `PolymerAndSoftMatter/MaierSaupeNematic.lean` | 15 | 向列相变的 Maier-Saupe 理论 |
| `M5-W19-GaussianChainSpring` | `PolymerAndSoftMatter/GaussianChainSpring.lean` | 18 | Gaussian 链的熵弹性 |
| `M5-W20-RadiusOfGyration` | `PolymerAndSoftMatter/RadiusOfGyration.lean` | 12 | 理想链的回转半径 |
| `M5-W23-PersistenceLength` | `PolymerAndSoftMatter/PersistenceLength.lean` | 17 | 蠕虫状链的持续长度 |
| `M5-W23-DepletionInteraction` | `PolymerAndSoftMatter/DepletionInteraction.lean` | 19 | 胶体-聚合物混合物中的耗尽相互作用 |
| `M5-W25-DLVOColloids` | `PolymerAndSoftMatter/DLVOColloids.lean` | 25 | Derjaguin-Landau-Verwey-Overbeek 胶体稳定性 |
| `M5-W25-OnsagerNematic` | `PolymerAndSoftMatter/OnsagerNematic.lean` | 27 | 各向同性-向列相变的 Onsager 理论 |
| `M5-W25-ManningCondensation` | `PolymerAndSoftMatter/ManningCondensation.lean` | 32 | 聚电解质上的 Manning 反离子凝聚 |
| `M5-W26-RouseDynamics` | `PolymerAndSoftMatter/RouseDynamics.lean` | 31 | 非缠结聚合物动力学的 Rouse 模型 |
| `M5-W27-RubberElasticity` | `PolymerAndSoftMatter/RubberElasticity.lean` | 28 | 橡胶弹性的仿射网络模型 |
| `M5-W28-MarkHouwink` | `PolymerAndSoftMatter/MarkHouwink.lean` | 23 | Mark-Houwink 特性黏度标度关系 |
| `M5-W29-FloryExponent` | `PolymerAndSoftMatter/FloryExponent.lean` | 18 | 由排除体积平衡得到的 Flory 指数 |
| `M5-W33-FloryRehnerSwelling` | `PolymerAndSoftMatter/FloryRehnerSwelling.lean` | 25 | 聚合物网络的 Flory-Rehner 溶胀平衡 |
| `M5-W33-ReptationDynamics` | `PolymerAndSoftMatter/ReptationDynamics.lean` | 37 | 缠结聚合物熔体的蛇行模型 |
| `M5-W33-ZimmDynamics` | `PolymerAndSoftMatter/ZimmDynamics.lean` | 42 | 含流体力学相互作用的 Zimm 模型 |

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
| `M4-W5-FickDiffusion` | `ChemicalEngineering/FickDiffusion.lean` | 15 | Fick 定律与一维稳态扩散 |
| `M4-W5-HenryLaw` | `ChemicalEngineering/HenryLaw.lean` | 15 | Henry 定律与相分配系数 |
| `M4-W5-ReactionEnthalpy` | `ChemicalEngineering/ReactionEnthalpy.lean` | 15 | 反应焓的 Kirchhoff 定律与 Hess 定律 |
| `M4-W6-ConversionSelectivity` | `ChemicalEngineering/ConversionSelectivity.lean` | 15 | 转化率、收率与选择性的关系 |
| `M4-W9-ResidenceTimeDistribution` | `ChemicalEngineering/ResidenceTimeDistribution.lean` | 15 | 理想反应器的停留时间分布 |
| `M4-W11-EffectivenessNTU` | `ChemicalEngineering/EffectivenessNTU.lean` | 15 | 换热器的效能-NTU 关系 |
| `M4-W11-ErgunPackedBed` | `ChemicalEngineering/ErgunPackedBed.lean` | 15 | 填充床流动的 Ergun 方程 |
| `M4-W12-ConsecutiveReactions` | `ChemicalEngineering/ConsecutiveReactions.lean` | 15 | 连串一级反应中的最优时间 |
| `M4-W12-EquilibriumConversion` | `ChemicalEngineering/EquilibriumConversion.lean` | 15 | 可逆反应的平衡转化率 |
| `M4-W16-PinchAnalysis` | `ChemicalEngineering/PinchAnalysis.lean` | 15 | 换热器网络的夹点分析目标 |
| `M5-W19-BubbleDewPoint` | `ChemicalEngineering/BubbleDewPoint.lean` | 17 | 理想混合物的泡点与露点 |
| `M5-W22-FilmTheory` | `ChemicalEngineering/FilmTheory.lean` | 17 | 双膜理论与总传质系数 |
| `M5-W22-DryingKinetics` | `ChemicalEngineering/DryingKinetics.lean` | 23 | 恒速干燥阶段与降速干燥阶段 |
| `M5-W24-AdiabaticReactor` | `ChemicalEngineering/AdiabaticReactor.lean` | 15 | 绝热能量衡算与稳态多重性 |
| `M5-W24-AxialDispersion` | `ChemicalEngineering/AxialDispersion.lean` | 20 | 轴向扩散模型及其停留时间方差 |
| `M5-W24-MembraneSeparation` | `ChemicalEngineering/MembraneSeparation.lean` | 23 | 膜法气体分离的溶解-扩散模型 |
| `M5-W26-McCabeThiele` | `ChemicalEngineering/McCabeThiele.lean` | 56 | McCabe-Thiele 理论板图解法 |
| `M5-W27-FlashCalculation` | `ChemicalEngineering/FlashCalculation.lean` | 21 | Rachford-Rice 闪蒸方程 |
| `M5-W33-UnderwoodReflux` | `ChemicalEngineering/UnderwoodReflux.lean` | 28 | 最小回流比的 Underwood 方程 |

*假设。* 反应器假设体积流量恒定、无压降与温梯、理想平推流或完全混合，且操作区间内消耗速率正、严格递增。Semenov 模型采用集总热容、单一零级 Arrhenius 热源、线性 Newton 冷却，并仅在指数项上做 Frank-Kamenetskii 线性化。输运假设等温一阶反应、常数扩散系数、Fick 准稳态扩散、无外传质阻力、Thiele 模数严格为正。分离假设理想级与恒定摩尔流；Fenske 另需恒定相对挥发度 $\alpha > 1$ 与全回流；Kremser 使用有限正吸收因子 $A = L/(mV)$、稀溶质、线性平衡关系与无溶质入口溶剂（或以入口平衡为基准的浓度）。

*地基目录剩余目标。* **无。** 本域全部第一版地基模块均已毕业进入 `ChemPaperLib/`；20 个目录域的第一版地基目录均已结项（见 [`catalog/README.md`](../../catalog/README.md)）。第一版之后的深度扩展见 [`ROADMAP.zh-CN.md`](../../ROADMAP.zh-CN.md)。

---

### `EnvironmentalAndGeochemistry` —— 23 个已证条目，439 条定理，地基目录剩余 0 个模块


| 条目 | 模块 | 定理 | 内容 |
|---|---|---|---|
| `M3-AquaticAndPourbaix` | `EnvironmentalAndGeochemistry/AquaticAndPourbaix.lean` | 21 | Pourbaix 优势域为仿射半空间之交及其连续性与重叠结构、具有共同 Nernst 斜率的水稳定窗口、碳酸盐 Bjerrum 物种单纯形与碱度守恒及 Revelle 缓冲因子 |
| `M3-AtmosphericAndBoxModels` | `EnvironmentalAndGeochemistry/AtmosphericAndBoxModels.lean` | 23 | Leighton $\mathrm{NO}_x$–$\mathrm{O}_3$ 光稳态、Chapman 臭氧平衡的精确二次式与平方根近似及忽略判据、开放线性 Metzler 箱室模型的唯一稳态与停留时间恒等式 $\tau = \mathbf{1}^\top M^*/F_{\mathrm{in}}$ |
| `M4-W2-IsotopeMixing` | `EnvironmentalAndGeochemistry/IsotopeMixing.lean` | 15 | δ 记号同位素比值作为仿射映射、守恒总量的两端元质量平衡、混合物的精确同位素组成，以及由实测 δ 反推混合分数 |
| `M4-W5-DarcyFlow` | `EnvironmentalAndGeochemistry/DarcyFlow.lean` | 15 | Darcy 定律与一维地下水流动 |
| `M4-W7-SolubilityProduct` | `EnvironmentalAndGeochemistry/SolubilityProduct.lean` | 15 | 溶度积与同离子沉淀 |
| `M4-W10-PhotolysisRate` | `EnvironmentalAndGeochemistry/PhotolysisRate.lean` | 15 | 由光化通量与量子产率给出的光解速率 |
| `M4-W10-RadiativeForcing` | `EnvironmentalAndGeochemistry/RadiativeForcing.lean` | 15 | 温室气体的对数辐射强迫 |
| `M4-W9-GeothermalConduction` | `EnvironmentalAndGeochemistry/GeothermalConduction.lean` | 15 | 稳态地热传导 |
| `M4-W13-LiebigMinimum` | `EnvironmentalAndGeochemistry/LiebigMinimum.lean` | 15 | Liebig 最小因子定律 |
| `M4-W9-MetalSpeciation` | `EnvironmentalAndGeochemistry/MetalSpeciation.lean` | 15 | 金属-配体物种分布与条件形成常数 |
| `M4-W13-PhaseBoundaryClapeyron` | `EnvironmentalAndGeochemistry/PhaseBoundaryClapeyron.lean` | 15 | 相界处的 Clapeyron 方程 |
| `M5-W20-ContaminantTransport` | `EnvironmentalAndGeochemistry/ContaminantTransport.lean` | 22 | 对流-弥散输运中污染物的迟滞 |
| `M5-W20-MineralDissolution` | `EnvironmentalAndGeochemistry/MineralDissolution.lean` | 24 | 矿物溶解的过渡态理论 |
| `M5-W20-FugacityModel` | `EnvironmentalAndGeochemistry/FugacityModel.lean` | 17 | 环境多介质之间的平衡逸度分配 |
| `M5-W21-TransientDiffusion` | `EnvironmentalAndGeochemistry/TransientDiffusion.lean` | 24 | 有限源的瞬态扩散 |
| `M5-W22-DepositionVelocity` | `EnvironmentalAndGeochemistry/DepositionVelocity.lean` | 17 | 干沉降速度与污染物去除 |
| `M5-W22-GasParticlePartitioning` | `EnvironmentalAndGeochemistry/GasParticlePartitioning.lean` | 22 | 半挥发性有机物的气-粒分配 |
| `M5-W24-KohlerActivation` | `EnvironmentalAndGeochemistry/KohlerActivation.lean` | 18 | 云滴活化的 Köhler 理论 |
| `M5-W28-Bioaccumulation` | `EnvironmentalAndGeochemistry/Bioaccumulation.lean` | 19 | 生物富集因子与生物放大因子 |
| `M5-W29-SurfaceComplexation` | `EnvironmentalAndGeochemistry/SurfaceComplexation.lean` | 28 | 表面配合与随 pH 变化的表面电荷 |
| `M5-W29-StreeterPhelps` | `EnvironmentalAndGeochemistry/StreeterPhelps.lean` | 28 | 河流中的 Streeter-Phelps 氧垂曲线 |
| `M5-W29-SilicateWeathering` | `EnvironmentalAndGeochemistry/SilicateWeathering.lean` | 27 | 硅酸盐风化恒温机制 |
| `M5-W31-GaussianPlume` | `EnvironmentalAndGeochemistry/GaussianPlume.lean` | 14 | 连续源的 Gaussian 烟羽扩散 |

*假设。* Pourbaix 坐标为 $(E_h, \mathrm{pH})$；固定氧化态与配位态时每个物种的自由能为仿射函数，平衡取有限物种族上的全局最小值，忽略动力学亚稳性，因此优势域可能为空或无界。单位活度下氢与氧边界共享斜率 $-RT\ln 10/F$。碳酸盐系统封闭、稀溶液、活度系数为 1、解离常数正。大气模型采用稳态光化学平衡、理想气体、均匀温度与光解速率、忽略输运；Leighton 平衡吸收 $\mathrm{O} + \mathrm{NO}_2 \to \mathrm{NO} + \mathrm{O}_2$ 支路。箱室模型良好混合、源非负恒定、一阶交换与流出、系数时不变、无化学转化，且每个隔室都能到达流出。

*地基目录剩余目标。* **无。** 本域全部第一版地基模块均已毕业进入 `ChemPaperLib/`；20 个目录域的第一版地基目录均已结项（见 [`catalog/README.md`](../../catalog/README.md)）。第一版之后的深度扩展见 [`ROADMAP.zh-CN.md`](../../ROADMAP.zh-CN.md)。

