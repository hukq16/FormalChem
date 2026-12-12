<div align="center">

# FormalChem

**化学的理论与数学基础，在 Lean 4 中逐条机器校验。**

<p>
  <a href="https://github.com/FormalChem/FormalChem/actions/workflows/ci.yml"><img alt="Lean CI" src="https://github.com/FormalChem/FormalChem/actions/workflows/ci.yml/badge.svg"></a>
  <img alt="Lean 4.36.0" src="https://img.shields.io/badge/Lean-4.36.0-2f4f4f?style=flat-square">
  <img alt="Mathlib v4.36.0" src="https://img.shields.io/badge/Mathlib-v4.36.0-1f6feb?style=flat-square">
  <a href="PROOFS.md"><img alt="10,736 条核验定理" src="https://img.shields.io/badge/verified%20theorems-10%2C736-success?style=flat-square"></a>
  <a href="formalization.yaml"><img alt="524 个已证条目" src="https://img.shields.io/badge/proved%20entries-524-informational?style=flat-square"></a>
  <a href="PAPERS.zh-CN.md"><img alt="12 篇伴随论文（314 页，Zenodo DOI）" src="https://img.shields.io/badge/companion%20papers-12%20(314%20pp.%2C%20Zenodo%20DOIs)-0969da?style=flat-square"></a>
  <a href="#伴随论文与前沿猜想推导总览"><img alt="13 份原生推导导读" src="https://img.shields.io/badge/derivation%20guides-13%20DERIVATION.md-8250df?style=flat-square"></a>
  <a href="https://formalchem.github.io/website/"><img alt="门户网站" src="https://img.shields.io/badge/portal-formalchem.github.io-0a7ea4?style=flat-square"></a>
  <img alt="许可" src="https://img.shields.io/badge/license-Apache--2.0-blue?style=flat-square">
</p>

**[门户网站](https://formalchem.github.io/website/)** &nbsp;·&nbsp; **[伴随论文与 DOI 总表（`PAPERS.zh-CN.md`）](PAPERS.zh-CN.md)** &nbsp;·&nbsp; **[`papers-v0.3` Release PDF](https://github.com/FormalChem/FormalChem/releases/tag/papers-v0.3)** &nbsp;·&nbsp; **[13 份推导导读](#伴随论文与前沿猜想推导总览)** &nbsp;·&nbsp; **[定理索引（`PROOFS.md`）](PROOFS.md)**

[概览](#概览) &nbsp;·&nbsp; [数字一览](#数字一览) &nbsp;·&nbsp; [论文与推导](#伴随论文与前沿猜想推导总览) &nbsp;·&nbsp; [设计约定](#设计约定) &nbsp;·&nbsp; [覆盖](#覆盖) &nbsp;·&nbsp; [快速开始](#快速开始) &nbsp;·&nbsp; [参与方式](#两条参与路径) &nbsp;·&nbsp; [文档](#文档入口)

<sub>English：[`README.md`](README.md) · 英文页为准，两页在同一次提交内维护。</sub>

</div>

---

## 概览

化学有成熟的数学传统——热力学恒等式、反应网络理论、微动力学模型、光谱选择定则——但几乎没有被机器校验过。**FormalChem** 提供一套共享、可复用的 Lean 4 基础，使化学结论可以被精确陈述、一次证明、跨子学科复用，而不是各自孤立重推。

它的范围覆盖化学的全部广度：物理、有机、无机、分析、高分子与软物质、放射与核、计算、环境与地球化学，以及化学工程。**当前实际验证的范围比这个范畴更窄，且以下述数字精确给出**——不多说一分。

可复用的核心库为 **`ChemPaperLib`**。可前往 **[formalchem.github.io/website](https://formalchem.github.io/website/)** 按化学学科浏览门户站点，或查阅 **[`PAPERS.zh-CN.md`](PAPERS.zh-CN.md)** 获取 12 篇伴随论文、12 个永久 Zenodo DOI 与 13 份原生推导导读的完整索引。

## 数字一览

- **10,736 条内核验证定理**——全部声明均处于 `standard_only` 公理配置（`propext`、`Classical.choice`、`Quot.sound`），零 `sorry`。
- **524 个已证条目**，覆盖**全部 19 个科学域**、`Composition` 接口域与 `Meta` 基础设施命名空间（[`formalization.yaml`](formalization.yaml) 共登记 **532** 个条目，含 **8** 个 `statement_audited` 条目、18 个哈希锁定的已审声明：7 个 `ComparatorChallenges` 与 `Conjectures/SquareLatticeSAW.lean`）。
- **按条目类型分布：** `core_library` **9,693** 条（503 个已证模块）、`conjecture` **966** 条（14 条已证 + 1 条 `statement_audited`）、`paper` **76** 条（6 套已证论文模块）、`comparator` **1** 条（1 条已证 + 7 条 `statement_audited`）。
- **12 篇伴随论文（共 314 页，12 个永久 Zenodo DOI）** 已在 [`papers-v0.3`](https://github.com/FormalChem/FormalChem/releases/tag/papers-v0.3) Release 公开提供 PDF 下载，并配套 **13 份 GitHub 原生 `DERIVATION.md` 推导导读**覆盖全部 13 套前沿猜想。
- **地基目录（Foundation Catalog）：** 第一版地基目录已经**结项**。初始 **458** 个模块中已有 **455** 个毕业进入 `ChemPaperLib/`；未毕业的 3 个模块——中子扩散与临界、含缓发中子的点堆动力学、同位素级联浓缩——已标记为 **out of scope（超出范围）**，20 个目录域的活跃模块目标均为 **0**。
- **Lean 4.36.0 / Mathlib `v4.36.0`**，分别由 [`lean-toolchain`](lean-toolchain) 与 [`lake-manifest.json`](lake-manifest.json) 固定。

上述全部已证统计取自 [`formalization.yaml`](formalization.yaml)，地基目录待认领数取自 [`catalog/domains/`](catalog/README.md)。两个定理级索引 [`STATEMENTS.md`](STATEMENTS.md)、[`PROOFS.md`](PROOFS.md) 由 [`scripts/check_repo.py`](scripts/check_repo.py) 在条目 ID、域、路径、状态、公理配置与定理集合上与 [`formalization.yaml`](formalization.yaml) 逐项核对。

## 伴随论文与前沿猜想推导总览

12 套前沿猜想配有独立伴随论文（**共 314 页**，12 份 PDF 全部在 [`papers-v0.3`](https://github.com/FormalChem/FormalChem/releases/tag/papers-v0.3) Release 生效并分配永久 Zenodo DOI，LaTeX 源码均在仓内），且全部 **13** 套前沿猜想均配有 GitHub 原生可读的 **`DERIVATION.md`** 推导导读。各套件的登记结果描述、条件假设、`ComplexBalancedGAC.lean`、`SquareLatticeSAW.lean` 及 `Papers/` 下 6 套已证论文模块（76 条定理）详见 **[`PAPERS.zh-CN.md`](PAPERS.zh-CN.md)**（英文原版 [`PAPERS.md`](PAPERS.md)）。

| # | 套件 | 域 | 定理数 | 页数 | PDF（`papers-v0.3`） | Zenodo DOI | LaTeX 源码 | 原生推导导读 |
|---:|---|---|---:|---:|---|---|---|---|
| 1 | [`UniversalIonization`](Conjectures/UniversalIonization/) | `QuantumChemistry` | 62 | 22 | [PDF](https://github.com/FormalChem/FormalChem/releases/download/papers-v0.3/UniversalIonization.pdf) | [10.5281/zenodo.25106392](https://doi.org/10.5281/zenodo.25106392) | [`main.tex`](Conjectures/UniversalIonization/paper/main.tex) | [`DERIVATION.md`](Conjectures/UniversalIonization/DERIVATION.md) |
| 2 | [`ElectrocatalysisGlobalLimits`](Conjectures/ElectrocatalysisGlobalLimits/) | `Electrochemistry` | 51 | 31 | [PDF](https://github.com/FormalChem/FormalChem/releases/download/papers-v0.3/ElectrocatalysisGlobalLimits.pdf) | [10.5281/zenodo.25106397](https://doi.org/10.5281/zenodo.25106397) | [`main.tex`](Conjectures/ElectrocatalysisGlobalLimits/paper/main.tex) | [`DERIVATION.md`](Conjectures/ElectrocatalysisGlobalLimits/DERIVATION.md) |
| 3 | [`LowerEndotacticPersistence`](Conjectures/LowerEndotacticPersistence/) | `Kinetics` | 14 | 37 | [PDF](https://github.com/FormalChem/FormalChem/releases/download/papers-v0.3/LowerEndotacticPersistence.pdf) | [10.5281/zenodo.25106402](https://doi.org/10.5281/zenodo.25106402) | [`main.tex`](Conjectures/LowerEndotacticPersistence/paper/main.tex) | [`DERIVATION.md`](Conjectures/LowerEndotacticPersistence/DERIVATION.md) |
| 4 | [`PerdewSunFx`](Conjectures/PerdewSunFx/) | `QuantumChemistry` | 61 | 15 | [PDF](https://github.com/FormalChem/FormalChem/releases/download/papers-v0.3/PerdewSunFx.pdf) | [10.5281/zenodo.25106406](https://doi.org/10.5281/zenodo.25106406) | [`main.tex`](Conjectures/PerdewSunFx/paper/main.tex) | [`DERIVATION.md`](Conjectures/PerdewSunFx/DERIVATION.md) |
| 5 | [`LJ8GlobalMin`](Conjectures/LJ8GlobalMin/) | `Structure` | 78 | 30 | [PDF](https://github.com/FormalChem/FormalChem/releases/download/papers-v0.3/LJ8GlobalMin.pdf) | [10.5281/zenodo.25106408](https://doi.org/10.5281/zenodo.25106408) | [`main.tex`](Conjectures/LJ8GlobalMin/paper/main.tex) | [`DERIVATION.md`](Conjectures/LJ8GlobalMin/DERIVATION.md) |
| 6 | [`BeIonization`](Conjectures/BeIonization/) | `QuantumChemistry` | 23 | 38 | [PDF](https://github.com/FormalChem/FormalChem/releases/download/papers-v0.3/BeIonization.pdf) | [10.5281/zenodo.25106414](https://doi.org/10.5281/zenodo.25106414) | [`main.tex`](Conjectures/BeIonization/paper/main.tex) | [`DERIVATION.md`](Conjectures/BeIonization/DERIVATION.md) |
| 7 | [`MullerQ2Atomic`](Conjectures/MullerQ2Atomic/) | `QuantumChemistry` | 149 | 35 | [PDF](https://github.com/FormalChem/FormalChem/releases/download/papers-v0.3/MullerQ2Atomic.pdf) | [10.5281/zenodo.25106416](https://doi.org/10.5281/zenodo.25106416) | [`main.tex`](Conjectures/MullerQ2Atomic/paper/main.tex) | [`DERIVATION.md`](Conjectures/MullerQ2Atomic/DERIVATION.md) |
| 8 | [`MorseAnd2DLJ`](Conjectures/MorseAnd2DLJ/) | `Structure` | 106 | 13 | [PDF](https://github.com/FormalChem/FormalChem/releases/download/papers-v0.3/MorseAnd2DLJ.pdf) | [10.5281/zenodo.25106421](https://doi.org/10.5281/zenodo.25106421) | [`main.tex`](Conjectures/MorseAnd2DLJ/paper/main.tex) | [`DERIVATION.md`](Conjectures/MorseAnd2DLJ/DERIVATION.md) |
| 9 | [`CatalysisHopfERK`](Conjectures/CatalysisHopfERK/) | `Kinetics` | 102 | 22 | [PDF](https://github.com/FormalChem/FormalChem/releases/download/papers-v0.3/CatalysisHopfERK.pdf) | [10.5281/zenodo.25106429](https://doi.org/10.5281/zenodo.25106429) | [`main.tex`](Conjectures/CatalysisHopfERK/paper/main.tex) | [`DERIVATION.md`](Conjectures/CatalysisHopfERK/DERIVATION.md) |
| 10 | [`PhaseEqThermo`](Conjectures/PhaseEqThermo/) | `Thermodynamics` | 106 | 23 | [PDF](https://github.com/FormalChem/FormalChem/releases/download/papers-v0.3/PhaseEqThermo.pdf) | [10.5281/zenodo.25106434](https://doi.org/10.5281/zenodo.25106434) | [`main.tex`](Conjectures/PhaseEqThermo/paper/main.tex) | [`DERIVATION.md`](Conjectures/PhaseEqThermo/DERIVATION.md) |
| 11 | [`FancherHorowitz`](Conjectures/FancherHorowitz/) | `StatisticalMechanics` | 63 | 23 | [PDF](https://github.com/FormalChem/FormalChem/releases/download/papers-v0.3/FancherHorowitz_TUR.pdf) | [10.5281/zenodo.25106436](https://doi.org/10.5281/zenodo.25106436) | [`main.tex`](Conjectures/FancherHorowitz/paper/main.tex) | [`DERIVATION.md`](Conjectures/FancherHorowitz/DERIVATION.md) |
| 12 | [`Mohar`](Conjectures/Mohar/) | `Structure` | 64 | 25 | [PDF](https://github.com/FormalChem/FormalChem/releases/download/papers-v0.3/Mohar_MedianEigenvalues.pdf) | [10.5281/zenodo.25106438](https://doi.org/10.5281/zenodo.25106438) | [`main.tex`](Conjectures/Mohar/paper/main.tex) | [`DERIVATION.md`](Conjectures/Mohar/DERIVATION.md) |
| 13 | [`ZZUnimodality`](Conjectures/ZZUnimodality/) | `OrganicAndInorganic` | 86 | — | — | — | [`README.md`](Conjectures/ZZUnimodality/README.md) | [`DERIVATION.md`](Conjectures/ZZUnimodality/DERIVATION.md) |

> **完整论文与猜想目录：** [`PAPERS.zh-CN.md`](PAPERS.zh-CN.md)（英文：[`PAPERS.md`](PAPERS.md)）· **Release 归档：** [`papers-v0.3`](https://github.com/FormalChem/FormalChem/releases/tag/papers-v0.3) · 猜想路线另含 [`Conjectures/ComplexBalancedGAC.lean`](Conjectures/ComplexBalancedGAC.lean)（`proved`，1 条定理，使 `kind: conjecture` 合计 **966** 条核验定理）及 [`Conjectures/SquareLatticeSAW.lean`](Conjectures/SquareLatticeSAW.lean)（`statement_audited`，4 个已审声明）。`Papers/` 下另有 6 套已证论文模块（共 **76** 条定理）。登记为 `proved` 的猜想条目表示其 Lean 登记陈述在显式假设下已有经内核验证的证明或反驳，并不断言该问题在登记时仍属开放。

## 设计约定

- **统一分类，全学科覆盖。** 19 个科学域对齐 IUPAC 分部与 ACS 技术分类，加 `Composition` 接口域与 `Megatheorems`、`Meta` 两个基础设施命名空间，共 22 域，登记于 [`formalization.yaml`](formalization.yaml)，并在 [`ChemPaperLib/Meta/Status.lean`](ChemPaperLib/Meta/Status.lean) 中有对应的 Lean 枚举定义。域、条目类型、状态与公理配置都是*类型化的*，不是自由文本标签。
- **假设显式化。** 经验内容——理想溶液、准稳态近似、平均场侧向相互作用、Born–Oppenheimer 近似、恒定相对挥发度——一律作为数据传入：或为类型化的 `ModelAssumptions` 等结构作为前提，或为承载适用范围约束的参数记录。模块文档字符串与 `## ModelAssumptions` 小节以文字复述；[`docs/zh-CN/domains.md`](docs/zh-CN/domains.md) 按域汇总。
- **公理受控。** 只允许 Lean/Mathlib 的三条基础公理。任何额外公理必须在 [`ChemPaperLib/Megatheorems/`](ChemPaperLib/Megatheorems/README.zh-CN.md) 登记、审计并追踪消解；CI 在 `ChemPaperLib/Megatheorems/` 下的文件中，拦截施加于扫描器所识别公理的名单内全局自动化属性。
- **陈述与证明分离。** 论文套件与自包含验证目标（[`ComparatorChallenges/`](ComparatorChallenges/README.zh-CN.md)）设有专门的陈述文件，与证明实现分开，外部审稿人可以直接读到“究竟断言了什么”，并用同一类型签名重新证明；挑战文件也可以在其一般命题之外带一个已证见证。猜想路线（[`Conjectures/`](Conjectures/README.zh-CN.md)）收录陈述与形式化结果，部分套件在同一模块中陈述并证明定理。

## 覆盖

22 个登记命名空间按四层呈现，分类本身不变。`Dynamics` 归入系统底座：它提供的是前向轨迹词汇、不变性与 Lyapunov 工具，被多个域复用，而不属于某个化学分支。

| 学科域 | 层 | 已证条目 | 已审条目 | 已证定理 | 已审声明 | 地基目录剩余 |
|---|:---:|---:|---:|---:|---:|---:|
| `Foundations` | 1 | 25 | 0 | 362 | 0 | 0 |
| `Dynamics` | 1 | 22 | 0 | 429 | 0 | 0 |
| `Composition` | 1 | 18 | 0 | 439 | 0 | 0 |
| `Meta` | 1 | 1 | 0 | 2 | 0 | — |
| `Megatheorems` | 1 | 0 | 0 | 0 | 0 | — |
| `QuantumChemistry` | 2 | 33 | 1 | 968 | 2 | 0 |
| `Structure` | 2 | 30 | 1 | 789 | 2 | 0 |
| `Thermodynamics` | 2 | 34 | 1 | 710 | 2 | 0 |
| `Kinetics` | 2 | 36 | 1 | 739 | 2 | 0 |
| `StatisticalMechanics` | 2 | 30 | 1 | 729 | 2 | 0 |
| `SpectroscopyAndPhotochemistry` | 2 | 26 | 0 | 610 | 0 | 0 |
| `OrganicAndInorganic` | 3 | 27 | 0 | 470 | 0 | 0 |
| `ComputationalChemistry` | 3 | 27 | 0 | 395 | 0 | 0 |
| `Biochemistry` | 3 | 26 | 0 | 402 | 0 | 0 |
| `AnalyticalChemistry` | 3 | 25 | 0 | 403 | 0 | 0 |
| `NuclearAndRadiochemistry` | 3 | 21 | 0 | 326 | 0 | 0 |
| `Electrochemistry` | 4 | 27 | 1 | 760 | 2 | 0 |
| `SurfaceAndCatalysis` | 4 | 23 | 0 | 376 | 0 | 0 |
| `ChemicalEngineering` | 4 | 24 | 0 | 455 | 0 | 0 |
| `MaterialsAndSolidState` | 4 | 23 | 0 | 413 | 0 | 0 |
| `EnvironmentalAndGeochemistry` | 4 | 23 | 0 | 439 | 0 | 0 |
| `PolymerAndSoftMatter` | 4 | 23 | 2 | 520 | 6 | 0 |
| **合计** | | **524** | **8** | **10,736** | **18** | **0** |

**按层：** 1 —— 66 条已证 / 1,232 定理；2 —— 189 条已证 + 5 条已审 / 4,545 定理 / 10 个已审声明；3 —— 126 条已证 / 1,996 定理；4 —— 143 条已证 + 3 条已审 / 2,963 定理 / 8 个已审声明。第 1 层计入 `Meta`，各层合计与登记簿总数完全一致。

**按条目类型：** core `ChemPaperLib` 模块 503 条（9,693 定理）、论文套件 6 条（76 定理）、猜想路线 15 条（966 定理，分布于 14 个已证条目与 1 个 `statement_audited`）、comparator 挑战 8 条（1 条已证 + 7 条 `statement_audited`）。逐域范围、假设与剩余缺口见 [`docs/zh-CN/domains.md`](docs/zh-CN/domains.md)；定理级清单见 [`PROOFS.md`](PROOFS.md)。

## 快速开始

```bash
# 1. 安装 elan（自动读取 lean-toolchain 中的固定工具链）
#    https://github.com/leanprover/elan

# 2. 获取预编译的 Mathlib v4.36.0 oleans
lake exe cache get

# 3. 构建全部库目标
bash scripts/build_all.sh

# 4. 校验目录一致性、公开文件敏感信息、源码策略与内核公理
python3 -B scripts/check_repo.py
```

`check_repo.py` 需要 Python 3 与 `PyYAML`。它会逐条在内核中复查登记声明，耗时数分钟；迭代期间可用 `--skip-axioms` 只跑静态检查，但提交前必须跑全量。完整说明见 [`docs/zh-CN/verification.md`](docs/zh-CN/verification.md)。

## 两条参与路径

工作分为**地基**与**问题**，目录里明确区分：

- **地基**——已知但尚未在本仓形式化的定理。包括待建的核心模块（`kind: core_library`，列于 `catalog/domains/<Domain>.yaml`），以及以最小形式陈述、供外部重新证明的经典定理（`ComparatorChallenges/`，`kind: comparator`，`statement_audited`）。
- **问题**——文献中确实未解决、且在入库前经一手文献核验的问题（`Conjectures/`，`kind: conjecture`，`statement_audited`）。

已知定理绝不标为猜想，开放问题绝不写成“等待形式化”，也不会为了构建通过而被公理化。细节与流程见 [`CONTRIBUTING.zh-CN.md`](CONTRIBUTING.zh-CN.md#两条参与路径地基与问题)。

## 路线与生态

域级覆盖在分类层面已完整，接下来的工作是深度而非广度。[地基目录](catalog/README.md) 最初发布 **458 个模块**（**1,374** 条 `key_theorems`），横跨 20 个域；目前已有 **455** 个模块毕业进入 `ChemPaperLib/`，未毕业的 3 个模块——中子扩散与临界、含缓发中子的点堆动力学、同位素级联浓缩——已标记为超出范围，因此第一版地基目录已经结项，活跃模块目标为 **0**。下面三档是长期目标，不是对现状的陈述：

| 档 | 模块数 | 核心定理目标 | 预计内核验证声明数 |
|---|---:|---:|---:|
| **第一档 —— 经典教材主干** | 600–800 | 1,800–2,400 | 8,000–12,000 |
| **第二档 —— 研究级可形式化化学** | 1,500–2,500 | 4,500–7,500 | 20,000–40,000 |
| **第三档 —— 真正未决问题** | 50–150 条经审查的猜想 | 每条一个陈述 | 由 `Conjectures/` 跟踪 |

两个定理数测的不是同一件事：`key_theorems` 是目录自身的枚举，每模块固定三条目标陈述；较大的那个数估计的是完成后的库在 `verified_declarations` 中登记的规模，因为每个模块还会带支撑引理与辅助构造。

目录与登记簿分开存放是刻意的。[`formalization.yaml`](formalization.yaml) 是登记簿——当前 532 个条目中 524 条为 `proved`、8 条为 `statement_audited`——因此保持精小而可机器校验；政策把成批的地基路线图放在 `catalog/` 而非这里。[`catalog/domains/<Domain>.yaml`](catalog/domains/) 每域一个文件；第一版结项后，各文件已无活跃条目，格式本身仍是承载意图而非证据的位置。同一个模块不得同时出现在两处。二者都与 [`ComparatorChallenges/`](ComparatorChallenges/README.zh-CN.md) 和 [`Conjectures/`](Conjectures/README.zh-CN.md) 严格区分。

与同生态 Lean 4 项目的互操作是欢迎的，但从不预设：见 [`ROADMAP.zh-CN.md`](ROADMAP.zh-CN.md#上游评估与独立复现政策)。当前依赖为固定版本的 Mathlib 与作为 `GACPersistence` 编译的 vendored 持久性模块（[`vendor/openai-math-persistence/`](vendor/openai-math-persistence/ATTRIBUTION.md)）；路线图中提到的其他项目均为待评估对象，**不**构成 FormalChem 的验证背书。

## 文档入口

| 文档 | 内容 |
|---|---|
| [`PAPERS.zh-CN.md`](PAPERS.zh-CN.md) | 12 篇伴随论文（314 页、Zenodo DOI、`papers-v0.3` PDF）、13 份 `DERIVATION.md` 推导与 6 套 `Papers/` 模块 |
| [`docs/zh-CN/README.md`](docs/zh-CN/README.md) | 文档索引与按角色的阅读路径 |
| [`docs/zh-CN/architecture.md`](docs/zh-CN/architecture.md) | 层次边界、目录结构、状态词汇、CI 校验链 |
| [`docs/zh-CN/verification.md`](docs/zh-CN/verification.md) | 本地复现与全部内核校验 |
| [`docs/zh-CN/domains.md`](docs/zh-CN/domains.md) | 22 域矩阵：已验证模块、假设、地基目录结项状态 |
| [`catalog/README.md`](catalog/README.md) | 地基目录：第一版已结项（458 个中已毕业 455 个，3 个超出范围，活跃目标 0 个） |
| [`docs/zh-CN/glossary.md`](docs/zh-CN/glossary.md) | 化学与 Lean 术语 |
| [`docs/zh-CN/faq.md`](docs/zh-CN/faq.md) | 范围、严谨性与贡献常见问题 |
| [`ROADMAP.zh-CN.md`](ROADMAP.zh-CN.md) | 阶段计划、上游政策、生态与远期方向 |
| [`CONTRIBUTING.zh-CN.md`](CONTRIBUTING.zh-CN.md) | 贡献流程与 PR 检查清单 |
| [`AI-POLICY.zh-CN.md`](AI-POLICY.zh-CN.md) | AI 辅助形式化的强制要求 |
| [`STATEMENTS.md`](STATEMENTS.md)、[`PROOFS.md`](PROOFS.md) | 陈述与证明索引（10,736 条定理 / 524 个已证条目，按登记簿核对，保持英文） |

英文原文：[README.md](README.md) 与 [`docs/`](docs/README.md)。

## 仓库结构

```text
FormalChem/
├── README.md                  # 英文首页（为准）
├── README.zh-CN.md            # 本页
├── PAPERS.md                  # 12 篇伴随论文、Zenodo DOI、13 份推导与 6 套 Papers/ 模块（英文）
├── PAPERS.zh-CN.md            # 已形式化论文与前沿猜想总表（中文）
├── ROADMAP.md                 # 阶段、上游政策、生态
├── CONTRIBUTING.md            # 如何贡献
├── AI-POLICY.md               # AI 辅助形式化政策
├── STATEMENTS.md              # 陈述索引（按登记簿核对）
├── PROOFS.md                  # 证明索引（按登记簿核对）
├── formalization.yaml         # 条目与声明的权威目录
├── lean-toolchain             # 固定 Lean 4 工具链
├── lakefile.toml              # Lake 构建配置
├── catalog/                   # 地基目录：剩余模块目标，每域一个文件
├── docs/                      # 架构、验证、域目录、术语、FAQ
│   └── zh-CN/                 # 上述五页与索引的中文译本
├── ChemPaperLib/              # 核心可复用库，每域一个目录
│   ├── Meta/                  # 类型化的域、条目类型、状态与公理配置
│   ├── Megatheorems/          # 已登记上游公理及其审计注册表
│   └── <Domain>/              # 按域分组的已验证模块
├── Papers/                    # 逐套件零 sorry 形式化与对齐说明
├── Conjectures/               # 前沿猜想套件、LaTeX 伴随论文与 DERIVATION.md 推导导读
├── ComparatorChallenges/      # 最小导入的自包含验证目标
├── vendor/                    # vendored、独立编译的 Apache-2.0 模块
└── scripts/                   # 构建、目录审计与内核验证
```

## 贡献

欢迎按上述两条路径参与。流程与 PR 检查清单见 [`CONTRIBUTING.zh-CN.md`](CONTRIBUTING.zh-CN.md)；若形式化借助 AI，另读 [`AI-POLICY.zh-CN.md`](AI-POLICY.zh-CN.md)。两条规则处处适用：每个已证条目必须在 `standard_only` 公理配置下零 `sorry` 编译通过，且任何结论在 `scripts/check_repo.py` 通过之前不得称为已验证。

## 相关项目

- [`FormalChemGen`](https://github.com/FormalChem/FormalChemGen)：同组织下的配套仓库（Apache-2.0，v0.0 骨架），承载下游机理枚举、变异与数值仿真工具以消费 `ChemPaperLib`；FormalChem 证明基座本身不依赖它。
- [`FormalControl`](https://github.com/FormalControl/FormalControl)（核心库 `ControlPaperLib`）与 [`FormalControlGen`](https://github.com/FormalControl/FormalControlGen)：控制理论姐妹仓，Apache-2.0，对齐 Lean v4.36.0 与同套 CI 及审计规范。属相关工作，FormalChem 不对其做验证或背书。

## 署名与学术责任说明

FormalChem 的伴随论文与推导文档采用双版本署名约定：

- **GitHub 归档与仓库记录：** `Gemini, Claude, GPT, Keqin Hu` —— 如实记录 AI 辅助形式化工作流及人工统筹与审查。
- **学术署名与责任主体：** `Keqin Hu`（Oasis Era，`hkq@lvzhou.tech`）在 Zenodo 归档及外部学术投稿中承担全部学术责任与通信联络。

## 许可

采用 **Apache-2.0**（见 [LICENSE](LICENSE)），与 Mathlib 及 Lean 4 科学形式化生态兼容。

## 引用

若基于 FormalChem 开展工作，请按 [`CITATION.cff`](CITATION.cff) 引用，或使用 [`PAPERS.zh-CN.md`](PAPERS.zh-CN.md) 中各篇伴随论文的永久 Zenodo DOI。
