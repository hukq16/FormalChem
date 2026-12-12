# 文档

> 中文译本，对应英文 [`docs/README.md`](../README.md)，以英文版为准。
> 同步标记：本页与英文页在同一次提交内维护；修改英文页时请在同一提交内更新本页。

FormalChem 的文档按职责拆分：每页只回答一类问题，不重复其他页的内容，定量结论回溯到各自的来源：已验证内容的数量来自 [`formalization.yaml`](../../formalization.yaml)，地基目标的数量来自 [`catalog/domains/<Domain>.yaml`](../../catalog/README.md)。

## 按角色的阅读路径

**化学与化工研究者。** 先看 [README](../../README.zh-CN.md) 的伴随论文精选表与覆盖表，确认 22 个域里哪些已有验证内容；查阅 [`PAPERS.zh-CN.md`](../../PAPERS.zh-CN.md) 获取 12 篇伴随论文（314 页、Zenodo DOI）与 13 份 `DERIVATION.md` 推导导读；再读 [`domains.md`](domains.md)，看你所在领域的定理以及它们成立的假设。查找具体结论时，可按声明全名检索 [`PROOFS.md`](../../PROOFS.md)（它列出 `proved` 条目的已验证声明）。[地基目录](../../catalog/README.md)记录第一版结项状态（458 个模块中已毕业 455 个，3 个标记为超出范围，已无活跃目标），[`ROADMAP.zh-CN.md`](../../ROADMAP.zh-CN.md) 说明长期计划。

**Lean / Mathlib 使用者。** [`architecture.md`](architecture.md) 说明层次边界与目录结构；[`verification.md`](verification.md) 给出确切的构建与审计命令；[`PROOFS.md`](../../PROOFS.md) 按全名列出 `proved` 条目的已验证声明。

**审稿人或质疑者。** [`verification.md`](verification.md) 说明内核审计究竟证明了什么、不证明什么；[`AI-POLICY.zh-CN.md`](../../AI-POLICY.zh-CN.md) 说明在类型检查之外还要求的语义审查。[`ComparatorChallenges/`](../../ComparatorChallenges/README.zh-CN.md) 的存在是为了让头条结论能从最小陈述被重新证明。

**贡献者。** [`CONTRIBUTING.zh-CN.md`](../../CONTRIBUTING.zh-CN.md) 讲流程，[`AI-POLICY.zh-CN.md`](../../AI-POLICY.zh-CN.md) 讲完整性规则，[`domains.md`](domains.md) 告诉你题目归哪个域，[地基目录](../../catalog/README.md) 讲如何新增目录条目或提出新模块：第一版已无活跃目标，需要认领的工作即由你自己先登记的工作。

**AI Agent。** 动手前先读 [`AI-POLICY.zh-CN.md`](../../AI-POLICY.zh-CN.md) 与 [`verification.md`](verification.md)。`formalization.yaml` 是机器可读的权威来源，散文文档由它派生。从[地基目录](../../catalog/README.md)认领的工作与其他贡献适用同一套规则：目录条目描述的是意图，只有条目毕业之后才构成关于本仓的主张。

## 页面索引

| 页面 | 回答什么问题 |
|---|---|
| [`../../PAPERS.zh-CN.md`](../../PAPERS.zh-CN.md) | 12 篇伴随论文（Zenodo DOI、`papers-v0.3` PDF）、13 份 `DERIVATION.md` 推导导读与 6 套 `Papers/` 模块索引 |
| [`architecture.md`](architecture.md) | 仓库如何分层，每层保证什么 |
| [`verification.md`](verification.md) | 如何在本地复现全部结论，检查会拦下什么 |
| [`domains.md`](domains.md) | 22 个域各自真正证明了什么 |
| [`glossary.md`](glossary.md) | 这里的化学与 Lean 术语是什么含义 |
| [`faq.md`](faq.md) | 范围、严谨性、许可与贡献方面的常见问题 |
| [`../../catalog/README.md`](../../catalog/README.md) | 第一版地基目录覆盖了哪些模块、如何毕业，以及第一版之后如何扩展 |

英文原文见 [`docs/`](../README.md)。

## 单一事实来源

| 事实 | 权威出处 |
|---|---|
| 条目、状态、公理配置、已声明定理 | [`formalization.yaml`](../../formalization.yaml) |
| 地基模块目标、其文献与难度 | [`catalog/domains/<Domain>.yaml`](../../catalog/README.md)，格式见 [`catalog/schema.yaml`](../../catalog/schema.yaml) |
| 定理级证明索引（按登记簿核对） | [`PROOFS.md`](../../PROOFS.md) |
| 论文、猜想与 comparator 的陈述目标 | [`STATEMENTS.md`](../../STATEMENTS.md) |
| 已登记公理 | [`ChemPaperLib/Megatheorems/registry.yaml`](../../ChemPaperLib/Megatheorems/registry.yaml) |
| 类型化域分类 | [`ChemPaperLib/Meta/Status.lean`](../../ChemPaperLib/Meta/Status.lean) |
| 构建与审计行为 | [`scripts/`](../../scripts) |

`scripts/check_repo.py` 会在索引行与目录在 ID、域、路径、状态、公理配置与定理集合上不一致时报错，因此这些字段不会静默漂移。行序不参与比较，`STATEMENTS.md` 的 `Statement / Target` 文字只检查非空，所以那里的措辞仍需人工审查。`catalog/` 与其他受跟踪文件一样接受通用卫生扫描，但其 schema 与条目由审查把关、不由 CI 把关，且对一个还没有证明的目标谈不上内核审计。

`STATEMENTS.md` 与 `PROOFS.md` 保持英文，理由是维护性而非解析限制：检查器按固定文件名读取它们，独立的中文副本不会影响解析，但一份权威索引比两份互相比对的索引更不容易漂移。若需要中文说明，写在本页或对应域目录，不另建索引。
