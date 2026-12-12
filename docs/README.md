# Documentation

> 中文版： [`zh-CN/README.md`](zh-CN/README.md)。英文页为准；两页在同一次提交内维护。

FormalChem's documentation is split by responsibility. Each page answers one kind of question; no page restates another's content, and quantitative claims trace back to their source: verified counts to [`formalization.yaml`](../formalization.yaml), foundation target counts to [`catalog/domains/<Domain>.yaml`](../catalog/README.md).

## Reading paths

**Chemist or chemical engineer.** Start with the coverage table and featured papers table in the [README](../README.md) to see which of the 22 domains carry verified content, browse [`PAPERS.md`](../PAPERS.md) for the 12 companion papers (314 pp., Zenodo DOIs) and 13 `DERIVATION.md` guides, and read [`domains.md`](domains.md) for the specific theorems in your field and the assumptions under which they hold. For individual results, search [`PROOFS.md`](../PROOFS.md) and the module [`domains.md`](domains.md) points to; the [foundation catalog](../catalog/README.md) records the Version 1 closure (455 of 458 modules graduated, 3 marked out of scope, no active targets), and [`ROADMAP.md`](../ROADMAP.md) describes the longer-term plan.

**Lean or Mathlib user.** [`architecture.md`](architecture.md) describes the layer boundaries and catalog schema. [`verification.md`](verification.md) gives the exact build and audit commands. [`PROOFS.md`](../PROOFS.md) lists the verified declarations of `proved` entries by fully qualified name; helper lemmas that no entry registers are not indexed.

**Reviewer or sceptic.** [`verification.md`](verification.md) explains what the kernel audit actually proves and what it does not; [`AI-POLICY.md`](../AI-POLICY.md) states the semantic review required in addition to type-checking. [`ComparatorChallenges/`](../ComparatorChallenges/README.md) exists so a headline result can be re-proved from a minimal statement.

**Contributor.** [`CONTRIBUTING.md`](../CONTRIBUTING.md) for the workflow, [`AI-POLICY.md`](../AI-POLICY.md) for the integrity rules, [`domains.md`](domains.md) for where your topic belongs, and the [foundation catalog](../catalog/README.md) for how to add a new catalog entry or propose a new module: Version 1 carries no active targets, so the work to claim is the work you record first.

**AI agent.** Read [`AI-POLICY.md`](../AI-POLICY.md) and [`verification.md`](verification.md) before touching anything. The registry in `formalization.yaml` is machine-readable and authoritative; prose documents are derived from it. Work claimed from the [foundation catalog](../catalog/README.md) is subject to the same rules as any other contribution—catalog entries describe intent, and an entry becomes a claim about the repository only when it graduates.

## Page index

| Page | Question it answers |
|---|---|
| [`../PAPERS.md`](../PAPERS.md) | Which 12 companion papers (Zenodo DOIs, `papers-v0.3` PDFs), 13 `DERIVATION.md` guides and 6 `Papers/` suites exist? |
| [`architecture.md`](architecture.md) | How is the repository structured, and what does each layer guarantee? |
| [`verification.md`](verification.md) | How do I reproduce every claim locally, and what do the checks reject? |
| [`domains.md`](domains.md) | What is actually proved in each of the 22 domains? |
| [`glossary.md`](glossary.md) | What do these chemistry and Lean terms mean here? |
| [`faq.md`](faq.md) | Scope, rigour, licensing and contribution questions |
| [`../catalog/README.md`](../catalog/README.md) | Which foundation modules Version 1 covered, how they graduated, and how the catalog is extended beyond Version 1 |

## Single source of truth

| Fact | Authority |
|---|---|
| Entries, statuses, axiom profiles, declared theorems | [`formalization.yaml`](../formalization.yaml) |
| Foundation module targets, their references and difficulty | [`catalog/domains/<Domain>.yaml`](../catalog/README.md), format in [`catalog/schema.yaml`](../catalog/schema.yaml) |
| Theorem-level proof index (registry-checked view) | [`PROOFS.md`](../PROOFS.md) |
| Statement targets for papers, conjectures, comparators | [`STATEMENTS.md`](../STATEMENTS.md) |
| Registered axioms | [`ChemPaperLib/Megatheorems/registry.yaml`](../ChemPaperLib/Megatheorems/registry.yaml) |
| Domain taxonomy, typed | [`ChemPaperLib/Meta/Status.lean`](../ChemPaperLib/Meta/Status.lean) |
| Build and audit behaviour | [`scripts/`](../scripts) |

`scripts/check_repo.py` fails the build if an indexed row disagrees with the registry on ID, domain, path, status, axiom profile or the theorem set, so those fields cannot drift silently. `catalog/` is scanned for public hygiene like any other tracked file, but its schema and its entries are checked by review, not by CI, and no kernel audit applies to a target that has no proof. Row order is not compared, and the `Statement / Target` text of `STATEMENTS.md` is only checked for being non-empty—so the prose there still needs review.
