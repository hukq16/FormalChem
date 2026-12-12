<div align="center">

# FormalChem

**The mathematical foundations of chemistry, machine-checked in Lean 4.**

<p>
  <a href="https://github.com/FormalChem/FormalChem/actions/workflows/ci.yml"><img alt="Lean CI" src="https://github.com/FormalChem/FormalChem/actions/workflows/ci.yml/badge.svg"></a>
  <img alt="Lean 4.36.0" src="https://img.shields.io/badge/Lean-4.36.0-2f4f4f?style=flat-square">
  <img alt="Mathlib v4.36.0" src="https://img.shields.io/badge/Mathlib-v4.36.0-1f6feb?style=flat-square">
  <a href="PROOFS.md"><img alt="10,736 Verified Theorems" src="https://img.shields.io/badge/verified%20theorems-10%2C736-success?style=flat-square"></a>
  <a href="formalization.yaml"><img alt="524 Proved Entries" src="https://img.shields.io/badge/proved%20entries-524-informational?style=flat-square"></a>
  <a href="PAPERS.md"><img alt="12 Companion Papers (314 pp.)" src="https://img.shields.io/badge/companion%20papers-12%20(314%20pp.%2C%20Zenodo%20DOIs)-0969da?style=flat-square"></a>
  <a href="#companion-papers-and-frontier-conjecture-derivations"><img alt="13 Native Derivation Guides" src="https://img.shields.io/badge/derivation%20guides-13%20DERIVATION.md-8250df?style=flat-square"></a>
  <a href="https://formalchem.github.io/website/"><img alt="Portal" src="https://img.shields.io/badge/portal-formalchem.github.io-0a7ea4?style=flat-square"></a>
  <img alt="License" src="https://img.shields.io/badge/license-Apache--2.0-blue?style=flat-square">
</p>

**[Portal](https://formalchem.github.io/website/)** &nbsp;·&nbsp; **[Companion Papers & DOIs (`PAPERS.md`)](PAPERS.md)** &nbsp;·&nbsp; **[`papers-v0.3` Release PDFs](https://github.com/FormalChem/FormalChem/releases/tag/papers-v0.3)** &nbsp;·&nbsp; **[13 Derivation Guides](#companion-papers-and-frontier-conjecture-derivations)** &nbsp;·&nbsp; **[Proof Index (`PROOFS.md`)](PROOFS.md)**

[Overview](#overview) &nbsp;·&nbsp; [At a glance](#at-a-glance) &nbsp;·&nbsp; [Papers & Derivations](#companion-papers-and-frontier-conjecture-derivations) &nbsp;·&nbsp; [Design](#design-principles) &nbsp;·&nbsp; [Coverage](#coverage) &nbsp;·&nbsp; [Quick start](#quick-start) &nbsp;·&nbsp; [Contributing](#two-ways-to-take-part) &nbsp;·&nbsp; [Documentation](#documentation)

<sub>中文版：[`README.zh-CN.md`](README.zh-CN.md) · the English pages are canonical, and both front pages are maintained in the same commit.</sub>

</div>

---

## Overview

Chemistry carries a deep informal mathematical tradition—thermodynamic identities, reaction-network theory, microkinetic models, spectral selection rules—yet almost none of it is machine-checked. **FormalChem** provides a shared, reusable Lean 4 base so chemical results can be stated precisely, proved once, and reused across subfields instead of being re-derived in isolation.

Its scope is the full breadth of the chemical sciences: physical, organic, inorganic, analytical, polymer, nuclear, computational, environmental and engineering chemistry. What is actually verified is **narrower than that scope, and is stated exactly**—never more.

The reusable core library is **`ChemPaperLib`**. Browse the chemistry-first documentation portal at **[formalchem.github.io/website](https://formalchem.github.io/website/)**, or read the full catalog of companion papers and Zenodo DOIs in **[`PAPERS.md`](PAPERS.md)**.

## At a glance

- **10,736 kernel-verified theorems**—distinct declarations, every one in the `standard_only` axiom profile (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.
- **524 proved entries** across all **19 scientific domains**, the `Composition` interface domain and the `Meta` infrastructure namespace (**532** registry entries in total, including **8** `statement_audited` entries with 18 hash-locked audited declarations: seven `ComparatorChallenges` and `Conjectures/SquareLatticeSAW.lean`).
- **Breakdown by entry kind:** `core_library` **9,693** theorems (503 proved modules), `conjecture` **966** theorems (14 proved + 1 `statement_audited`), `paper` **76** theorems (6 proved suites), `comparator` **1** theorem (1 proved + 7 `statement_audited`).
- **12 companion papers (314 pages, 12 permanent Zenodo DOIs)** published as PDFs in the [`papers-v0.3`](https://github.com/FormalChem/FormalChem/releases/tag/papers-v0.3) release, paired with **13 GitHub-native `DERIVATION.md` guides** covering all 13 frontier conjecture suites.
- **Foundation Catalog:** the Version 1 catalog is **closed**. **455** of the original **458** modules have graduated into `ChemPaperLib/`; the three that did not—neutron diffusion and criticality, point kinetics with delayed neutrons, and isotope cascade enrichment—are marked **out of scope**, leaving **0** active module targets in all 20 catalog domains.
- **Lean 4.36.0 / Mathlib `v4.36.0`**, pinned by [`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json).

Every verified count here is read from [`formalization.yaml`](formalization.yaml) and every catalog target count from [`catalog/domains/`](catalog/README.md). The two theorem-level indices, [`STATEMENTS.md`](STATEMENTS.md) and [`PROOFS.md`](PROOFS.md), are checked against [`formalization.yaml`](formalization.yaml) by [`scripts/check_repo.py`](scripts/check_repo.py) on ID, domain, path, status, axiom profile and declared theorem set.

## Companion Papers and Frontier Conjecture Derivations

Twelve frontier conjecture suites carry self-contained companion papers (**314 pages total**, all 12 publicly released as PDFs in [`papers-v0.3`](https://github.com/FormalChem/FormalChem/releases/tag/papers-v0.3) with permanent Zenodo DOIs and LaTeX sources in-tree), and all **13** frontier conjecture suites carry a GitHub-native **`DERIVATION.md`** guide walking through the proof structure and theorem map. For registered result descriptions, conditional hypotheses, `ComplexBalancedGAC.lean`, `SquareLatticeSAW.lean` and the six `Papers/` suites (76 theorems), see the complete index in **[`PAPERS.md`](PAPERS.md)**.

| # | Suite | Domain | Thms | Pages | PDF (`papers-v0.3`) | Zenodo DOI | LaTeX | Native Derivation |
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

> **Full paper & conjecture catalog:** [`PAPERS.md`](PAPERS.md) (中文：[`PAPERS.zh-CN.md`](PAPERS.zh-CN.md)) · **Release archive:** [`papers-v0.3`](https://github.com/FormalChem/FormalChem/releases/tag/papers-v0.3) · Also on the conjecture track: [`Conjectures/ComplexBalancedGAC.lean`](Conjectures/ComplexBalancedGAC.lean) (`proved`, 1 theorem, bringing `kind: conjecture` to **966** verified theorems) and [`Conjectures/SquareLatticeSAW.lean`](Conjectures/SquareLatticeSAW.lean) (`statement_audited`, 4 audited declarations). Six additional formalized paper suites under `Papers/` contribute **76** verified theorems. A `proved` conjecture-track entry holds a kernel-verified proof or disproof of its registered statement under the explicit hypotheses in the Lean source; it does not assert the problem was open at registration.

## Design principles

- **Full coverage, one taxonomy.** Nineteen scientific domains aligned with IUPAC divisions and ACS technical disciplines, plus the `Composition` interface domain and the `Megatheorems` and `Meta` infrastructure namespaces—22 domains registered in [`formalization.yaml`](formalization.yaml) and mirrored in [`ChemPaperLib/Meta/Status.lean`](ChemPaperLib/Meta/Status.lean). Domain, entry kind, status and axiom profile are *typed Lean enums*, not free-text labels.
- **Hypotheses are explicit.** Empirical content—ideal-solution behaviour, quasi-steady state, mean-field lateral interactions, Born–Oppenheimer separation, constant relative volatility—enters as data: a typed structure such as `ModelAssumptions` passed as a hypothesis, or a parameter record whose fields carry the regime restrictions. Module docstrings and `## ModelAssumptions` sections restate them in words, and [`docs/domains.md`](docs/domains.md) collects them per domain.
- **Axioms are controlled.** The only permitted axioms are the three Lean/Mathlib foundations. Any additional axiom must be registered, justified and tracked in [`ChemPaperLib/Megatheorems/`](ChemPaperLib/Megatheorems/README.md); CI rejects listed global automation attributes on axioms it identifies in files under `ChemPaperLib/Megatheorems/`.
- **Statements are separable from proofs.** Paper suites and comparator challenges ([`ComparatorChallenges/`](ComparatorChallenges/README.md)) keep dedicated statement files apart from the proof engineering, so an external reviewer can read exactly what is claimed and re-prove it; a challenge file may also carry a proved witness alongside its general target. The conjecture track ([`Conjectures/`](Conjectures/README.md)) holds statements and formalizations, including suites that state and prove their results in the same module.

## Coverage

The 22 registered namespaces are organised into four layers; the taxonomy itself is unchanged. `Dynamics` sits with the systems foundation because what it provides—forward-trajectory vocabulary, invariance and Lyapunov tools—is reused across domains rather than belonging to one.

| Domain | Layer | Proved entries | Audited entries | Verified theorems | Audited decls | Catalog remaining |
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
| **Total** | | **524** | **8** | **10,736** | **18** | **0** |

**By layer:** 1 — 66 proved entries / 1,232 theorems; 2 — 189 proved + 5 audited entries / 4,545 theorems / 10 audited decls; 3 — 126 proved entries / 1,996 theorems; 4 — 143 proved + 3 audited entries / 2,963 theorems / 8 audited decls. Layer totals include `Meta` in Layer 1 and add to the registry total exactly.

**By entry kind:** 503 core `ChemPaperLib` modules (9,693 theorems), 6 paper suites (76), 15 conjecture-track suites (966 theorems across 14 proved entries and one `statement_audited`), 8 comparator challenges (1 proved theorem + 7 `statement_audited`). Per-domain scope, assumptions and remaining gaps are in [`docs/domains.md`](docs/domains.md); the authoritative theorem-level list is [`PROOFS.md`](PROOFS.md).

## Quick start

```bash
# 1. Install elan (selects the pinned toolchain from lean-toolchain)
#    https://github.com/leanprover/elan

# 2. Fetch precompiled Mathlib v4.36.0 oleans
lake exe cache get

# 3. Build every library target
bash scripts/build_all.sh

# 4. Verify catalog sync, public hygiene, source policy and kernel axioms
python3 -B scripts/check_repo.py
```

`check_repo.py` requires Python 3 with `PyYAML` and takes several minutes, because it re-checks every declared theorem in the Lean kernel. Use `--skip-axioms` for a fast static-only pass while iterating. The full walkthrough, including what each guard rejects and how to diagnose failures, is in [`docs/verification.md`](docs/verification.md).

## Two ways to take part

The work splits into **foundation** and **problem**, and the distinction is kept explicit in the catalog:

- **Foundation** — a theorem already known but not yet formalized here. This covers core modules still to be built (`kind: core_library`, tracked in `catalog/domains/<Domain>.yaml`) and classical theorems stated in minimal form for independent re-proof (`ComparatorChallenges/`, `kind: comparator`, `statement_audited`).
- **Problem** — a question genuinely open in the literature, verified against primary sources before entry (`Conjectures/`, `kind: conjecture`, `statement_audited`).

A known theorem is never filed as a conjecture, and an open problem is never described as awaiting formalization or axiomatized to make a build pass. Details and the contribution workflow are in [`CONTRIBUTING.md`](CONTRIBUTING.md#two-participation-paths-foundation-and-problem).

## Roadmap and ecosystem

Domain coverage is complete at the level of taxonomy, so the next work is depth rather than breadth. The [foundation catalog](catalog/README.md) launched with **458 modules** (**1,374** `key_theorems`) across 20 domains; **455** modules have graduated into `ChemPaperLib/` and the remaining three—neutron diffusion and criticality, point kinetics with delayed neutrons, and isotope cascade enrichment—are marked out of scope, so Version 1 is **closed** with **0** active module targets. The tiers below are the long-term target, not a description of current content:

| Tier | Modules | Key theorem targets | Projected kernel-verified declarations |
|---|---:|---:|---:|
| **1 — classical textbook core** | 600–800 | 1,800–2,400 | 8,000–12,000 |
| **2 — research-grade formalizable chemistry** | 1,500–2,500 | 4,500–7,500 | 20,000–40,000 |
| **3 — genuinely open problems** | 50–150 audited conjectures | one statement per entry | tracked in `Conjectures/` |

The two theorem counts measure different things: `key_theorems` is what the catalog itself enumerates—exactly three target statements per module—while the projected figure estimates what a finished library registers as `verified_declarations`, since each module also carries supporting lemmas and helper constructions.

The catalog and the registry are stored apart on purpose. [`formalization.yaml`](formalization.yaml) is the registry—524 of its 532 current entries are `proved` and 8 are `statement_audited`—and stays small and machine-checked; policy keeps bulk foundation roadmaps in `catalog/` instead. [`catalog/domains/<Domain>.yaml`](catalog/domains/) keeps one file per domain; with Version 1 closed each file now carries no active entry, and the format remains the place for intent rather than evidence. No module may appear in both. Both stay distinct from [`ComparatorChallenges/`](ComparatorChallenges/README.md) and [`Conjectures/`](Conjectures/README.md).

Interoperability with sibling Lean 4 projects is welcome but never assumed: see the [upstream evaluation and independent reproduction policy](ROADMAP.md#upstream-evaluation-and-independent-reproduction-policy). The only dependencies are pinned Mathlib and the vendored persistence modules compiled as `GACPersistence` ([`vendor/openai-math-persistence/`](vendor/openai-math-persistence/ATTRIBUTION.md)). Every other project named in the roadmap is tracked for evaluation and is **not** endorsed as verified by FormalChem.

## Documentation

| Document | Contents |
|---|---|
| [`PAPERS.md`](PAPERS.md) | 12 companion papers (314 pp., Zenodo DOIs, `papers-v0.3` PDFs), 13 `DERIVATION.md` guides, and 6 `Papers/` suites |
| [`docs/README.md`](docs/README.md) | Documentation index and reading paths by role |
| [`docs/architecture.md`](docs/architecture.md) | Layer boundaries, catalog schema, status vocabulary, CI checks |
| [`docs/verification.md`](docs/verification.md) | Reproducing the build and every kernel check locally |
| [`docs/domains.md`](docs/domains.md) | The 22-domain matrix: verified modules, assumptions, catalog closure |
| [`catalog/README.md`](catalog/README.md) | Foundation catalog: Version 1 closed (455 graduated of 458, 3 out of scope, 0 active) |
| [`docs/glossary.md`](docs/glossary.md) | Chemistry and Lean terminology used across the repository |
| [`docs/faq.md`](docs/faq.md) | Common questions about scope, rigour and contribution |
| [`ROADMAP.md`](ROADMAP.md) | Phased plan, upstream policy, ecosystem and future directions |
| [`STATEMENTS.md`](STATEMENTS.md) | Indexed statement targets for papers, conjectures and comparators |
| [`PROOFS.md`](PROOFS.md) | Indexed kernel-verified theorems (10,736 declarations across 524 proved entries) |
| [`CONTRIBUTING.md`](CONTRIBUTING.md) | Contribution workflow and PR checklist |
| [`AI-POLICY.md`](AI-POLICY.md) | Requirements for AI-assisted formalization |

Chinese readers can start from [`README.zh-CN.md`](README.zh-CN.md); the English documents are canonical.

## Repository layout

```text
FormalChem/
├── README.md                  # This file
├── README.zh-CN.md            # Chinese front door
├── PAPERS.md                  # 12 companion papers, Zenodo DOIs, 13 derivations, 6 Papers/ suites
├── PAPERS.zh-CN.md            # Chinese companion papers & conjectures index
├── ROADMAP.md                 # Phases, upstream policy, ecosystem
├── CONTRIBUTING.md            # How to contribute
├── AI-POLICY.md               # AI-assisted formalization policy
├── STATEMENTS.md              # Statement index (checked against the registry)
├── PROOFS.md                  # Proof index (checked against the registry)
├── formalization.yaml         # Authoritative catalog of entries and declarations
├── lean-toolchain             # Pinned Lean 4 toolchain
├── lakefile.toml              # Lake build configuration
├── catalog/                   # Foundation catalog: remaining module targets, one file per domain
├── docs/                      # Architecture, verification, domains, glossary, FAQ
├── ChemPaperLib/              # Core reusable library, one directory per domain
│   ├── Meta/                  # Typed domain, kind, status and axiom-profile enums
│   ├── Megatheorems/          # Registered upstream axioms and their audit registry
│   └── <Domain>/              # Verified modules, grouped by scientific domain
├── Papers/                    # Per-paper zero-sorry formalizations with alignment notes
├── Conjectures/               # Frontier conjecture suites, LaTeX companion papers & DERIVATION.md guides
├── ComparatorChallenges/      # Minimal-import self-contained verification targets
├── vendor/                    # Vendored, independently compiled Apache-2.0 modules
└── scripts/                   # Build, catalog audit and kernel verification
```

## Contributing

Contributions are welcome along the two paths above. Read [`CONTRIBUTING.md`](CONTRIBUTING.md) for the workflow and PR checklist, and [`AI-POLICY.md`](AI-POLICY.md) if formalization is AI-assisted. Two rules hold everywhere: every proved entry must compile with zero `sorry` under the `standard_only` axiom profile, and no result is described as verified until `scripts/check_repo.py` passes.

## Related projects

- [`FormalChemGen`](https://github.com/FormalChem/FormalChemGen): companion repository under the FormalChem organization (Apache-2.0, v0.0 skeleton) for downstream mechanism enumeration, mutation and numerical tooling consuming `ChemPaperLib`; FormalChem itself does not depend on it.
- [`FormalControl`](https://github.com/FormalControl/FormalControl) (core library `ControlPaperLib`) and [`FormalControlGen`](https://github.com/FormalControl/FormalControlGen): control-theory sister repositories under Apache-2.0, aligned to Lean v4.36.0 and the same CI and audit conventions. They are related work that FormalChem does not verify or endorse.

## Authorship and attribution

FormalChem uses a dual-version attribution convention for its companion papers and derivations:

- **GitHub archive & repository record:** `Gemini, Claude, GPT, Keqin Hu` — explicitly crediting the AI-assisted formalization workflow alongside human orchestration and review.
- **Academic & scholarly responsibility:** `Keqin Hu` (Oasis Era, `hkq@lvzhou.tech`) assumes full academic responsibility for claims, curation, and correspondence on Zenodo and external scholarly submissions.

## License

Released under the **Apache License 2.0** (see [LICENSE](LICENSE)), compatible with Mathlib and the wider Lean 4 scientific ecosystem.

## Citation

If you build on FormalChem, cite it using [`CITATION.cff`](CITATION.cff) or cite individual companion papers by their permanent Zenodo DOIs listed in [`PAPERS.md`](PAPERS.md).
