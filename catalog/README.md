# FormalChem Foundation Catalog

This directory holds the roadmap of classic chemistry theorem modules that have
**not yet been formalized in Lean 4**. Each entry is a self-contained scientific
result that someone can claim, prove, and check into the repository. Nothing in
this directory is claimed to be proved.

**Version 1 of the catalog is closed.** The 455 in-scope modules have all
graduated into `ChemPaperLib/`, and the three that did not are marked out of
scope, so every domain file now carries no active entry. The directory and its
format remain in place for the targets that come after Version 1.

The machine-readable format is specified in [`schema.yaml`](schema.yaml).

## Why a separate catalog

FormalChem tracks three different kinds of statement, and they must not be
mixed:

| Layer | Location | What it holds |
|---|---|---|
| **Foundation Catalog** | `catalog/domains/<Domain>.yaml` | Classic textbook and research-level chemistry theorems that have no Lean 4 formalization yet. Intent, not evidence. |
| **Verified Registry** | `formalization.yaml` | Authoritative repository registry. The validator accepts four statuses -- `planned`, `in_progress`, `statement_audited` (existing Lean statement with `semantic_audit_record` and `audited_declarations`; typically `axioms: pending_proof`, with byte-hash locks enforced by path pattern in `scripts/statement_hashes.json`), or `proved` (compiled and kernel-checked with `verified_declarations` and a listed axiom profile) -- and four kinds (`core_library`, `paper`, `conjecture`, `comparator`). |
| **Conjecture Track** | `Conjectures/` | Lean 4 statements on the conjecture track, across the whole lifecycle: `planned`, `in_progress`, `statement_audited`, or `proved` once the open problem has been settled inside the repository. Unformalized open-problem ideas are listed as backlog items labelled `candidate` in `Conjectures/README.md`, a backlog-only label that is not a registry status. Managed independently of this catalog. |

While `scripts/check_repo.py` accepts `planned` and `in_progress` records in
`formalization.yaml` without requiring existing `.lean` files or declaration
lists, repository policy keeps `formalization.yaml` small and authoritative for
active or checked Lean code. The catalog is
where scale lives, so that the roadmap can grow to thousands of entries without
inflating the proof registry. Current verified counts, declaration lists and
axiom status are reported by `formalization.yaml`, `PROOFS.md` and
`STATEMENTS.md` rather than duplicated here, where they would go stale.

The two public indices split by kind and status, not by directory. `PROOFS.md`
lists exactly the `status: proved` registry entries. `STATEMENTS.md` lists every
registry entry whose `kind` is `paper`, `conjecture` or `comparator`, plus every
`status: statement_audited` entry whatever its kind. A proved `core_library`
module therefore appears in `PROOFS.md` only.

## Version 1 coverage

Version 1 of the catalog launched with **458 modules** (**1,374 key theorem
targets**) across **20 domains** -- the 19 chemistry domains plus the
`Composition` interface domain. **455** of those modules have since graduated
into `ChemPaperLib/`. The remaining three, all in `NuclearAndRadiochemistry`,
concern nuclear reactor criticality and isotope-cascade enrichment and are
**marked out of scope** for an open chemistry foundation catalog. The catalog
therefore carries **0 active module targets** and **0 key theorem targets**.

Domains are presented in four logical layers. The layer split is a
presentation device: it groups domains for readers and for the community
portal. It does not merge Lean namespaces, and every domain keeps its own target
directory under `ChemPaperLib/`. All twenty exist there today; Layer 1's
composition interface lives in `ChemPaperLib/Composition/`, created when the
first module graduated in that domain (see "Graduating a `Composition` module"
below).

| Layer | Name | Domains |
|---|---|---|
| 1 | Mathematical & Systems Foundations | Foundations, Dynamics, Composition |
| 2 | Core Physical & Theoretical Chemistry | Structure, QuantumChemistry, Thermodynamics, StatisticalMechanics, Kinetics, SpectroscopyAndPhotochemistry |
| 3 | Chemical Subdisciplines & Computation | OrganicAndInorganic, AnalyticalChemistry, Biochemistry, NuclearAndRadiochemistry, ComputationalChemistry |
| 4 | Materials, Interfaces & Applied Chemistry | SurfaceAndCatalysis, Electrochemistry, MaterialsAndSolidState, PolymerAndSoftMatter, ChemicalEngineering, EnvironmentalAndGeochemistry |

### Domain statistics

Every number below is computed directly from `catalog/domains/*.yaml`. Each
module carries exactly three `key_theorems` targets, so the last column is
three times the module count. After the Version 1 closure every row is zero. This is the catalog's own enumeration, not a
declaration count: a finished module also registers supporting lemmas and
helper constructions, and the projected total of kernel-verified declarations
is the separate, larger estimate given under "Long-term coverage targets".

| Domain | Layer | Catalog Modules | Starter | Intermediate | Hard | Key Theorem Targets (`key_theorems`) |
|---|---|---|---|---|---|---|
| AnalyticalChemistry | 3 | 0 | 0 | 0 | 0 | 0 |
| Biochemistry | 3 | 0 | 0 | 0 | 0 | 0 |
| ChemicalEngineering | 4 | 0 | 0 | 0 | 0 | 0 |
| Composition | 1 | 0 | 0 | 0 | 0 | 0 |
| ComputationalChemistry | 3 | 0 | 0 | 0 | 0 | 0 |
| Dynamics | 1 | 0 | 0 | 0 | 0 | 0 |
| Electrochemistry | 4 | 0 | 0 | 0 | 0 | 0 |
| EnvironmentalAndGeochemistry | 4 | 0 | 0 | 0 | 0 | 0 |
| Foundations | 1 | 0 | 0 | 0 | 0 | 0 |
| Kinetics | 2 | 0 | 0 | 0 | 0 | 0 |
| MaterialsAndSolidState | 4 | 0 | 0 | 0 | 0 | 0 |
| NuclearAndRadiochemistry | 3 | 0 | 0 | 0 | 0 | 0 |
| OrganicAndInorganic | 3 | 0 | 0 | 0 | 0 | 0 |
| PolymerAndSoftMatter | 4 | 0 | 0 | 0 | 0 | 0 |
| QuantumChemistry | 2 | 0 | 0 | 0 | 0 | 0 |
| SpectroscopyAndPhotochemistry | 2 | 0 | 0 | 0 | 0 | 0 |
| StatisticalMechanics | 2 | 0 | 0 | 0 | 0 | 0 |
| Structure | 2 | 0 | 0 | 0 | 0 | 0 |
| SurfaceAndCatalysis | 4 | 0 | 0 | 0 | 0 | 0 |
| Thermodynamics | 2 | 0 | 0 | 0 | 0 | 0 |
| **Total** | | **0** | **0** | **0** | **0** | **0** |

### Difficulty grades

- **Starter** -- direct consequences of definitions and standard Mathlib
  analysis, algebra or linear algebra. A reasonable first contribution.
- **Intermediate** -- needs a nontrivial construction or a multi-step argument,
  typically building on one or two earlier catalog modules.
- **Hard** -- research-level formalization: substantial measure theory,
  functional analysis, topology or combinatorics, or a long dependency chain.

## Long-term coverage targets

The catalog is designed to grow along three tiers without changing its format.
Two theorem counts are quoted per tier, and they measure different things:

- **Key theorem targets (`key_theorems`)** is what the catalog itself
  enumerates: exactly three target statements per module, so the tier figure is
  three times its module count.
- **Projected verified declarations (`verified_declarations_estimate`)** is an
  estimate of what the completed library would register in
  `formalization.yaml`. A finished module also carries supporting lemmas and
  helper constructions around its three headline results, roughly twelve to
  sixteen verified declarations per module.

| Tier | Scope | Modules | Key theorem targets (`key_theorems`, 3 per module) | Projected verified declarations (`verified_declarations`, ~12-16 per module) |
|---|---|---|---|---|
| **Tier 1 -- textbook core** | Undergraduate and first-year graduate theory: every axiomatizable law of the standard textbooks, about 30-40 modules per domain | 600-800 | 1,800-2,400 | about 8,000-12,000 |
| **Tier 2 -- research-level foundations** | Most research-level formalizable chemistry: specialized theorems, counterexamples, approximation error bounds, symmetry classification, reaction-network topology criteria, multistability and bifurcation, band and topological invariants, microkinetic and transport equations; about 80-150 modules per domain | 1,500-2,500 | 4,500-7,500 | about 20,000-40,000 |
| **Tier 3 -- open conjectures** | Genuinely unresolved frontier chemistry conjectures in `Conjectures/`, each verified against primary literature as still open, stated with explicit model assumptions and a non-vacuous witness, and frozen by a statement hash | 50-150 | one statement per entry | not projected; tracked in `Conjectures/` |

## How to claim and graduate a foundation module

1. **Pick a module.** Choose an entry from a domain file. Version 1 left every
   domain file empty, so the entries to claim are the ones added under "Adding
   new catalog entries" below. Open an issue or comment on an existing tracking
   issue so the claim is visible. Entries that are `Starter` with
   `prerequisites: ["Mathlib"]` are the easiest entry points.

2. **Check the prerequisites.** Every named `ChemPaperLib.*` prerequisite in the
   entry must already be a proved module; entries that also list `Mathlib` add
   no requirement of their own. A list that is exactly `["Mathlib"]` is the only
   form meaning "no in-repository prerequisite". Read the `scope_notes` before
   starting: they state the physical regime and the assumptions under which the
   three target statements hold, and they are part of the contract, not
   commentary.

3. **Write the proof.** Create
   `ChemPaperLib/<Domain>/<Module>.lean` at the entry's `target_path`, open
   the namespace, and prove the target statements with:
   - zero `sorry` and zero `admit`;
   - zero custom axioms -- only the standard Lean/Mathlib axioms accepted by
     `scripts/verify_axioms.sh`;
   - Mathlib only. Do not add external dependencies to the toolchain.

4. **Register the module.** In the same pull request:
   - import the new module from `ChemPaperLib.lean`;
   - add a record to `formalization.yaml` with `kind: core_library`,
     `status: proved`, `axioms: standard_only`, its `path`, and the
     `verified_declarations` for each proved theorem;
   - add a row to `PROOFS.md`;
   - leave `STATEMENTS.md` alone unless the new entry is `paper`, `conjecture`
     or `comparator` in kind: `STATEMENTS.md` is synced with entries of those
     kinds, plus every `statement_audited` entry, while `PROOFS.md` carries the
     `proved` entries. A proved `core_library` module lands in `PROOFS.md` only.
   - delete the graduated entry from `catalog/domains/<Domain>.yaml`.
     A module must never appear in both the catalog and the registry.

5. **Verify locally.** From the repository root run:

   ```
   bash scripts/build_all.sh
   python3 -B scripts/check_repo.py
   ```

   These are the two commands CI runs, and they do different jobs.
   `scripts/build_all.sh` runs `lake build` over the library and the paper,
   conjecture and comparator tracks; it checks that everything compiles.
   `python3 -B scripts/check_repo.py` is the metadata and policy check: registry
   sync for `formalization.yaml` against `PROOFS.md` and `STATEMENTS.md`,
   statement-hash verification, public-hygiene scanning, a Lean source scan for
   `sorry`, custom axioms and forbidden imports, and a call to
   `scripts/verify_axioms.sh` for each declaration group in `proved` and `statement_audited` entries. It also needs
   `pyyaml` installed (`python3 -m pip install pyyaml`, as in CI). Run it as
   `python3 -B scripts/check_repo.py`; the file is not marked executable, so
   `./scripts/check_repo.py` is not the supported invocation. A pull request is
   ready when both pass and CI is green.

### Graduating a `Composition` module

`Composition` has already graduated: `ChemPaperLib/Composition/` exists, and
`Composition` appears in the `DOMAINS` list of `scripts/check_repo.py`, in the
`domains:` list of `formalization.yaml`, and as a constructor of the `Domain`
inductive in `ChemPaperLib/Meta/Status.lean`. A later `Composition` module
therefore follows the ordinary graduation steps, with no domain set-up.

The history is worth keeping in mind for any new domain: when a domain first
appears here, three files must gain the domain in the same pull request -- the
`DOMAINS` list in `scripts/check_repo.py`, the `domains:` list in
`formalization.yaml` (both in matching order), and the `Domain` inductive in
`ChemPaperLib/Meta/Status.lean` -- together with the library directory and the
usual registration steps, so that the registry validator and the library layout
agree from the moment the first record appears.

## Adding new catalog entries

New entries are welcome, including whole new modules in existing domains.

- Use the eight per-record keys described in `schema.yaml`, keeping the existing
  key order: `id`, `title`, `target_path`, `difficulty`, `prerequisites`,
  `primary_reference`, `key_theorems`, `scope_notes`. The record's `domain` is
  the ninth logical field and comes from the file header, which already names
  the domain, so it is not repeated inside the record.
- Follow the identifier and path conventions: `CAT-<PREFIX>-<NNN>` with the
  domain prefix, three zero-padded digits, and `target_path` under
  `ChemPaperLib/<Domain>/`.
- Write exactly three `key_theorems`, each a self-contained, falsifiable
  mathematical statement in plain English.
- Give one verifiable `primary_reference` -- author, title, edition or journal,
  year, and chapter or pages. Textbooks and primary literature only.
- Fill `scope_notes` with the modelling assumptions and with what the module
  deliberately does not cover.
- Do not renumber or reuse identifiers, and do not delete a graduated entry's
  identifier from history. Identifiers are permanent.

Statements that are genuinely unresolved in the literature belong in
`Conjectures/`, not here. Statements whose proof already exists in the
repository belong in `formalization.yaml`, not here. The catalog is for the
middle ground: results that are known and standard in chemistry, and not yet
mechanized.

## License

Catalog metadata is contributed under the repository license (Apache-2.0). See
`LICENSE` and `CITATION.cff` at the repository root.
