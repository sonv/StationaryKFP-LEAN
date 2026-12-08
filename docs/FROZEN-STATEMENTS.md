# How the frozen statements work

The Lean statements of the paper's results were written down and approved by an author before they
were frozen. After that they could not change. This page explains how that is enforced, what the
frozen files and the two manifests contain, and what each check verifies.

- [The idea](#the-idea)
- [What is frozen](#what-is-frozen)
- [A frozen file](#a-frozen-file)
- [The manifests](#the-manifests)
- [The seal](#the-seal)
- [What each check verifies](#what-each-check-verifies)
- [The source pin](#the-source-pin)
- [The seal check](#the-seal-check)
- [Rulings](#rulings)
- [Vocabulary of the Lean comments](#vocabulary-of-the-lean-comments)

## The idea

1. **Approval before freezing.** T.-S. Van, one of the authors, read the exact Lean text of each
   statement and of every definition it uses (imports, binders, quantifier order, the scope of
   every constant) and approved it before it was frozen. The first approval, on 2026-11-10,
   covered the 30 definitions and six statements, one of them later withdrawn
   ([below](#what-is-frozen)). Ruling R5 (2026-11-11) added the positivity of u. These were
   approved before any proof of them was written. The two statements of ruling R8 were approved on
   2026-11-25, when trial proofs of them already existed, and then frozen. The [rulings](#rulings)
   are summarized below.
2. **Freeze.** Each approved theorem was copied byte for byte into its own file in
   [`StationaryKFP/Frozen/`](../StationaryKFP/Frozen), with the proof `by sorry`. The definitions
   went into [`StationaryKFP/Defs.lean`](../StationaryKFP/Defs.lean). Hashes of the bytes and of
   the elaborated statements were recorded in [`frozen-manifest.json`](../frozen-manifest.json)
   and [`frozen-definitions.json`](../frozen-definitions.json).
3. **Proof below the statement.** Each statement was then proved, under the same name in the
   namespace `StationaryKFP.Provider`, by an ordinary module, its *provider*, in
   [`StationaryKFP/Provider/`](../StationaryKFP/Provider). The providers use the rest of the
   library. No library module imports a frozen file; the root module
   [`StationaryKFP.lean`](../StationaryKFP.lean) imports all eight.
4. **Seal.** Once its provider was proved, a frozen theorem was *sealed*. Its `by sorry` was
   replaced by a one-line application of the provider, and no other byte of the file changed.
   All eight frozen theorems are sealed.

A wrong statement cannot be repaired in place. It can only be replaced by a new, versioned
statement that an author approves. The checkers never update a manifest.

## What is frozen

Eight theorems, one per file, all in the namespace `StationaryKFP`:

| Manifest entry | Lean theorem | Paper | Approved | Split |
|---|---|---|---|---|
| `thm_intro_weighted_L2_v1` | [`weighted_L2_approximation`](../StationaryKFP/Frozen/WeightedL2Approximation.lean) | Theorem 1.1 | 2026-11-10 | whole |
| `thm_intro_structure_v1` | [`projection_structure`](../StationaryKFP/Frozen/ProjectionStructure.lean) | Theorem 1.2 | 2026-11-10 | whole |
| `thm_selected_stationary_limit_v1` | [`selected_stationary_limit`](../StationaryKFP/Frozen/SelectedStationaryLimit.lean) | Theorem 1.3 | 2026-11-10 | whole |
| `thm_intro_rate_v1` | [`rate_iff_transport_corrector`](../StationaryKFP/Frozen/RateIffTransportCorrector.lean) | Theorem 1.4 | 2026-11-10 | whole |
| `stationary_approx_existsUnique_v1` | [`existsUnique_isCorrectedStationaryDensity`](../StationaryKFP/Frozen/ExistsUniqueIsCorrectedStationaryDensity.lean) | §1.1: u exists and is unique | 2026-11-10 | R4 |
| `stationary_approx_positive_v1` | [`pos_of_isCorrectedStationaryDensity`](../StationaryKFP/Frozen/PosOfIsCorrectedStationaryDensity.lean) | §1.1: u is positive | 2026-11-11 | R4 |
| `stationary_kfp_existence_of_hp_v1` | [`exists_isKineticStationaryDensity_of_hpDensity`](../StationaryKFP/Frozen/ExistsIsKineticStationaryDensityOfHpDensity.lean) | §1.1 and Appendix A: ρ exists under `hHP` | 2026-11-25 | R8 |
| `stationary_kfp_hp_iff_v1` | [`hpDensity_iff_exists_isKineticStationaryDensity`](../StationaryKFP/Frozen/HpDensityIffExistsIsKineticStationaryDensity.lean) | Appendix A: `hHP` holds exactly when a ρ with Gaussian-weighted decay exists | 2026-11-25 | R8 |

"Whole" means that the paper's theorem is one Lean theorem (split mode `NOT_SPLIT`). R4 means that
one sentence of Section 1.1 (l.232, justified at l.233–241) became independent statements: u
exists and is unique, and (ruling R5) u is positive. R8 means that the argument of Appendix A
became two independent statements: the existence of ρ under `hHP`, and the equivalence of `hHP`
with a decay property of ρ. Both use split mode `INDEPENDENT_BY_AUTHOR`.

The 30 definitions of [`Defs.lean`](../StationaryKFP/Defs.lean), approved on 2026-11-10, are
frozen as one file, bound by `frozen-definitions.json`.

The first approval also covered a ninth statement, `exists_isKineticStationaryDensity` (manifest
entry `stationary_kfp_existence_v1`): the existence of ρ, with centered profile in 𝒮_M, at each
ε > 0, for every flow b, without a hypothesis. It needs the Hairer–Pavliotis theorem, which is not
formalized. It was never proved, and ruling R9 withdrew it. The comments of
[`ExistsIsKineticStationaryDensityOfHpDensity.lean`](../StationaryKFP/Frozen/ExistsIsKineticStationaryDensityOfHpDensity.lean)
still mention it as if it remained.

## A frozen file

This is [`PosOfIsCorrectedStationaryDensity.lean`](../StationaryKFP/Frozen/PosOfIsCorrectedStationaryDensity.lean),
complete:

```lean
/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import StationaryKFP.Defs
public import StationaryKFP.Provider.PosOfIsCorrectedStationaryDensity

/-!
# Frozen statement: the positivity of the corrected stationary density (§1.1)

Author-approved Lean statement of the positivity of the corrected stationary density (§1.1) of
`main-ndim-projection.tex` (commit `1f1676f`, lines 219–241), frozen on 2026-11-11 as manifest
entry `stationary_approx_positive_v1` of `frozen-manifest.json` under author rulings R2, R4 and
R5 (`AUTHOR_RULINGS.md`).

Every byte of this file outside the proof region between the proof markers is frozen. The proof is
the manifest-authorized placeholder of state `DRAFT_SORRY`: the statement is final but unproved, and
no other module may import this file until it is sealed. The registered provider
`StationaryKFP.Provider.PosOfIsCorrectedStationaryDensity` will prove the statement; sealing
changes only the proof body, to a one-line application of
`StationaryKFP.Provider.pos_of_isCorrectedStationaryDensity`. A defect in the statement
requires an author-approved versioned successor, never an edit in place.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-- **Positivity of `u^ε_∞`** (§1.1 after `eq:stationary-approx`: "a unique normalized positive
solution", by Krein–Rutman and the strong maximum principle): for every `ε > 0`, every normalized
smooth stationary density of the corrected approximation is positive at every point. With the
companion `existsUnique_isCorrectedStationaryDensity` this is the unique normalized positive
solution of the source. -/
theorem pos_of_isCorrectedStationaryDensity (hn : 2 ≤ n) (b : Vec n → Vec n)
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) (ε : ℝ)
    (hε : 0 < ε) (u : Vec n → ℝ) (hu : IsCorrectedStationaryDensity b ε u) (x : Vec n) :
    0 < u x :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact @Provider.pos_of_isCorrectedStationaryDensity n hn b hb hb_per hb_div ε hε u hu x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end StationaryKFP
-- FROZEN_ANCHOR_SUFFIX_END
```

The markers cut the file into three parts.

- **The prefix**: every byte from the start of the file through the line
  `-- FROZEN_ANCHOR_PROOF_BEGIN`. It holds the copyright line, the module header, the imports, the
  docstrings and the statement. Its SHA-256 is `prefix_sha256` in the manifest.
- **The proof body**: the lines between `-- FROZEN_ANCHOR_PROOF_BEGIN` and
  `-- FROZEN_ANCHOR_PROOF_END`. These are the only bytes that ever changed, once: from `by sorry`
  to the seal.
- **The suffix**: every byte from the line `-- FROZEN_ANCHOR_PROOF_END` to the end of the file.
  Its SHA-256 is `suffix_sha256`.

Each marker occurs exactly once, in this order. The file declares exactly one theorem, public,
and imports only `StationaryKFP.Defs` and its provider.

**The comments of the frozen files are stale.** Each module docstring was written when its file
was frozen, while the proof was still `by sorry`. It describes that state ("the manifest-authorized
placeholder of state `DRAFT_SORRY`", "will prove", "no other module may import this file until it
is sealed"). The docstrings lie in the hashed prefix, so correcting them would change the frozen
bytes, and they are left as written. The proof bodies and the state in the manifest (`SEALED`
for all eight) are current. The docstrings also cite line ranges ("lines 285–306",
"l.5392–5398") and labels of the pinned manuscript, and the authors' record of approvals,
`AUTHOR_RULINGS.md`, which is not part of this repository; its rulings are summarized
[below](#rulings). One range is out of date: the docstring of
`ExistsUniqueIsCorrectedStationaryDensity.lean` cites lines 220–241, where the manifest, corrected
by ruling R5, cites lines 219–241. The other terms of the Lean comments are explained in
[Vocabulary of the Lean comments](#vocabulary-of-the-lean-comments).

## The manifests

[`frozen-manifest.json`](../frozen-manifest.json) has one entry per frozen theorem:

| Field | Meaning |
|---|---|
| `id` | The versioned name of the entry. A changed statement would get a new entry (`_v2`), never an edit. |
| `kind` | `theorem`. |
| `author_approval` | Who approved the statement (T.-S. Van, recorded as `TSV`), when, the ruling that records it, and the version of the approval (`approval_version`). |
| `source` | The manuscript revision and the line ranges of the statement. |
| `contract` | The LaTeX label of the statement in the manuscript. For the four split statements, a name for their part of the passage: `sec:intro.stationary-approx-existence-uniqueness` and `sec:intro.stationary-approx-positivity` in Section 1.1, which has no LaTeX label, and `app:weighted-smoothness.conditional-existence` and `app:weighted-smoothness.hp-correspondence` in Appendix A. Each comes with a `version`. |
| `path`, `export` | The frozen file and the full name of its theorem. |
| `implementation` | The provider module and its theorem. |
| `split_policy` | `NOT_SPLIT`, or `INDEPENDENT_BY_AUTHOR` with the ruling that allows the split, and the `source_group` of the statement: its label, `sec:intro.stationary-densities` for the statements of Section 1.1, or `app:weighted-smoothness` for those of Appendix A. |
| `prefix_sha256`, `suffix_sha256` | The SHA-256 of the prefix and of the suffix. |
| `abi_sha256` | The SHA-256 of the elaborated statement and of every project constant that it reaches through types and definition bodies, as computed by [`scripts/abi.py`](../scripts/abi.py). |
| `definition_closure`, `draft_allowlist` | Empty here. The guard uses them for frozen definitions and for statements still waiting for a proof. |
| `state` | `SEALED` for all eight. Before its seal each entry was `DRAFT_SORRY`. |

At the top level, `manifest_state` is `AUTHOR_APPROVED` and `seal_limits` caps a sealed proof body
at 3 lines and 240 bytes.

[`frozen-definitions.json`](../frozen-definitions.json) binds `Defs.lean`: its approval, the
source pin (below), the SHA-256 of the whole file (`full_file_sha256`), the ABI hash of all 30
definitions together (`abi_sha256`), and, for each definition, its name, its kind and the
manuscript lines it formalizes.

The ABI hash is computed from the statement as Lean elaborates it, not from the text. `abi.py`
loads the compiled frozen modules and writes each frozen theorem's elaborated statement, together
with every project constant reachable from it through types and definition bodies; the hash is the
SHA-256 of that text. It changes when the elaborated statement, a binder name or the meaning of a
project definition it uses changes. It does not change when only comments, proofs or file
locations change. Mathlib's constants enter by name only; Mathlib is pinned by
`lake-manifest.json`.

## The seal

The rule (ruling R7) is that the proof body is a single non-blank line,

```lean
  by exact @Provider.pos_of_isCorrectedStationaryDensity n hn b hb hb_per hb_div ε hε u hu x
```

that is, `by exact @` followed by the registered provider theorem and by the frozen theorem's own
binders, in order, as plain identifiers. Nothing else may appear: no other tactic, term or comment.
The frozen theorems take their hypotheses as binders before the colon, so the provider must be
applied to them. The `@` makes every argument explicit, so the application can be checked
literally.

Two checkers enforce the rule.

- The guard [`scripts/check_frozen_anchors.py`](../scripts/check_frozen_anchors.py) checks the text
  of the body: one non-blank line, within `seal_limits`, of the form `by exact @` followed by the registered
  provider and plain identifiers. It does not check that the identifiers are the theorem's
  binders in order.
- The seal check [`scripts/check_seals.py`](../scripts/check_seals.py) checks the compiled result.
  The frozen theorem and its provider must have equal statements, as Lean expressions. The frozen
  theorem's proof term must reduce, by eta-reduction, to the provider constant itself, which holds
  only when the arguments are the theorem's binders in order. Every axiom
  that the frozen theorem reaches must be one of Lean's three standard axioms, `propext`,
  `Classical.choice` and `Quot.sound`.

So each frozen statement is proved by exactly its provider, and its provider proves exactly the
frozen statement. The statement that was approved is the statement that is proved. The seal check
runs only on the authors' installation ([below](#the-seal-check)); readers can confirm the eight
one-line seals by eye.

## What each check verifies

| Check | Needs | Verifies |
|---|---|---|
| `python3 -I scripts/check_frozen.py --skip-source` | Python 3.11+ | The guard: the prefix and suffix hashes, one public theorem per frozen file, the seal pattern (as text), the registered providers, the import rules, and that no Lean file of the project uses `sorry` or `admit` in its code or declares an `axiom` or `constant` (a lexical check; comments and strings are skipped). Then `frozen-definitions.json`: the bytes of `Defs.lean`, its exact list of public declarations, that it imports no project module, that every frozen file imports it, and that every manifest entry cites the same manuscript revision as the definitions. The guard would permit `sorry` only in the proof of a statement in state `DRAFT_SORRY` or in a challenge file named in a `comparator.json`; this repository has neither. |
| `python3 -I scripts/abi.py --check` | `lake build` | The elaborated statements of the 8 theorems and of the 30 definitions have the recorded ABI hashes. |
| [`checks/PrintAxioms.lean.txt`](../checks/PrintAxioms.lean.txt) | `lake build` | `#print axioms` for the 8 theorems: each depends only on `propext`, `Classical.choice` and `Quot.sound`. |
| [`checks/KernelReplay.lean.txt`](../checks/KernelReplay.lean.txt) | `lake build` | The Lean kernel checks again every constant of the root module and of the project modules it imports (2071 constants of 182 modules; the examples `DefinitionChecks` and `ShearFlow`, which import all of Mathlib, are not included), on top of Lean and Mathlib. |
| `python3 -I scripts/test_seal_pattern.py` | `lake build` | 232 fixtures for the checkers themselves, including tampered files and modules that must be rejected. On another installation the fixture that runs the preflight on this checkout fails, like the preflight. |
| `python3 -I scripts/check_frozen.py --abi` | the authors' installation and manuscript repository | The guard, the definitions and the source pin (unless `--skip-source`), the ABI check, and the seal check: its preflight, its own axiom walk, a kernel replay of the frozen modules and the project modules they import (2038 constants of 173 modules), and a second, independent kernel (see [below](#the-seal-check)). The fixtures and the two `checks/` files run separately. |

Run as shown here, no checker writes into the project tree. `check_seals.py --snapshot FILE` writes
FILE, and `abi.py --dump-dir DIR` keeps the ABI texts in DIR.

## The source pin

The statements were approved against one revision of the authors' LaTeX source,
`main-ndim-projection.tex` at commit `1f1676ff12724578c019941510e808fe2e15806c` of the authors'
manuscript repository, which is not public. Its SHA-256 is
`04997f957444c9a49553cb142f8b93daf220e8c68e3cdcfb59be19474a7fc142` (5489 lines). The line
numbers in the Lean comments ("l.235–236", "lines 285–306") and in the manifests
(`main-ndim-projection.tex:219-241`) are lines of this file.

Without `--skip-source`, `check_frozen.py` reads the file at that revision from a git checkout of
the manuscript repository, given with `--source-repo PATH` (without it, the script uses the path
recorded in `frozen-definitions.json`, the authors' layout). It checks that the file has the
recorded SHA-256, that each of the 14 recorded LaTeX labels sits on its recorded line, that every
cited range lies inside the file, and that the label of each of the four main theorems, the
statements whose contract is a LaTeX label, lies inside the theorem's range. The range check counts
the empty text after the final line break as a line, so it would admit a range that ends one line
past the end; the recorded ranges end by line 5483. A reader without the manuscript repository uses
`--skip-source`. Everything else is checked the same way.

## The seal check

`python3 -I scripts/check_frozen.py --abi` is the check that guarded each seal on the authors'
machine. Where the manuscript repository is not available, add `--skip-source`. It runs in this
order.

1. **The frozen surface**, as above, with the source pin unless `--skip-source` is given.
2. **The preflight**, before any Lake or Lean process starts. `lakefile.lean`, `lean-toolchain`
   and `lake-manifest.json` must have pinned SHA-256 hashes. `.lake/packages` must hold exactly the
   pinned packages, each a plain git checkout at its pinned revision. The whole toolchain tree and
   the package checkouts, their compiled files included, must have digests recorded on the
   authors' machine. The project tree must hold no symbolic link and no cached Python bytecode. A
   lint rejects Lean files that could run code at build time or bypass the kernel.
3. **The ABI check**, as `abi.py --check`.
4. **The compiled check.** A standalone Lean program imports the frozen modules. It checks that
   every imported module comes from the toolchain, from a pinned package or from the project's
   own build. It replays through the kernel every constant of the frozen modules and of the
   project modules they import (2038 constants of 173 modules), and checks each seal as described
   [above](#the-seal).
5. **The second kernel.** For each frozen theorem, `lean4export` (the toolchain's `leanexport`)
   writes the theorem and its whole dependency closure, Mathlib included. The independent type
   checker nanoda (the toolchain's `nanoda_bin`, written in Rust) checks all of it, with only the
   three standard axioms permitted.

On the authors' machine the run ends with `SEAL CHECK OK: 8 sealed anchors` (about 6 minutes on 32
cores). The digests of step 2 are those of the authors' installation: the toolchain files, the
files of each package checkout outside `.git` (compiled Mathlib included), and the git files of each
checkout that configure git or run code. On another installation they will usually differ:
`python3 -I scripts/check_frozen.py --skip-source --abi` then stops with `SEAL PREFLIGHT FAILED`
before Lean starts, after listing the failed items (only the build files, if one of them
differs), and without `--skip-source` the run stops earlier, at the source pin. That is by design:
the preflight is a guard for the checkout in which the seals were made. On other installations, the
checks of the README cover steps 1 (without the source pin) and 3, and the kernel replay of step 4
(theirs covers 182 modules, a superset). The type check of step 5 can be run by hand, for one
theorem at a time, after `lake build`:

```bash
K="$(mktemp -d)"
lake env leanexport StationaryKFP.Frozen.PosOfIsCorrectedStationaryDensity -- StationaryKFP.pos_of_isCorrectedStationaryDensity > "$K/closure.export"
```

```bash
cat > "$K/nanoda.json" <<EOF
{"export_file_path": "$K/closure.export", "use_stdin": false,
 "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
 "unpermitted_axiom_hard_error": true, "nat_extension": true, "string_extension": true,
 "pp_declars": [], "pp_to_stdout": false, "print_success_message": true}
EOF
```

```bash
lake env nanoda_bin "$K/nanoda.json"
```

For this theorem the export is a file of about 300 MB, and nanoda prints

```text
Checked 48422 declarations with no typechecker errors, 1 pretty printer errors: [
    "Unable to print axioms",
]
```

The count is the number of declarations in the export. The pretty-printer message concerns
printing only; an axiom other than the three permitted ones would be a type-checker error. This
takes about half a minute per theorem. The seal check also verifies what these commands leave to
the reader: that the export was written by `lean4export` for Lean 4.35.0-rc2, that it ends with the
theorem, that it names no axiom other than the three standard ones and no name that cannot be
resolved, and that nanoda checked exactly as many declarations as the export holds.

For another theorem, replace the module (`StationaryKFP.Frozen.<File>`) and the theorem name, as
listed in [What is frozen](#what-is-frozen).

## Rulings

The manifests, the check scripts and the docstrings of the frozen files cite the authors' record
of approvals and rulings, `AUTHOR_RULINGS.md`, by name (`AUTHOR_RULINGS.md#R8`); the other Lean
comments cite a ruling by its number ("ruling R6"). That record is not part of this repository.
The rulings have numbered items, which two frozen docstrings cite ("ruling R6, item 1"); the
items are not reproduced here. The rulings are:

| Ruling | Date | Decision |
|---|---|---|
| Approval | 2026-11-10 | T.-S. Van approved the exact Lean text of the 30 definitions and of the first statements: the four main theorems, the existence and uniqueness of u, and the unconditional existence of ρ (later withdrawn, R9). |
| R1 | 2026-11-10 | Theorems 1.1, 1.2 and 1.4 assume that the centered profile of ρ lies in the class 𝒮_M (`MemSM (centeredProfile b ρ)`). In the paper this is not an assumption but Lemma 3.7, which Appendix A derives from Hairer and Pavliotis (2004), Theorem 3.1. R1 notes that inside this class the paper's stability estimate gives the uniqueness of ρ for ε ≤ ε_b, and an energy identity gives it for constant b at every ε; Lean proves the constant case (Theorem 1.1). |
| R2 | 2026-11-10 | The solution predicates do not require positivity, so the theorems also cover signed solutions. |
| R3 | 2026-11-10 | Readings: "sharp" in Theorem 1.4 is a lower bound c ε; Theorem 1.1 uses one threshold ε_b for both bounds; O(ε) means a bound C ε for all small ε; "exactly one u₀" means unique up to null sets; H¹(𝕋ⁿ) is the space of periodic functions with a periodic weak gradient. |
| R4 | 2026-11-10 | The sentence of Section 1.1 that both stationary problems have unique normalized solutions (l.232) became independent statements. |
| R5 | 2026-11-11 | The positivity of u is a further statement of that group. |
| R6 | 2026-11-12 | Nothing enters a proof that is not itself proved in Lean: no axiom and no unproved input. A Lean proof may take another route than the paper; [DIFFERENCES.md](DIFFERENCES.md) lists these routes. |
| R7 | 2026-11-12 | The seal rule [above](#the-seal). |
| R8 | 2026-11-25 | Two statements about ρ and the hypothesis `hHP`, the conclusion of Hairer and Pavliotis's Theorem 3.1 written as a PDE with smoothness, periodicity, mass and decay conditions: under `hHP` a ρ with centered profile in 𝒮_M exists at each ε > 0; and `hHP` holds exactly when some normalized stationary ρ has the Gaussian-weighted decay of Appendix A. |
| R9 | 2026-11-27 | `hHP` stays a hypothesis. The unconditional existence of ρ, which had no proof, was withdrawn on 2026-11-28. Since then no Lean file of the project contains `sorry`. |

T.-S. Van made the approvals and rulings R1–R5, R8 and R9. R6 and R7 were made by the AI system
that wrote the code, under a delegation from T.-S. Van.

## Vocabulary of the Lean comments

The comments of the Lean files follow a few conventions. None of them affects a statement or a
proof.

| In the comments | Meaning |
|---|---|
| "l.464–490", "lines 285–306" | Lines of the pinned manuscript file ([The source pin](#the-source-pin)). |
| `thm:intro-weighted-L2`, `eq:stationary-kfp` | LaTeX labels of that file. |
| "graph node X", `X#part` | A node of the paper's proof graph: a LaTeX label, or a label followed by `#` and the name of one claim or step of that result. Each `label#part` is a node of the graph in the interactive guide, [docs/index.html](index.html). |
| "ruling R6" | One of the rulings R1–R9, summarized [above](#rulings). The docstrings of the eight frozen files also name the authors' record of approvals, `AUTHOR_RULINGS.md`, which is not part of this repository, and two of them cite "ruling R6, item 1"; the numbered items of the rulings are not reproduced. |
| "the Kato–Hopf route" | The proof that u is positive by Kato's inequality, a nodal lemma and the Hopf lemma, in place of the Krein–Rutman theorem and the strong maximum principle that the paper cites ([DIFFERENCES.md](DIFFERENCES.md#how-the-lean-proofs-differ-from-the-proofs-in-the-paper), item 1). |
