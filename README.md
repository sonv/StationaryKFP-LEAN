# StationaryKFP-LEAN

A Lean 4 formalization of the main results of

> Yoichiro Mori, Chanoknun Sintavanuruk and Truong-Son Van,
> *Sharp stationary advection-diffusion approximation for kinetic Langevin dynamics in arbitrary dimension*
> (manuscript),

in every dimension n ≥ 2. The paper compares two stationary densities. The first, ρ, solves the
stationary kinetic Fokker–Planck equation of Langevin dynamics on 𝕋ⁿ × ℝⁿ, with relaxation time
ε > 0 and a smooth, divergence-free, ℤⁿ-periodic background flow b:

    ∇ₓ·(vρ) + ε⁻¹ ∇ᵥ·((b(x) − v)ρ) − ε⁻¹ Δᵥρ = 0,   ∫ρ = 1.

The second, u, solves the corrected diffusion on 𝕋ⁿ, with the acceleration c = (Dₓb)b:

    ∇ₓ·((b − εc) u) − ε Δₓu = 0,   ∫u = 1.

Theorem 1.1 shows that ρ is within O(ε) of M_b u, where M_b(x, v) is the Gaussian in v centred at
b(x), and that this order is sharp when b is not constant. Theorem 1.2 describes the flux, the
marginal and the microscopic part of ρ. Theorem 1.3 identifies the limit of u as ε → 0. Theorem 1.4
characterizes when that limit is reached at the rate O(ε).

- [What is proved](#what-is-proved)
- [Build](#build)
- [Check](#check)
- [How the frozen statements work](#how-the-frozen-statements-work)
- [How the code follows the paper](#how-the-code-follows-the-paper)
- [Where the Lean differs from the paper](#where-the-lean-differs-from-the-paper)
- [Layout](#layout)
- [How this was made](#how-this-was-made)
- [License and credits](#license-and-credits)

**Interactive guide.** [`docs/index.html`](docs/index.html) is a self-contained page: it explains
the frozen statements line by line and shows how they fit together. It includes the paper's proof
graph of 204 nodes, which you can drag and click, and the places where the Lean differs from the
paper. GitHub shows only its source, so open it in a browser after cloning. Its links to the Lean
files work only next to them, in a copy of the whole repository.

## What is proved

Eight theorems are frozen: the four main theorems, two facts of Section 1.1 about u, and two
statements of Appendix A about the existence of ρ. All are in the namespace `StationaryKFP`, and
all are proved.

| Paper | Lean theorem | Status |
|---|---|---|
| Theorem 1.1 (`thm:intro-weighted-L2`) | [`weighted_L2_approximation`](StationaryKFP/Frozen/WeightedL2Approximation.lean) | proved |
| Theorem 1.2 (`thm:intro-structure`) | [`projection_structure`](StationaryKFP/Frozen/ProjectionStructure.lean) | proved |
| Theorem 1.3 (`thm:selected-stationary-limit`) | [`selected_stationary_limit`](StationaryKFP/Frozen/SelectedStationaryLimit.lean) | proved |
| Theorem 1.4 (`thm:intro-rate`) | [`rate_iff_transport_corrector`](StationaryKFP/Frozen/RateIffTransportCorrector.lean) | proved |
| Section 1.1: u exists and is unique | [`existsUnique_isCorrectedStationaryDensity`](StationaryKFP/Frozen/ExistsUniqueIsCorrectedStationaryDensity.lean) | proved |
| Section 1.1: u is positive | [`pos_of_isCorrectedStationaryDensity`](StationaryKFP/Frozen/PosOfIsCorrectedStationaryDensity.lean) | proved |
| Section 1.1 and Appendix A: ρ exists | [`exists_isKineticStationaryDensity_of_hpDensity`](StationaryKFP/Frozen/ExistsIsKineticStationaryDensityOfHpDensity.lean) | proved, under the hypothesis `hHP` |
| Appendix A: the change of variables | [`hpDensity_iff_exists_isKineticStationaryDensity`](StationaryKFP/Frozen/HpDensityIffExistsIsKineticStationaryDensity.lean) | proved |

- No Lean file of the project uses `sorry` or `admit` or declares an axiom.
- The build prints no warnings.
- Each of the eight theorems depends only on Lean's three standard axioms: `propext`,
  `Classical.choice` and `Quot.sound`.
- The 30 definitions that give the statements their meaning are frozen in
  [`StationaryKFP/Defs.lean`](StationaryKFP/Defs.lean).

**The 𝒮_M premise and `hHP`.** Theorems 1.1 and 1.2, and the kinetic bounds of Theorem 1.4, are
stated for every normalized smooth solution ρ whose centered profile ρ(x, b(x) + y)/M(y) lies in the
class 𝒮_M of Definition 3.6. The paper places its ρ in this class by Lemma 3.7, which Appendix A
derives from a theorem of Hairer and Pavliotis (J. Stat. Phys. 117 (2004), Theorem 3.1). That
theorem is not formalized.

- `exists_isKineticStationaryDensity_of_hpDensity` proves that such a ρ exists at each ε > 0 under
  one hypothesis, `hHP`: the conclusion of that Theorem 3.1 for the flow b, written as a PDE. It
  asks for a smooth function, periodic in x and of total mass one, that solves the stationary
  forward equation of their generator and whose Gaussian-weighted derivatives decay faster than any
  power; its sign is not assumed. Deviation 10 of [docs/DIFFERENCES.md](docs/DIFFERENCES.md) states
  it in full.
- For constant b, Lean proves `hHP` and exhibits ρ = M_b.
- For non-constant b, Lean proves that such a ρ exists if `hHP` holds, and does not prove `hHP`.

Theorem 1.3, the H¹ equivalence of Theorem 1.4 and the two statements about u involve no ρ and no
such hypothesis. The uniqueness and the positivity of ρ are not formalized for non-constant b (for
constant b, Theorem 1.1 gives ρ = M_b).

## Build

You need [elan](https://github.com/leanprover/elan). The toolchain is `leanprover/lean4:v4.35.0-rc2`
(file `lean-toolchain`), and Mathlib is pinned to its tag `v4.35.0-rc2`, commit
`065356127b1dc0016f66b7283ce0ce2c4055aa55` (file `lake-manifest.json`). Mathlib is the only declared
dependency; its own dependencies (Batteries, Aesop, Qq, ProofWidgets, Plausible, LeanSearchClient,
ImportGraph, lean4-cli) are pinned in the same file.

```bash
lake exe cache get
lake build
```

`lake exe cache get` downloads Mathlib's compiled files, so that only this project is compiled.
The build should end with `Build completed successfully` and print no warnings: a `sorry` would
show up as the warning ``declaration uses `sorry` ``. On a 32-core machine the 184 modules of this
project compile in about a minute.

The file `.gitattributes` turns off git's conversion of line endings. Without it, a git that
converts line endings at checkout (Git for Windows does so by default, through `core.autocrlf`)
would change the bytes of the frozen files, and step 1 below would fail.

## Check

Run these from the repository root after `lake build`, in a POSIX shell; they were run on Linux.
The Python scripts need Python 3.11 or later; run them with `python3 -I`. `scripts/abi.py` runs Lake with the `PATH` set to the
toolchain, `/usr/bin` and `/bin`, so `git` must be installed in `/usr/bin` or `/bin`.

1. **The frozen statements are the approved ones.**

   ```bash
   python3 -I scripts/check_frozen.py --skip-source
   ```

   It should print `note: source pin not checked (--skip-source)` and then
   `FROZEN SURFACE CHECK OK: 8 theorem anchors, 30 definitions`. The checker compares every byte
   of each frozen file outside its one-line proof, and the whole of `Defs.lean`, with the hashes
   in `frozen-manifest.json` and `frozen-definitions.json`. It checks the text of each sealed proof
   and the imports of the frozen files. It also checks that no Lean file of the project uses
   `sorry` or `admit` in its code (comments and strings are skipped) or declares an `axiom` or
   `constant`. This check is lexical; step 3 checks the axioms of each theorem. `--skip-source`
   skips the check of the manuscript pin, which needs the authors' manuscript repository; see
   [docs/FROZEN-STATEMENTS.md](docs/FROZEN-STATEMENTS.md#the-source-pin). The check shows that the
   files agree with the manifests of this repository; that the manifests hold the approved hashes
   rests on the authors' records.

2. **The statements still mean what was approved.**

   ```bash
   python3 -I scripts/abi.py --check
   ```

   Lean loads the compiled frozen modules and writes each frozen theorem's elaborated statement,
   together with every project constant (a name beginning with `StationaryKFP.`) that it reaches
   through the types of constants and the bodies of definitions. The script compares the SHA-256 of that text with the `abi_sha256` recorded in the manifests. A
   change of meaning in any project definition a statement uses changes its hash; Mathlib is pinned
   by `lake-manifest.json`. The script runs the toolchain of `lean-toolchain` from elan's directory
   (`$ELAN_HOME`, by default `~/.elan`). It prints one line `<sha256>  <name>  OK` for each of the
   eight theorems and one for the definitions (`StationaryKFP.Defs`), then `ABI CHECK OK`.

3. **Only the standard axioms.**

   ```bash
   cp checks/PrintAxioms.lean.txt /tmp/PrintAxioms.lean
   lake env lean /tmp/PrintAxioms.lean
   ```

   For each of the eight theorems the output should name exactly the axioms `propext`,
   `Classical.choice` and `Quot.sound` (Lean breaks long messages over several lines). The file
   is kept as `.lean.txt` and run from outside the project, because a Lean file with a `#` command
   inside the project would fail the lint of `scripts/check_seals.py`.

4. **The kernel accepts every constant that the root module imports.**

   ```bash
   cp checks/KernelReplay.lean.txt /tmp/KernelReplay.lean
   lake env lean --run /tmp/KernelReplay.lean
   lake env lean --run /tmp/KernelReplay.lean tamper
   ```

   The first run reads, from the compiled files, every constant of the root module `StationaryKFP`
   and of the project modules it imports: 182 of the 184 modules, all but
   `Examples/DefinitionChecks.lean` and `Examples/ShearFlow.lean`, which import all of Mathlib and
   are checked only by `lake build`. Lean's kernel checks each constant again, on top of the
   non-project imports. It takes about half a minute, needs about 9 GB of memory, and should end
   with `KERNEL REPLAY OK: 2071 constants accepted`. Before the replay it lists the project
   constants it would leave out, those already in the base environment and those that are unsafe
   or partial; both lists are empty here (`skipped: 0 #[]` and `[]`), and if either were not, the
   program would stop with `KERNEL REPLAY INCOMPLETE` and exit status 1. The second run is the
   negative control: it swaps the proof of one theorem for the proof of another. The kernel must
   then reject the replay, printing a line that begins with `KERNEL REPLAY REJECTED:`, and the
   program exits with status 1.

5. **The full seal check (on the authors' machine).** `python3 -I scripts/check_frozen.py --abi`
   (add `--skip-source` where the manuscript repository is not available) adds the seal check of
   `scripts/check_seals.py`, described in
   [docs/FROZEN-STATEMENTS.md](docs/FROZEN-STATEMENTS.md#the-seal-check). For each sealed theorem,
   a standalone Lean program checks that the proof is the provider theorem itself. A second,
   independent kernel, `nanoda`, then checks the theorem's whole dependency closure, Mathlib
   included. Before that, a preflight compares digests of every file of the toolchain, and of every
   file of the package checkouts outside `.git` (compiled Mathlib included) together with the git
   files of each checkout that configure git or run code, with digests recorded on the authors'
   machine.

   On another installation, `python3 -I scripts/check_frozen.py --skip-source --abi` stops with
   `SEAL PREFLIGHT FAILED` before any Lean runs. The preflight first checks the pinned build files
   (`lakefile.lean`, `lean-toolchain`, `lake-manifest.json`); if one of them differs, it reports only
   that. Otherwise it checks the package revisions, the digests, symbolic links, cached bytecode and
   the lint of every project Lean file, and lists every failure. The line
   `the package checkouts differ from their pinned digest` (and possibly the line about the
   toolchain tree) is expected; a line about anything else is a real failure. Without
   `--skip-source` the run stops earlier, with `FROZEN SURFACE CHECK FAILED` at the source pin.
   That does not mean that a proof failed. Steps 1–4 do not depend on the authors' installation,
   and the type check of the second kernel can be run by hand, as
   [docs/FROZEN-STATEMENTS.md](docs/FROZEN-STATEMENTS.md#the-seal-check) shows.

The fixtures of the seal checks run with `python3 -I scripts/test_seal_pattern.py` (about a minute
on 32 cores). They are synthetic files and toy modules, written outside the project tree, on which
every check must give its expected verdict. On the authors' machine the run ends with
`SEAL PATTERN FIXTURES: 232 of 232 as expected`. On another installation the fixture
`clean: the preflight on the project itself` (group `pins`) fails for the same reason as the
preflight of step 5; if it is the only failure, the run ends with `231 of 232 as expected` and exit
status 1. A failure of any other fixture is real.

## How the frozen statements work

The statements were frozen, and the proofs then had to reach them as written.
- **The approval.** T.-S. Van approved the exact Lean text of every definition and statement
  before it was frozen; all except the two statements of ruling R8 (Appendix A) before any proof
  of them existed.
- **One theorem per file.** Each statement lives alone in a file under
  [`StationaryKFP/Frozen/`](StationaryKFP/Frozen/), and the 30 definitions in
  [`StationaryKFP/Defs.lean`](StationaryKFP/Defs.lean).
- **The hashes.** [`frozen-manifest.json`](frozen-manifest.json) and
  [`frozen-definitions.json`](frozen-definitions.json) record, for every frozen file, the SHA-256
  of its bytes outside the proof and the hash of its elaborated meaning (the ABI hash).
- **The proof slot.** Each proof sits between two marker comments. At the freeze it read
  `by sorry`. It was then *sealed*: replaced by one line, such as

  ```lean
  by exact @Provider.weighted_L2_approximation n hn b hb hb_per hb_div
  ```

  This line applies a theorem with the identical statement in
  [`StationaryKFP/Provider/`](StationaryKFP/Provider/), which in turn applies a theorem of the
  library. The text check (step 1) accepts only `by exact @<provider>` applied to plain
  identifiers. The seal check on the authors' machine verifies, on the compiled terms, that these
  are exactly the theorem's binders in order and that the two statements are equal. Readers can
  confirm the eight one-line seals by eye. So no proof can hide in the frozen file.
- **No edits.** A frozen file is never edited outside its proof. A wrong statement can only be
  replaced by a new, separately approved version, under a new name.

The comments in the frozen files were frozen with the statements, so some of them still describe
the files as they were at the freeze, with a `sorry` proof. The manifest records the current state:
all eight are `SEALED`. [docs/FROZEN-STATEMENTS.md](docs/FROZEN-STATEMENTS.md) gives the details.
It covers the manifest fields, the seal rule, the checks behind each script and what the comments
in the frozen files refer to.

## How the code follows the paper

The Lean proofs follow the paper's arguments, section by section. The formalization was made
against the authors' draft of 2026-11-10. In the Lean comments, "l." means a line of that draft's
`main-ndim-projection.tex`, and labels such as `thm:intro-weighted-L2` are its LaTeX labels.
"Graph node X" names a node of the proof graph in the interactive guide, and "ruling R6" one of
the author rulings summarized in [docs/FROZEN-STATEMENTS.md](docs/FROZEN-STATEMENTS.md#rulings),
which also [lists these conventions](docs/FROZEN-STATEMENTS.md#vocabulary-of-the-lean-comments).

| Folder | Files | Lines | What it formalizes |
|---|---:|---:|---|
| [`Defs.lean`](StationaryKFP/Defs.lean) | 1 | 183 | the 30 frozen definitions: the torus, the two equations, the class 𝒮_M, the norms, H¹(𝕋ⁿ), first integrals and transport correctors |
| [`Frozen/`](StationaryKFP/Frozen/) | 8 | 498 | the eight frozen statements |
| [`Provider/`](StationaryKFP/Provider/) | 8 | 535 | their proofs, each one application of a library theorem |
| [`Approximation/`](StationaryKFP/Approximation/) | 44 | 10,666 | Section 3 (the Maxwellian projection, the transport operator and the corrector), Section 6 except Lemma 6.1, the assembly of Theorems 1.1, 1.2 and 1.4, and Proposition 9.1 |
| [`Kinetic/`](StationaryKFP/Kinetic/) | 36 | 10,008 | Section 5 except Lemma 5.2 (kinetic stability and the flux defect), the proved parts of Lemma 3.7, Appendix A |
| [`Macroscopic/`](StationaryKFP/Macroscopic/) | 34 | 9,881 | the existence, uniqueness and positivity of u (Section 1.1), Section 4, Lemma 6.1, Section 7 with Theorem 1.3, Section 8 |
| [`Torus/`](StationaryKFP/Torus/) | 36 | 8,523 | analysis on 𝕋ⁿ: periodic functions, L² and H¹, Fourier series, Poincaré and Sobolev inequalities, Rellich compactness, the H¹ chain rule |
| [`Gaussian/`](StationaryKFP/Gaussian/) | 8 | 1,962 | the Gaussian M: moments, integration by parts, the Gaussian Poincaré inequality, Lemma 5.2 |
| [`Calculus/`](StationaryKFP/Calculus/) | 4 | 744 | coordinates, chain rules, the Hopf boundary-point lemma |
| [`Examples/`](StationaryKFP/Examples/) | 4 | 942 | constant flows, a shear flow, and checks of the definitions |

The root file [`StationaryKFP.lean`](StationaryKFP.lean) (190 lines) imports every module except the
two example files that import all of Mathlib, `DefinitionChecks` and `ShearFlow`; `lake build`
compiles them too. Line counts include comments and blank lines. The documentation comments of 164
of the 183 library files cite the paper by LaTeX label; of the other 19, 15 are general analysis on
the torus and for the Gaussian. The interactive guide links the results and proof steps on the
paper's routes to the main theorems to the Lean declarations that prove them.

## Where the Lean differs from the paper

[docs/DIFFERENCES.md](docs/DIFFERENCES.md) lists every difference between the frozen statements
and the paper, with its reason and its effect. It also describes where the Lean proofs take another
route, gives examples of library theorems that are more general than the paper's lemmas, and links
to the Lean declarations. In short:

- **The statements quantify over solution classes.** Where the paper speaks of *the* normalized
  stationary solutions, the Lean statements cover *every* normalized smooth periodic solution of
  either sign. In Theorems 1.1 and 1.2 the constants are uniform over them; in Theorem 1.4 the
  constants and the range of ε are chosen after u₀ and the families. For ρ the statements also
  ask that the centered profile lie in 𝒮_M, the premise described above.
- **Readings fixed explicitly.** "Exactly one" in Theorem 1.3 is read up to null sets. In
  Theorem 1.4, "O(ε)" is a bound for all small ε and "sharp" is a lower bound of the same order.
  H¹(𝕋ⁿ) consists of periodic functions carried with their weak gradients. In Theorem 1.4, u₀ is
  given by its defining property rather than by reference to Theorem 1.3.
- **Conventions.** The torus is modelled by ℤⁿ-periodic functions on ℝⁿ, and its integrals are
  integrals over the unit cube. Norms take values in [0, ∞]. Lean's total functions (x / 0 = 0, the
  integral of a non-integrable function is 0) never affect a statement.
- **Proof routes.** A few proofs take another route than the paper's:
  - The existence, uniqueness and positivity of u are proved by a Fourier–Galerkin method, Kato's
    inequality, a nodal lemma, the Hopf lemma and the paper's weighted Dirichlet identity
    (`eq:Leps-dirichlet-identity`), instead of the Krein–Rutman theorem and elliptic regularity.
  - Theorem 1.4 is proved without citing Theorem 1.3.
  - The H¹ calculus is proved for smooth functions first and then extended by one density lemma.
  - The standard results the paper uses without proof are proved in Lean: Rellich's theorem, the
    Gaussian Poincaré inequality, the Sobolev and Poincaré inequalities, and the forms of the
    Sobolev chain rule that the proofs use.
- **Not formalized.** These are outside the formalization:
  - the uniqueness and sign of ρ for non-constant b, and the results of Hairer and Pavliotis;
  - Section 2 (formal expansion and proof ideas), apart from the space 𝓗 that it defines, and
    Section 10 (examples) except two worked cases;
  - Propositions 6.7, 6.8 and 7.2–7.4, Corollary 7.5 and Remarks 3.2, 3.4 and 9.2, with
    Sections 7.2 and 7.5 and the discussion at l.4852–4891 (Section 8.2).

  No proof of Theorems 1.1–1.4 uses them. The full list is in
  [docs/DIFFERENCES.md](docs/DIFFERENCES.md#what-is-outside-the-scope).

## Layout

```
StationaryKFP.lean           root module: imports all but two example files
StationaryKFP/Defs.lean      the 30 frozen definitions
StationaryKFP/Frozen/        the 8 frozen statements, one per file
StationaryKFP/Provider/      their one-line proofs, by library theorems
StationaryKFP/<Folder>/      the library (table above)
frozen-manifest.json         hashes, sources and states of the 8 frozen statements
frozen-definitions.json      hashes and sources of the 30 definitions
scripts/                     the checkers (see scripts/README.md)
checks/                      the axiom check and the kernel replay, as .lean.txt files
docs/FROZEN-STATEMENTS.md    how the frozen statements and their checks work
docs/DIFFERENCES.md          where the Lean differs from the paper, and why
docs/index.html              the interactive guide
.gitattributes               keeps git from converting line endings
```

## How this was made

The Lean code was written by Claude, Anthropic's AI model, from 2026-11-10 to 2026-11-30, working
in Claude Code. Every frozen definition and statement was approved by T.-S. Van before it was
frozen, and all but the two Appendix A statements before their proofs began. The proofs are
checked by Lean's kernel, so their correctness does not depend on who wrote them;
what needs a human eye is whether the frozen statements say what the paper says. That is why the
statements, their definitions and every difference from the paper are documented here.

## License and credits

No license has been chosen yet. The Lean files carry the copyright line of the three authors.

`scripts/check_frozen_anchors.py` is adapted from
`skills/lean-orchestrator/scripts/check_frozen_anchors.py` in LeanAutoformalizationSkills by
Scott Armstrong, <https://github.com/scottnarmstrong/LeanAutoformalizationSkills> (commit
`1837b95b3d5a9fd8d311367603902ad7fe261adf`), licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); Copyright © 2026 Scott Armstrong. One
branch of the function `check_theorem_region` was replaced and three helpers were added, as
[scripts/README.md](scripts/README.md) describes. The formalization uses
[Mathlib](https://github.com/leanprover-community/mathlib4) (Apache 2.0).
