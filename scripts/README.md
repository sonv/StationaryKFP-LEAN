# Scripts

Run every script with `python3 -I`, from the root of the repository. The scripts load one another
from their source text, never from cached bytecode. Use Python 3.11 or later: the seal preflight
hashes files with `hashlib.file_digest`, which Python 3.11 added. The seals were checked under
Python 3.14.4. [`docs/FROZEN-STATEMENTS.md`](../docs/FROZEN-STATEMENTS.md) explains what the
frozen statements are and which check verifies what; the README lists the commands and their
expected output.

- `check_frozen.py` is the project checker. It runs the frozen-anchor guard on
  `frozen-manifest.json`, then checks `frozen-definitions.json` and the source pin (skip the pin
  with `--skip-source` when the manuscript repository is not available, or point to it with
  `--source-repo PATH`). With `--abi` it first runs the seal preflight of `check_seals.py`, then
  recomputes the elaborated ABI hashes, then runs `check_seals.py` in full. Without the manuscript
  repository, run it as `--skip-source --abi`.
- `abi.py` computes those hashes. The ABI of a frozen theorem covers its elaborated statement and
  every project constant (a name beginning with `StationaryKFP.`) that it reaches through the types
  of constants and the bodies of definitions, so it detects a change in meaning anywhere in that
  closure; Mathlib's constants enter by name only, and Mathlib is pinned by `lake-manifest.json`.
  The targets are always those of the manifests: the eight theorem exports and the 30 definitions.
  With `--check` it compares the hashes with the manifests. With `--prelude FILE` it reads the
  declarations from a non-module Lean file in place of the compiled project modules: the file must
  declare every target under its manifest name (a missing one stops the run with
  `unknown ABI root`), and its other declarations are ignored. With `--dump-dir DIR` it keeps the
  ABI texts in DIR. Its docstring defines the format. It runs the pinned toolchain's
  `lake env lean` directly, with a clean environment, never a `lake` found on `PATH`. That
  environment's `PATH` holds only the toolchain, `/usr/bin` and `/bin`, so `git`, which Lake runs,
  must be installed in `/usr/bin` or `/bin`. Run `lake build` first.
- `check_frozen_anchors.py` is the frozen-anchor guard. It is a copy (sha256
  `634ae87ae198056277e6b50448d144a967ee04f8e6cd86635fd420d079521a7f`) of
  `skills/lean-orchestrator/scripts/check_frozen_anchors.py` in LeanAutoformalizationSkills by
  Scott Armstrong, <https://github.com/scottnarmstrong/LeanAutoformalizationSkills>, at commit
  `1837b95b3d5a9fd8d311367603902ad7fe261adf`, licensed under
  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); Copyright © 2026 Scott Armstrong. In
  the copy, one branch of `check_theorem_region` was replaced and three helpers were added:
  - **The seal pattern of ruling R7** (2026-11-12). In the `SEALED` branch of
    `check_theorem_region`, the upstream seal pattern (`by exact <export>` or
    `by simpa using <export>`) is replaced by `r7_seal_body`. The upstream pattern cannot
    elaborate here, because the frozen theorems take their hypotheses as binders before the colon.
    `r7_seal_body` accepts one line, `by exact @<export>`, where the export is written in full or
    relative to the frozen file's namespace, applied to plain identifiers. It and its helpers
    `r7_argument` and `R7_RESERVED` are added after the module's constants. Nothing else changed.
    The guard checks only this text; the compiled check of `check_seals.py` verifies that the
    identifiers are the frozen theorem's binders in order.
    The changed file has sha256
    `894ff7a76683cffa848325a1dee6dbe71fd0843385b50fd430b3eaed3986a382`.
- `check_seals.py` is the seal check of R7, in two parts.
  - **The preflight** runs on every call except `--snapshot` and `--against`, before any Lake or
    Lean process starts.
    - It checks the pinned `lakefile.lean`, `lean-toolchain` and `lake-manifest.json`. If one of
      them differs, the preflight reports only that and checks nothing else.
    - It checks that `.lake/packages` holds exactly the manifest's packages, each at its pinned
      revision, read from `.git/HEAD` without running git.
    - It checks a digest of every file of the toolchain tree, and a digest of every file of the
      package checkouts outside `.git`, with the git files that configure git or run code. These
      digests were recorded on the authors' machine, so on another installation the preflight
      usually fails; see [The seal check](../docs/FROZEN-STATEMENTS.md#the-seal-check).
    - It rejects cached bytecode and symbolic links in the project tree.
    - It lints every Lean file of the project tree outside its top-level `.lake` and `.git`, the
      pinned `lakefile.lean` excepted, for constructs by which a project file runs its own code at
      build time, performs input or output, or bypasses the kernel. The lint blanks only
      comments, with the extent that Lean gives them (a port of Lean's comment lexing), and fails
      closed. Its rules make every blanked span a comment for Lean, also while Lean recovers from
      a parse error; the docstring of `scan` gives the argument and the fact about the pinned
      tokens that it rests on.
  - **The compiled check** runs for every `SEALED` anchor. A standalone Lean program runs under the
    pinned toolchain's `lean` directly, without Lake. It imports the sealed anchors' frozen modules
    at the private level of the compiled files. Imported initializers do not run. It tags its
    verdict lines with a nonce drawn for each run. It checks the origin of every module in the
    import closure and replays in the kernel every constant of the frozen modules and of the project
    modules they import. It then checks that each anchor's proof term eta-reduces to
    `implementation.export`, that the two statements are equal as Lean expressions, and that every
    reachable axiom is standard. Finally a second, independent kernel checks each sealed anchor.
    `leanexport` writes its whole dependency closure, Mathlib included. The export must end with the
    anchor and hold only the three standard axioms. `nanoda_bin` checks all of it, with only those
    three axioms permitted.
  - `--snapshot FILE` and `--against FILE` record and compare the sha256 of every file of the
    project tree outside its top-level `.lake` and `.git` (and outside a top-level `Audit` folder,
    which this repository does not have). They run no preflight, and `--snapshot` writes FILE.
- `test_seal_pattern.py` runs 232 positive and negative fixtures of the checks. They cover:
  - the guard's seal pattern;
  - the lint, including known ways to bypass it;
  - the pins, digests and snapshots;
  - the nonce lines and the Lake-free invocation;
  - toy anchors in one file, and compiled toy modules for each known attack, checked by both
    kernels;
  - the export checks;
  - the lint against Lean itself: every attack that a rule excludes runs code in Lean, and Lean
    runs no hidden command of any lint-clean fixture, or of the lint-clean files among 2,500
    generated ones;
  - the fact about the pinned tokens that the lint's argument rests on.

  It prints one line per fixture and ends with `SEAL PATTERN FIXTURES: 232 of 232 as expected`
  (about a minute on 32 cores). It writes only to temporary directories outside the project tree.
  On another installation the fixture `clean: the preflight on the project itself` (group `pins`)
  fails for the same reason as the preflight; if it is the only failure, the run ends with
  `231 of 232 as expected` and exit status 1.

None of the scripts updates a manifest. A new or changed statement is written by hand and
approved by an author.
