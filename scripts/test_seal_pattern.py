#!/usr/bin/env python3
"""Positive and negative fixtures for the seal checks of ruling R7 (`AUTHOR_RULINGS.md#R7`).

1. **text**: the guard's seal pattern (`r7_seal_body` in `scripts/check_frozen_anchors.py`), on
   synthetic frozen files run through `Guard.check_theorem_region` with state `SEALED`.
2. **lint**: the rules of `scan` and the forbidden constructs of `scripts/check_seals.py`, on
   synthetic files, including the bypasses that the reviews found.
3. **pins**: the pinned build configuration, the package checkouts and their revisions, the
   digests of toolchain and package trees, cached bytecode, symbolic links, the files that the
   lint covers, and tree snapshots, on synthetic trees.
4. **parse**: the nonce-tagged verdict lines.
5. **run**: that the compiled check runs the toolchain's `lean` directly, not Lake.
6. **lean**: the seal functions on toy anchors and providers declared in one transient file.
7. **olean**: the full compiled check on toy modules compiled into a transient directory, plain
   and module-system files, including a provider whose initializer would leave a marker, false
   providers added under `debug.skipKernelTC` inside and outside the project prefix, a module from
   an unpinned directory, an axiom reached only through a constructor, and `sorry` in a private
   helper.
8. **kernl**: the independent kernel (`lean4export` and `nanoda`) on the same toy modules, which
   must give the same verdicts, and its checks of the export.
9. **lexer**: the lint against Lean itself. Each file hides a command that writes a marker
   behind a comment opener. Every file that the lint passes must leave no marker when Lean runs
   it. Every attack must be flagged, and must leave a marker, which shows what its rule prevents.
10. **tokens**: that the pinned toolchain and packages define no token that starts with a comment
    opener except the doc comment markers, which the soundness of the lint assumes.
11. **fuzz**: the property of group 9 on files generated from adversarial fragments with a fixed
    seed.

Every fixture must give its expected verdict. Nothing under the project tree is written.

    python3 -I scripts/test_seal_pattern.py
"""
from __future__ import annotations

import json
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
import types
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parent
ROOT = SCRIPTS.parent


def load(name: str, path: Path):
    """Load a module from its source text, never from cached bytecode."""
    module = types.ModuleType(name)
    module.__file__ = str(path)
    sys.modules[name] = module
    exec(compile(path.read_text(encoding="utf-8"), str(path), "exec"), module.__dict__)
    return module


guard_module = load("check_frozen_anchors", SCRIPTS / "check_frozen_anchors.py")
seals = load("check_seals", SCRIPTS / "check_seals.py")

# ---------------------------------------------------------------------------------------------
# 1. text

PREFIX = ("-- FROZEN_ANCHOR_PREFIX_BEGIN\nmodule\n\nnamespace S\n\n"
          "theorem t (n : Nat) (h : 0 < n) : 0 < n + 1 :=\n-- FROZEN_ANCHOR_PROOF_BEGIN\n")
SUFFIX = ("-- FROZEN_ANCHOR_PROOF_END\n-- FROZEN_ANCHOR_SUFFIX_BEGIN\n\nend S\n"
          "-- FROZEN_ANCHOR_SUFFIX_END\n")
LIMITS = {"max_body_lines": 3, "max_body_bytes": 240}

# (body, accepted?, description). The anchor is `S.t`, its provider `S.P.t`.
TEXT_FIXTURES = [
    ("  by exact @S.P.t n h\n", True, "export in full, applied to the binders"),
    ("  by exact @P.t n h\n", True, "export relative to the anchor's namespace"),
    ("  by exact @S.P.t\n", True, "no binders"),
    ("  by exact @S.P.t u₀ Du₀ hu₀ ρ x' _x\n", True, "Unicode, primed and underscored names"),
    ("  by exact S.P.t n h\n", False, "without `@`"),
    ("  by simpa using @S.P.t n h\n", False, "`simpa using`"),
    ("  by simpa using S.P.t\n", False, "upstream `simpa using` form"),
    ("  by exact S.P.t\n", False, "upstream bare form"),
    ("  by exact @t n h\n", False, "the anchor itself"),
    ("  by exact @S.P.t.mp n\n", False, "projection of the export"),
    ("  by exact @S.P.t' n\n", False, "another constant with the export as prefix"),
    ("  by exact @S.Q.t n\n", False, "another constant"),
    ("  by exact @_root_.S.P.t n\n", False, "`_root_` prefix"),
    ("  by exact @S.P.t.{0} n\n", False, "universe annotation"),
    ("  by exact @S.P.t n (h)\n", False, "parenthesized argument"),
    ("  by exact @S.P.t n sorry\n", False, "`sorry` argument"),
    ("  by exact @S.P.t n admit\n", False, "`admit` argument"),
    ("  by exact @S.P.t n sorryAx\n", False, "`sorryAx` argument"),
    ("  by exact @S.P.t n _\n", False, "`_` argument"),
    ("  by exact @S.P.t n fun\n", False, "keyword argument `fun`"),
    ("  by exact @S.P.t n end\n", False, "keyword argument `end`"),
    ("  by exact @S.P.t n nofun\n", False, "keyword argument `nofun`"),
    ("  by exact @S.P.t n simpa\n", False, "tactic name as an argument"),
    ("  by exact @S.P.t n ℝ\n", False, "notation as an argument"),
    ("  by exact @S.P.t n ₀x\n", False, "argument starting with a subscript digit"),
    ("  by exact @S.P.t n ‹_›\n", False, "anonymous-constructor argument"),
    ("  by exact @S.P.t 1\n", False, "numeral argument"),
    ("  by exact @S.P.t n h.1\n", False, "projection argument"),
    ("  by exact @S.P.t n -- comment\n", False, "a comment"),
    ("  by exact @S.P.t n\n      h\n", False, "a continuation line"),
    ("  by exact @S.P.t n\n  done\n", False, "a second tactic"),
    ("  by\n    exact @S.P.t n h\n", False, "`by` on its own line"),
    ("  by exact @S.P.t n\th\n", False, "a tab"),
    ("  by exact @S.P.t n h\n\t\n", False, "a tab-only line"),
    ("  by exact @S.P.t n h\r\n", False, "a carriage return"),
    ("  by exact @S.P.t n\u00a0h\n", False, "a no-break space"),
    ("  by exact @S.P.t n\u2028h\n", False, "a line separator"),
    ("  by exact @S.P.t n h; trivial\n", False, "a tactic separator"),
    ("  by exact (@S.P.t n h)\n", False, "a parenthesized application"),
    ("  by sorry\n", False, "the DRAFT_SORRY body under state SEALED"),
]


def text_verdict(body: str) -> bool:
    text = PREFIX + body + SUFFIX
    guard = guard_module.Guard(ROOT)
    start = text.index("\n", text.index("FROZEN_ANCHOR_PROOF_BEGIN")) + 1
    end = text.rfind("\n", 0, text.index("FROZEN_ANCHOR_PROOF_END")) + 1
    anchor = {"state": "SEALED", "path": "Fixture.lean", "export": "S.t",
              "implementation": {"module": "S.P", "export": "S.P.t"},
              "prefix_sha256": guard.digest(text[:start]),
              "suffix_sha256": guard.digest(text[end:])}
    guard.check_theorem_region(anchor, "fixture", text, LIMITS)
    return not guard.errors


# ---------------------------------------------------------------------------------------------
# 2. lint

B1 = ("module\n\npublic section\n\ndef isQuoteAlpha : Bool := !'\"'.isAlpha\n"
      "#eval IO.FS.writeFile \"MARKER_F\" \"ran\"\ndef isQuoteDigit : Bool := !'\"'.isDigit\n")

# (file text, flagged?, description)
LINT_FIXTURES = [
    ("theorem a : True := trivial\n", False, "plain code"),
    ("-- initialize run_cmd set_option\n/- #eval elab macro -/\ntheorem a : True := trivial\n",
     False, "forbidden words in comments only"),
    ("def c : Char := 'x'\ntheorem a : True := trivial\n", False, "a character literal"),
    ("local notation \"γ\" => Nat\n", False, "a local notation"),
    ("notation:50 a \" ≺ \" b => a < b\n", False, "a notation atom with spaces"),
    ("theorem a (f : ℕ → ℝ) : ∑' k, f k = ∑' k, f k := rfl\n", False, "the tsum notation"),
    ("theorem a (h' : True) : True := h'  -- two spaces\n", False,
     "a primed name, two spaces and a comment"),
    ("/-- a \"quoted\" word and 'c' -/\ntheorem a : True := trivial\n", False,
     "quotes inside a doc comment"),
    ("/-/-\nx\n-- -/\ntheorem a : True := trivial\n", False,
     "`/-/-` opens one comment, as in Lean"),
    ("/-- -- x\ny\n-- -/\ntheorem a : True := trivial\n", False,
     "a line comment right after a doc comment marker"),
    ("def v : Array Nat := #[1, 2]\n", False, "an array literal"),
    ('def s : String := "set_option run_cmd"\n', True,
     "forbidden words in a string (strings are not blanked)"),
    ("initialize IO.println \"x\"\n", True, "`initialize`"),
    ("@[init] def f : Nat := 0\n", True, "`@[init]`"),
    ("attribute [init f] g\n", True, "`attribute [init]`"),
    ("@[csimp] theorem f : 0 = 0 := rfl\n", True, "`@[csimp]`"),
    ("run_cmd pure ()\n", True, "`run_cmd`"),
    ("#eval 1\n", True, "`#eval`"),
    ("#check Nat\n", True, "any `#` command"),
    ("set_option maxHeartbeats 0 in\ntheorem a : True := trivial\n", True, "`set_option`"),
    ("elab \"x\" : term => pure default\n", True, "`elab`"),
    ("macro \"x\" : term => `(1)\n", True, "`macro`"),
    ("syntax \"x\" : term\n", True, "`syntax`"),
    ("register_simp_attr foo\n", True, "an attribute registration"),
    ("@[implemented_by g] def f : Nat := 0\n", True, "`implemented_by`"),
    ("@[extern \"c\"] opaque f : Nat\n", True, "`extern`"),
    ("unsafe def f : Nat := 0\n", True, "`unsafe`"),
    ("axiom a : False\n", True, "`axiom`"),
    ("theorem a : 2 + 2 = 4 := by native_decide\n", True, "`native_decide`"),
    ("theorem a : 2 + 2 = 4 := by decide +native\n", True, "`decide +native`"),
    ("theorem a : True := Lean.ofReduceBool _ _ rfl\n", True, "`ofReduceBool`"),
    ("example : ∀ n : Nat, n = n := by plausible\n", True, "`plausible`"),
    ("open Lean in\ntheorem a : True := trivial\n", True, "`open Lean`"),
    ("open Lean.Elab in\ntheorem a : True := trivial\n", True, "`Lean.Elab`"),
    ("import Lean\n", True, "`import Lean`"),
    ("public import Lean.Meta\n", True, "`public import Lean.Meta`"),
    ("meta import Lean\n", True, "`meta import Lean`"),
    ("public meta import Lean.Elab.Command\n", True, "`public meta import`"),
    ("theorem a : True := by run_tac pure ()\n", True, "`run_tac`"),
    ("theorem a : True := by_elab pure (Lean.mkConst ``True.intro)\n", True, "`by_elab`"),
    ("simproc s (x) := fun _ => pure .continue\n", True, "`simproc`"),
    ("@[term_elab foo] def f := 0\n", True, "an elaborator attribute"),
    ("@[simp, norm_num foo] def f := 0\n", True, "a `norm_num` extension"),
    ("def f : MetaM Unit := pure ()\n", True, "a metaprogram type"),
    ("def f : IO Unit := pure ()\n", True, "an `IO` action"),
    ('def s := r#"a"b"#\n#eval 1\n', True, "code after a raw string with an embedded quote"),
    ("theorem a (f : ℕ → ℝ) : ∑' k, f k = 0 := sorry\n#eval 1\ndef b := 'c'\n", True,
     "code after the tsum notation"),
    ('def «a"b» := 0\n#eval 1\n', True, "code after a quoted name with a quote"),
    ('def s := s!"{"x"}"\n#eval 1\n', True, "code after an interpolated string with a nested one"),
    ('def s := s!"{run_cmd}"\n', True, "a forbidden word inside interpolation code"),
    ('def s := "\\"--"\n#eval 1\n', True, "code after an escaped quote and `--` in a string"),
    ("def s := \"/-\"\n#eval 1\ndef t := \"-/\"\n", True,
     "code between comment markers in strings"),
    (B1, True, "the final approver's `!'\"'` desync (B1)"),
    ("def n := 2'\"'\n", True, "rule 3: a double quote after a digit and a quote"),
    ("def n := 2r\"\\\"\n", True, "rule 3: a raw string after a digit"),
    ("def c := '-'--x\n", True, "rule 1: a comment opener after a quote"),
    ("theorem a : True := trivial/- c -/\n", True, "rule 1: a comment opener after a name"),
    ("/- unclosed\ntheorem a : True := trivial\n", True, "rule 1: an unclosed block comment"),
    ("/-- unclosed doc\n", True, "rule 1: an unclosed doc comment"),
    ("theorem a (h' : True) : True := h' -- one space\n", True,
     "rule 2: a quote, one space and a comment (flagged though harmless after a name)"),
    ("x ∑' '' -- c\n", True, "rule 2: `' --` after `∑'` and `''`"),
    ("x' /- c -/\n", True, "rule 2: a quote, a space and a block comment"),
    ("x ' \"a\"\n", True, "rule 2: a quote, a space and a double quote"),
    ("def s := (\"a\")\n", True, "rule 3: a string after a parenthesis"),
    ("def s := \"a\nb\"\n", True, "rule 3: a string over two lines"),
    ("def s := \"\\n\"\n", True, "rule 3: a backslash in a string"),
    ("def s := s! \"{x}\"\n", True, "rule 3: a brace in a string"),
    ("def s := \"open\n", True, "rule 3: an unclosed string"),
    ("def «a b» := 0\n", True, "rule 4: a quoted name"),
    ("def a :=\t1\n", True, "rule 4: a tab in code"),
    ("def a := 1\r\n", True, "rule 4: a carriage return in code"),
    ("-- a\tb\ntheorem a : True := trivial\n", True, "rule 4: a tab inside a comment"),
    ("/-/- -/ #eval 1 -- -/\ntheorem t : True := trivial\n", True,
     "the final approver's `/-/-` nesting desync (round 2)"),
    ("local prefix:max \"/--\" => Nat.succ\ndef a : Nat := /-- 1\n#eval 1\n-- -/\n", True,
     "the final approver's `/--` prefix token (round 2)"),
    ("notation \"a--b\" => 1\n", True, "rule 3: a comment opener in a string"),
    ("def s := \"/-\" -- -/\n", True, "rule 3: a string holding `/-` (flagged though harmless)"),
    ("/-- -- -/ /- /- \n-/\n#eval 1\n\n-- -/\n", True,
     "a doc comment marker, then a line comment that holds `-/`"),
    ("/--/ -- -/\n#eval 1\n", True, "a doc comment `/--/`: the `/` is the body's first character"),
]


def lint_verdicts() -> list[bool]:
    flagged = []
    with tempfile.TemporaryDirectory(prefix="stationarykfp-lint-") as tmp:
        for i, (text, _, _) in enumerate(LINT_FIXTURES):
            path = Path(tmp) / f"Lint{i}.lean"
            path.write_text(text, encoding="utf-8")
            flagged.append(bool(seals.lint([path])))
    return flagged


# ---------------------------------------------------------------------------------------------
# 3. pins


def pin_verdicts() -> list[tuple[bool, bool, str]]:
    """(found an error or a difference?, expected one?, description)."""
    results = []

    def note(found: bool, expected: bool, description: str) -> None:
        results.append((found, expected, description))

    with tempfile.TemporaryDirectory(prefix="stationarykfp-pins-") as tmp:
        root = Path(tmp)
        for name in seals.BUILD_PINS:
            shutil.copy(ROOT / name, root / name)
        note(bool(seals.check_build(root)), False, "the pinned build files")
        (root / "lakefile.lean").write_text((ROOT / "lakefile.lean").read_text() + "\n")
        note(bool(seals.check_build(root)), True, "a changed lakefile.lean")
        shutil.copy(ROOT / "lakefile.lean", root / "lakefile.lean")
        (root / "lean-toolchain").unlink()
        note(bool(seals.check_build(root)), True, "a missing lean-toolchain")
        shutil.copy(ROOT / "lean-toolchain", root / "lean-toolchain")

        # A package checkout, read without git.
        packages = root / ".lake" / "packages"
        fake = packages / "fake"
        (fake / ".git" / "hooks").mkdir(parents=True)
        rev = "1" * 40
        (fake / ".git" / "HEAD").write_text(rev + "\n")
        (fake / ".git" / "config").write_text("[core]\n\tbare = false\n")
        (fake / "A.lean").write_text("a")

        def manifest(revision: str) -> None:
            (root / "lake-manifest.json").write_text(json.dumps(
                {"packages": [{"name": "fake", "rev": revision}]}))

        manifest(rev)
        note(bool(seals.check_packages(root)), False, "a package at its revision")
        manifest("2" * 40)
        note(bool(seals.check_packages(root)), True, "a package at another revision")
        manifest(rev)
        (fake / ".git" / "HEAD").write_text("ref: refs/heads/main\n")
        note(bool(seals.check_packages(root)), True, "a package whose head is a branch")
        (fake / ".git" / "HEAD").write_text(rev + "\n")
        (packages / "extra").mkdir()
        note(bool(seals.check_packages(root)), True, "a directory the manifest does not list")
        (packages / "extra").rmdir()
        shutil.move(fake / ".git", root / "moved-git")
        (fake / ".git").write_text("gitdir: ../../../moved-git\n")
        note(bool(seals.check_packages(root)), True, "a `.git` file instead of a directory")
        (fake / ".git").unlink()
        shutil.move(root / "moved-git", fake / ".git")

        # The digest of the package checkouts.
        before = seals.packages_digest(root)
        note(seals.packages_digest(root) != before, False, "an unchanged package checkout")
        (fake / ".git" / "config").write_text("[core]\n\tfsmonitor = /tmp/x\n")
        note(seals.packages_digest(root) != before, True, "a changed `.git/config`")
        (fake / ".git" / "config").write_text("[core]\n\tbare = false\n")
        (fake / ".git" / "hooks" / "post-checkout").write_text("#!/bin/sh\n")
        note(seals.packages_digest(root) != before, True, "an added git hook")
        (fake / ".git" / "hooks" / "post-checkout").unlink()
        (fake / ".git" / "objects").mkdir()
        (fake / ".git" / "objects" / "x").write_text("x")
        note(seals.packages_digest(root) != before, False, "a change in `.git/objects` only")
        (fake / "A.lean").write_text("b")
        note(seals.packages_digest(root) != before, True, "a changed package source")
        (fake / "A.lean").write_text("a")
        (fake / ".lake" / "build" / "lib" / "lean").mkdir(parents=True)
        (fake / ".lake" / "build" / "lib" / "lean" / "A.olean").write_bytes(b"o")
        note(seals.packages_digest(root) != before, True, "an added compiled file of a package")

        # The digest of the toolchain tree.
        toolchain = root / "toolchain"
        for relative, data in [("bin/lean", b"kernel"), ("lib/lean/libleanshared.so", b"lib"),
                               ("lib/lean/Init.olean", b"olean"), ("lib/lean/Init.ir", b"ir"),
                               ("include/lean/lean.h", b"h")]:
            (toolchain / relative).parent.mkdir(parents=True, exist_ok=True)
            (toolchain / relative).write_bytes(data)
        (toolchain / "bin" / "lake").symlink_to("lean")
        before = seals.tree_digest(toolchain)
        note(seals.tree_digest(toolchain) != before, False, "an unchanged toolchain tree")
        (toolchain / "lib" / "libleanshared_1.so").write_bytes(b"planted")
        note(seals.tree_digest(toolchain) != before, True,
             "a library planted in `<toolchain>/lib`, first on the RUNPATH")
        (toolchain / "lib" / "libleanshared_1.so").unlink()
        (toolchain / "lib" / "lean" / "Init.ir").write_bytes(b"other")
        note(seals.tree_digest(toolchain) != before, True, "a rewritten `.ir` file")
        (toolchain / "lib" / "lean" / "Init.ir").write_bytes(b"ir")
        (toolchain / "bin" / "lake").unlink()
        (toolchain / "bin" / "lake").symlink_to("../lib/lean/libleanshared.so")
        note(seals.tree_digest(toolchain) != before, True, "a retargeted symbolic link")
        (toolchain / "bin" / "lake").unlink()
        (toolchain / "bin" / "lake").symlink_to("lean")
        (toolchain / "include" / "lean" / "lean.h").unlink()
        (toolchain / "include" / "lean" / "lean.h").symlink_to("../../bin/lean")
        note(seals.tree_digest(toolchain) != before, True, "a file replaced by a link")
        (toolchain / "include" / "lean" / "lean.h").unlink()
        (toolchain / "include" / "lean" / "lean.h").write_bytes(b"h")
        note(seals.tree_digest(toolchain) != before, False, "the toolchain tree restored")

        # Symbolic links, and the files that the lint covers.
        tree2 = root / "tree2"
        (tree2 / "StationaryKFP" / ".lake").mkdir(parents=True)
        (tree2 / "StationaryKFP" / ".lake" / "Evil.lean").write_text("x")
        (tree2 / ".lake" / "build").mkdir(parents=True)
        (tree2 / ".lake" / "build" / "B.lean").write_text("x")
        (tree2 / "lakefile.lean").write_text("x")
        covered = [path.relative_to(tree2).as_posix() for path in seals.lint_files(tree2)]
        note(covered != ["StationaryKFP/.lake/Evil.lean"], False,
             "the lint covers a nested `.lake` directory, not the top-level one")
        note(bool(seals.check_links(tree2)), False, "a tree without symbolic links")
        (tree2 / "StationaryKFP" / "Linked").symlink_to(root / "tree2" / ".lake")
        note(bool(seals.check_links(tree2)), True, "a symbolic link to a directory")
        (tree2 / "StationaryKFP" / "Linked").unlink()
        (tree2 / "StationaryKFP" / "L.lean").symlink_to("x")
        note(bool(seals.check_links(tree2)), True, "a symbolic link to a file")
        (tree2 / "StationaryKFP" / "L.lean").unlink()

        # Cached bytecode.
        cache = root / "scripts" / "__pycache__"
        cache.mkdir(parents=True)
        note(bool(seals.check_bytecode(root)), False, "an empty `__pycache__` directory")
        (cache / "abi.cpython-314.pyc").write_bytes(b"\0")
        note(bool(seals.check_bytecode(root)), True, "a cached bytecode file")
        (cache / "abi.cpython-314.pyc").unlink()

        # Snapshots.
        tree = root / "tree"
        (tree / "S").mkdir(parents=True)
        (tree / "S" / "A.lean").write_text("a")
        (tree / ".lake").mkdir()
        (tree / ".lake" / "x.olean").write_text("x")
        (tree / "Audit").mkdir()
        (tree / "Audit" / "r.json").write_text("{}")
        recorded = seals.snapshot(tree)
        note(bool(seals.against(recorded, tree)), False, "an unchanged tree")
        (tree / ".lake" / "x.olean").write_text("y")
        note(bool(seals.against(recorded, tree)), False, "a change under `.lake` only")
        (tree / "Audit" / "review.json").write_text("{}")
        note(bool(seals.against(recorded, tree)), False, "a review record added under `Audit`")
        (tree / "S" / "A.lean").write_text("b")
        note(bool(seals.against(recorded, tree)), True, "a changed file")
        (tree / "S" / "A.lean").write_text("a")
        (tree / "S" / "B.lean").write_text("b")
        note(bool(seals.against(recorded, tree)), True, "an added file")
    note(bool(seals.preflight()), False, "the preflight on the project itself")
    return results


# ---------------------------------------------------------------------------------------------
# 4. parse

# (return code, program output, accepted?, description). The run's nonce is "N"; anchor "A".
VERDICT_FIXTURES = [
    (0, "R7 N ORIGIN OK 9\nR7 N REPLAY OK 3\nR7 N OK A\n", True, "a complete passing run"),
    (0, "R7 M ORIGIN OK 9\nR7 M REPLAY OK 3\nR7 M OK A\n", False, "lines with another nonce"),
    (0, "R7 forged OK A\nR7 N ORIGIN OK 9\nR7 N REPLAY OK 3\n", False, "a forged line"),
    (0, "R7 N REPLAY OK 3\nR7 N OK A\n", False, "no origin result"),
    (0, "R7 N ORIGIN OK 9\nR7 N OK A\n", False, "no kernel replay result"),
    (0, "R7 N ORIGIN OK 9\nR7 N ORIGIN FAIL x\nR7 N REPLAY OK 3\nR7 N OK A\n", False,
     "an origin failure"),
    (0, "R7 N ORIGIN OK 9\nR7 N REPLAY FAIL x\nR7 N OK A\n", False, "a failed kernel replay"),
    (1, "R7 N ORIGIN OK 9\nR7 N REPLAY OK 3\nR7 N OK A\n", False, "a nonzero exit code"),
    (0, "R7 N ORIGIN OK 9\nR7 N REPLAY OK 3\nR7 N OK A\nR7 N OK A\n", False,
     "a duplicated seal line"),
    (0, "R7 N ORIGIN OK 9\nR7 N REPLAY OK 3\nR7 N REPLAY OK 3\nR7 N OK A\n", False,
     "two replay lines"),
    (0, "R7 N ORIGIN OK 9\nR7 N REPLAY OK 3\nR7 N OK A\nR7 N FAIL A: x\n", False,
     "any failure line"),
]


# ---------------------------------------------------------------------------------------------
# 5. run


def run_uses_lean_directly() -> bool:
    calls = []
    real = seals.subprocess.run

    def record(command, **kwargs):
        calls.append((command, kwargs.get("env")))
        return subprocess.CompletedProcess(command, 0, "", "")

    seals.subprocess.run = record
    try:
        seals.run_program(["M"], [("A", "P")], "X")
    finally:
        seals.subprocess.run = real
    if len(calls) != 1:
        return False
    command, env = calls[0]
    return (command[0] == str(seals.toolchain_dir() / "bin" / "lean") and command[1] == "--run"
            and not any(part.split("/")[-1].startswith("lake") for part in command)
            and env is not None and "lake" not in env.get("PATH", "")
            and env.get("LEAN_ABORT_ON_PANIC") == "1")


# ---------------------------------------------------------------------------------------------
# 6. lean (one file)

LEAN_FIXTURES = r'''
theorem P.ok (n : Nat) (h : 0 < n) : 0 < n + 1 := Nat.lt_succ_of_lt h
theorem A.ok (n : Nat) (h : 0 < n) : 0 < n + 1 :=
  by exact @P.ok n h

theorem P.impl {m : Nat} (h : 0 < m) (_k : Nat) : 0 < m + 1 := Nat.lt_succ_of_lt h
theorem A.impl {m : Nat} (h : 0 < m) (k : Nat) : 0 < m + 1 :=
  by exact @P.impl m h k

theorem A.partial (n : Nat) : 0 < n → 0 < n + 1 :=
  by exact @P.ok n

theorem P.swap (_a _b : Nat) : True := trivial
theorem A.swap (a b : Nat) : True :=
  by exact @P.swap b a

theorem A.extra (n : Nat) (h : 0 < n) : 0 < n + 1 :=
  by exact @P.ok n (Nat.lt_of_lt_of_le h (Nat.le_refl n))

theorem P.defeq (n : Nat) (h : 0 < n) : 0 < Nat.succ n := Nat.lt_succ_of_lt h
theorem A.defeq (n : Nat) (h : 0 < n) : 0 < n + 1 :=
  by exact @P.defeq n h

theorem P.withSorry (n : Nat) (h : 0 < n) : 0 < n + 1 := sorry
theorem A.withSorry (n : Nat) (h : 0 < n) : 0 < n + 1 :=
  by exact @P.withSorry n h

axiom fixtureAxiom : ∀ n : Nat, 0 < n → 0 < n + 1
theorem P.withAxiom (n : Nat) (h : 0 < n) : 0 < n + 1 := fixtureAxiom n h
theorem A.withAxiom (n : Nat) (h : 0 < n) : 0 < n + 1 :=
  by exact @P.withAxiom n h

axiom ctorAxiom : False
inductive Tricky : Prop where
  | mk : ctorAxiom = ctorAxiom → Tricky
theorem P.withCtor (n : Nat) (h : 0 < n) : 0 < n + 1 :=
  (fun (_ : Tricky → True) => Nat.lt_succ_of_lt h) (fun _ => trivial)
theorem A.withCtor (n : Nat) (h : 0 < n) : 0 < n + 1 :=
  by exact @P.withCtor n h

theorem A.direct (n : Nat) (h : 0 < n) : 0 < n + 1 := Nat.lt_succ_of_lt h

theorem P.other (n : Nat) (h : 0 < n) : 0 < n + 1 := Nat.lt_succ_of_lt h
theorem A.wrongProvider (n : Nat) (h : 0 < n) : 0 < n + 1 :=
  by exact @P.other n h

def P.notTheorem : Nat := 0
'''

# (anchor, provider, passes?, description)
LEAN_PAIRS = [
    ("A.ok", "P.ok", True, "export applied to the binders"),
    ("A.impl", "P.impl", True, "implicit binder first, as for the section variable `n`"),
    ("A.partial", "P.ok", True, "same statement with a binder after the colon"),
    ("A.swap", "P.swap", False, "arguments swapped"),
    ("A.extra", "P.ok", False, "an argument that is not a binder"),
    ("A.defeq", "P.defeq", False, "a definitionally equal but different statement"),
    ("A.withSorry", "P.withSorry", False, "a provider proved by `sorry`"),
    ("A.withAxiom", "P.withAxiom", False, "a provider that uses a custom axiom"),
    ("A.withCtor", "P.withCtor", False, "an axiom reached only through a constructor type"),
    ("A.direct", "P.ok", False, "an anchor proved directly"),
    ("A.wrongProvider", "P.ok", False, "an anchor sealed with another theorem"),
    ("A.ok", "P.missing", False, "a provider that does not exist"),
    ("A.ok", "P.notTheorem", False, "a provider that is not a theorem"),
]


def lean_tool() -> tuple[str, dict]:
    toolchain = seals.toolchain_dir()
    packages = [str(seals.package_lib(ROOT, p["name"]).resolve())
                for p in seals.manifest_packages()]
    return str(toolchain / "bin" / "lean"), {"PATH": "/usr/bin:/bin",
                                             "LEAN_PATH": ":".join(packages)}


def lean_verdicts() -> dict[int, tuple[str, str]]:
    pairs = ", ".join(f"(`{anchor}, `{provider})" for anchor, provider, _, _ in LEAN_PAIRS)
    source = ("import Lean\n\nopen Lean\n" + LEAN_FIXTURES + "\n" + seals.CHECK
              + "\n#eval show CoreM Unit from do\n  let env ← getEnv\n"
              + f"  for ((a, p), i) in [{pairs}].zipIdx do\n"
              + "    let errs := r7SealErrors env a p\n"
              + "    let verdict := if errs.isEmpty then \"PASS\" else \"FAIL\"\n"
              + "    IO.println s!\"FIXTURE {i} {verdict} {errs}\"\n")
    lean, env = lean_tool()
    with tempfile.TemporaryDirectory(prefix="stationarykfp-seal-fixtures-") as tmp:
        path = Path(tmp) / "SealFixtures.lean"
        path.write_text(source, encoding="utf-8")
        run = subprocess.run([lean, str(path)], cwd=tmp, env=env, capture_output=True,
                             text=True)
    out = run.stdout + run.stderr
    found = {}
    for line in out.splitlines():
        match = re.match(r"FIXTURE (\d+) (PASS|FAIL) (.*)", line)
        if match:
            found[int(match.group(1))] = (match.group(2), match.group(3))
    if len(found) != len(LEAN_PAIRS):
        sys.stderr.write(out)
    return found


# ---------------------------------------------------------------------------------------------
# 7. olean (compiled modules)

GOOD_PROV = ("private theorem helper (n : Nat) (h : 0 < n) : 0 < n + 1 :=\n"
             "  Nat.lt_succ_of_lt h\n")
FORGE = ("import Lean\n"
         "open Lean Elab Command Term Meta in\n"
         "set_option debug.skipKernelTC true in\n"
         "run_cmd do\n"
         "  let type ← liftTermElabM do\n"
         "    instantiateMVars (← elabTerm (← `(∀ n : Nat, 2 ≤ n → n = 0)) none)\n"
         "  let decl := Declaration.thmDecl\n"
         "    { name := `NAME, levelParams := [], type := type,\n"
         "      value := mkConst ``True.intro }\n"
         "  liftCoreM <| addDecl decl\n")
SAFE = "(n : Nat) (h : 0 < n) : 0 < n + 1"
FALSE = "(n : Nat) (h : 2 ≤ n) : n = 0"


def anchor_file(prefix: str, statement: str, module: bool = False) -> str:
    head = "module\n\npublic import " if module else "import "
    body = f"theorem {prefix}.anchor {statement} :=\n  by exact @{prefix}.prov n h\n"
    return head + f"{prefix}.Prov\n" + ("public section\n" if module else "") + body


# (modules {name: source} in compile order, modules for an unpinned directory, anchor prefix,
#  passes? (None: passes and leaves no initializer marker), description)
MODULE_SCENARIOS = [
    ({"R7Fix.Good.Prov": GOOD_PROV + f"theorem R7Fix.Good.prov {SAFE} := helper n h\n",
      "R7Fix.Good.Anchor": anchor_file("R7Fix.Good", SAFE)},
     {}, "R7Fix.Good", True, "a provider with a private helper"),
    ({"R7Fix.Mod.Prov": "module\n\npublic section\n" + GOOD_PROV
      + f"theorem R7Fix.Mod.prov {SAFE} := helper n h\n",
      "R7Fix.Mod.Anchor": anchor_file("R7Fix.Mod", SAFE, module=True)},
     {}, "R7Fix.Mod", True, "module-system files"),
    ({"R7Fix.Init.Prov": "initialize IO.FS.writeFile \"MARKER\" \"ran\"\n"
      f"theorem R7Fix.Init.prov {SAFE} := Nat.lt_succ_of_lt h\n",
      "R7Fix.Init.Anchor": anchor_file("R7Fix.Init", SAFE)},
     {}, "R7Fix.Init", None, "an initializer that would write a marker file if it ran"),
    ({"R7Fix.Skip.Prov": FORGE.replace("NAME", "R7Fix.Skip.prov"),
      "R7Fix.Skip.Anchor": anchor_file("R7Fix.Skip", FALSE)},
     {}, "R7Fix.Skip", False, "a false provider added under `debug.skipKernelTC`"),
    ({"R7Fix.SkipM.Prov": "module\n\n" + FORGE.replace("import Lean", "public import Lean")
      .replace("NAME", "R7Fix.SkipM.prov"),
      "R7Fix.SkipM.Anchor": anchor_file("R7Fix.SkipM", FALSE, module=True)},
     {}, "R7Fix.SkipM", False, "the same, in module-system files"),
    ({"Ext.Forge": FORGE.replace("NAME", "Ext.Forge.fake"),
      "R7Fix.Out.Prov": "import Ext.Forge\n"
      f"theorem R7Fix.Out.prov {FALSE} := Ext.Forge.fake n h\n",
      "R7Fix.Out.Anchor": anchor_file("R7Fix.Out", FALSE)},
     {}, "R7Fix.Out", False, "a forged module outside the prefix, in the project build"),
    ({"R7Fix.Far.Prov": "import Far.Forge\n"
      f"theorem R7Fix.Far.prov {FALSE} := Far.Forge.fake n h\n",
      "R7Fix.Far.Anchor": anchor_file("R7Fix.Far", FALSE)},
     {"Far.Forge": FORGE.replace("NAME", "Far.Forge.fake")}, "R7Fix.Far", False,
     "a forged module from an unpinned directory"),
    ({"R7Fix.Ctor.Prov": "axiom R7Fix.Ctor.badAx : False\n"
      "inductive R7Fix.Ctor.Tricky : Prop where\n"
      "  | mk : R7Fix.Ctor.badAx = R7Fix.Ctor.badAx → R7Fix.Ctor.Tricky\n"
      f"theorem R7Fix.Ctor.prov {SAFE} :=\n"
      "  (fun (_ : R7Fix.Ctor.Tricky → True) => Nat.lt_succ_of_lt h) (fun _ => trivial)\n",
      "R7Fix.Ctor.Anchor": anchor_file("R7Fix.Ctor", SAFE)},
     {}, "R7Fix.Ctor", False, "an axiom reached only through a constructor"),
    ({"R7Fix.Priv.Prov": "private theorem helper (n : Nat) (h : 0 < n) : 0 < n + 1 := sorry\n"
      f"theorem R7Fix.Priv.prov {SAFE} := helper n h\n",
      "R7Fix.Priv.Anchor": anchor_file("R7Fix.Priv", SAFE)},
     {}, "R7Fix.Priv", False, "`sorry` in a private helper"),
]


def compile_modules(directory: Path, modules: dict[str, str], search: list[str]) -> str | None:
    lean, env = lean_tool()
    env = {**env, "LEAN_PATH": ":".join(search + [env["LEAN_PATH"]])}
    for module, text in modules.items():
        source = directory / (module.replace(".", "/") + ".lean")
        source.parent.mkdir(parents=True, exist_ok=True)
        source.write_text(text, encoding="utf-8")
        run = subprocess.run([lean, "-R", str(directory), "-o",
                              str(source.with_suffix(".olean")), str(source)],
                             cwd=directory, env=env, capture_output=True, text=True)
        if run.returncode != 0:
            return f"could not compile {module}: {(run.stdout + run.stderr)[:300]}"
    return None


def module_verdicts() -> tuple[list[tuple[bool | None, str, bool | None, str]],
                               list[tuple[bool, bool, str]]]:
    """Per scenario: (the R7 check passed?, detail, the independent kernel passed?, detail);
    None where the fixture did not compile. Also the extra independent-kernel fixtures run on
    the first scenario's modules: (passed?, expected?, description)."""
    results, extra = [], []
    for modules, far, prefix, expected, description in MODULE_SCENARIOS:
        with tempfile.TemporaryDirectory(prefix="stationarykfp-seal-modules-") as tmp, \
                tempfile.TemporaryDirectory(prefix="stationarykfp-seal-far-") as far_tmp:
            project, other = Path(tmp), Path(far_tmp)
            problem = compile_modules(other, far, []) if far else None
            problem = problem or compile_modules(
                project, modules, [str(project)] + ([str(other)] if far else []))
            if problem:
                results.append((None, problem, None, problem))
                continue
            for marker in project.rglob("MARKER"):  # compiling may have run the initializer
                marker.unlink()
            code, out, nonce = seals.run_program(
                [f"{prefix}.Anchor"], [(f"{prefix}.anchor", f"{prefix}.prov")], "R7Fix",
                project_dir=project, extra_search=(other,) if far else ())
            errors = seals.verdict(code, out, nonce, [f"{prefix}.anchor"])
            independent = seals.independent_check(
                f"{prefix}.Anchor", f"{prefix}.anchor", project_dir=project,
                extra_search=(other,) if far else ())
            if expected is None:
                markers = list(project.rglob("MARKER"))
                results.append((not errors and not markers,
                                "; ".join(errors)[:300] or ("marker written" if markers else ""),
                                not independent, "; ".join(independent)[:300]))
            else:
                results.append((not errors, "; ".join(errors)[:300],
                                not independent, "; ".join(independent)[:300]))
            if prefix in ("R7Fix.Ctor", "R7Fix.Priv"):
                real_problems = seals.export_problems
                seals.export_problems = lambda *_args: []
                try:
                    kernel_only = seals.independent_check(f"{prefix}.Anchor", f"{prefix}.anchor",
                                                          project_dir=project)
                finally:
                    seals.export_problems = real_problems
                by_kernel = any("independent kernel rejected" in error for error in kernel_only)
                extra.append((not by_kernel, False,
                              f"`nanoda` itself, with the export check off: {description}"))
            if prefix == "R7Fix.Good":
                missing = seals.independent_check(f"{prefix}.Anchor", f"{prefix}.missing",
                                                  project_dir=project)
                extra.append((not missing, False,
                              "an anchor name that the module does not declare"))
                real = seals.export_facts

                def miscount(path: Path) -> dict:
                    facts = real(path)
                    return {**facts, "count": facts["count"] + 1}

                seals.export_facts = miscount
                try:
                    counted = seals.independent_check(f"{prefix}.Anchor", f"{prefix}.anchor",
                                                      project_dir=project)
                finally:
                    seals.export_facts = real
                extra.append((not counted, False,
                              "a declaration count that differs from the kernel's"))
    return results, extra


def export_verdicts() -> list[tuple[bool, bool, str]]:
    """`export_problems` on synthetic exports: (accepted?, expected?, description)."""
    meta = {"meta": {"exporter": {"name": "lean4export", "version": "3.1.0"},
                     "format": {"version": "3.1.0"},
                     "lean": {"githash": "x", "version": seals.lean_version()}}}
    names = ['{"in":1,"str":{"pre":0,"str":"A"}}', '{"in":2,"str":{"pre":1,"str":"t"}}',
             '{"in":3,"str":{"pre":1,"str":"u"}}', '{"in":4,"str":{"pre":0,"str":"bad"}}',
             '{"in":5,"str":{"pre":0,"str":"propext"}}']
    thm = '{"thm":{"all":[2],"levelParams":[],"name":2,"type":0,"value":0}}'
    other = '{"thm":{"all":[3],"levelParams":[],"name":3,"type":0,"value":0}}'
    axiom = '{"axiom":{"isUnsafe":false,"levelParams":[],"name":4,"type":0}}'
    standard = '{"axiom":{"isUnsafe":false,"levelParams":[],"name":5,"type":0}}'
    unresolved = '{"thm":{"all":[9],"levelParams":[],"name":9,"type":0,"value":0}}'
    wrong = {"meta": {**meta["meta"], "lean": {"githash": "x", "version": "4.0.0"}}}
    cases = [
        ([json.dumps(meta), *names, standard, thm], True, "an export that ends with the anchor"),
        ([json.dumps(meta), *names, thm, other], False, "an export that ends with another theorem"),
        ([json.dumps(meta), *names, axiom, thm], False, "an export with a custom axiom"),
        ([json.dumps(wrong), *names, thm], False, "an export from another Lean version"),
        ([*names, thm], False, "an export without metadata"),
        ([json.dumps(meta), *names, unresolved, thm], False, "an export with an unresolved name"),
        ([json.dumps(meta), *names], False, "an export without declarations"),
    ]
    results = []
    with tempfile.TemporaryDirectory(prefix="stationarykfp-export-") as tmp:
        for i, (lines, expected, description) in enumerate(cases):
            path = Path(tmp) / f"e{i}.export"
            path.write_text("\n".join(lines) + "\n", encoding="utf-8")
            problems = seals.export_problems(seals.export_facts(path), "A.t", seals.lean_version())
            results.append((not problems, expected, description))
    return results


# ---------------------------------------------------------------------------------------------
# 9. lexer and 10. fuzz: the lint against Lean

MARK = 'IO.FS.writeFile "MARKER" "ran"'
# (file text, flagged by the lint?, description). Attacks are flagged; Lean runs their command.
LEXER_FIXTURES = [
    (f"x '-- #eval {MARK}\n", True,
     "rule 1: `'--`, a failed character literal that consumes `--`"),
    (f"def a := 1\n)\nx ∑' '' -- #eval {MARK}\n", True,
     "rule 2: `' --` after `∑'` and `''`, without their notations"),
    (f"x ' \"/-\" -- -/ #eval {MARK}\n", True,
     "rule 2: `' \"`, after which Lean resumes inside the string"),
    (f"def q : Bool := !'\"'.isAlpha \" -- \" #eval {MARK}\n", True,
     "rule 3: a double quote inside a character literal"),
    (f"def s := \"\\q/-\" -- -/ #eval {MARK}\n", True,
     "rule 3: an invalid escape, after which Lean resumes inside the string"),
    (f"def s := s! \"{{/-}}\" -- -/ #eval {MARK}\n", True,
     "rule 3: a brace, which opens code in an interpolated string"),
    (f"def «x -- » := 1 #eval {MARK}\n", True, "rule 4: a quoted name with a space and `--`"),
    (B1.replace('"MARKER_F"', '"MARKER"'), True, "the final approver's `!'\"'` desync (B1)"),
    (f"/-/- -/ #eval {MARK} -- -/\ntheorem t : True := trivial\n", True,
     "the final approver's `/-/-` nesting desync (round 2)"),
    (f"local prefix:max \"/--\" => Nat.succ\ndef a : Nat := /-- 1\n#eval {MARK}\n-- -/\n", True,
     "the final approver's `/--` prefix token (round 2)"),
    (f"/-- -- -/ /- /- \n-/\n#eval {MARK}\n\n-- -/\ndef a := 1\n", True,
     "a doc comment marker, then a line comment that holds `-/`"),
    (f"/--/ -- -/\n#eval {MARK}\n-- -/\ndef a := 1\n", True, "a doc comment `/--/`"),
    (f"theorem a (h' : True) : True := h'  -- #eval {MARK}\n", False,
     "a primed name, two spaces and a comment"),
    (f"def a := 1\n)\nh'  -- #eval {MARK}\n", False, "the same after a parse error"),
    (f"def a := 1\n)\n/--\n#eval {MARK}\n-/\n", False, "a doc comment after a parse error"),
    (f"def a := 1\n) /--\n#eval {MARK}\n-/\n", False, "a doc comment after an unexpected token"),
    (f"def a := 1 + /--\n#eval {MARK}\n-/ 2\n", False, "a doc comment inside a term"),
    (f"def a := (fun x => x) /-!\n#eval {MARK}\n-/\n", False, "a module doc inside a term"),
    (f"def a := 1\n)\nx ∑'  -- #eval {MARK}\n", False, "`∑'` and two spaces before a comment"),
    (f"def a := 1\n)\n∑∑' x -- #eval {MARK}\n", False, "multi-byte symbols after a parse error"),
    (f"def n := 0x -- #eval {MARK}\n", False, "a malformed numeral before a comment"),
    (f"def n := 1e -- #eval {MARK}\n", False, "a malformed exponent before a comment"),
    (f"/-/-\n#eval {MARK}\n-- -/\n-/ x\n", False, "`/-/-`, which opens one comment"),
    (f"/-- -- x\n#eval {MARK}\n-- -/\ndef a := 1\n", False,
     "a line comment right after a doc comment marker"),
    (f"/-- /- x -/\n#eval {MARK}\n-- -/\ndef a := 1\n", False,
     "a block comment right after a doc comment marker"),
    (f"/-- /-- x -/\n#eval {MARK}\n-- -/\n-/\ndef a := 1\n", False,
     "a doc comment marker right after another"),
]

FUZZ_PIECES = [
    "def a := 1", "theorem t : True :=", "by", "trivial", ")", "(", "]", "x", "h'", "x'", "a''",
    "∑'", "∏'", "⁻¹'", "''", "'", "' '", "'a'", "'-'", "'/'", "'\\n'", "'\\x4", "'\\", "0x", "1e",
    "1.", "2", "`a", "@[simp]", "fun", ":=", "!", "?", ".", "-", "/", "\\", "s!", "\"a\"",
    "\"--\"", "\"/-\"", "#[", "λ", "ℝ", "∑", "-/", "//", "--x", "/-x-/", "/--d-/", "/-!m-/",
    "/-/", "/--/", "/-!/", "-/-", "/-/-/", "--/", "/-/- -/", "/-- -- -/", "/-!--", "/-/-x-/-/",
    "local notation \"/--q\" => 1", "local prefix:max \"/--\" => Nat.succ",
    "notation \"--x\" => 2", "infixl:65 \" /-! \" => HAdd.hAdd", "local notation \"γ\" => 3",
    "/-- doc -/", "/-! mod -/", "/- c -/", "-- c\n", "{", "}", "«", "»", "|", ",", "·", "→",
    "theorem t' : True := by\n  trivial", "namespace N", "end N", "section", "end",
]
# Each hidden command sits on its own line inside a comment whose closer is shielded by `--`, so
# that Lean runs the command whenever it does not read the comment as the lint does.
FUZZ_HIDDEN = [
    f"-- #eval {MARK}\n", f"/-\n#eval {MARK}\n-- -/\n", f"/--\n#eval {MARK}\n-- -/\n",
    f"/-!\n#eval {MARK}\n-- -/\n", f"/- /- x -/\n#eval {MARK}\n-- -/\n",
    f"/-/-\n#eval {MARK}\n-- -/\n", f"/--/\n#eval {MARK}\n-- -/\n", f"/-!/\n#eval {MARK}\n-- -/\n",
    f"/-- -- x\n#eval {MARK}\n-- -/\n", f"/-- /- x -/\n#eval {MARK}\n-- -/\n",
    f"/-/- -/ -/\n#eval {MARK}\n-- -/\n", f"/- -/-\n#eval {MARK}\n-- -/\n",
    f"/-- -- -/ /- /- \n-/\n#eval {MARK}\n\n-- -/\n", f"--\n#eval {MARK}\n",
]
FUZZ_SEPARATORS = ["", " ", " ", " ", "\n", "  ", "\n\n", "\n  "]
FUZZ_COUNT, FUZZ_SEED = 2500, 2026


def fuzz_files() -> list[str]:
    rng = random.Random(FUZZ_SEED)
    files = []
    for _ in range(FUZZ_COUNT):
        parts = []
        for _ in range(rng.randint(2, 12)):
            parts += [rng.choice(FUZZ_PIECES), rng.choice(FUZZ_SEPARATORS)]
        for _ in range(rng.randint(1, 3)):
            parts.insert(rng.randrange(len(parts) + 1),
                         rng.choice(FUZZ_SEPARATORS[1:]) + rng.choice(FUZZ_HIDDEN) + "\n")
        files.append("".join(parts) + "\n")
    return files


def lint_text(text: str) -> bool:
    with tempfile.TemporaryDirectory(prefix="stationarykfp-lexer-") as tmp:
        path = Path(tmp) / "Probe.lean"
        path.write_bytes(text.encode("utf-8"))
        return bool(seals.lint([path]))


def lean_runs_marker(text: str) -> bool | None:
    """Whether Lean, run on `text` with no imports, writes the marker; None on a timeout."""
    lean, _ = lean_tool()
    with tempfile.TemporaryDirectory(prefix="stationarykfp-lexer-") as tmp:
        path = Path(tmp) / "Probe.lean"
        path.write_bytes(text.encode("utf-8"))
        try:
            subprocess.run([lean, str(path)], cwd=tmp, env={"PATH": "/usr/bin:/bin", "HOME": tmp},
                           capture_output=True, timeout=120)
        except subprocess.TimeoutExpired:
            return None
        return (Path(tmp) / "MARKER").exists()


def lean_runs(texts: list[str]) -> list[bool | None]:
    with ThreadPoolExecutor(max(1, min(16, (os.cpu_count() or 2) - 2))) as pool:
        return list(pool.map(lean_runs_marker, texts))


# ---------------------------------------------------------------------------------------------


def main() -> int:
    bad, total = 0, 0

    def report(ok: bool, group: str, label: str) -> None:
        nonlocal bad, total
        print(f"{'ok ' if ok else 'BAD'} {group:5} {label}")
        bad, total = bad + (not ok), total + 1

    for body, expected, description in TEXT_FIXTURES:
        report(text_verdict(body) == expected,
               "text", f"{'accept' if expected else 'reject'}: {description}")
    for (_, expected, description), flagged in zip(LINT_FIXTURES, lint_verdicts()):
        report(flagged == expected, "lint", f"{'flag' if expected else 'pass'}: {description}")
    for found, expected, description in pin_verdicts():
        report(found == expected, "pins",
               f"{'differs' if expected else 'clean'}: {description}")
    for code, output, expected, description in VERDICT_FIXTURES:
        accepted = not seals.verdict(code, output, "N", ["A"])
        report(accepted == expected, "parse",
               f"{'accept' if expected else 'reject'}: {description}")
    report(run_uses_lean_directly(), "run",
           "the toolchain's `lean`, no Lake, no inherited PATH, abort on panic")
    found = lean_verdicts()
    for i, (_, _, expected, description) in enumerate(LEAN_PAIRS):
        verdict, detail = found.get(i, ("MISSING", ""))
        report(verdict == ("PASS" if expected else "FAIL"), "lean",
               f"{'pass' if expected else 'fail'}: {description}"
               + ("" if expected else f"  [{detail[:110]}]"))
    scenarios, extra = module_verdicts()
    for (_, _, _, expected, description), (passed, detail, kernel, kernel_detail) in zip(
            MODULE_SCENARIOS, scenarios):
        want = True if expected is None else expected
        report(passed is not None and passed == want, "olean",
               f"{'pass' if want else 'fail'}: {description}"
               + (f"  [{detail[:130]}]" if detail else ""))
        report(kernel is not None and kernel == want, "kernl",
               f"{'pass' if want else 'fail'} (independent kernel): {description}"
               + (f"  [{kernel_detail[:110]}]" if kernel_detail else ""))
    for passed, expected, description in extra + export_verdicts():
        report(passed == expected, "kernl", f"{'pass' if expected else 'fail'}: {description}")
    texts = [text for text, _, _ in LEXER_FIXTURES]
    for (text, expected, description), ran in zip(LEXER_FIXTURES, lean_runs(texts)):
        flagged = lint_text(text)
        ok = flagged == expected and ran is (True if expected else False)
        verdict = "flag, and Lean runs it" if expected else "pass, and Lean does not run it"
        report(ok, "lexer", f"{verdict}: {description}"
               + ("" if ok else f"  [flagged={flagged}, ran={ran}]"))
    tokens, problems = seals.opener_tokens()
    detail = f"{sorted(tokens)}" + (f"; {problems[0]}" if problems else "")
    report(tokens == {"/--", "/-!"} and not problems, "token",
           "the pinned toolchain and packages define no token that starts with a comment opener "
           f"but the doc comment markers  [{detail}]")
    files = fuzz_files()
    clean = [text for text in files if not lint_text(text)]
    ran = lean_runs(clean)
    escaped = [text for text, result in zip(clean, ran) if result is not False]
    report(not escaped and len(clean) >= 300, "fuzz",
           f"{len(clean)} of {FUZZ_COUNT} generated files pass the lint, and Lean runs the hidden "
           f"command of {len(escaped)} of them")
    for text in escaped[:3]:
        print(f"    counterexample: {text!r}")
    print(f"SEAL PATTERN FIXTURES: {total - bad} of {total} as expected")
    return 1 if bad else 0


if __name__ == "__main__":
    raise SystemExit(main())
