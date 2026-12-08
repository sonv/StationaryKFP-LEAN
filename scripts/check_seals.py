#!/usr/bin/env python3
"""Seal check of the frozen anchors (ruling R7, `AUTHOR_RULINGS.md#R7`). Run it with `python3 -I`.

A seal changes only the proof body of a frozen theorem, to `by exact @<implementation.export>`
applied to the theorem's binders. The frozen-anchor guard checks that text. This script checks the
build and the compiled result. It runs in two parts.

**The preflight** runs on every call, before any Lake or Lean process starts.
- **Build configuration.** `lakefile.lean`, `lean-toolchain` and `lake-manifest.json` have the
  sha256 pinned below.
- **Packages.** `.lake/packages` holds exactly the manifest's packages. Each is a plain git
  checkout whose `.git/HEAD`, read as a file, is the pinned revision. No git process runs.
- **Digests.** Every file of the toolchain tree has the pinned digest. So does every file of each
  package checkout outside `.git`, together with the files of `.git` that configure git or run
  code (`HEAD`, `config`, `config.worktree`, `commondir`, `hooks/`, `info/`). These trees hold the
  Lean executables, the kernel, every shared library and compiled file that `lean` loads, and the
  package configurations that Lake runs.
- **No cached bytecode.** The project tree holds no `__pycache__` directory and no `.pyc` file.
  The scripts load one another from source.
- **No symbolic links.** The project tree holds none, since Lake's module globs follow links and
  the lint does not.
- **Lint.** Every Lean file of the project tree outside its top-level `.lake` and `.git` passes
  `scan` and contains none of the `FORBIDDEN` constructs, by which a project file runs its own
  code at build time, performs input or output, registers code with the elaborator, or bypasses
  the kernel. Dot-directories below the top level
  are included, since Lake builds their files. The pinned `lakefile.lean` is exempt. `scan`
  blanks comments with the extent that Lean gives them, and its docstring argues why. The
  argument assumes that the pinned toolchain and packages define no token that starts with a
  comment opener but the doc comment markers; `opener_tokens` lists them, for the fixtures.

**The compiled check** runs when an anchor is sealed. A standalone Lean program, written to a
transient file outside the project tree, runs under the pinned toolchain's `lean` binary directly,
not through Lake, with a search path computed from the manifest. It does four things.
1. It imports the sealed anchors' frozen modules at the private level of the compiled files.
   Imported initializers do not run. Its output lines carry a random nonce drawn for each run.
2. **Origins.** Every module in the import closure must come from the toolchain, from a package
   directory of the manifest, or from the project build directory. The project build directory
   may hold only modules under the `StationaryKFP` prefix.
3. **Kernel replay.** Every constant declared by a module of the project build directory is
   re-checked by the kernel, on a base environment of the toolchain and the pinned packages.
4. **The seal.** For each pair (anchor, `implementation.export`):
   - both are theorems with the same universe parameters;
   - their statements are equal as Lean expressions (`Expr ==`, alpha-equivalence);
   - the anchor's proof term eta-reduces to the constant `implementation.export` itself;
   - every axiom reachable from the anchor is `propext`, `Classical.choice` or `Quot.sound`. The
     walk follows types, values and the constructors of inductive types, as `CollectAxioms` does.

**The independent kernel.** Then, for each sealed anchor, `lean4export` (the toolchain's
`leanexport`) writes the anchor's whole dependency closure, Mathlib included, and the type checker
`nanoda` (the toolchain's `nanoda_bin`, written in Rust) checks it. The export must end with the
anchor's theorem and contain no axiom but the three standard ones, and `nanoda` must check exactly
the export's declarations, with only those three axioms permitted. Both kernels must accept every
seal. They share the pinned toolchain's runtime and its loading of compiled files, so they guard
against a kernel bug, not against a changed toolchain; the digests guard against that.

`--snapshot FILE` writes the sha256 of every file of the project tree outside its top-level `.lake`
and `.git`, and outside `Audit`. `--against FILE` compares the tree with such a snapshot. R7 uses
them to bind the landed tree to the reviewed candidate. `scripts/test_seal_pattern.py` runs
fixtures of every part.

    python3 -I scripts/check_seals.py
    python3 -I scripts/check_seals.py --snapshot FILE | --against FILE
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import secrets
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PROJECT_PREFIX = "StationaryKFP"

# The build that the seal check certifies (ruling R7). A change to any of these needs an
# author-approved update of its pin.
BUILD_PINS = {
    "lakefile.lean": "d042230cf4ca4a73d221f8610f05c2a89e931be9123b439b48782a992dbf4953",
    "lean-toolchain": "8dc8d6f560141069d9073e370611716ef77ada0da8ffa37e2149f44b2e63ac7a",
    "lake-manifest.json": "c6bbc3e44ae8c6f52e3605210e59df3d087ae020b3ea9158bfd1d128f4ace036",
}
# `tree_digest` of the whole toolchain directory, recorded 2026-11-12, when the narrower pins of the
# toolchain's compiled files, executables and Lean shared libraries that it replaces still held.
TOOLCHAIN_DIGEST = "4022159d9a1367dbcfefd0c16ed94e78d081a42d7cbf5d87680f90ffef140cff"
# `packages_digest` of the package checkouts, recorded at the same time, when the narrower pin of
# the packages' compiled files still held.
PACKAGES_DIGEST = "dffa0b5a8ae2b8de4b368b0353a86f4925a2636773dcab406f3c53550a1773d4"
GIT_METADATA = ("HEAD", "config", "config.worktree", "commondir", "hooks", "info")
STANDARD_AXIOMS = ("propext", "Classical.choice", "Quot.sound")

# Attributes that register code with the elaborator or replace compiled code.
CODE_ATTRIBUTES = (r"(?:init|builtin_\w*|command_elab|term_elab|tactic|macro|delab|app_unexpander|"
                   r"env_linter|simproc|dsimproc|norm_num|positivity|aesop|gcongr_discharger|"
                   r"linter|attr_parser|code_action|csimp|\w*_parser)")
# Constructs by which a project file runs its own code at build time, performs input or output,
# registers code with the elaborator, or bypasses the kernel. They are matched in the text of
# every project Lean file with its comments blanked.
FORBIDDEN = [
    # Every `#` command, and the other commands that run code.
    r"#[A-Za-z_]", r"\binitialize\b", r"\bbuiltin_initialize\b", r"\brun_cmd\b", r"\brun_elab\b",
    r"\brun_meta\b",
    # Tactics and terms that run code: compiled evaluation, testing, external services.
    r"\brun_tac\b", r"\bby_elab\b", r"\bnative\w*", r"[Rr]educe(?:Bool|Nat)\b", r"\bplausible\b",
    r"\bslim_check\b", r"\bpolyrith\b",
    # Syntax, elaborators and macros, and declarations that register code or run initializers.
    r"\belab\b", r"\belab_rules\b", r"\bmacro\b", r"\bmacro_rules\b", r"\bsyntax\b",
    r"\bbinder_predicate\b", r"\bdeclare_\w+", r"\bregister_\w+", r"\bsimproc\b", r"\bdsimproc\b",
    rf"@\[[^\]]*\b{CODE_ATTRIBUTES}\b", rf"\battribute\s*\[[^\]]*\b{CODE_ATTRIBUTES}\b",
    # Options, and declarations that the kernel does not check.
    r"\bset_option\b", r"\bdebug\.", r"\baddDecl\b", r"\baddAndCompile\b", r"\bimplemented_by\b",
    r"\bextern\b", r"\bunsafe\w*", r"\bpartial\b", r"\bopaque\b", r"\baxiom\b",
    # Metaprogramming, and input and output.
    r"\bmeta\b", r"\bLean\b", r"\bLake\b", r"\bMetaM\b", r"\bTacticM\b", r"\bTermElabM\b",
    r"\bCommandElabM\b", r"\bCoreM\b", r"\bMacroM\b", r"\bIO\b", r"\bEIO\b", r"\bBaseIO\b",
    r"\bSyntax\b",
]

# The Lean side of the compiled check: the functions (reused verbatim by the fixtures) and the
# program around them.
CHECK = r'''
/-- The axioms reachable from `root`, and the names that could not be resolved. The walk
follows what `Lean.CollectAxioms` follows: types; definition, theorem and opaque values; the
constructors of inductive types. -/
def r7AxiomWalk (env : Environment) (root : Name) : Array Name × Array Name := Id.run do
  let mut todo : Array Name := #[root]
  let mut seen : NameHashSet := {}
  let mut axioms : Array Name := #[]
  let mut missing : Array Name := #[]
  while true do
    let some n := todo.back? | break
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | none => missing := missing.push n
    | some ci =>
      if ci matches .axiomInfo _ then axioms := axioms.push n
      for d in ci.type.getUsedConstants do todo := todo.push d
      if let some v := ci.value? (allowOpaque := true) then
        for d in v.getUsedConstants do todo := todo.push d
      if let .inductInfo v := ci then
        for c in v.ctors do todo := todo.push c
  return (axioms, missing)

/-- The errors of the R7 seal check of `anchor` against its provider export `provider`. -/
def r7SealErrors (env : Environment) (anchor provider : Name) : Array String := Id.run do
  let mut errs : Array String := #[]
  match env.find? anchor, env.find? provider with
  | some (.thmInfo a), some (.thmInfo p) =>
    if a.levelParams != p.levelParams then
      errs := errs.push
        s!"{anchor}: universe parameters {a.levelParams} differ from {p.levelParams}"
    if !(a.type == p.type) then
      errs := errs.push s!"{anchor}: its statement is not the statement of {provider}"
    if !(a.value.eta == .const provider (a.levelParams.map Level.param)) then
      errs := errs.push s!"{anchor}: its proof term is not {provider} applied to its own binders"
    let (axs, missing) := r7AxiomWalk env anchor
    let bad := axs.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless bad.isEmpty do errs := errs.push s!"{anchor}: nonstandard axioms {bad}"
    unless missing.isEmpty do errs := errs.push s!"{anchor}: unresolved constants {missing}"
  | some (.thmInfo _), _ => errs := errs.push s!"{provider}: not a theorem in the environment"
  | _, _ => errs := errs.push s!"{anchor}: not a theorem in the environment"
  return errs

/-- Kernel replay of every constant declared by a module for which `isProject` holds, on a base
environment of the other modules' imports. Returns the number of replayed constants. -/
def r7Replay (env : Environment) (isProject : Name → Bool) : IO (Except String Nat) := do
  let mods := env.header.moduleNames
  let mut todo : Std.HashMap Name ConstantInfo := {}
  for (nm, ci) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? nm then
      if isProject mods[i]! then todo := todo.insert nm ci
  let mut baseImports : Array Import := #[]
  for h : i in [0:mods.size] do
    if isProject mods[i] then
      for imp in env.header.moduleData[i]!.imports do
        if !isProject imp.module && !(baseImports.any (·.module == imp.module)) then
          baseImports := baseImports.push { module := imp.module }
  let base ← importModules baseImports {} (level := .private)
  for (nm, _) in todo.toList do
    if base.contains nm then return .error s!"project constant {nm} is already in the base"
  try
    let _ ← base.toKernelEnv.replay todo
    return .ok todo.size
  catch e => return .error (toString e)

/-- The origin of each module of `env`: "project" (under `projectDir`), "package" (under one of
`packageDirs`) or "core" (under `coreDir`), and the errors for modules from anywhere else. -/
def r7Origins (env : Environment) (projectDir coreDir : String) (packageDirs : List String) :
    IO (Array (Name × String) × Array String) := do
  let mut origins : Array (Name × String) := #[]
  let mut errors : Array String := #[]
  for m in env.header.moduleNames do
    let path := (← IO.FS.realPath (← findOLean m)).toString
    let under (dir : String) : Bool := path.startsWith (dir ++ "/")
    let origin :=
      if under projectDir then "project"
      else if packageDirs.any under then "package"
      else if under coreDir then "core"
      else "unknown"
    if origin == "unknown" then errors := errors.push s!"{m} comes from {path}, outside the pins"
    origins := origins.push (m, origin)
  return (origins, errors)

/-- Consecutive names, in pairs. -/
def r7Pairs : List String → List (Name × Name)
  | a :: p :: more => (a.toName, p.toName) :: r7Pairs more
  | _ => []
'''

MAIN = r'''
/-- Arguments: nonce, project module prefix, toolchain sysroot, project build directory, package
build directories joined by `:`, `--`, the modules to import, `--`, then anchor and provider names
in pairs. -/
def main (args : List String) : IO UInt32 := do
  let nonce :: pre :: sysroot :: projectDir :: packageDirs :: "--" :: rest := args | return 2
  let mods := rest.takeWhile (· != "--")
  let names := (rest.dropWhile (· != "--")).drop 1
  initSearchPath sysroot
  let env ← importModules (mods.toArray.map fun m => { module := m.toName }) {}
    (level := .private)
  let prefixName := pre.toName
  let coreDir := (← IO.FS.realPath ((sysroot : System.FilePath) / "lib" / "lean")).toString
  let (origins, errors) ← r7Origins env projectDir coreDir
    (packageDirs.splitOn ":" |>.filter (· != ""))
  let mut errors := errors
  for (m, origin) in origins do
    if origin == "project" && !prefixName.isPrefixOf m then
      errors := errors.push s!"{m} is in the project build directory but outside {pre}"
    if origin != "project" && prefixName.isPrefixOf m then
      errors := errors.push s!"{m} is under {pre} but not in the project build directory"
  if errors.isEmpty then IO.println s!"R7 {nonce} ORIGIN OK {origins.size}"
  for e in errors do IO.println s!"R7 {nonce} ORIGIN FAIL {e}"
  let project : NameHashSet := origins.foldl (init := {}) fun set (m, origin) =>
    if origin == "project" then set.insert m else set
  match ← r7Replay env (project.contains ·) with
  | .ok k => IO.println s!"R7 {nonce} REPLAY OK {k}"
  | .error e => IO.println s!"R7 {nonce} REPLAY FAIL {(e.replace "\n" " ").take 400}"
  for (a, p) in r7Pairs names do
    let errs := r7SealErrors env a p
    if errs.isEmpty then IO.println s!"R7 {nonce} OK {a}"
    else IO.println s!"R7 {nonce} FAIL {a}: {String.intercalate "; " errs.toList}"
  return 0
'''

PROGRAM = "import Lean\n\nopen Lean\n" + CHECK + MAIN

# The tokens that start with a comment opener: builtin ones, and those recorded by the imported
# modules, globally or in a namespace. Lean source: its doc comments must not hold an opener.
TOKENS = r'''
/-- Arguments: the toolchain sysroot, then the modules to import. Prints the matching tokens. -/
def main (args : List String) : IO UInt32 := do
  let sysroot :: mods := args | return 2
  initSearchPath sysroot
  let env ← importModules (mods.toArray.map fun m => { module := m.toName }) {}
    (level := .private)
  let opener (tk : String) : Bool := tk.startsWith "/-" || tk.startsWith "--"
  for tk in (← builtinTokenTable.get).values do
    if opener tk then IO.println s!"TOKEN builtin {tk}"
  let mut count := 0
  for h : i in [0:env.header.moduleNames.size] do
    for e in parserExtension.ext.getModuleEntries env i do
      let (scope, entry) := match e with
        | .global a => ("global", a)
        | .scoped ns a => (s!"scoped {ns}", a)
      if let .token tk := entry then
        count := count + 1
        if opener tk then IO.println s!"TOKEN {env.header.moduleNames[i]} {scope} {tk}"
  IO.println s!"MODULES {env.header.moduleNames.size} TOKEN_ENTRIES {count}"
  return 0
'''

OPENERS = ("--", "/-")


def finish_comment_block(text: str, index: int) -> int | None:
    """A port of Lean's `finishCommentBlock`, at nesting 1: the end of a block comment whose body
    starts at `index`, or None if the text ends first."""
    size, nesting = len(text), 1
    while index < size:
        char = text[index]
        index += 1
        if char == "-" and index < size and text[index] == "/":
            index, nesting = index + 1, nesting - 1
            if nesting == 0:
                return index
        elif char == "/" and index < size and text[index] == "-":
            index, nesting = index + 1, nesting + 1
    return None


def comment_end(text: str, start: int) -> int | None:
    """The end of the comment that Lean reads at the opener at `start`, when Lean is between
    tokens there; None if the comment is not closed. A port of Lean's lexing (`whitespace`,
    `finishCommentBlock` and the doc comment parsers in `Lean/Parser`):
    - `--` runs to the line break;
    - `/-` skips the character after the opener and then counts nesting, so `/-/-` opens one
      comment, not two;
    - a doc comment marker, `/--` or `/-!`, is a token. As after any token, Lean then skips spaces,
      line breaks and comments, and the body runs from there to its closing `-/`."""
    size = len(text)
    if text.startswith("--", start):
        end = text.find("\n", start)
        return size if end == -1 else end
    if text[start + 2:start + 3] not in ("-", "!"):
        return finish_comment_block(text, start + 3)
    index: int | None = start + 3
    while index is not None and index < size:
        if text[index] in " \n":
            index += 1
        elif text.startswith("--", index) or (text.startswith("/-", index)
                                              and text[index + 2:index + 3] not in ("-", "!")):
            index = comment_end(text, index)
        else:
            break
    return None if index is None else finish_comment_block(text, index)


def scan(text: str) -> tuple[str, list[tuple[int, str]]]:
    """Blank the comments of the Lean source `text`; return the result and the rule violations,
    as (offset, description). Strings, characters and names are not blanked, so the forbidden
    patterns see them. Each comment is blanked with the extent that Lean gives it
    (`comment_end`).

    The rules:
    1. a comment opener (`--` or `/-`, doc comments included) follows a space, a line break or
       the start of the file, and every comment closes;
    2. no quote `'` in code is followed by a space or a line break and then a comment opener or
       a double quote;
    3. every double quote in code opens a plain string: it follows a space or a line break, and
       the string closes on the same line with no backslash, no brace and no comment opener;
    4. the text has no tab or carriage return anywhere, and code has no `«` or `»`.

    Why every blanked span is a comment for Lean, also while Lean recovers from a parse error
    (Lean still runs the later commands of a file with an error):
    - Lean reads a comment opener as a comment wherever it is between tokens, with the extent of
      `comment_end`. At a doc comment marker it reads a token, and the doc comment parsers then
      read the same extent. If the grammar takes no doc comment there, Lean fails at the marker
      and resumes there, where a command starts with one. This rests on one fact about the
      pinned toolchain and packages, which `test_seal_pattern.py` checks (group `tokens`): no
      token starts with a comment opener except the two markers. Rule 3 keeps project files from
      defining such a token, since tokens come from strings.
    - Lean's tokens contain no space or line break, apart from strings, quoted names and
      character literals such as `' '`. A failed character literal consumes two characters
      before Lean resumes after them. Rule 1 puts a space or a line break before every opener,
      so only those can cover it. Rule 3 makes every string the same for Lean and for this scan.
      Rule 4 excludes quoted names, and the tabs and carriage returns on which Lean's whitespace
      fails. Rule 2 excludes the failed literal `'` + space + opener (or `"`), which resumes
      inside the opener.
    - After an error, Lean resumes at a token boundary, at the position of a lexical error, or
      one byte after a token that fails to lex (inside a multi-byte character, `lean` reads each
      byte as `A`). None of these passes a space or a line break otherwise.
    """
    out = list(text)
    problems = [(match.start(), "a tab or a carriage return")
                for match in re.finditer(r"[\t\r]", text)]
    size, index = len(text), 0

    def blank(start: int, end: int) -> None:
        for k in range(start, end):
            if out[k] != "\n":
                out[k] = " "

    while index < size:
        char = text[index]
        after_space = index == 0 or text[index - 1] in " \n"
        if text.startswith(OPENERS, index):
            if not after_space:
                problems.append((index, "a comment opener after neither a space nor a line break"))
            end = comment_end(text, index)
            if end is None:
                problems.append((index, "an unclosed comment"))
                end = size
            blank(index, end)
            index = end
            continue
        if char == '"':
            end = text.find('"', index + 1)
            body = text[index + 1:end] if end != -1 else ""
            if (after_space and end != -1 and not any(c in body for c in "\n\\{}")
                    and not any(opener in body for opener in OPENERS)):
                index = end + 1
                continue
            problems.append((index, "a double quote that does not open a plain one-line string "
                             "after a space, without a backslash, a brace or a comment opener"))
        elif char in "«»":
            problems.append((index, "a quoted name"))
        elif (char == "'" and text[index + 1:index + 2] in (" ", "\n")
              and text.startswith((*OPENERS, '"'), index + 2)):
            problems.append((index, "a quote, a space, then a comment opener or a double quote"))
        index += 1
    return "".join(out), problems


def lint(files: list[Path]) -> list[str]:
    """The rule violations of `scan` and the forbidden constructs in `files`."""
    found = []
    for path in files:
        shown = path.relative_to(ROOT) if path.is_relative_to(ROOT) else path
        try:  # the bytes as Lean reads them, with no newline translation
            text = path.read_bytes().decode("utf-8")
        except UnicodeDecodeError:
            found.append(f"{shown}: not UTF-8")
            continue
        masked, problems = scan(text)
        for offset, problem in problems:
            found.append(f"{shown}:{text.count(chr(10), 0, offset) + 1}: {problem}")
        for pattern in FORBIDDEN:
            for match in re.finditer(pattern, masked, flags=re.M):
                line = masked.count("\n", 0, match.start()) + 1
                found.append(f"{shown}:{line}: forbidden {pattern!r}")
    return found


def project_walk(root: Path = ROOT):
    """`os.walk` of the project tree without its top-level `.lake` and `.git`. It lists, but
    never follows, symbolic links; dot-directories below the top level are included, since
    Lake's module globs include them."""
    for directory, subdirectories, files in os.walk(root):
        here = Path(directory)
        if here == root:
            subdirectories[:] = [name for name in subdirectories if name not in (".lake", ".git")]
        yield here, subdirectories, files


def project_files(root: Path = ROOT, suffix: str = ".lean") -> list[Path]:
    """The regular files of the project tree outside its top-level `.lake` and `.git`."""
    return sorted(here / name for here, _, files in project_walk(root) for name in files
                  if name.endswith(suffix) and (here / name).is_file()
                  and not (here / name).is_symlink())


def check_links(root: Path = ROOT) -> list[str]:
    """No symbolic link in the project tree outside its top-level `.lake` and `.git`. Lake's
    module globs follow links; the lint and the snapshot do not."""
    return [f"{(here / name).relative_to(root)}: a symbolic link in the project tree"
            for here, subdirectories, files in project_walk(root)
            for name in subdirectories + files if (here / name).is_symlink()]


def lint_files(root: Path = ROOT) -> list[Path]:
    """The files that the lint covers: every project Lean file but the pinned `lakefile.lean`."""
    return [path for path in project_files(root) if path != root / "lakefile.lean"]


def check_build(root: Path = ROOT) -> list[str]:
    """The pinned build configuration."""
    errors = []
    for name, pinned in BUILD_PINS.items():
        path = root / name
        found = hashlib.sha256(path.read_bytes()).hexdigest() if path.is_file() else "missing"
        if found != pinned:
            errors.append(f"{name}: sha256 {found[:12]}… is not the pinned {pinned[:12]}…")
    return errors


def manifest_packages(root: Path = ROOT) -> list[dict]:
    return json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))["packages"]


def git_head(checkout: Path) -> str | None:
    """The revision in `.git/HEAD` of a plain checkout with a detached head, read as a file."""
    git, head = checkout / ".git", checkout / ".git" / "HEAD"
    if git.is_symlink() or not git.is_dir() or head.is_symlink() or not head.is_file():
        return None
    text = head.read_text(encoding="utf-8", errors="replace").strip()
    return text if re.fullmatch(r"[0-9a-f]{40}", text) else None


def check_packages(root: Path = ROOT) -> list[str]:
    """`.lake/packages` holds exactly the manifest's packages, each at its pinned revision."""
    directory = root / ".lake" / "packages"
    names = sorted(package["name"] for package in manifest_packages(root))
    present = sorted(path.name for path in directory.iterdir()) if directory.is_dir() else []
    errors = [] if present == names else [
        f".lake/packages holds {present}, not exactly the manifest's packages {names}"]
    for package in manifest_packages(root):
        if git_head(directory / package["name"]) != package["rev"]:
            errors.append(f"package {package['name']}: not a checkout at its pinned revision")
    return errors


def file_sha256(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def tree_digest(base: Path, exclude: frozenset[str] = frozenset()) -> str:
    """sha256 of the sorted lines `<entry>  <path>`, one for each file under `base` (with its
    path relative to `base`): the file's sha256 for a regular file, `link <target>` for a
    symbolic link (never followed), `special` for anything else. Top-level names in `exclude`
    are left out."""
    lines = []
    for directory, subdirectories, files in os.walk(base):
        here = Path(directory)
        if here == base:
            subdirectories[:] = [name for name in subdirectories if name not in exclude]
            files = [name for name in files if name not in exclude]
        for name in subdirectories + files:
            path = here / name
            relative = path.relative_to(base).as_posix()
            if path.is_symlink():
                lines.append((relative, f"link {os.readlink(path)}"))
            elif name in files:
                lines.append((relative, file_sha256(path) if path.is_file() else "special"))
    digest = hashlib.sha256()
    for relative, entry in sorted(lines):
        digest.update(f"{entry}  {relative}\n".encode())
    return digest.hexdigest()


def git_metadata_digest(checkout: Path) -> str:
    """The digest of the files of `.git` that configure git or run code."""
    digest = hashlib.sha256()
    for name in GIT_METADATA:
        path = checkout / ".git" / name
        if path.is_symlink():
            entry = f"link {os.readlink(path)}"
        elif path.is_dir():
            entry = f"tree {tree_digest(path)}"
        elif path.is_file():
            entry = file_sha256(path)
        else:
            entry = "missing"
        digest.update(f"{entry}  {name}\n".encode())
    return digest.hexdigest()


def packages_digest(root: Path = ROOT) -> str:
    """The digest of each package checkout: every file outside `.git`, and its git metadata."""
    digest = hashlib.sha256()
    for name in sorted(package["name"] for package in manifest_packages(root)):
        checkout = root / ".lake" / "packages" / name
        digest.update(f"{name} {tree_digest(checkout, frozenset({'.git'}))} "
                      f"{git_metadata_digest(checkout)}\n".encode())
    return digest.hexdigest()


def package_lib(root: Path, name: str) -> Path:
    return root / ".lake" / "packages" / name / ".lake" / "build" / "lib" / "lean"


def toolchain_name(root: Path = ROOT) -> str:
    return (root / "lean-toolchain").read_text(encoding="utf-8").strip()


def lean_version(root: Path = ROOT) -> str:
    """The Lean version of the pinned toolchain, such as `4.35.0-rc2`."""
    return toolchain_name(root).rsplit(":", 1)[-1].removeprefix("v")


def toolchain_dir(root: Path = ROOT) -> Path:
    """The pinned toolchain, from `lean-toolchain`, in the elan toolchain directory."""
    elan = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    return elan / "toolchains" / toolchain_name(root).replace("/", "--").replace(":", "---")


def check_compiled(root: Path = ROOT) -> list[str]:
    """The toolchain tree and the package checkouts have their pinned digests."""
    toolchain = toolchain_dir(root)
    if not (toolchain / "bin" / "lean").is_file():
        return [f"the pinned toolchain is not installed at {toolchain}"]
    errors = []
    if tree_digest(toolchain) != TOOLCHAIN_DIGEST:
        errors.append(f"the toolchain tree {toolchain} differs from its pinned digest")
    if packages_digest(root) != PACKAGES_DIGEST:
        errors.append("the package checkouts differ from their pinned digest")
    return errors


def check_bytecode(root: Path = ROOT) -> list[str]:
    """No cached Python bytecode in the project tree."""
    return [f"{path.relative_to(root)}: cached bytecode in the project tree"
            for path in project_files(root, suffix="")
            if path.suffix == ".pyc" or "__pycache__" in path.relative_to(root).parts]


def preflight(root: Path = ROOT) -> list[str]:
    """Everything that must hold before any Lake or Lean process starts."""
    errors = check_build(root)
    if errors:
        return errors
    return (check_packages(root) + check_compiled(root) + check_links(root)
            + check_bytecode(root) + lint(lint_files(root)))


def search_path(project_dir: Path | None = None, extra_search: tuple[Path, ...] = ()
                ) -> tuple[Path, list[str], list[str]]:
    """The project build directory, the package build directories, and the search path made of
    them (with `extra_search` appended, for fixtures)."""
    project = (project_dir or ROOT / ".lake" / "build" / "lib" / "lean").resolve()
    packages = [str(package_lib(ROOT, p["name"]).resolve()) for p in manifest_packages()]
    return project, packages, [str(project), *packages, *(str(path) for path in extra_search)]


DECLARATION_KINDS = ("axiom", "def", "thm", "opaque", "quot", "inductive")
FIRST_KEY = re.compile(rb'\{"(\w+)":')


def export_facts(export: Path) -> dict:
    """Facts about a `lean4export` file: its `meta` record; the number of declarations, counted
    as `nanoda` counts them (every type, constructor and recursor of an inductive block counts);
    the names of its axioms; the kind and name of its last declaration record; and the names
    that could not be resolved."""
    names: dict[int, tuple[int, str]] = {}
    facts: dict = {"meta": None, "count": 0, "axioms": [], "last": None, "unresolved": 0}

    def name(index: int) -> str:
        parts = []
        while index != 0:
            if index not in names:
                facts["unresolved"] += 1
                return f"<unresolved {index}>"
            index, part = names[index]
            parts.append(part)
        return ".".join(reversed(parts))

    with export.open("rb") as stream:
        for raw in stream:
            key = FIRST_KEY.match(raw)
            kind = key.group(1).decode() if key else None
            if kind == "in":
                record = json.loads(raw)
                if "str" in record:
                    names[record["in"]] = (record["str"]["pre"], record["str"]["str"])
                else:
                    names[record["in"]] = (record["num"]["pre"], str(record["num"]["i"]))
            elif kind == "meta":
                facts["meta"] = json.loads(raw)["meta"]
            elif kind in DECLARATION_KINDS:
                record = json.loads(raw)[kind]
                if kind == "inductive":
                    facts["count"] += sum(len(record[part]) for part in ("types", "ctors", "recs"))
                    facts["last"] = (kind, None)
                else:
                    facts["count"] += 1
                    facts["last"] = (kind, name(record["name"]))
                if kind == "axiom":
                    facts["axioms"].append(facts["last"][1])
    return facts


def export_problems(facts: dict, anchor: str, lean_version: str) -> list[str]:
    """What is wrong with an export of `anchor`'s closure, by its `export_facts`."""
    meta = facts["meta"] or {}
    problems = []
    if meta.get("exporter", {}).get("name") != "lean4export":
        problems.append("the export has no lean4export metadata")
    if meta.get("lean", {}).get("version") != lean_version:
        problems.append(f"the export is not from Lean {lean_version}")
    if facts["last"] != ("thm", anchor):
        problems.append(f"the export does not end with the theorem {anchor}")
    bad = [axiom for axiom in facts["axioms"] if axiom not in STANDARD_AXIOMS]
    if bad:
        problems.append(f"the export has nonstandard axioms {bad}")
    if facts["unresolved"]:
        problems.append("the export has names that cannot be resolved")
    if facts["count"] == 0:
        problems.append("the export has no declarations")
    return [f"{anchor}: {problem}" for problem in problems]


def opener_tokens() -> tuple[set[str], list[str]]:
    """The tokens of the pinned toolchain and packages that start with a comment opener: the
    builtin ones, and those that any module of the packages, or of the toolchain's `Std`,
    records, globally or in a namespace (Lean's and Lake's modules come in through them). The
    modules are imported in groups by their first name component, because some of them cannot
    be imported together (Mathlib's `Cache` clashes with `Mathlib`). Returns (tokens, errors)."""
    toolchain = toolchain_dir()
    groups: dict[str, list[str]] = {}
    for package in manifest_packages():
        lib = package_lib(ROOT, package["name"])
        for path in sorted(lib.rglob("*.olean")):
            module = ".".join(path.relative_to(lib).with_suffix("").parts)
            groups.setdefault(module.split(".")[0], []).append(module)
    core = toolchain / "lib" / "lean"
    groups["Std"] = ["Std"] + [".".join(path.relative_to(core).with_suffix("").parts)
                               for path in sorted((core / "Std").rglob("*.olean"))]
    _, _, search = search_path()
    env = {"PATH": "/usr/bin:/bin", "HOME": os.environ.get("HOME", "/tmp"),
           "LEAN_PATH": ":".join(search), "LEAN_ABORT_ON_PANIC": "1"}
    tokens: set[str] = set()
    errors = []
    with tempfile.TemporaryDirectory(prefix="stationarykfp-tokens-") as tmp:
        program = Path(tmp) / "Tokens.lean"
        program.write_text("import Lean\n\nopen Lean Parser\n" + TOKENS, encoding="utf-8")
        for name, modules in sorted(groups.items()):
            run = subprocess.run([str(toolchain / "bin" / "lean"), "--run", str(program),
                                  str(toolchain), *modules], cwd=tmp, env=env,
                                 capture_output=True, text=True)
            if run.returncode != 0 or not re.search(r"^MODULES \d+", run.stdout, flags=re.M):
                errors.append(f"group {name}: {(run.stdout + run.stderr)[-300:]}")
            tokens |= {line.split()[-1] for line in run.stdout.splitlines()
                       if line.startswith("TOKEN ")}
    return tokens, errors


def independent_check(module: str, anchor: str, project_dir: Path | None = None,
                      extra_search: tuple[Path, ...] = ()) -> list[str]:
    """Check `anchor` and its whole dependency closure, Mathlib included, with an independent
    kernel: `lean4export` (the toolchain's `leanexport`) writes the closure, and the type checker
    `nanoda` (the toolchain's `nanoda_bin`) checks it, permitting only the three standard axioms.
    Both executables are pinned with the toolchain. Returns the errors."""
    toolchain = toolchain_dir()
    _, _, search = search_path(project_dir, extra_search)
    env = {"PATH": f"{toolchain / 'bin'}:/usr/bin:/bin", "HOME": os.environ.get("HOME", "/tmp"),
           "LEAN_PATH": ":".join(search), "LEAN_ABORT_ON_PANIC": "1"}
    with tempfile.TemporaryDirectory(prefix="stationarykfp-nanoda-") as tmp:
        export = Path(tmp) / "closure.export"
        with export.open("wb") as out:
            run = subprocess.run([str(toolchain / "bin" / "leanexport"), module, "--", anchor],
                                 cwd=tmp, env=env, stdout=out, stderr=subprocess.PIPE)
        if run.returncode != 0 or export.stat().st_size == 0:
            return [f"{anchor}: lean4export failed (exit {run.returncode}): "
                    + run.stderr.decode(errors="replace")[:300]]
        facts = export_facts(export)
        problems = export_problems(facts, anchor, lean_version())
        if problems:
            return problems
        config = Path(tmp) / "nanoda.json"
        config.write_text(json.dumps({
            "export_file_path": str(export), "use_stdin": False,
            "permitted_axioms": list(STANDARD_AXIOMS), "unpermitted_axiom_hard_error": True,
            "nat_extension": True, "string_extension": True, "pp_declars": [],
            "pp_to_stdout": False, "print_success_message": True}), encoding="utf-8")
        run = subprocess.run([str(toolchain / "bin" / "nanoda_bin"), str(config)], cwd=tmp,
                             env=env, capture_output=True, text=True)
    output = run.stdout + run.stderr
    checked = re.match(r"Checked (\d+) declarations with no typechecker errors", run.stdout)
    if run.returncode != 0 or checked is None:
        return [f"{anchor}: the independent kernel rejected the closure: "
                + " ".join(output.split())[-300:]]
    if int(checked.group(1)) != facts["count"]:
        return [f"{anchor}: the independent kernel checked {checked.group(1)} declarations, "
                f"but the export has {facts['count']}"]
    return []


def run_program(modules: list[str], pairs: list[tuple[str, str]], prefix: str,
                project_dir: Path | None = None,
                extra_search: tuple[Path, ...] = ()) -> tuple[int, str, str]:
    """Run PROGRAM under the pinned toolchain's `lean`, without Lake, with a fresh nonce.

    The project build directory is `.lake/build/lib/lean`, or `project_dir` for fixtures (which
    is then also put on the search path). Returns (return code, output, nonce).
    """
    nonce = secrets.token_hex(16)
    toolchain = toolchain_dir()
    project, packages, search = search_path(project_dir, extra_search)
    env = {"PATH": "/usr/bin:/bin", "HOME": os.environ.get("HOME", "/tmp"),
           "LEAN_PATH": ":".join(search), "LEAN_ABORT_ON_PANIC": "1"}
    with tempfile.TemporaryDirectory(prefix="stationarykfp-seals-") as tmp:
        program = Path(tmp) / "SealCheck.lean"
        program.write_text(PROGRAM, encoding="utf-8")
        args = [nonce, prefix, str(toolchain), str(project), ":".join(packages), "--", *modules,
                "--", *[name for pair in pairs for name in pair]]
        command = [str(toolchain / "bin" / "lean"), "--run", str(program), *args]
        run = subprocess.run(command, cwd=tmp, env=env, capture_output=True, text=True)
    return run.returncode, run.stdout + run.stderr, nonce


def verdict(returncode: int, output: str, nonce: str, anchors: list[str]) -> list[str]:
    """The errors of one run: only lines with this run's nonce count."""
    lines = [line for line in output.splitlines() if line.startswith(f"R7 {nonce} ")]
    errors = [] if returncode == 0 else [f"the check program exited with code {returncode}"]
    failures = [line for line in lines
                if re.match(rf"R7 {nonce} (?:ORIGIN |REPLAY )?FAIL\b", line)]
    errors += failures
    for tag in ("ORIGIN", "REPLAY"):
        if sum(line.startswith(f"R7 {nonce} {tag} OK ") for line in lines) != 1:
            errors.append(f"{tag.lower()}: no single passing result")
    for anchor in anchors:
        if lines.count(f"R7 {nonce} OK {anchor}") != 1:
            errors.append(f"{anchor}: no single passing result")
    return errors


def sealed_anchors() -> list[dict]:
    manifest = json.loads((ROOT / "frozen-manifest.json").read_text(encoding="utf-8"))
    return [anchor for anchor in manifest["anchors"]
            if anchor.get("kind") == "theorem" and anchor.get("state") == "SEALED"]


def snapshot(root: Path = ROOT) -> dict[str, str]:
    """sha256 of every file of the project tree outside its top-level `.lake` and `.git`, and
    outside `Audit`."""
    return {str(path.relative_to(root)): file_sha256(path)
            for path in project_files(root, suffix="")
            if path.relative_to(root).parts[0] != "Audit"}


def against(recorded: dict[str, str], root: Path = ROOT) -> list[str]:
    now = snapshot(root)
    return ([f"{p}: changed since the snapshot" for p in sorted(recorded)
             if p in now and now[p] != recorded[p]]
            + [f"{p}: missing" for p in sorted(recorded) if p not in now]
            + [f"{p}: not in the snapshot" for p in sorted(now) if p not in recorded])


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--snapshot", type=Path, help="write a snapshot of the project tree")
    group.add_argument("--against", type=Path, help="compare the project tree with a snapshot")
    args = parser.parse_args(argv)
    if args.snapshot:
        recorded = snapshot()
        args.snapshot.write_text(json.dumps(recorded, indent=1, sort_keys=True) + "\n",
                                 encoding="utf-8")
        print(f"snapshot of {len(recorded)} files written to {args.snapshot}")
        return 0
    if args.against:
        differences = against(json.loads(args.against.read_text(encoding="utf-8")))
        for difference in differences:
            print(f"- {difference}", file=sys.stderr)
        print("TREE MATCHES THE SNAPSHOT" if not differences
              else f"TREE DIFFERS FROM THE SNAPSHOT in {len(differences)} files")
        return 1 if differences else 0
    errors = preflight()
    sealed = sealed_anchors()
    if sealed and not errors:
        modules = [anchor["path"].removesuffix(".lean").replace("/", ".") for anchor in sealed]
        pairs = [(anchor["export"], anchor["implementation"]["export"]) for anchor in sealed]
        returncode, output, nonce = run_program(modules, pairs, PROJECT_PREFIX)
        errors += verdict(returncode, output, nonce, [anchor for anchor, _ in pairs])
        if not errors:
            for module, (anchor, _) in zip(modules, pairs):
                errors += independent_check(module, anchor)
    if errors:
        print("SEAL CHECK FAILED:", file=sys.stderr)
        for error in errors:
            print(f"- {error}", file=sys.stderr)
        return 1
    print("SEAL PREFLIGHT OK: build configuration, packages, toolchain and package trees pinned; "
          "no cached bytecode or symbolic links; lint clean")
    if not sealed:
        print("SEAL CHECK OK: no anchor is sealed")
        return 0
    for anchor, provider in pairs:
        print(f"R7 OK {anchor} = {provider}; the independent kernel accepts its closure")
    print(f"SEAL CHECK OK: {len(sealed)} sealed anchors")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
