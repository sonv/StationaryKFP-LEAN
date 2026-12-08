#!/usr/bin/env python3
"""Elaborated ABI hashes of the frozen StationaryKFP declarations.

The ABI text of a target lists, in this order,

* each root constant: its kind, universe parameters and the `repr` of its elaborated type and, for
  a definition, its reducibility and the `repr` of its elaborated value; then
* every other project-owned constant (name prefix `StationaryKFP.`) reachable from the roots
  through types and definition values, in the same format and in name order.

Binder names keep their user-visible part; their macro scopes, which only record the module that
elaborated a notation, are erased. So the ABI of a frozen theorem changes when its elaborated
statement or one of its binder names changes, or when a definition it depends on changes meaning,
but not when only comments, docstrings, proofs or file locations change. The
`abi_sha256` fields of `frozen-manifest.json` (one target per theorem anchor, rooted at its export)
and `frozen-definitions.json` (one target rooted at every definition of `StationaryKFP/Defs.lean`)
are the SHA-256 of these texts.

The tool writes a transient Lean file outside the project tree, because no project file may import
a DRAFT_SORRY anchor, runs it with `lake env lean`, and hashes the dumped texts. It runs the
pinned toolchain's `lake` directly, with a clean environment, so no `lake` or Lean found on
`PATH` is used. Run `lake build` first.

    python3 scripts/abi.py                  # print the hashes
    python3 scripts/abi.py --check          # compare them with the manifests
    python3 scripts/abi.py --prelude FILE   # hash the declarations of the non-module Lean FILE
                                            # instead of importing the project modules
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFINITIONS_LABEL = "StationaryKFP.Defs"

DUMP = r'''
open Lean in
/-- Project-owned constants reachable from `todo` through types and definition values. -/
private partial def abiClosure (env : Environment) : List Name → NameSet → NameSet
  | [], seen => seen
  | n :: rest, seen =>
    if seen.contains n then abiClosure env rest seen else
      let seen := seen.insert n
      match env.find? n with
      | none => abiClosure env rest seen
      | some ci =>
        let valueDeps := match ci with
          | .defnInfo d => d.value.getUsedConstants.toList
          | _ => []
        let deps := ci.type.getUsedConstants.toList ++ valueDeps
        abiClosure env (deps.filter (`StationaryKFP).isPrefixOf ++ rest) seen

open Lean in
/-- Erase the macro scopes of binder names: they record the module that elaborated a notation,
not the meaning of the term. User-visible binder names are kept. -/
private partial def abiNormalize : Expr → Expr
  | .forallE n t b bi => .forallE n.eraseMacroScopes (abiNormalize t) (abiNormalize b) bi
  | .lam n t b bi => .lam n.eraseMacroScopes (abiNormalize t) (abiNormalize b) bi
  | .letE n t v b nonDep =>
    .letE n.eraseMacroScopes (abiNormalize t) (abiNormalize v) (abiNormalize b) nonDep
  | .app f a => .app (abiNormalize f) (abiNormalize a)
  | .mdata d e => .mdata d (abiNormalize e)
  | .proj s i e => .proj s i (abiNormalize e)
  | e => e

open Lean in
/-- The ABI record of one constant. -/
private def abiRecord (env : Environment) (n : Name) : String :=
  let show_ (e : Expr) : String := toString (repr (abiNormalize e))
  match env.find? n with
  | none => s!"missing {n}\n"
  | some (.defnInfo d) =>
    let hints := match d.hints with
      | .opaque => "opaque"
      | .abbrev => "abbrev"
      | .regular h => s!"regular {h}"
    let status := repr (getReducibilityStatusCore env n)
    s!"def {n} {d.levelParams} [{status}, {hints}] :\n{show_ d.type}\n:=\n{show_ d.value}\n"
  | some (.thmInfo t) => s!"theorem {n} {t.levelParams} :\n{show_ t.type}\n"
  | some ci => s!"other {n} {ci.levelParams} :\n{show_ ci.type}\n"

open Lean Meta in
#eval show MetaM Unit from do
  let env ← getEnv
  let some dir ← IO.getEnv "STATIONARYKFP_ABI_OUT" | throwError "STATIONARYKFP_ABI_OUT is unset"
  for (label, roots) in abiTargets do
    for root in roots do
      unless env.contains root do throwError "unknown ABI root {root}"
    let others := (abiClosure env roots {}).toList.filter (!roots.contains ·)
    let others := others.toArray.qsort (fun a b => a.toString < b.toString)
    let text := String.join ((roots ++ others.toList).map (abiRecord env))
    IO.FS.writeFile (System.FilePath.mk dir / s!"{label}.abi") text
'''


def targets() -> list[tuple[str, list[str], str]]:
    """(label, roots, recorded hash) for every manifest-bound ABI."""
    manifest = json.loads((ROOT / "frozen-manifest.json").read_text(encoding="utf-8"))
    definitions = json.loads((ROOT / "frozen-definitions.json").read_text(encoding="utf-8"))
    found = [(anchor["export"], [anchor["export"]], anchor["abi_sha256"])
             for anchor in manifest["anchors"] if anchor["kind"] == "theorem"]
    found.append((DEFINITIONS_LABEL, [entry["export"] for entry in definitions["exports"]],
                  definitions["abi_sha256"]))
    return found


def lean_targets(found: list[tuple[str, list[str], str]]) -> str:
    """The Lean list of (label, roots) pairs that the dump iterates over."""
    rows = ",\n  ".join(f'("{label}", [{", ".join("`" + root for root in roots)}])'
                        for label, roots, _ in found)
    return f"private def abiTargets : List (String × List Lean.Name) := [\n  {rows}]\n"


def pinned_toolchain() -> Path:
    """The toolchain named by `lean-toolchain`, in the elan toolchain directory."""
    name = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    elan = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    return elan / "toolchains" / name.replace("/", "--").replace(":", "---")


def compute(found: list[tuple[str, list[str], str]], prelude: Path | None,
            dump_dir: Path | None) -> dict[str, str]:
    """Run Lean once and return the SHA-256 of each target's ABI text."""
    manifest = json.loads((ROOT / "frozen-manifest.json").read_text(encoding="utf-8"))
    with tempfile.TemporaryDirectory(prefix="stationarykfp-abi-") as tmp:
        work = Path(dump_dir) if dump_dir else Path(tmp)
        work.mkdir(parents=True, exist_ok=True)
        if prelude is None:
            modules = ["StationaryKFP.Defs"] + [
                anchor["path"].removesuffix(".lean").replace("/", ".")
                for anchor in manifest["anchors"] if anchor["kind"] == "theorem"]
            header = "".join(f"import {module}\n" for module in modules)
        else:
            header = prelude.read_text(encoding="utf-8") + "\n"
        source = Path(tmp) / "AbiDump.lean"
        source.write_text(header + "\n" + lean_targets(found) + DUMP, encoding="utf-8")
        toolchain = pinned_toolchain()
        env = {"PATH": f"{toolchain / 'bin'}:/usr/bin:/bin",
               "HOME": os.environ.get("HOME", "/tmp"), "STATIONARYKFP_ABI_OUT": str(work)}
        run = subprocess.run([str(toolchain / "bin" / "lake"), "env", "lean", str(source)],
                             cwd=ROOT, env=env, capture_output=True, text=True)
        if run.returncode != 0:
            sys.stderr.write(run.stdout + run.stderr)
            raise SystemExit("abi.py: Lean failed (did you run `lake build`?)")
        return {label: hashlib.sha256((work / f"{label}.abi").read_bytes()).hexdigest()
                for label, _, _ in found}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--check", action="store_true", help="compare with the manifests")
    parser.add_argument("--prelude", type=Path, help="non-module Lean file declaring the targets")
    parser.add_argument("--dump-dir", type=Path, help="keep the ABI texts in this directory")
    args = parser.parse_args(argv)
    found = targets()
    hashes = compute(found, args.prelude, args.dump_dir)
    drift = [label for label, _, recorded in found if hashes[label] != recorded]
    for label, _, recorded in found:
        mark = "" if not args.check else ("  OK" if hashes[label] == recorded else "  DRIFT")
        print(f"{hashes[label]}  {label}{mark}")
    if args.check and drift:
        print(f"ABI CHECK FAILED: {len(drift)} target(s) drifted", file=sys.stderr)
        return 1
    if args.check:
        print("ABI CHECK OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
