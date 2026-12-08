#!/usr/bin/env python3
"""Fail-closed check of the frozen StationaryKFP statement surface.

1. Runs the frozen-anchor guard `scripts/check_frozen_anchors.py` (copied from the
   lean-orchestrator skill of LeanAutoformalizationSkills, with the one seal-pattern patch of
   ruling R7; see `scripts/README.md`) on `frozen-manifest.json`. It checks the frozen bytes
   outside each proof region, the single authorized `by sorry` of every DRAFT_SORRY anchor, the
   seal text of every SEALED anchor, the registered providers, the import quarantine, and that no
   project Lean file has any other `sorry`, `admit`, `axiom` or `constant`.
2. Checks `frozen-definitions.json`: the bytes of `StationaryKFP/Defs.lean`, its exact list of
   public declarations, that it imports no project module, and that every frozen anchor imports it
   and cites the same source revision.
3. Checks the source pin: at the pinned revision the manuscript has the recorded SHA-256, every
   recorded label sits on its recorded line, every cited range lies inside the manuscript, and the
   label of each frozen theorem lies inside that theorem's range.
4. With `--abi`, first runs the preflight of `scripts/check_seals.py` (ruling R7: the pinned
   build configuration, the toolchain and package trees, and the lint) before any Lake process
   starts, then recomputes the elaborated ABI hashes with `scripts/abi.py`, which runs the
   pinned toolchain's `lake env lean`, then runs `scripts/check_seals.py`, preflight included
   (run `lake build` first).

The checker never updates a manifest: a changed frozen declaration needs an author-approved
successor entry. Run it with `python3 -I`; it loads the other scripts from their source.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
import types
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
SCRIPTS = Path(__file__).resolve().parent
DEFINITION_KEYS = {"schema_version", "manifest_state", "author_approval", "source", "contract",
                   "path", "full_file_sha256", "abi_sha256", "exports"}
SOURCE_KEYS = {"repository", "path", "revision", "sha256", "labels"}
RANGE = re.compile(r"(?P<path>[^:]+):(?P<spans>\d+(?:-\d+)?(?:,\d+(?:-\d+)?)*)")


def load(name: str, path: Path) -> Any:
    """Load a module from its source text, never from cached bytecode."""
    module = types.ModuleType(name)
    module.__file__ = str(path)
    sys.modules[name] = module
    exec(compile(path.read_text(encoding="utf-8"), str(path), "exec"), module.__dict__)
    return module


def spans(value: Any, source_path: str, label: str, errors: list[str]) -> list[tuple[int, int]]:
    """The line spans of a range such as `paper.tex:10-20,30-31`."""
    match = RANGE.fullmatch(value) if isinstance(value, str) else None
    if match is None or match["path"] != source_path:
        errors.append(f"{label}: source range must have the form {source_path}:a-b[,c-d...]")
        return []
    found = []
    for part in match["spans"].split(","):
        first, _, last = part.partition("-")
        found.append((int(first), int(last or first)))
    return found


def check_definitions(guard: Any, manifest: dict, definitions: Any) -> list[str]:
    if not isinstance(definitions, dict) or set(definitions) != DEFINITION_KEYS:
        return ["frozen-definitions.json: missing or unauthorized top-level fields"]
    errors = []
    if definitions["schema_version"] != 1 or definitions["manifest_state"] != "AUTHOR_APPROVED":
        errors.append("frozen-definitions.json: unsupported schema_version or manifest_state")
    path = ROOT / definitions["path"]
    if not path.is_file():
        return errors + [f"frozen-definitions.json: missing {definitions['path']}"]
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != definitions["full_file_sha256"]:
        errors.append(f"{definitions['path']}: whole-file hash drift")
    declarations = guard.declarations(raw.decode("utf-8"))
    declared = [(export, kind) for _modifier, kind, _name, export in declarations]
    recorded = [(entry.get("export"), entry.get("kind")) for entry in definitions["exports"]]
    if declared != recorded:
        errors.append(f"{definitions['path']}: declarations differ from the recorded exports")
    for modifier, _kind, _name, export in declarations:
        if modifier is not None:
            errors.append(f"{definitions['path']}: {export} is {modifier}")
    module = guard.module_name(path)
    _modules, graph = guard.project_module_graph()
    if graph.get(module):
        errors.append(f"{definitions['path']}: imports project modules {sorted(graph[module])}")
    for anchor in manifest.get("anchors", []):
        frozen = ROOT / anchor.get("path", "")
        if frozen.is_file() and module not in guard.imports(frozen):
            errors.append(f"{anchor.get('id')}: frozen file does not import {module}")
        if anchor.get("source", {}).get("revision") != definitions["source"].get("revision"):
            errors.append(f"{anchor.get('id')}: source revision differs from the definitions pin")
    return errors


def check_source(manifest: dict, definitions: dict, repo: Path | None) -> list[str]:
    source = definitions.get("source")
    if not isinstance(source, dict) or set(source) != SOURCE_KEYS:
        return ["frozen-definitions.json: source needs exactly " + ", ".join(sorted(SOURCE_KEYS))]
    checkout = (repo or ROOT / source["repository"]).resolve()
    try:
        raw = subprocess.run(["git", "-C", str(checkout), "show",
                              f"{source['revision']}:{source['path']}"],
                             check=True, capture_output=True).stdout
    except (OSError, subprocess.CalledProcessError) as exc:
        return [f"source: cannot read {source['path']} at {source['revision']} in {checkout} "
                f"({exc}); pass --source-repo or --skip-source"]
    errors = []
    if hashlib.sha256(raw).hexdigest() != source["sha256"]:
        errors.append("source: the manuscript at the pinned revision has a different SHA-256")
    lines = raw.decode("utf-8").split("\n")
    for label, line in source["labels"].items():
        if not (isinstance(line, int) and 1 <= line <= len(lines)
                and f"\\label{{{label}}}" in lines[line - 1]):
            errors.append(f"source: \\label{{{label}}} is not on line {line}")
    cited = [(anchor.get("id"), anchor.get("source", {}).get("range"),
              anchor.get("contract", {}).get("id")) for anchor in manifest.get("anchors", [])]
    cited += [(entry.get("export"), entry.get("source"), None)
              for entry in definitions["exports"]]
    for label, value, contract in cited:
        found = spans(value, source["path"], label, errors)
        if any(not 1 <= first <= last <= len(lines) for first, last in found):
            errors.append(f"{label}: source range {value} lies outside the manuscript")
        if contract in source["labels"]:
            line = source["labels"][contract]
            if not any(first <= line <= last for first, last in found):
                errors.append(f"{label}: \\label{{{contract}}} (line {line}) is outside {value}")
    return errors


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--source-repo", type=Path,
                        help="manuscript checkout (default: the repository path in the pin)")
    parser.add_argument("--skip-source", action="store_true",
                        help="skip the source pin when no manuscript checkout is available")
    parser.add_argument("--abi", action="store_true",
                        help="also recompute the elaborated ABI hashes (needs `lake build`)")
    args = parser.parse_args(argv)
    guard_module = load("check_frozen_anchors", SCRIPTS / "check_frozen_anchors.py")
    manifest = json.loads((ROOT / "frozen-manifest.json").read_text(encoding="utf-8"))
    definitions = json.loads((ROOT / "frozen-definitions.json").read_text(encoding="utf-8"))
    guard = guard_module.Guard(ROOT)
    guard.check(manifest)
    errors = list(guard.errors) + check_definitions(guard, manifest, definitions)
    if args.skip_source:
        print("note: source pin not checked (--skip-source)")
    elif isinstance(definitions, dict):
        errors += check_source(manifest, definitions, args.source_repo)
    if errors:
        print("FROZEN SURFACE CHECK FAILED:", file=sys.stderr)
        for error in errors:
            print(f"- {error}", file=sys.stderr)
        return 1
    print(f"FROZEN SURFACE CHECK OK: {len(manifest['anchors'])} theorem anchors, "
          f"{len(definitions['exports'])} definitions")
    if args.abi:
        # The seal preflight runs before `abi.py` starts Lake. Then every lakefile that Lake
        # runs is pinned, and the lint has excluded code that runs when Lean imports a module.
        seals = load("check_seals", SCRIPTS / "check_seals.py")
        preflight = seals.preflight()
        if preflight:
            print("SEAL PREFLIGHT FAILED:", file=sys.stderr)
            for error in preflight:
                print(f"- {error}", file=sys.stderr)
            return 1
        abi_status = load("abi", SCRIPTS / "abi.py").main(["--check"])
        return abi_status or seals.main([])
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
