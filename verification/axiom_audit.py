#!/usr/bin/env python3
"""Axiom audit for one Lake package of this repository.

Usage: python3 verification/axiom_audit.py "section 2"

The package must already be built. The script reads the names of the package's Lean libraries
from its lakefile, then runs Lean (through `lake env`) on a short file that imports those
libraries and collects the axioms of every declaration in their modules: public declarations
and private ones. Compiler-generated auxiliary declarations are reached through the declarations
that use them. The audit fails if a declaration depends on an axiom other than `propext`,
`Classical.choice` and `Quot.sound`; in particular it fails on `sorryAx`. It also fails if it
finds no declaration at all, so that a wrong library name cannot pass.
"""

from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

ALLOWED = ("propext", "Classical.choice", "Quot.sound")

AUDIT = r"""
open Lean Elab Command

/-- Check the axioms of every declaration whose module lies under one of the given roots. -/
elab "#axiom_audit" roots:ident+ : command => do
  let env ← getEnv
  let roots := roots.map (·.getId)
  let allowed : List Name := [ALLOWED]
  let mut checked : Nat := 0
  let mut bad : Array (Name × List Name) := #[]
  for (n, _) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless roots.contains mod.getRoot do continue
    if n.isInternal && !isPrivateName n then continue
    checked := checked + 1
    let axs ← liftCoreM <| collectAxioms n
    let extra := axs.toList.filter (fun a => !allowed.contains a)
    unless extra.isEmpty do bad := bad.push (n, extra)
  if checked == 0 then
    logError m!"axiom audit: no declarations found under {roots}"
  else if bad.isEmpty then
    logInfo m!"axiom audit: checked {checked} declarations under {roots}; \
      none uses an axiom beyond propext, Classical.choice and Quot.sound"
  else
    for (n, e) in bad.qsort (fun a b => a.1.toString < b.1.toString) do
      logError m!"{n} depends on {e}"
    logError m!"axiom audit: {bad.size} of {checked} declarations under {roots} \
      use other axioms"
"""


def library_names(package: Path) -> list[str]:
    """The `lean_lib` names declared in the package's lakefile."""
    toml = package / "lakefile.toml"
    lean = package / "lakefile.lean"
    names: list[str] = []
    if toml.is_file():
        in_lib = False
        for line in toml.read_text(encoding="utf-8").splitlines():
            stripped = line.strip()
            if stripped.startswith("["):
                in_lib = stripped == "[[lean_lib]]"
                continue
            match = re.fullmatch(r'name\s*=\s*"([^"]+)"', stripped)
            if in_lib and match:
                names.append(match.group(1))
                in_lib = False
    elif lean.is_file():
        text = lean.read_text(encoding="utf-8")
        names = re.findall(r"^\s*lean_lib\s+«?([A-Za-z_][\w.]*)»?", text, flags=re.M)
    else:
        raise SystemExit(f"{package}: no lakefile.toml or lakefile.lean")
    if not names:
        raise SystemExit(f"{package}: the lakefile declares no lean_lib")
    return names


def main() -> int:
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    package = Path(sys.argv[1])
    libraries = library_names(package)
    allowed = ", ".join(f"``{name}" for name in ALLOWED)
    source = "\n".join(
        ["import Lean", *(f"import {lib}" for lib in libraries)]
        + [AUDIT.replace("ALLOWED", allowed), f"#axiom_audit {' '.join(libraries)}", ""]
    )
    print(f"Axiom audit of {package} ({', '.join(libraries)})", flush=True)
    result = subprocess.run(
        ["lake", "env", "lean", "--stdin"], cwd=package, input=source, text=True
    )
    return result.returncode


if __name__ == "__main__":
    sys.exit(main())
