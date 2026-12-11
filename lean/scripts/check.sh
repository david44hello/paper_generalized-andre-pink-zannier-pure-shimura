#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
set -eu -o pipefail
cd "$(dirname "$0")/.."
sha256sum -c FROZEN_STATEMENTS_SHA256SUMS
python3 - <<'PY'
from pathlib import Path
import json
import re

config = json.loads(Path("comparator.json").read_text())
targets = config["theorem_names"]
assert targets and len(set(targets)) == len(targets)
assert set(config["permitted_axioms"]) == {"propext", "Classical.choice", "Quot.sound"}
challenge = Path("RegistryChallenge.lean").read_text()
assert len(re.findall(r"^  sorry$", challenge, re.M)) == len(targets)
assert not re.search(r"^(?:public )?import (?!Mathlib\.)", challenge, re.M)
for p in [*Path("APZ").rglob("*.lean"), Path("RegistrySolution.lean")]:
    s = p.read_text()
    assert not re.search(r"\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern)\b", s), p
    if "UNREFEREED" not in p.parts:
        assert not re.search(r"^(?:public )?import APZ\.UNREFEREED", s, re.M), p
PY
lake env lean --version
lake build RegistrySolution RegistryChallenge APZ.UNREFEREED.OptimalLifts APZ.UNREFEREED.WeightTransfer
report=$(lake env lean -j1 PrintAxioms.lean)
printf '%s\n' "$report"
python3 - "$report" <<'PY'
from pathlib import Path
import json
import re
import sys

expected = re.findall(r"^#print axioms (\S+)$", Path("PrintAxioms.lean").read_text(), re.M)
targets = set(json.loads(Path("comparator.json").read_text())["theorem_names"])
reported = {}
for name, used in re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", sys.argv[1]):
    reported[name] = {a.strip() for a in used.split(",") if a.strip()}
allowed = {"propext", "Classical.choice", "Quot.sound"}
if (len(expected) != len(set(expected)) or set(expected) != set(reported)
        or not targets <= set(expected) or any(a - allowed for a in reported.values())):
    raise SystemExit("Axiom report failed the coverage or dependency check.")
print(f"Verified {len(reported)} axiom reports, including {len(targets)} comparator targets.")
PY
