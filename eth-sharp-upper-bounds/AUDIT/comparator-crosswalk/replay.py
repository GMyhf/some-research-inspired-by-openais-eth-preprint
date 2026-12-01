"""Rebuild the standalone comparator crosswalk into a fresh object directory."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

MODULES = ["ActualGetD24","ActualTape24","PrimitiveTrimFixture24","VisitedTrimFixture24","CountWordFixture24","ComparatorBinaryFixture24","ComparatorCNFSpec","ComparatorInputBridge","ComparatorInputOrder","ComparatorInputEndpoint","MachineCrosswalk","NativeRunBridge","FileCallMiddle","FileCallHalt","InputSetup","NativeInputSetup","OutputFinish","CrosswalkCountWord","CrosswalkResources","CrosswalkTime","CrosswalkNumeric","CrosswalkStitch","CrosswalkLayout","CrosswalkFull","CrosswalkComparator","CombinedAudit"]
STANDARD = {"propext", "Quot.sound", "Classical.choice"}
LEAN_COMMIT = "797c613eb9b6d4ec95db23e3e00af9ac6657f24b"
UPSTREAM = "3344da59991ed94f9ba711217b29c1d760badfa6"

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", required=True, type=Path)
    p.add_argument("--paper-build", required=True, type=Path,
                   help="ETH standalone rebuild's already checked obj directory")
    p.add_argument("--external", required=True, action="append", type=Path,
                   help="Pinned Mathlib and other external library object roots")
    p.add_argument("--build", required=True, type=Path)
    a = p.parse_args()
    src = Path(__file__).resolve().parent / "src"
    lean = a.lean.resolve(strict=True)
    paper = a.paper_build.resolve(strict=True)
    ext = [x.resolve(strict=True) for x in a.external]
    version = subprocess.check_output([str(lean), "--version"], text=True).strip()
    if LEAN_COMMIT not in version:
        raise SystemExit("This compatibility replay requires the pinned Lean 4.24.0")
    if not (paper / "T2FullyNativeBoth.olean").is_file():
        raise SystemExit("--paper-build does not point to an ETH standalone object tree")
    out = a.build.resolve()
    out.mkdir(parents=True, exist_ok=False)
    obj = out / "obj"
    logs = out / "logs"
    obj.mkdir()
    logs.mkdir()
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join(str(x) for x in [obj, paper, *ext])
    rows = []
    for mod in MODULES:
        raw = src / (mod + ".lean")
        compiled = obj / (mod + ".olean")
        log = logs / (mod + ".log")
        with log.open("wb") as f:
            run = subprocess.run([str(lean), "-j1", "-DwarningAsError=true",
                                  "-o", str(compiled), raw.name],
                                 cwd=src, env=env, stdout=f, stderr=subprocess.STDOUT)
        text = log.read_text(encoding="utf-8", errors="replace")
        if run.returncode or re.search(r"sorryAx|(?:warning|error):", text):
            raise SystemExit(f"FAILED {mod}\n{text}")
        for axioms in re.findall(r"depends on axioms: \[([^\]]*)\]", text):
            if not set(axioms.split(", ")).issubset(STANDARD):
                raise SystemExit(f"Unexpected axioms in {mod}: {axioms}")
        if mod == "CombinedAudit" and "FULL modules=" not in text:
            raise SystemExit("Expected exhaustive declaration audit is missing")
        rows.append(dict(module=mod, source=digest(raw), object=digest(compiled),
                         log=digest(log)))
        print("PASS", mod, flush=True)
    (out / "receipt.json").write_text(json.dumps(dict(
        status="pass", lean=version, upstream=UPSTREAM,
        scope="fresh compatibility crosswalk, reusing checked standalone and external dependencies",
        modules=rows), indent=2) + "\n", encoding="utf-8")
    print(digest(out / "receipt.json"))

if __name__ == "__main__":
    main()
