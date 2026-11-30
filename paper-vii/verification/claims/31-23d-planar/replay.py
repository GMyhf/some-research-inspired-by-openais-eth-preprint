#!/usr/bin/env python3
"""Re-elaborate every task-06 module in a fresh directory and audit its declarations."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time


PACKAGE = Path(__file__).resolve().parent
WORKSPACE = PACKAGE.parent.parent
MODULES = ("ForcedClosingArc", "PlanarHamiltonianEndpoints", "PlanarOddEndpoint", "PlanarEndpointExamples")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
AUDIT = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)")


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True, help="empty directory for new objects and evidence")
    parser.add_argument("--environment", type=Path, default=WORKSPACE / "verification/environment.json")
    parser.add_argument("--baseline-objects", type=Path, default=WORKSPACE / "verification/dev/lib")
    parser.add_argument("--lean", help="override the compiler in the environment record")
    parser.add_argument("--mathlib-path", help="override the compiled Mathlib search path")
    parser.add_argument("--resume-checked", type=Path, help="verify an interrupted run's checkpoint before continuing it")
    args = parser.parse_args()
    config = json.loads(args.environment.read_text()) if args.environment.exists() else {}
    compiler = args.lean or config.get("lean") or shutil.which("lean")
    mathlib = args.mathlib_path or config.get("lean_path") or os.environ.get("LEAN_PATH")
    if not compiler or not mathlib or not args.baseline_objects.is_dir():
        parser.error("supply Lean 4.24.0, its Mathlib path and the compiled frozen CP131 directory")
    version = subprocess.check_output([compiler, "--version"], text=True).strip()
    if "(version 4.24.0," not in version:
        parser.error("CP131 requires Lean 4.24.0")
    build = args.out.resolve()
    checkpoint = json.loads(args.resume_checked.read_text()) if args.resume_checked else None
    if checkpoint and checkpoint.get("mathlib_commit") != config.get("mathlib_commit"):
        parser.error("the checkpoint uses a different Mathlib revision")
    prior = checkpoint["records"] if checkpoint else {}
    if set(prior) != set(MODULES[:len(prior)]):
        parser.error("the checkpoint must contain an initial segment of the module order")
    if not checkpoint and build.exists() and any(build.iterdir()):
        parser.error("--out must be empty or new")
    objects = build / "lib"
    logs = build / "logs"
    (objects / "CP131").mkdir(parents=True, exist_ok=bool(checkpoint))
    logs.mkdir(exist_ok=bool(checkpoint))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(objects), str(args.baseline_objects.resolve()), mathlib]))
    records = []
    for mod in MODULES:
        src = PACKAGE / "CP131" / (mod + ".lean")
        code = src.read_text()
        obj = objects / "CP131" / (mod + ".olean")
        dependencies = {}
        for imported in re.findall(r"^import ([\w.]+)$", code, re.M):
            if imported.startswith("Mathlib."):
                continue
            parent = objects if imported.startswith("CP131.") else args.baseline_objects
            dep = parent.joinpath(*imported.split(".")).with_suffix(".olean")
            dependencies[imported] = sha(dep)
        cmd = [compiler, "-DwarningAsError=true", "--root=" + str(PACKAGE), "-o", str(obj), str(src)]
        log = logs / (mod + ".log")
        elapsed = None
        if mod in prior:
            observed = {"source_sha256": sha(src), "object_sha256": sha(obj), "log_sha256": sha(log), "imports": dependencies}
            if observed != prior[mod]:
                raise SystemExit("source, object, log or import hash differs from the checkpoint for " + mod)
            output = log.read_text()
        else:
            started = time.monotonic()
            p = subprocess.run(cmd, cwd=PACKAGE, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            elapsed = round(time.monotonic() - started, 3)
            output = p.stdout
            log.write_text(output)
            if p.returncode:
                print(output, end="", file=sys.stderr)
                raise SystemExit(p.returncode)
        names = re.findall(r"^#print axioms ([\w.]+)$", code, re.M)
        audited = {n: sorted(s.strip() for s in ax.split(",") if s.strip()) for n, ax in AUDIT.findall(output)}
        if set(names) != set(audited) or any(set(values) - ALLOWED for values in audited.values()):
            raise SystemExit("unexpected or missing axiom audit in " + str(log))
        records.append({"module": "CP131." + mod, "source_sha256": sha(src), "object_sha256": sha(obj),
                        "log_sha256": sha(log), "imports": dependencies, "audited": audited,
                        "exit_code": 0, "elapsed_seconds": elapsed, "from_prior_stage": mod in prior,
                        "command": cmd})
        print(f"PASS CP131.{mod} ({len(audited)} declarations)", flush=True)
    result = {"lean_version": version, "mathlib_commit": config.get("mathlib_commit"),
              "mathlib_manifest_sha256": config.get("manifest_sha256"), "fresh_task_modules": len(records),
              "frozen_dependencies": "compiled inputs", "records": records}
    if args.resume_checked:
        result["checkpoint_sha256"] = sha(args.resume_checked)
    (build / "receipt.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
