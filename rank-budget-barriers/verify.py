"""Verify the pinned build and audit all stored declarations of its owned sources."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent
FORMAL = ROOT / "formal"
EVIDENCE = ROOT / "verification"
LEAN_VERSION = "4.24.0"
LEAN_COMMIT = "797c613eb9b6d4ec95db23e3e00af9ac6657f24b"
SOURCE_MANIFESTS = ("modules.sha256", "current-section-modules.sha256")


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def pinned_sources(formal, evidence):
    """Return module names from the exact union of both source manifests."""
    expected = {}
    for name in SOURCE_MANIFESTS:
        for number, line in enumerate((evidence / name).read_text(encoding="ascii").splitlines(), 1):
            match = re.fullmatch(r"([0-9a-f]{64})  ([A-Za-z_][A-Za-z_0-9]*\.lean)", line)
            if not match:
                raise ValueError(f"Invalid source record in {name}:{number}")
            sha, file = match.groups()
            if file in expected:
                raise ValueError(f"Duplicate source record for {file}")
            expected[file] = sha
    actual = {}
    for directory, dirs, files in os.walk(formal):
        dirs[:] = [name for name in dirs if name not in {".lake", ".git"}]
        for file in files:
            if file.endswith(".lean"):
                source = Path(directory) / file
                actual[source.relative_to(formal).as_posix()] = digest(source)
    if not expected or actual != expected:
        missing = sorted(expected.keys() - actual.keys())
        extra = sorted(actual.keys() - expected.keys())
        changed = sorted(x for x in expected.keys() & actual.keys() if actual[x] != expected[x])
        raise ValueError(f"Source inventory changed: missing={missing} extra={extra} different={changed}")
    return tuple(Path(file).stem for file in sorted(expected))


def verify_dependencies(formal, evidence, env):
    pins = json.loads((evidence / "dependency-pins.json").read_text(encoding="utf-8"))
    observed = {pin["name"]: pin["pin"] for pin in pins}
    lake_manifest = json.loads((formal / "lake-manifest.json").read_text(encoding="utf-8"))
    locked = {p["name"]: p["rev"] for p in lake_manifest["packages"]}
    if observed != locked or len(observed) != len(pins):
        raise ValueError("Dependency pins do not match the Lake lockfile")
    for name, rev in observed.items():
        dep = formal / ".lake" / "packages" / name
        command = ["git", "-C", str(dep)]
        actual = subprocess.check_output(command + ["rev-parse", "HEAD"], text=True, env=env).strip()
        dirty = subprocess.check_output(
            command + ["status", "--porcelain", "--untracked-files=no"], text=True, env=env
        ).strip()
        if actual != rev or dirty:
            raise ValueError(f"Dependency differs from recorded checkout: {name}")


def render_audit(template, modules):
    if template.count("@OWNED_NAMES@") != 1:
        raise ValueError("Invalid audit template")
    imports = "import Lean.Elab.Command\nimport Lean.Util.FoldConsts\n" + "".join(f"import {name}\n" for name in modules)
    targets = ", ".join(json.dumps(name) for name in modules)
    return imports + "\n" + template.replace("@OWNED_NAMES@", targets)


def run_current_audit(lean_command, tool_cwd, evidence, modules, logs, env):
    audit = logs / "AllModulesCurrent.lean"
    template = (evidence / "CurrentAudit.lean.in").read_text(encoding="utf-8")
    audit.write_bytes(render_audit(template, modules).encode("utf-8"))
    command = [*lean_command, "-j1", "-s65536", "-DwarningAsError=true", f"--root={logs}", str(audit)]
    with (logs / "current-audit.log").open("wb") as stream:
        result = subprocess.run(command, cwd=tool_cwd, env={**env, "P5_AUDIT_OUTPUT": str(logs)},
                                stdout=stream, stderr=subprocess.STDOUT)
    if result.returncode:
        report = (logs / "current-audit.log").read_text(encoding="utf-8", errors="replace")
        print("\n".join(report.splitlines()[-20:]), file=sys.stderr)
        result.check_returncode()
    summary = (logs / "summary.txt").read_text(encoding="utf-8").strip()
    if not summary.startswith(f"P5_CURRENT_AUDIT modules={len(modules)} "):
        raise ValueError("Audit did not report the complete owned source set")
    print(summary, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--logs", type=Path, help="Keep audit reports in a new or empty directory")
    args = parser.parse_args()
    env = dict(os.environ)
    env.pop("LEAN_PATH", None)
    env.pop("LEAN_SRC_PATH", None)
    env["GIT_OPTIONAL_LOCKS"] = "0"
    source_pins = tuple(digest(EVIDENCE / file) for file in SOURCE_MANIFESTS)
    modules = pinned_sources(FORMAL, EVIDENCE)
    verify_dependencies(FORMAL, EVIDENCE, env)
    lean_command = ["lake", "env", "lean"]
    version = subprocess.check_output([*lean_command, "--version"], cwd=FORMAL, env=env, text=True)
    if f"version {LEAN_VERSION}," not in version or LEAN_COMMIT not in version:
        raise ValueError(f"Unexpected toolchain: {version.strip()}")
    subprocess.run(["lake", "build"], cwd=FORMAL, env=env, check=True)
    if (source_pins != tuple(digest(EVIDENCE / file) for file in SOURCE_MANIFESTS)
            or pinned_sources(FORMAL, EVIDENCE) != modules):
        raise ValueError("Source files changed during the build")
    with tempfile.TemporaryDirectory(prefix="rank-budget-audit-") as tmp:
        logs = args.logs.resolve() if args.logs else Path(tmp)
        logs.mkdir(parents=True, exist_ok=True)
        if any(logs.iterdir()):
            raise ValueError(f"Expected an empty audit log directory: {logs}")
        if args.logs:
            print(f"Audit reports: {logs}", flush=True)
        run_current_audit(lean_command, FORMAL, EVIDENCE, modules, logs, env)
    subprocess.run([*lean_command, f"--root={EVIDENCE}", "-DwarningAsError=true",
                    str(EVIDENCE / "UnclonedPrecision.lean")],
                   cwd=FORMAL, env=env, check=True)


if __name__ == "__main__":
    main()
