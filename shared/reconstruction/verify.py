"""Build Papers 2 and 3 with their supplements and audit their Lean axioms."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent
FORMAL = ROOT / "formal"
REPOSITORY = ROOT.parent.parent
SOURCE_DIRS = (
    FORMAL,
    REPOSITORY / "node-dependent-reconstruction" / "supplements",
    REPOSITORY / "ternary-local-recovery" / "supplements",
)
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def recorded(args, log):
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env.pop("LEAN_SRC_PATH", None)
    with log.open("wb") as stream:
        result = subprocess.run(args, cwd=FORMAL, env=env, stdout=stream, stderr=subprocess.STDOUT)
    if result.returncode:
        raise SystemExit(f"{' '.join(args)} failed (exit {result.returncode}). See {log}")
    return log.read_text(encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--logs", type=Path, default=Path("replay"),
                        help="directory for new replay logs (default: ./replay)")
    logs = parser.parse_args().logs.resolve()
    historical = (ROOT / "verification").resolve()
    if logs == historical or historical in logs.parents:
        parser.error("choose a log directory outside the published verification record")
    logs.mkdir(parents=True, exist_ok=True)
    result_file = logs / "result.txt"
    result_file.write_text("Replay started. A successful result has not been recorded.\n", encoding="utf-8")
    groups = [sorted(directory.glob("*.lean")) for directory in SOURCE_DIRS]
    for directory, group in zip(SOURCE_DIRS, groups):
        if not group:
            raise ValueError(f"No Lean sources found in {directory}")
    sources = [path for group in groups for path in group]
    modules = [p.stem for p in sources]
    if len(set(modules)) != len(modules):
        raise ValueError("Duplicate Lean module names across the project and supplements")
    for p in sources:
        if re.search(r"\b(sorry|admit|sorryAx|axiom|implemented_by|native_decide)\b", p.read_text("utf-8")):
            raise ValueError(f"Unresolved proof or trust annotation in {p.relative_to(REPOSITORY)}")
    print(f"Replay scope: {len(groups[0])} shared, {len(groups[1])} Paper 2, "
          f"{len(groups[2])} Paper 3 modules.", flush=True)
    version = recorded(["lake", "--wfail", "env", "lean", "--version"], logs / "toolchain.txt")
    expected_version = (FORMAL / "lean-toolchain").read_text().strip().split(":v")[-1]
    if f"version {expected_version}," not in version:
        raise ValueError(f"Unexpected toolchain: {version}")
    manifest = json.loads((FORMAL / "lake-manifest.json").read_text(encoding="utf-8"))
    packages_dir = FORMAL / manifest["packagesDir"]
    revisions = []
    for pkg in manifest["packages"]:
        checkout = packages_dir / pkg["name"]
        actual = subprocess.check_output(["git", "-C", str(checkout), "rev-parse", "HEAD"], text=True).strip()
        if actual != pkg["rev"]:
            raise ValueError(f"Unexpected revision for {pkg['name']}")
        if subprocess.check_output(["git", "-C", str(checkout), "status", "--porcelain", "--untracked-files=no"]):
            raise ValueError(f"Locally modified dependency: {pkg['name']}")
        revisions.append(f"{pkg['name']} {actual}")
    (logs / "dependencies.txt").write_text("\n".join(revisions) + "\n", encoding="utf-8")
    mathlib_init = packages_dir / "mathlib" / ".lake" / "build" / "lib" / "lean" / "Mathlib" / "Init.olean"
    if not mathlib_init.is_file():
        print("Fetching the pinned Mathlib cache.", flush=True)
        recorded(["lake", "--wfail", "exe", "cache", "get"], logs / "cache.txt")
    print(f"Building {len(modules)} modules with warnings treated as errors. See {logs / 'build.txt'}", flush=True)
    # Explicit targets also make a missing Lake registration fail at build time.
    recorded(["lake", "--wfail", "build", *(f"+{name}" for name in modules)], logs / "build.txt")
    imports = "".join("import " + m + "\n" for m in modules)
    names_array = ", ".join('"' + m + '"' for m in modules)
    with tempfile.TemporaryDirectory(dir=logs) as tmp:
        inventory = Path(tmp) / "Inventory.lean"
        inventory.write_text("import Lean.Util.CollectAxioms\n" + imports + """
open Lean Elab Command
set_option maxRecDepth 10000
run_cmd
  let env ← getEnv
  let wanted : Array String := #[""" + names_array + """]
  for modName in wanted do
    unless env.header.moduleNames.any (fun n => n.toString == modName) do
      throwError "Missing module from replay: {modName}"
  let mut names : Array Name := #[]
  for (n, info) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let modName := env.header.moduleNames[i.toNat]!
      if wanted.contains modName.toString then
        names := names.push n
        if info matches .axiomInfo _ then
          throwError "Unexpected local axiom: {n}"
        if info matches .thmInfo _ then
          if !n.isInternal then
            liftIO <| IO.println ("AUDIT_DECL " ++ n.toString)
  let (_, result) := ((names.forM Lean.CollectAxioms.collect).run env).run {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  unless result.axioms.all (fun axiomName => allowed.contains axiomName) do
    throwError "Unexpected transitive axioms: {result.axioms}"
""", encoding="utf-8")
        lean = ["lake", "--wfail", "env", "lean", f"--root={tmp}", "-DwarningAsError=true"]
        output = recorded([*lean, str(inventory)], logs / "inventory.txt")
        theorems = sorted(set(re.findall(r"^AUDIT_DECL (\S+)$", output, re.M)))
        if not theorems:
            raise ValueError("No public local theorems found")
        audit = Path(tmp) / "Audit.lean"
        audit.write_text(imports + "".join("#print axioms " + n + "\n" for n in theorems), encoding="utf-8")
        output = recorded([*lean, str(audit)], logs / "axioms.txt")
    reports = {}
    for name, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output):
        reports[name] = {x.strip() for x in axioms.split(",") if x.strip()}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", output):
        reports[name] = set()
    if set(theorems) != set(reports):
        raise ValueError(f"Unmatched declarations: {set(theorems) ^ set(reports)}")
    for name, deps in reports.items():
        if deps - STANDARD:
            raise ValueError(f"Unexpected axioms for {name}: {deps - STANDARD}")
    checked = sources + [FORMAL / n for n in ("lean-toolchain", "lake-manifest.json", "lakefile.toml")]
    (logs / "source-sha256.txt").write_text("".join(
        hashlib.sha256(p.read_bytes()).hexdigest() + "  " + Path(os.path.relpath(p, ROOT)).as_posix() + "\n"
        for p in checked
    ), encoding="utf-8")
    result = (f"Verified {len(sources)} Lean source modules and {len(theorems)} public theorem declarations.\n"
              f"Modules by source: {len(groups[0])} shared, {len(groups[1])} Paper 2, {len(groups[2])} Paper 3.")
    result_file.write_text(result + "\n", encoding="utf-8")
    print(result)


if __name__ == "__main__":
    main()
