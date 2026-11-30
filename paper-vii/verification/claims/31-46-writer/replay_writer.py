from pathlib import Path
import hashlib
import os
import json
import subprocess
import shutil
import re

local = Path(__file__).resolve().parent
project = local.parents[1]
shared = local.parent / "replay-task04"
tools = project / "deps" / "lean-4.24.0-linux" / "bin"
env = dict(os.environ)
cache = project / "deps" / "mathlib4"
ext = sorted(p for p in cache.rglob("lean") if p.is_dir() and str(p).endswith("/.lake/build/lib/lean"))
env["LEAN_PATH"] = ":".join(map(str, [local / "obj", shared / "obj", local.parent / "PeakTrace" / "obj"] + ext))
plan = json.loads((shared / "plan.json").read_text())["project"]
receipts = local / "writer-logs"
receipts.mkdir(exist_ok=True)
seen = set()
def sync_shared():
    for artifact in (shared/"obj").rglob("*"):
        if not artifact.is_file():
            continue
        dest = local/"obj"/artifact.relative_to(shared/"obj")
        dest.parent.mkdir(parents=True,exist_ok=True)
        if not dest.exists() and not dest.is_symlink():
            dest.symlink_to(artifact)

sync_shared()

def build_file(mod, src):
    if shutil.disk_usage(project).free < 2*1024**3:
        raise SystemExit("Low disk")
    if re.search(r"FAIL [1-9]", (shared/"run.log").read_text()):
        raise SystemExit("Shared failure")
    out = local / "obj" / Path(*mod.split(".")).with_suffix(".olean")
    out.parent.mkdir(parents=True, exist_ok=True)
    if out.is_symlink():
        return
    with (receipts / (mod+".log")).open("wb") as log:
        s = subprocess.run([tools / "lean", "-DwarningAsError=true", "-o", out, src],
                           cwd=project, env=env, stdout=log, stderr=subprocess.STDOUT)
    if s.returncode:
        (receipts / (mod+".fail")).write_text(str(s.returncode))
        raise SystemExit(f"Error {mod}")
    print(mod, hashlib.sha256(src.read_bytes()).hexdigest(),
          hashlib.sha256(out.read_bytes()).hexdigest(), flush=True)

def build(mod):
    if mod in seen or mod not in plan:
        return
    seen.add(mod)
    rel = Path(*mod.split(".")).with_suffix(".olean")
    if (shared/"obj"/rel).is_file():
        sync_shared()
        return
    item = plan[mod]
    for child in item["imports"]:
        build(child)
    if (shared/"obj"/rel).is_file():
        sync_shared()
        return
    if (local/"obj"/rel).is_file() and not (receipts/(mod+".fail")).exists():
        return
    src = project / item["source"]
    if hashlib.sha256(src.read_bytes()).hexdigest() != item["sha256"]:
        raise SystemExit(f"Source changed: {mod}")
    build_file(mod, src)
    
build("Paper7.WordMultiTapeMachine")
build("Paper7.FinitePrecisionPromiseStages")
for mod in ["PeakWriterArithmetic", "NativePeakWriter", "NativeBitCopy", "PeakProgramObstruction", "NativeWriterJoin"]:
    build_file(mod, local / (mod+".lean"))
