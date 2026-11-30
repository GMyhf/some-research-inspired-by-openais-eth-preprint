#!/usr/bin/env python3
"""Prepare only pinned third-party Lean dependencies, then run fresh project replay."""
import argparse, json, os, pathlib, subprocess, sys

MATHLIB = "f897ebcf72cd16f89ab4577d0c826cd14afaafc7"
LEAN = "leanprover/lean4:v4.24.0"
HERE = pathlib.Path(__file__).resolve().parent

def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument("--deps",type=pathlib.Path,required=True,help="Separate folder for the pinned Mathlib checkout")
    a.add_argument("--build",type=pathlib.Path,required=True,help="New or empty project output folder")
    a.add_argument("--jobs",type=int,default=6)
    a.add_argument("--from-source-mathlib",action="store_true",help="Do not fetch Mathlib binary cache")
    a.add_argument("--audit-all",action="store_true",help="Also audit every owned declaration")
    x=a.parse_args()
    env=dict(os.environ)
    env.pop("LEAN_PATH",None);env.pop("LEAN_SRC_PATH",None)
    def run(args,cwd=None,output=False):
        if output:return subprocess.check_output(args,cwd=cwd,env=env,text=True).strip()
        subprocess.run(args,cwd=cwd,env=env,check=True)
    deps=x.deps.resolve()
    if not deps.exists():
        deps.mkdir(parents=True)
        run(["git","init"],deps)
        run(["git","remote","add","origin","https://github.com/leanprover-community/mathlib4.git"],deps)
        run(["git","fetch","--depth","1","origin",MATHLIB],deps)
        run(["git","checkout","--detach","FETCH_HEAD"],deps)
    if run(["git","rev-parse","HEAD"],deps,True)!=MATHLIB:
        a.error("wrong Mathlib commit")
    expected=json.loads((HERE/"mathlib-lake-manifest.json").read_text(encoding="utf-8"))
    current=json.loads((deps/"lake-manifest.json").read_text(encoding="utf-8"))
    pin=lambda z: {(e["name"],e["rev"],e["url"]) for e in z["packages"]}
    if pin(expected)!=pin(current):a.error("Mathlib dependency lock mismatch")
    if run(["git","status","--porcelain","--untracked-files=no"],deps,True):
        a.error("pinned Mathlib checkout contains tracked modifications")
    lake=["elan","run",LEAN,"lake"]
    if x.from_source_mathlib:
        run(lake+["--no-cache","build","Mathlib"],deps)
    else:
        run(lake+["exe","cache","get"],deps)
    libs=[deps/".lake"/"build"/"lib"/"lean"]
    for name,rev,url in sorted(pin(current)):
        d=deps/".lake"/"packages"/name
        if run(["git","rev-parse","HEAD"],d,True)!=rev or run(["git","status","--porcelain","--untracked-files=no"],d,True):
            a.error("package checkout differs from pin: "+name)
        lib=d/".lake"/"build"/"lib"/"lean"
        if lib.is_dir():libs.append(lib)
    # elan chooses the already-verified toolchain locally; no inherited project objects.
    tool=run(["elan","which","lean"],deps,True)
    cmd=[sys.executable,str(HERE/"replay.py"),"--build",str(x.build.resolve()),"--lean",tool,"--jobs",str(x.jobs)]
    for lib in libs:cmd+=["--external",str(lib)]
    run(cmd,HERE)
    if x.audit_all:
        cmd=[sys.executable,str(HERE/"audit_all.py"),"--build",str(x.build.resolve()),"--lean",tool]
        for lib in libs:cmd+=["--external",str(lib)]
        run(cmd,HERE)

if __name__=="__main__":main()