#!/usr/bin/env python3
"""Compile the pinned project source closure from an empty object directory."""
import argparse, concurrent.futures as cf, hashlib, json, os, pathlib, re, subprocess, sys, time

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
TOOLCHAIN = "797c613eb9b6d4ec95db23e3e00af9ac6657f24b"
ROOTS = ("SharpFixedDensityEndpoint", "T2FullyNativeBoth")
EXTERNAL = {"Mathlib","Lean","Std","Init","Aesop","Batteries","Qq","ProofWidgets","Plausible","ImportGraph","LeanSearchClient","Cli"}

def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source",type=pathlib.Path,default=pathlib.Path(__file__).resolve().parent/"src")
    p.add_argument("--lock",type=pathlib.Path,default=pathlib.Path(__file__).resolve().parent/"source-lock.json")
    p.add_argument("--build",type=pathlib.Path,required=True)
    p.add_argument("--lean",default="lean")
    p.add_argument("--external",type=pathlib.Path,action="append",default=[],help="Pinned Lean/Mathlib package library root; never project objects.")
    p.add_argument("--jobs",type=int,default=6)
    args=p.parse_args()
    if args.jobs<1:p.error("--jobs must be positive")
    src=args.source.resolve(); dest=args.build.resolve(); ext=[x.resolve() for x in args.external]
    if any(not x.is_dir() for x in ext):p.error("external root not found")
    if any((x/"Paper7").exists() or any((x/(m+".olean")).exists() for m in ROOTS) for x in ext):
        p.error("external library must not contain Paper7 or target project objects")
    version=subprocess.check_output([args.lean,"--version"],text=True).strip()
    if TOOLCHAIN not in version or "4.24.0" not in version:p.error("need the pinned Lean 4.24.0 executable")
    lock=json.loads(args.lock.read_text(encoding="utf-8"))
    modules=lock["modules"]
    if lock.get("unresolved"): p.error("source closure is incomplete: "+", ".join(sorted(lock["unresolved"])))
    active=set()
    def visit(m,stack):
        if m in stack: raise ValueError("import cycle: "+str(stack+[m]))
        if m in active: return
        if m not in modules: raise ValueError("unavailable import: "+m)
        for d in modules[m]["imports"]:
            if d.split(".",1)[0] not in EXTERNAL: visit(d,stack+[m])
        active.add(m)
    for m in ROOTS:visit(m,[])
    by={}
    for m in sorted(active):
        pr=pathlib.Path(*m.split(".")).with_suffix(".lean")
        f=src/pr
        if not f.is_file() or sha(f)!=modules[m]["sha256"]: raise ValueError("source hash mismatch: "+m)
        by[m]=(f,pr)
    if dest.exists() and (not dest.is_dir() or any(dest.iterdir())):p.error("the build directory must be empty")
    dest.mkdir(parents=True,exist_ok=True); obj=dest/"obj";logs=dest/"logs";obj.mkdir();logs.mkdir()
    env=dict(os.environ);env.pop("LEAN_SRC_PATH",None);env.pop("LEAN_PATH",None)
    env["LEAN_PATH"]=os.pathsep.join(map(str,[obj]+ext))
    deps={m:set(modules[m]["imports"]) & active for m in active}
    reverse={m:[] for m in active}
    for m,ds in deps.items():
        for d in ds:reverse[d].append(m)
    ready=sorted(m for m in active if not deps[m]); done={}; failed=set()
    def compile_(m):
        f,rel=by[m];o=(obj/rel).with_suffix(".olean");o.parent.mkdir(parents=True,exist_ok=True)
        log=logs/(m+".log");start=time.monotonic()
        with log.open("wb") as fd:
            p=subprocess.run([args.lean,"-j1","-s65536","-DwarningAsError=true","--root="+str(src),"-o",str(o),str(f)],
                            cwd=src,env=env,stdout=fd,stderr=subprocess.STDOUT)
        success=p.returncode==0 and o.is_file()
        return {"status":"PASS" if success else "FAIL","module":m,"source_sha256":modules[m]["sha256"],
                "object_sha256":sha(o) if success else None,"log_sha256":sha(log),"seconds":round(time.monotonic()-start,3)}
    with (dest/"results.jsonl").open("w",encoding="utf-8") as report, cf.ThreadPoolExecutor(args.jobs) as pool:
        pending={}
        while ready or pending:
            while ready and len(pending)<args.jobs:
                m=ready.pop();pending[pool.submit(compile_,m)]=m
            if not pending:break
            finished,_=cf.wait(pending,return_when=cf.FIRST_COMPLETED)
            for f in finished:
                m=pending.pop(f);result=f.result();done[m]=result
                report.write(json.dumps(result)+"\n");report.flush()
                if result["status"]=="FAIL":
                    failed.add(m);print("FAIL",m,flush=True);continue
                for child in reverse[m]:
                    deps[child].remove(m)
                    if not deps[child]:ready.append(child)
                if len(done)%40==0:print(f"{len(done)}/{len(active)} attempted",flush=True)
    result={"lean":version,"mathlib":"f897ebcf72cd16f89ab4577d0c826cd14afaafc7","source_lock_sha256":sha(args.lock),
            "modules":len(active),"passed":len(done)-len(failed),"failed":sorted(failed),"blocked":sorted(active-done.keys())}
    if not failed and len(done)==len(active):
        audit=dest/"AxiomAudit.lean"
        audit.write_text("import SharpFixedDensityEndpoint\nimport T2FullyNativeBoth\n"
                         "#print axioms SharpETH.Fixed.ConcreteNative.sharp_fixed_density\n"
                         "#print axioms SharpETH.Ordinary.t2_fully_native_both\n",encoding="utf-8")
        proc=subprocess.run([args.lean,"-j1","-DwarningAsError=true",str(audit)],env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        auditlog=dest/"axioms.log";auditlog.write_bytes(proc.stdout)
        audits=re.findall(r"depends on axioms:\s*\[([^\]]*)\]",proc.stdout.decode("utf-8",errors="replace"),re.S)
        ok=proc.returncode==0 and len(audits)==2 and all(set(re.findall(r"[A-Za-z][A-Za-z0-9_.]*",a))<=ALLOWED for a in audits)
        result.update({"endpoints":list(ROOTS),"axiom_audit":"PASS" if ok else "FAIL","axiom_log_sha256":sha(auditlog)})
    (dest/"receipt.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
    print(json.dumps({k:v for k,v in result.items() if k not in {"blocked"}},indent=2))
    return 0 if result.get("axiom_audit")=="PASS" else 1

if __name__=="__main__":sys.exit(main())