#!/usr/bin/env python3
"""Audit every declaration in the cold-built project import closure."""
import argparse, hashlib, json, os, pathlib, re, subprocess, sys

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--build",type=pathlib.Path,required=True)
    p.add_argument("--lean",default="lean")
    p.add_argument("--external",type=pathlib.Path,action="append",default=[])
    p.add_argument("--lock",type=pathlib.Path,default=pathlib.Path(__file__).resolve().parent/"source-lock.json")
    a=p.parse_args(); b=a.build.resolve()
    locked=json.loads(a.lock.read_text(encoding="utf-8"))
    receipt=json.loads((b/"receipt.json").read_text(encoding="utf-8"))
    if receipt["axiom_audit"]!="PASS" or receipt["source_lock_sha256"]!=sha(a.lock):
        p.error("need the successful cold run for this source lock")
    done={r["module"]:r for r in map(json.loads,(b/"results.jsonl").read_text(encoding="utf-8").splitlines())}
    if len(done)!=receipt["modules"] or any(r["status"]!="PASS" for r in done.values()):p.error("incomplete fresh objects")
    for m,r in done.items():
        o=(b/"obj").joinpath(*m.split(".")).with_suffix(".olean")
        if locked["modules"][m]["sha256"]!=r["source_sha256"] or sha(o)!=r["object_sha256"]:
            p.error("source/object receipt mismatch for "+m)
    ext=[q.resolve() for q in a.external]
    if any(not q.is_dir() or (q/"Paper7").exists() for q in ext):p.error("external roots must not hold project objects")
    if subprocess.check_output([a.lean,"--version"],text=True).strip()!=receipt["lean"]:p.error("compiler mismatch")
    text='''import Lean.Util.CollectAxioms
import SharpFixedDensityEndpoint
import T2FullyNativeBoth
open Lean Elab Command
set_option maxRecDepth 100000
set_option maxHeartbeats 0
run_cmd
  let env ← getEnv
  let owned : Std.HashSet String := Std.HashSet.ofList [OWNED]
  let standard := [`propext, `Classical.choice, `Quot.sound]
  let mut declarations : Array Name := #[]
  let mut theorems := 0
  let mut visited : Std.HashSet String := {}
  for (n, info) in env.constants.toList do
    if let some index := env.getModuleIdxFor? n then
      let key := (env.header.moduleNames[index.toNat]!).toString
      if owned.contains key then
        if info matches .axiomInfo _ then throwError m!"Unexpected project axiom {n} in {key}"
        if info matches .thmInfo _ then theorems := theorems + 1
        declarations := declarations.push n
        visited := visited.insert key
  let (_, ax) := ((declarations.forM Lean.CollectAxioms.collect).run env).run {}
  unless ax.axioms.all (fun n => standard.contains n) do
    throwError m!"Unexpected transitive axioms: {ax.axioms}"
  logInfo m!"AUDITED modules={visited.size} declarations={declarations.size} theorems={theorems} axioms={ax.axioms}"
'''.replace("OWNED",", ".join(json.dumps(m,ensure_ascii=False) for m in sorted(done)))
    f=b/"AllAxioms.lean";f.write_text(text,encoding="utf-8")
    env=dict(os.environ);env.pop("LEAN_SRC_PATH",None)
    env["LEAN_PATH"]=os.pathsep.join(str(q) for q in [b/"obj",*ext])
    r=subprocess.run([a.lean,"-j1","-s65536","-DwarningAsError=true",str(f)],env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    log=b/"all-axioms.log";log.write_bytes(r.stdout)
    sys.stdout.buffer.write(r.stdout)
    if r.returncode:return r.returncode
    if not re.search(rb"AUDITED modules=\d+ declarations=[1-9]",r.stdout):return 1
    return 0
if __name__=="__main__":sys.exit(main())