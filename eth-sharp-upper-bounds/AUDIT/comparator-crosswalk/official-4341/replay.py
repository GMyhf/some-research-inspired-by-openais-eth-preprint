#!/usr/bin/env python3
import argparse, hashlib, os, pathlib, re, shutil, subprocess
P=pathlib.Path
def gitblob(data):
    return hashlib.sha1(f"blob {len(data)}\0".encode()+data).hexdigest()
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def require(ok, message):
    if not ok: raise SystemExit(message)
p=argparse.ArgumentParser();p.add_argument("--upstream",type=P,required=True);p.add_argument("--mathlib",type=P,required=True);p.add_argument("--out",type=P,required=True);a=p.parse_args();here=P(__file__).resolve().parent
expected="a8d5ff3a3e80323675b1f2d1ea611560b783e9ca"
src=a.upstream.read_bytes().replace(b"\r\n",b"\n");require(gitblob(src)==expected,"Wrong upstream comparator source")
# Fix the mathlib revision, not just the compiler string or dependency manifest.
ml=a.mathlib.resolve()
try:
    verified=subprocess.check_output(["git","-C",str(ml),"rev-parse","HEAD"],text=True,stderr=subprocess.DEVNULL).strip()=="d13f23b723b8a846827a245b89c10fc7d3f11612"
except (FileNotFoundError, subprocess.CalledProcessError):
    verified=False
if not verified:
    # A GitHub commit archive has no .git; the original canonical archive can attest its snapshot.
    tar=ml.parent/"mathlib-source.tgz"
    import tarfile
    require(tar.is_file() and sha(tar)=="a8c019444a1edd6091d8416e492e218a311db340dafbea96c61c6dc358c28f05","Actual pinned Git checkout or original archived source required")
    with tarfile.open(tar) as tf:
        require(tf.pax_headers.get("comment")=="d13f23b723b8a846827a245b89c10fc7d3f11612","Archive commit mismatch")
require(gitblob((ml/"lake-manifest.json").read_bytes().replace(b"\r\n",b"\n"))=="de612f43de68d2b64dc65f74fc9b37d1f9d20898","Wrong Mathlib manifest")
lean=shutil.which("lean");require(lean is not None,"lean not found")
ver=subprocess.check_output([lean,"--version"],text=True);require("4.34.1," in ver and "5045d0056413266e57c625dcd7c365b10e377c52" in ver,"Wrong Lean toolchain")
root=a.out.resolve();root.mkdir(parents=True,exist_ok=False)
mods=["Mathlib.Computability.TuringMachine.PostTuringMachine","Mathlib.Algebra.BigOperators.Group.Finset.Basic","Mathlib.Data.Fintype.Pi","Mathlib.Data.Finset.Sort","Mathlib.Data.Nat.Bits"]
lines=src.splitlines(keepends=True)
body="".join("import "+x+"\n" for x in mods).encode()+b"\n"+b"".join(lines[2:128])+b"".join(lines[142:189])+b"\nend OAI.Algorithms.SubexponentialSAT.SqrtLogSpace\n"
require(body==(here/"SmallOfficialInterface.lean").read_bytes().replace(b"\r\n",b"\n"),"Source slice mismatch")
(root/"SmallOfficialInterface.lean").write_bytes(body);shutil.copy2(here/"ComparatorFieldLemmas.lean",root/"ComparatorFieldLemmas.lean")
# Lake may give checkout-relative cache roots. Expand them before changing cwd.
lp=os.pathsep.join(str(P(s).resolve()) for s in os.environ.get("LEAN_PATH","").split(os.pathsep) if s);env={**os.environ,"LEAN_PATH":str(root)+(os.pathsep+lp if lp else "")}
for name in ["SmallOfficialInterface","ComparatorFieldLemmas"]:
    r=subprocess.run([lean,"-DwarningAsError=true","-j1","-o",name+".olean",name+".lean"],cwd=root,env=env,capture_output=True)
    log=r.stdout+r.stderr;(root/(name+".log")).write_bytes(log);print(log.decode(),end="",flush=True);r.check_returncode()
    require(b"sorryAx" not in log,"Disallowed sorryAx")
    if name=="ComparatorFieldLemmas":
        local=re.findall(rb"'ComparatorFieldLemmas\.([^']+)' depends on axioms: \[([^\]]+)\]",log)
        claims={b'inner_sorted_nodup',b'outer_sorted_nodup',b'monitor_config',b'located_step_projection',b'same_length_project',b'same_length_lift',b'initial_visited_exact'}
        require(len(local)==7 and {n for n,_ in local}==claims and all(set(v.split(b", "))<={b"propext",b"Classical.choice",b"Quot.sound"} for _,v in local),"Unexpected axiom report")
print("PASS",ver.strip())
