"""Strictly rebuild the four selected Section 30.14 modules and audit all their constants."""
from argparse import ArgumentParser
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import os, json, re, hashlib, subprocess, datetime
here=Path(__file__).resolve().parent
a=ArgumentParser(); a.add_argument('--lean',required=True); a.add_argument('--lean-path',required=True,action='append'); a.add_argument('--output',required=True); a.add_argument('--baseline',default=None)
args=a.parse_args()
lean=Path(args.lean).resolve()
paths=[Path(x).resolve() for x in args.lean_path]
out=Path(args.output).resolve()
assert not out.exists(), 'Use an unoccupied output directory'
source, obj, log=[out/k for k in ['sources','objects','logs']]
for p in [source,obj,log]:p.mkdir(parents=True,exist_ok=True)
mods=['SectionPhysicalCoreSupport','SectionPermittedChoice','SectionNoWrapInteger','SectionPhysicalNumbering']
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
byname={}
for k in mods:
    p=here/'sources'/(k+'.lean')
    (source/p.name).write_bytes(p.read_bytes())
    byname[k]=[i for i in re.findall(r'(?m)^import\s+([\w.]+)',p.read_text('utf-8-sig')) if i not in mods]
    assert not re.search(r'(?m)^\s*(sorry|admit|axiom)\b',p.read_text('utf-8-sig'))
seed=(here/'AuditTemplate.lean').read_text('utf-8')
(source/'AuditOriginalScope.lean').write_text('import Lean.Util.CollectAxioms\nimport Lean.Elab.Command\n'+'\n'.join('import '+n for n in mods)+'\n'+seed.replace('__OWNED__','#['+', '.join(json.dumps(n) for n in mods)+']'),encoding='utf-8')
e={**os.environ,'LEAN_PATH':os.pathsep.join(map(str,[obj,*paths]))}
cfg=['-j1','-s','65536','-DwarningAsError=true']
def build(n):
    with (log/(n+'.log')).open('wb') as f:
        rc=subprocess.run([str(lean),*cfg,'--root='+str(source),'-o',str(obj/(n+'.olean')),str(source/(n+'.lean'))],env=e,cwd=out,stdout=f,stderr=subprocess.STDOUT).returncode
    assert rc==0,(n,(log/(n+'.log')).read_text('utf-8')[:8000])
    print('PASS',n,flush=True)
for k in mods[:2]:build(k)
with ThreadPoolExecutor(2) as ex:
    for z in [ex.submit(build,k) for k in mods[2:]]:z.result()
build('AuditOriginalScope')
rows=(out/'all-declarations.tsv').read_text('utf-8').splitlines()[1:]
assert {r.split('\t')[0] for r in rows}==set(mods)
axs=(out/'all-axioms.txt').read_text('utf-8').splitlines()
assert set(axs)=={'Classical.choice','propext','Quot.sound'}
dep={}
for n in sorted(set(z for ns in byname.values() for z in ns)):
    f=next(Path(d)/Path(*n.split('.')).with_suffix('.olean') for d in paths if (Path(d)/Path(*n.split('.')).with_suffix('.olean')).is_file())
    dep[n]={'object_sha256':sha(f)}
base={}
if args.baseline:
    m=json.loads(Path(args.baseline).read_text())
    base={k:m[k] for k in ['actual_input_sha256','mathlib'] if k in m}
r={'checked_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'scope':'Section 30.14 measured physical core, legal chart, and exact count',
   'lean':subprocess.check_output([str(lean),'--version'],text=True).strip(),'lean_exe_sha256':sha(lean),'strict_flags':cfg,
   'replay':'four owned modules independently rebuilt from an initially empty object directory; checked baseline and chronological dependencies reused',
   'owned_modules':len(mods),'all_owned_declarations':len(rows),'owned_theorems':sum(x.endswith('\ttheorem') for x in rows),
   'transitive_axiom_allowlist':sorted(axs),'baseline':base,
   'direct_dependency_objects':dep,
   'modules':{n:{'source_sha256':sha(source/(n+'.lean')),'olean_sha256':sha(obj/(n+'.olean')),'log_sha256':sha(log/(n+'.log'))} for n in mods+['AuditOriginalScope']}}
(out/'REPLAY_RECEIPT.json').write_text(json.dumps(r,indent=2,ensure_ascii=False)+'\n','utf-8')
print('AUDITED',r['all_owned_declarations'],r['owned_theorems'],r['transitive_axiom_allowlist'],flush=True)
