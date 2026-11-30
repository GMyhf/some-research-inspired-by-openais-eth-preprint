"""Build the pinned chronological provider from its complete non-base source closure."""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
import json, subprocess, hashlib, os, datetime
h=Path(__file__).resolve().parent
ap=ArgumentParser()
ap.add_argument('--lean',required=True)
ap.add_argument('--lean-path',action='append',required=True)
ap.add_argument('--output',required=True)
ap.add_argument('--jobs',type=int,default=6)
opt=ap.parse_args()
assert opt.jobs>=1
p=Path(opt.output).resolve(); assert not p.exists(),'use an unoccupied output path'
src=h/'sources'; obj=p/'objects'; log=p/'logs'; obj.mkdir(parents=True); log.mkdir()
m=json.loads((h/'PROVIDER_MANIFEST.json').read_text('utf-8'))
mods=m['modules']; external=[Path(x).resolve() for x in opt.lean_path]
base=m['baseline_inputs']; sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
modrel=lambda n,suf:Path(*n.split('.')).with_suffix(suf)
for n,dep in sorted(base.items()):
    f=next((x/modrel(n,'.olean') for x in external if (x/modrel(n,'.olean')).is_file()),None)
    assert f is not None,f'missing baseline module {n}'
for n,v in mods.items():assert sha(src/modrel(n,'.lean'))==v['source_sha256'],n
env={**os.environ,'LEAN_PATH':os.pathsep.join(map(str,[obj,*external]))}
flags=['-j1','-s','65536','-DwarningAsError=true']
waiting=set(mods); done={}; running={}
def build(n):
    a=src/modrel(n,'.lean');b=obj/modrel(n,'.olean'); b.parent.mkdir(parents=True,exist_ok=True)
    l=log/modrel(n,'.log');l.parent.mkdir(parents=True,exist_ok=True)
    with l.open('wb') as s:
        returncode=subprocess.run([opt.lean,*flags,'--root='+str(src),'-o',str(b),str(a)],env=env,cwd=p,stdout=s,stderr=subprocess.STDOUT).returncode
    assert returncode==0,(n,l.read_text('utf-8',errors='replace')[:5000])
    print('PASS',n,flush=True)
    return {'source_sha256':sha(a),'object_sha256':sha(b),'log_sha256':sha(l)}
with ThreadPoolExecutor(max_workers=opt.jobs) as pool:
    while waiting or running:
        ready=sorted(n for n in waiting if all(x not in mods or x in done for x in mods[n]['imports']))
        for n in ready[:max(0,opt.jobs-len(running))]:
            waiting.remove(n); running[pool.submit(build,n)]=n
        assert running,'provider import cycle'
        fin,_=wait(running.keys(),return_when=FIRST_COMPLETED)
        for f in fin:done[running.pop(f)]=f.result()
audit=h/'verification'/'AuditProviderObjects.lean'
with (log/'AuditProviderObjects.log').open('wb') as f:
    rc=subprocess.run([opt.lean,*flags,'--root='+str(audit.parent),str(audit)],env=env,cwd=p,stdout=f,stderr=subprocess.STDOUT).returncode
assert rc==0,(log/'AuditProviderObjects.log').read_text('utf-8')
(p/'receipt.json').write_text(json.dumps({'checked_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'count':len(done),'modules':done},indent=2)+'\n','utf-8')
print('All',len(done),'provider modules built and audited from source',flush=True)
