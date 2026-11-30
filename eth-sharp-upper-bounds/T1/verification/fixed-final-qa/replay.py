"""Freeze or strictly replay the local T1 source extension, never baseline writes."""
from pathlib import Path
import argparse,json,re,subprocess,sys

H=Path(__file__).resolve().parent
V=H.parent
ROOT=V.parent
sys.dont_write_bytecode=True
sys.path.insert(0,str(V))
from strict_replay import cmd,digest,need,obj_root

B=Path('E:/Lean/eth-bundle-4.24')
E=Path('E:/Lean/eth-sharp-upper-dot-isolated')
LEAN=B/'lean-4.24.0-windows/bin/lean.exe'
LOCK=B/'project/lake-manifest.json'
PIN='797c613eb9b6d4ec95db23e3e00af9ac6657f24b'
ANCHORS={
 E/'verify-base-03/receipt.json':'f4a91ad96e3fc0881f2c46fa07b7c17a8417375ac6c8a04aaa2d1c55ac9a4b4a',
 E/'verify-base-portable-01/receipt.json':'853121bbd41403ea729092725beb00fd256212718e86c05054ea1d7132109e61'}
RCPTS=[
 V/'fixed-producer/producer-full-audit-03/receipt.json',
 V/'cp74-incremental-closure-audit-01/receipt.json',
 V/'fixed-integration-audit/replay-02/receipt.json']
SRCS=[ROOT/x for x in ['fixed','integrator','reuse/canonical','verification','verification/fixed-producer','verification/fixed-bank','official']]
IDENT=r'[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*'
FLAGS=['-j','1','-DwarningAsError=true']
ALLOWED={'propext','Classical.choice','Quot.sound'}

def load(path):
    return json.loads(path.read_text('utf-8-sig'))

def save(path, value):
    with path.open('x',encoding='utf8') as f:
        json.dump(value,f,indent=2,sort_keys=True)

def modfile(m,suffix):
    return Path(*m.split('.')).with_suffix(suffix)

def direct(path):
    # All current T1 modules use one import directive on its own line.
    # Unexpected syntax is refused rather than silently misordering a replay.
    found=[]
    for l in path.read_text('utf-8-sig').splitlines():
        if re.match(r'^(?:public\s+)?import\s+',l):
            l=l.split('--',1)[0].strip()
            m=re.fullmatch(r'(?:public\s+)?import(?:\s+all)?\s+('+IDENT+r')',l)
            need(m is not None,f'unsupported import directive: {path}: {l}')
            found.append(m[1])
    return found

def version():
    z=subprocess.check_output([str(LEAN),'--version'],text=True).strip()
    need(PIN in z,'compiled Lean commit mismatch')
    for p,h in ANCHORS.items():need(digest(p)==h,'anchor changed '+str(p))
    return z

def baseroots():
    packages=LOCK.parent/'.lake/packages'
    return [E/'verify-base-03/project-lib',E/'verify-base-portable-01/external-lib',
      *[obj_root(packages/o['name']) for o in load(LOCK)['packages'] if o['name']!='mathlib' and obj_root(packages/o['name']).is_dir()]]

def trust(rcpts):
    known={}
    for f in rcpts:
        q=load(f)
        for field in ('loaded_artifacts','actual_loaded_objects','dependency_hashes','dependencies','loaded_objects','deps','modules','external'):
            tab=q.get(field,{})
            if not isinstance(tab,dict): continue
            for m,x in tab.items():
                if not isinstance(x,dict): continue
                h=x.get('sha256',x.get('object',x.get('hash',x.get('object_sha256'))))
                if isinstance(h,str) and len(h)==64:
                    known.setdefault(m,set()).add(h.lower())
    return known

def plan(endpoint,decl,receipts, out):
    need(re.fullmatch(IDENT,endpoint) and re.fullmatch(IDENT,decl),'bad module/name')
    need(all(p.is_file() for p in receipts),'required evidence receipt missing')
    known=trust(receipts)
    roots=baseroots()
    srcs={}
    # Freeze only the executable dependency closure of the final endpoint.
    order=[]
    directbase={}
    visiting=set()
    def rec(m):
        if m in srcs or m in directbase:return
        need(m not in visiting,'cycle '+m)
        p=[d/modfile(m,'.lean') for d in SRCS if (d/modfile(m,'.lean')).is_file()]
        need(len(p)<=1,'ambiguous extension source '+m)
        if not p:
            path=next((d/modfile(m,'.olean') for d in [*roots, LEAN.parent.parent/'lib/lean'] if (d/modfile(m,'.olean')).is_file()),None)
            need(path is not None,'unresolved dependency '+m)
            h=digest(path)
            need(h in known.get(m,set()),'baseline import has no trusted hash: '+m+' '+h)
            directbase[m]=dict(path=str(path),sha256=h)
            return
        visiting.add(m)
        for d in direct(p[0]):rec(d)
        visiting.remove(m)
        srcs[m]=dict(path=str(p[0].relative_to(ROOT)),sha256=digest(p[0]),imports=direct(p[0]))
        order.append(m)
    rec(endpoint)
    need(endpoint in srcs,'end declaration must be in rebuilt extension')
    save(out,dict(scope='cold-extension/hot-exact-baseline',compiler=version(),tool_sha256=digest(LEAN),lock=digest(LOCK),
      receipts={str(f):digest(f) for f in receipts},endpoint_module=endpoint,endpoint_decl=decl,
      modules=srcs,order=order,direct_baseline=directbase,
      contract=digest(H/'Contract.template'),audit=digest(V/'StrictClosureAudit.lean')))
    print('frozen',len(order),'extension modules, direct known baseline',len(directbase),digest(out))

def replay(pfile,run):
    p=load(pfile)
    need(p['compiler']==version() and p['tool_sha256']==digest(LEAN) and p['lock']==digest(LOCK),'toolchain changed')
    receipts=[Path(f) for f in p['receipts']]
    need(all(digest(f)==p['receipts'][str(f)] for f in receipts),'evidence changed')
    k=trust(receipts)
    for m,x in p['direct_baseline'].items():
        need(digest(Path(x['path']))==x['sha256'] and x['sha256'] in k.get(m,set()),'direct baseline changed '+m)
    audit=V/'StrictClosureAudit.lean'
    contract=H/'Contract.template'
    need(p['audit']==digest(audit) and p['contract']==digest(contract),'QA source changed')
    need(re.fullmatch(IDENT,p['endpoint_module']) and re.fullmatch(IDENT,p['endpoint_decl']),'bad endpoint')
    need(p['endpoint_module'] in p['modules'] and set(p['order'])==set(p['modules']),'bad closure plan')
    need(re.fullmatch(r'[A-Za-z0-9_-]+',run),'bad run directory')
    stage=H/run
    stage.mkdir()
    root=stage/'src';root.mkdir()
    lib=stage/'lib';lib.mkdir()
    logs=stage/'logs';logs.mkdir()
    paths=[lib,*baseroots()]
    flags=[*FLAGS,'--root='+str(root)]
    mods={}
    for m in p['order']:
        need(re.fullmatch(IDENT,m),'bad module '+m)
        x=p['modules'][m];src=(ROOT/x['path']).resolve(strict=True)
        need(src.is_relative_to(ROOT.resolve()) and digest(src)==x['sha256'],'source drift '+m)
        rel=modfile(m,'.lean')
        t=root/rel;t.parent.mkdir(parents=True,exist_ok=True);t.write_bytes(src.read_bytes())
        need(digest(t)==x['sha256'] and direct(t)==x['imports'],'copied source or prologue drift '+m)
        o=lib/modfile(m,'.olean');o.parent.mkdir(parents=True,exist_ok=True)
        l=logs/(m+'.log')
        cmd(LEAN,[*flags,'-o',str(o),str(t)],root,paths,l)
        mods[m]=dict(source=x['sha256'],object=digest(o),log=digest(l))
        print('compiled',m,flush=True)
    a=root/'StrictClosureAudit.lean';a.write_bytes(audit.read_bytes())
    cmd(LEAN,[*flags,'-o',str(lib/'StrictClosureAudit.olean'),str(a)],root,paths,logs/'StrictClosureAudit.log')
    c=root/'FixedFinalQAContract.lean'
    c.write_text(contract.read_text('utf-8-sig').replace('__ENDPOINT_MODULE__',p['endpoint_module']).replace('__ENDPOINT_DECL__',p['endpoint_decl']),encoding='utf8')
    cmd(LEAN,[*flags,'-o',str(lib/'FixedFinalQAContract.olean'),str(c)],root,paths,logs/'contract.log')
    v=root/'FixedFinalQAAudit.lean'
    v.write_text('import StrictClosureAudit\nimport FixedFinalQAContract\nset_option maxHeartbeats 0\n'+
       '#strict_audit_object_root '+json.dumps(lib.as_posix())+'\n#strict_audit_dependencies\n',encoding='utf8')
    s=cmd(LEAN,[*flags,str(v)],root,paths,logs/'audit.log')
    def marker(tag):
        vals=[l.split(tag+' ',1)[1] for l in s.splitlines() if tag+' ' in l]
        need(len(vals)==1,'audit marker missing/repeated '+tag)
        return json.loads(vals[0])
    a=marker('SHARP_PROJECT_AUDIT')
    need(set(a['axioms'])<=ALLOWED,'unexpected axiom')
    need({x['module'] for x in a['modules']}==set(mods)|{'StrictClosureAudit','FixedFinalQAContract'},'import/rebuild closure differs')
    ds={}
    for d in marker('SHARP_DEPS'):
        m=d['module']; f=Path(d['path']).resolve(strict=True);h=digest(f)
        if m in mods:need(h==mods[m]['object'] and f.is_relative_to(lib.resolve()),'nonfresh source object '+m)
        elif m in ('StrictClosureAudit','FixedFinalQAContract'):need(f.is_relative_to(lib.resolve()),'nonfresh QA '+m)
        else:need(h in k.get(m,set()),'untrusted transitive baseline module '+m+' '+h)
        ds[m]=dict(path=str(f),sha256=h)
    save(stage/'receipt.json',dict(status='strict-pass',scope=p['scope'],plan=digest(pfile),modules=mods,dependency_objects=ds,
         audit=a,contract_source=digest(c),contract_log=digest(logs/'contract.log'),audit_log=digest(logs/'audit.log')))
    print('strict extension replay passed',digest(stage/'receipt.json'))

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ss=ap.add_subparsers(required=True,dest='op')
    fp=ss.add_parser('freeze');fp.add_argument('module');fp.add_argument('decl');fp.add_argument('plan',type=Path);fp.add_argument('--receipt',action='append',default=[],type=Path)
    rp=ss.add_parser('replay');rp.add_argument('plan',type=Path);rp.add_argument('run')
    a=ap.parse_args()
    if a.op=='freeze':
        plan(a.module,a.decl,[*RCPTS,*[p.resolve(strict=True) for p in a.receipt]],a.plan)
    else:
        replay(a.plan,a.run)
