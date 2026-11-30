"""Compare two genuinely separate replay results; neither is a cold CP74 build."""
from pathlib import Path
import argparse,json

p=argparse.ArgumentParser()
p.add_argument('a',type=Path)
p.add_argument('b',type=Path)
i=p.parse_args()
a=i.a.resolve(strict=True)
b=i.b.resolve(strict=True)
if a==b or a.parent==b.parent:
    raise SystemExit('must compare separate replay roots')
u,v=(json.loads(q.read_text('utf-8-sig')) for q in (a,b))
for z in (u,v):
    if z['status']!='strict-pass':
        raise SystemExit('only completed runs are comparable')
for field in ('plan','scope','modules','audit','contract_source','contract_log'):
    if u[field]!=v[field]:
        raise SystemExit('mismatch: '+field)
hashes=lambda z:{m:r['sha256'] for m,r in z['dependency_objects'].items()}
if hashes(u)!=hashes(v):
    raise SystemExit('loaded object hash mismatch')
print('Independent cold-extension replay receipts agree; candidate modules:',len(u['modules']))
