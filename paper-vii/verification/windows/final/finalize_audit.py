from pathlib import Path
import csv, collections, json, hashlib, re
r=Path.home()/'CP131-audit-only-20261130-r1'
b=Path(r'D:\work\paper7-cp131-independent\clean-replay-03')
out=Path.home()/'CP131-audit-final-20261130'
out.mkdir(exist_ok=False)
def h(p):
 with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
s=json.loads((r/'status.json').read_text(encoding='utf8'))
assert s['phase']=='failed_audit_retry' and s['failed_phase']=='audit' and s['shard']==7 and s['verified_donor_receipts']==8878
compile_sha=h(b/'compile.jsonl')
assert compile_sha==s['compile_receipts_sha256']=='5c8926f7cedcbc0a9aec1a8896d920f89ab2c3422afefa2af4fe2a1ed0118b32'
rs=[json.loads(l) for l in (b/'compile.jsonl').read_text(encoding='utf8').splitlines()]
mods=[a['module'] for a in rs];assert len(mods)==len(set(mods))==8878 and all(x['ok'] and not x['status'] for x in rs)
st=set(); seen_owned=set(); roots=[]; names=collections.defaultdict(list);shards=[]; ax=set();allow={'propext','Classical.choice','Quot.sound'}
for j in range(7):
 f=r/f'axioms-{j:02}'; group=mods[j*1400:(j+1)*1400];g=set(group)
 imported=[l[7:] for l in (f/'Audit.lean').read_text(encoding='utf8').splitlines() if l.startswith('import ')]
 assert imported==['Lean.Util.CollectAxioms','Lean.Elab.Command']+group and not seen_owned&g
 assert seen_owned.isdisjoint(g);seen_owned.update(g)
 p=f/'declarations.tsv'; al=f/'axioms.txt'; log=f/'audit.log'
 aa=set(al.read_text(encoding='utf8').splitlines());assert aa<=allow;ax.update(aa)
 with p.open(encoding='utf8',newline='') as fd: local=list(csv.DictReader(fd,delimiter='\t'))
 w=sum(v['kind']=='theorem' for v in local)
 txt=log.read_text(encoding='utf8',errors='strict')
 assert f'All project declarations: {len(local)}; theorems: {w}; nonstandard axiom dependencies: 0' in txt and 'error:' not in txt and 'sorryAx' not in txt
 for row in local:
  m,n,k=[row[x] for x in ['module','declaration','kind']]
  assert m in g and k!='axiom' and (m,n) not in st,(m,n,k)
  st.add((m,n));roots.append(row);names[n].append(m)
 shards.append({'shard':j+1,'modules':len(group),'declarations':len(local),'theorems':w,'axioms':sorted(aa),'audit_source_sha256':h(f/'Audit.lean'),'log_sha256':h(log),'declarations_sha256':h(p),'axioms_sha256':h(al)})
assert seen_owned==set(mods) and len(st)==len(roots)==sum(q['declarations'] for q in shards)
dups={k:v for k,v in names.items() if len(v)>1}
assert all(re.search(r'\.(eq_[0-9]+|eq_def|congr_simp)$',k) for k in dups), [k for k in dups if not re.search(r'\.(eq_[0-9]+|eq_def|congr_simp)$',k)]
with (out/'all-declarations.tsv').open('w',encoding='utf8',newline='') as fd:
 w=csv.DictWriter(fd,['module','declaration','kind'],delimiter='\t',lineterminator='\n');w.writeheader();w.writerows(roots)
(out/'all-axioms.txt').write_text('\n'.join(sorted(ax))+'\n',encoding='utf8')
(out/'generated-name-occurrences.json').write_text(json.dumps(dups,ensure_ascii=False,indent=2)+'\n',encoding='utf8')
receipt={'phase':'strict_pass','compiled':8878,'audited_owned_modules':len(seen_owned),'audited_module_declaration_rows':len(roots),'theorems':sum(q['theorems'] for q in shards),'distinct_display_names':len(names),'generated_cross_module_names':len(dups),'dependencies':sorted(ax),'owned_axioms':0,'audit_scope':'All declarations of every CP131 owned module, including private and generated constants; transitive used dependencies. No claim about unused external declarations or all-supplement passage.','reconciliation':'Seven Lean shards independently succeeded; the initial merge treated Lean-generated equation lemmas by bare printed name across importing modules, despite module-distinct audited roots. Correct aggregation preserves module and printed name; reported repetitions not erased; no rerun or relaxed axiom check.','baseline_manifest_sha256':h(b/'manifest.json'),'compile_receipts_sha256':compile_sha,'audit_only_runner_sha256':h(r/'audit_only.py'),'all_declarations_sha256':h(out/'all-declarations.tsv'),'all_axioms_sha256':h(out/'all-axioms.txt'),'generated_names_sha256':h(out/'generated-name-occurrences.json'),'shards':shards}
(out/'strict_audit_receipt.json').write_text(json.dumps(receipt,ensure_ascii=False,indent=2)+'\n',encoding='utf8')
print(json.dumps({k:v for k,v in receipt.items() if k not in ['shards','reconciliation','audit_scope']},ensure_ascii=False));print('receipt_sha256',h(out/'strict_audit_receipt.json'))

