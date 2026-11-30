#!/usr/bin/env python3
"""Build one overlay in an empty object directory over prebuilt pinned CP131."""
import argparse
import os
from pathlib import Path
import re
import subprocess

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('overlay', type=Path)
    ap.add_argument('objects', type=Path)
    ap.add_argument('--lean', default='lean')
    ap.add_argument('--provider', action='append', default=[], help='additional object root before LEAN_PATH')
    args = ap.parse_args()
    package = args.overlay.resolve()
    out = args.objects.resolve()
    if out.exists() and any(out.iterdir()):
        ap.error('the object directory must be empty')
    out.mkdir(parents=True, exist_ok=True)
    version = subprocess.check_output([args.lean, '--version'], text=True)
    if 'version 4.24.0' not in version:
        ap.error('Lean 4.24.0 is required')
    env = dict(os.environ)
    env['LEAN_PATH'] = os.pathsep.join([str(out), *args.provider, *([env['LEAN_PATH']] if env.get('LEAN_PATH') else [])])
    sources = {}
    for source in sorted(package.rglob('*.lean')):
        rel = source.relative_to(package)
        root = source.parent.parent if source.parent.name == 'CP131' else source.parent
        name = '.'.join(source.relative_to(root).with_suffix('').parts)
        if name in sources:
            ap.error(f'duplicate module {name}: {rel}')
        imports = set(re.findall(r'^(?:public )?import +([^\s]+)', source.read_text(encoding='utf-8'), re.M))
        sources[name] = (root, source, imports)
    pending = dict(sources)
    axioms = {'propext', 'Classical.choice', 'Quot.sound'}
    if not pending:
        ap.error('no overlay sources')
    while pending:
        ready = [n for n, (_, _, imports) in pending.items() if not (imports & pending.keys())]
        if not ready:
            ap.error('overlay import cycle')
        for n in ready:
            root, source, _ = pending.pop(n)
            obj = out.joinpath(*n.split('.')).with_suffix('.olean')
            obj.parent.mkdir(parents=True, exist_ok=True)
            log = obj.with_suffix('.log')
            with log.open('wb') as f:
                proc = subprocess.run([args.lean, '-j1', '-s', '65536', '-DwarningAsError=true',
                                       f'--root={root}', '-o', str(obj), str(source)],
                                      cwd=package, env=env, stdout=f, stderr=subprocess.STDOUT)
            content = log.read_text(encoding='utf-8', errors='replace')
            reports = re.findall(r'depends on axioms:\s*\[([^]]*)\]', content)
            found = {x.strip() for report in reports for x in report.split(',') if x.strip()}
            if proc.returncode or 'sorryAx' in content or not found <= axioms:
                raise SystemExit(f'FAIL {n}; inspect {log}')
            print(f'PASS {n}', flush=True)

if __name__ == '__main__':
    main()
