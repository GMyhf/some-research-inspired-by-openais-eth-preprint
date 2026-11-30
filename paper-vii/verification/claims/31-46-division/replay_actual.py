#!/usr/bin/env python3
"""Freshly compile task 03 in isolation, checking frozen source/object receipts.

The compiler's path includes an empty output tree, a read-only view restricted
to CP131's original Paper7/Legacy namespaces, and the pinned Mathlib runtime.
No previously built CP131 supplement module is importable. The work tree is
removed on exit; per-module hashes, logs and the all-declaration audit remain.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import json
import os
import subprocess
import sys
import time

TASK = Path(__file__).resolve().parent
ROOT = TASK.parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
from build import ENV, FORMAL, imports, sources

EVIDENCE = TASK / 'evidence' / 'actual'
CACHE = ROOT / 'verification' / 'dev'
TARGET = 'CP131.ActualDivisionAudit'


def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def main():
    EVIDENCE.mkdir(parents=True, exist_ok=True)
    catalog = sources()
    seq, seen = [], set()

    def visit(name):
        if name in seen:
            return
        seen.add(name)
        for child in imports(catalog[name][0]):
            if child in catalog:
                visit(child)
        seq.append(name)

    visit(TARGET)
    frozen, compiled = [], []
    with TemporaryDirectory(prefix='.actual-replay-', dir=TASK) as scratch:
        private = Path(scratch)
        fresh, base = private / 'new', private / 'frozen'
        fresh.mkdir()
        base.mkdir()
        (base / 'Paper7').symlink_to(CACHE / 'lib' / 'Paper7', target_is_directory=True)
        env = dict(os.environ, LEAN_PATH=':'.join([str(fresh), str(base), ENV['lean_path']]))
        for name in seq:
            source, root = catalog[name]
            source_sha = digest(source)
            if source.is_relative_to(FORMAL):
                old = CACHE / 'lib' / Path(*name.split('.')).with_suffix('.olean')
                record = json.loads((CACHE / 'records' / (name + '.json')).read_text())
                object_sha = digest(old)
                if not (record['passed'] and source_sha == record['source_sha256'] and
                        object_sha == record['object_sha256']):
                    raise ValueError('Frozen receipt mismatch: ' + name)
                if not name.startswith('Paper7.'):
                    if '.' in name:
                        raise ValueError('Unexpected legacy module name: ' + name)
                    (base / (name + '.olean')).symlink_to(old)
                frozen.append({'module': name, 'source_sha256': source_sha, 'object_sha256': object_sha})
                continue
            if root != TASK:
                raise ValueError('Unexpected outside supplement: ' + name)
            obj = fresh / Path(*name.split('.')).with_suffix('.olean')
            if obj.exists():
                raise ValueError('Fresh target exists: ' + name)
            obj.parent.mkdir(parents=True, exist_ok=True)
            cmd = [ENV['lean'], '-DwarningAsError=true', '--root=' + str(root), '-o', str(obj), str(source)]
            start = time.monotonic()
            proc = subprocess.run(cmd, env=env, cwd=root, capture_output=True, text=True)
            output = proc.stdout + proc.stderr
            log = EVIDENCE / (name + '.log')
            log.write_text(output)
            if proc.returncode != 0:
                print(output, flush=True)
                raise SystemExit(f'{name} failed, exit code {proc.returncode}')
            if digest(source) != source_sha:
                raise SystemExit('Source changed during compilation; this pass is invalid: ' + name)
            compiled.append({'module': name, 'source': str(source.relative_to(ROOT)),
                             'source_sha256': source_sha, 'object_sha256': digest(obj),
                             'log_sha256': digest(log), 'exit_code': proc.returncode,
                             'elapsed_seconds': round(time.monotonic() - start, 3), 'command': cmd})
            print('PASS', name, compiled[-1]['elapsed_seconds'], flush=True)
    receipt = {'passed': True, 'target': TARGET, 'project_dependencies_reused': len(frozen),
               'new_modules_built': len(compiled), 'new_objects_preseeded': 0,
               'mathlib_commit': ENV['mathlib_commit'], 'manifest_sha256': ENV['manifest_sha256'],
               'lean_version': subprocess.check_output([ENV['lean'], '--version'], text=True).strip(),
               'frozen_project_dependencies': frozen, 'fresh_modules': compiled}
    (EVIDENCE / 'fresh_receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print('PASS', len(compiled), 'fresh modules and', len(frozen), 'verified frozen project dependencies.', flush=True)


if __name__ == '__main__':
    main()
