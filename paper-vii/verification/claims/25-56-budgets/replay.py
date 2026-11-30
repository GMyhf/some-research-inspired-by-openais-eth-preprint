#!/usr/bin/env python3
"""Recompile every addition in an empty directory against CP131-only imports."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
ORDER = ['RawBudget', 'RawBudgetFrame', 'RawBudgetEndpoint', 'RawBudgetExamples']


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    args = argparse.ArgumentParser()
    args.add_argument('--lean', required=True)
    args.add_argument('--baseline-oleans', type=Path, required=True)
    args.add_argument('--dependency-path', required=True)
    opts = args.parse_args()
    print(subprocess.check_output([opts.lean, '--version'], text=True).strip(), flush=True)
    with TemporaryDirectory() as tmp:
        cache = Path(tmp) / 'frozen'
        output = Path(tmp) / 'added'
        cache.mkdir()
        (output / 'CP131').mkdir(parents=True)
        for member in opts.baseline_oleans.resolve().iterdir():
            if member.name != 'CP131':
                (cache / member.name).symlink_to(member, target_is_directory=member.is_dir())
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(output), str(cache), opts.dependency_path]))
        for module in ORDER:
            src = HERE / 'CP131' / (module + '.lean')
            obj = output / 'CP131' / (module + '.olean')
            cmd = [opts.lean, '-DwarningAsError=true', '--root=' + str(HERE), '-o', str(obj), str(src)]
            run = subprocess.run(cmd, env=env, capture_output=True, text=True, cwd=HERE)
            contents = run.stdout + run.stderr
            print(contents, end='')
            if run.returncode:
                raise SystemExit(run.returncode)
            groups = re.findall(r'depends on axioms:\s*\[([^]]*)\]', contents, flags=re.S)
            unexpected = set().union(*({s.strip() for s in group.split(',')} for group in groups)) - {'propext', 'Classical.choice', 'Quot.sound'}
            if unexpected or ('#print axioms' in src.read_text() and not groups and 'does not depend on any axioms' not in contents):
                raise SystemExit('Unexpected or empty axiom audit: ' + str(unexpected))
            print(json.dumps({'module': 'CP131.' + module, 'source_sha256': digest(src), 'object_sha256': digest(obj), 'exit': run.returncode}), flush=True)
        print('CLEAN INCREMENTAL REPLAY PASSED', flush=True)


if __name__ == '__main__':
    main()
