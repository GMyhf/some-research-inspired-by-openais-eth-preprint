"""Check the current release hash records against the tracked files.

Covers EDITORIAL_BUILDS.json and the delivered-file SHA256SUMS.txt
manifests. Historical records whose paths refer to an earlier layout or a
replay directory (shared/closeout and */audit/*-SHA256SUMS.txt) are skipped.
This checks file hashes only; it does not compile TeX or Lean.

    python check_release_hashes.py
"""
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
HISTORICAL = ("shared/closeout/",)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_manifest(manifest):
    problems = []
    for line in manifest.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        expected, name = line.split(maxsplit=1)
        target = manifest.parent / name.lstrip("*")
        if not target.is_file():
            problems.append(f"missing: {target.relative_to(ROOT)}")
        elif digest(target) != expected:
            problems.append(f"hash differs: {target.relative_to(ROOT)}")
    return problems


def check_editorial_builds():
    problems = []
    record = json.loads((ROOT / "EDITORIAL_BUILDS.json").read_text(encoding="utf-8"))
    for paper in record["papers"]:
        for suffix, key in ((".pdf", "sha256"), (".tex", "tex_sha256")):
            target = ROOT / (paper["paper"] + suffix)
            if not target.is_file():
                problems.append(f"missing: {target.relative_to(ROOT)}")
            elif digest(target) != paper[key]:
                problems.append(f"EDITORIAL_BUILDS.json {key} differs: {target.relative_to(ROOT)}")
    return problems


def main():
    problems = check_editorial_builds()
    manifests = sorted(ROOT.rglob("SHA256SUMS.txt"))
    for manifest in manifests:
        relative = manifest.relative_to(ROOT).as_posix()
        if relative.startswith(HISTORICAL) or "/.lake/" in relative:
            continue
        problems += check_manifest(manifest)
    for problem in problems:
        print(problem)
    print(f"{len(problems)} problem(s); checked EDITORIAL_BUILDS.json and "
          f"{len(manifests)} SHA256SUMS.txt files")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
