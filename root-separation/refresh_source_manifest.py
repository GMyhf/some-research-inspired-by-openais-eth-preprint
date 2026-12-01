"""Generate or check SOURCE_MANIFEST.json against the staged Paper 4 files."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
from tempfile import NamedTemporaryFile


ROOT = Path(__file__).resolve().parent
MANIFEST = "SOURCE_MANIFEST.json"


def git(*args):
    return subprocess.check_output(["git", "-C", str(ROOT), *args])


def staged_release():
    object_format = git("rev-parse", "--show-object-format").decode("ascii").strip()
    entries = git("ls-files", "--stage", "-z", "--", ".").split(b"\0")
    digests = {}
    for entry in filter(None, entries):
        metadata, _, raw_name = entry.partition(b"\t")
        mode, blob_id, stage = metadata.split()
        name = os.fsdecode(raw_name)
        if stage != b"0" or mode not in (b"100644", b"100755"):
            raise ValueError(f"Expected an ordinary, resolved staged file: {name}")
        if name == MANIFEST:
            continue
        path = ROOT / name
        if path.is_symlink() or not path.is_file() or ROOT not in path.resolve().parents:
            raise ValueError(f"Missing or unsafe checked-out release file: {name}")
        data = path.read_bytes()
        blob = hashlib.new(object_format)
        blob.update(f"blob {len(data)}\0".encode("ascii"))
        blob.update(data)
        if blob.hexdigest().encode("ascii") != blob_id:
            raise ValueError(f"Checked-out bytes differ from the Git index: {name}. "
                             "Stage the intended release and keep repository LF line endings.")
        digests[name] = hashlib.sha256(data).hexdigest()
    if not digests:
        raise ValueError("No staged Paper 4 files were found.")
    return digests


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="report drift without writing")
    args = parser.parse_args()
    target = ROOT / MANIFEST
    try:
        digests = staged_release()
        expected = (json.dumps(digests, indent=2, sort_keys=True) + "\n").encode("utf-8")
        if target.is_symlink():
            raise ValueError(f"Refusing a symbolic link at {MANIFEST}.")
        if not target.is_file() or target.read_bytes() != expected:
            if args.check:
                raise ValueError(f"{MANIFEST} differs from the staged release. Regenerate it.")
            temporary = None
            try:
                with NamedTemporaryFile(dir=ROOT, prefix=".source-manifest-", delete=False) as out:
                    temporary = Path(out.name)
                    out.write(expected)
                temporary.replace(target)
            finally:
                if temporary is not None and temporary.exists():
                    temporary.unlink()
        print(f"{MANIFEST}: {len(digests)} staged release files, SHA-256 {hashlib.sha256(expected).hexdigest()}")
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        raise SystemExit(str(error)) from error


if __name__ == "__main__":
    main()
