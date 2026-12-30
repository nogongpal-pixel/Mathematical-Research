#!/usr/bin/env bash
# Run two additional bundled checkers on the same exported proof closure.
set -euo pipefail
cd -- "$(dirname -- "$0")"
toolbin="$(lean --print-prefix)/bin"
export MIRROR_EXPORT="${MIRROR_EXPORT:-../MirrorPeriods-kernel.ndjson.gz}"
python3 - "$toolbin" <<'PY'
import json, os, shutil, gzip, subprocess, sys, tempfile
from pathlib import Path
from scripts.kernel_audit import STATUS, TARGETS, inspect_export, sha, require
bin_dir = Path(sys.argv[1])
archive = Path(os.environ["MIRROR_EXPORT"])
report = STATUS.read_text().splitlines()
require(report[0] == "PASS", "Run ./verify.sh first")
require("gzip_sha256=" + sha(archive) in report, "Archive hash mismatch")
require("theorems_sha256=" + sha(TARGETS) in report, "Target list hash mismatch")
with tempfile.TemporaryDirectory(prefix="mirror-cross-") as tmp:
    ndjson = Path(tmp) / "MirrorPeriods.ndjson"
    with gzip.open(archive, "rb") as f, ndjson.open("wb") as out:
        shutil.copyfileobj(f, out, length=1024 * 1024)
    require("ndjson_sha256=" + sha(ndjson) in report, "Export hash mismatch")
    inspect_export(ndjson, TARGETS.read_text().splitlines())
    config = Path(tmp) / "config.json"
    config.write_text(json.dumps(dict(use_stdin=False, export_file_path=str(ndjson),
        permitted_axioms=["propext", "Classical.choice", "Quot.sound"],
        unpermitted_axiom_hard_error=True, num_threads=2,
        nat_extension=True, string_extension=True)))
    for name, cmd in [
        ("paranoid", [bin_dir / "leanchecker-paranoid", "--from-export", ndjson]),
        ("nanoda", [bin_dir / "nanoda_bin", config])
    ]:
        print("Checking", name, flush=True)
        with Path("audit", name+".log").open("w") as out:
            subprocess.run(cmd, stdout=out, stderr=subprocess.STDOUT, check=True)
            print("PASS", file=out)
        print(name, "PASS")
PY
