#!/usr/bin/env bash
# Run two additional bundled checkers on the same exported proof closure.
set -euo pipefail
cd -- "$(dirname -- "$0")"
toolbin="$(lean --print-prefix)/bin"
export MIRROR_EXPORT="${MIRROR_EXPORT:-../MirrorPeriods-kernel.ndjson.gz}"
python3 - "$toolbin" <<'PY'
import json, subprocess, sys, tempfile
from pathlib import Path
from scripts.kernel_audit import verify_saved, ALLOWED
bin_dir = Path(sys.argv[1])
with tempfile.TemporaryDirectory(prefix="mirror-cross-") as tmp:
    ndjson = Path(tmp) / "MirrorPeriods.ndjson"
    verify_saved(ndjson)
    config = Path(tmp) / "config.json"
    config.write_text(json.dumps(dict(use_stdin=False, export_file_path=str(ndjson),
        permitted_axioms=sorted(ALLOWED),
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
