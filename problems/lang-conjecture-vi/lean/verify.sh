#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
lake env lean --version
lake build -q Lang12
lake env lean --trust=0 -DwarningAsError=true Statements.lean
lake env lean --trust=0 -DwarningAsError=true --run Replay.lean
