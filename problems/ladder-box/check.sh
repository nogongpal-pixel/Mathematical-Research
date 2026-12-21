#!/usr/bin/env bash
# Check the whole local project with Lean and mathlib preloaded.
set -euo pipefail
cd "$(dirname "$0")/lean"
lake build LadderBox
lake env lean -j1 --trust=0 -DwarningAsError=true Statements.lean
lake env lean -j1 --trust=0 --run Replay.lean
