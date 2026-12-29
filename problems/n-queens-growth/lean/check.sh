#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -B ../check_examples.py
exec python3 -B check.py
