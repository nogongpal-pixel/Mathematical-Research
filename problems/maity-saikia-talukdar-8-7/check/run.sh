#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -f "$tmp/verify" "$tmp/residues.bin"; rmdir "$tmp"' EXIT
python3 -B parameters.py
"${CXX:-g++}" -std=c++17 -O3 -Wall -Wextra verify.cpp -o "$tmp/verify"
"$tmp/verify" "$tmp/residues.bin"
python3 -B verify.py --compare "$tmp/residues.bin"
