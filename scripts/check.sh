#!/usr/bin/env bash
# Run from the repository root after a successful Lake build.
set -euo pipefail
python3 scripts/audit.py
while IFS= read -r root; do
  lake env lean -s 262144 -j1 --run scripts/Audit.lean "$root"
done < scripts/roots.txt
