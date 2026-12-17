#!/bin/bash
set -euo pipefail
umask 077
cd "$(dirname "$0")"
shasum -a 256 -c refs/sha256.txt
export PYTHONDONTWRITEBYTECODE=1
python3 --version
function compare_result() {
  local src="$1" dst="$2"
  echo "Comparing $src with results/$dst"
  python3 -B "$src" | diff -u "results/$dst" -
}
compare_result tables.py tables.json
compare_result moments.py moments.json
compare_result verify_moments.py second-moments.txt
compare_result fourier.py fourier.json
compare_result certificate.py bounds.json
compare_result crosscheck.py crosscheck.json
python3 -B test_checks.py
bash lean-check.sh
echo "PASS. All covariance computations and Lean statement replayed."
