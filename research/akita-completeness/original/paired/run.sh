set -eu
cd "$(dirname "$0")"
python3 -B experiment.py >series.txt 2>&1
python3 -B audit.py
