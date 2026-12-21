#!/bin/bash
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
exec "${PYTHON:-python3}" -B "$here/judge.py" search "$@"
