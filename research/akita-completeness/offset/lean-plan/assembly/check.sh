#!/bin/bash
# Regenerates ModelExact.lean, compiles the module chain from scratch and writes
# ../check-theorem81.log. Usage: bash check.sh
set -u
cd "$(dirname "$0")"
log=../check-theorem81.log
start=$(date +%s)
{
  date
  python3 -I gen_model.py || exit 1
  rm -rf build
  python3 -I build.py check
  code=$?
  echo "exit code $code, wall time $(( $(date +%s) - start )) s"
  echo "forbidden words in the compiled sources (sorry, axiom, native_decide, ofReduceBool as code):"
  grep -nE '^\s*(axiom|unsafe)\b|\bsorry\b|native_decide|ofReduceBool' build/*.lean | grep -v '^\S*:[0-9]*:\s*(--|/-)' | wc -l
} > "$log.tmp" 2>&1
python3 -I - "$log.tmp" >> "$log.tmp" <<'PY'
import re, sys
text = open(sys.argv[1]).read()
ok = {"propext", "Classical.choice", "Quot.sound"}
bad = [m.group(0) for m in re.finditer(r"'[^']+' depends on axioms: \[([^\]]*)\]", text)
       if not set(a.strip() for a in m.group(1).split(",")) <= ok]
print("#print axioms lines: %d with axioms, %d without any; outside the standard three: %d"
      % (len(re.findall(r"depends on axioms", text)),
         len(re.findall(r"does not depend on any axioms", text)), len(bad)))
for b in bad:
    print(b)
PY
mv "$log.tmp" "$log"
tail -5 "$log"
