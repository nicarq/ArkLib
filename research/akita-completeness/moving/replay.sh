#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
base="$(cd "$(dirname "$0")" && pwd)"
cd "$base"
export PYTHONDONTWRITEBYTECODE=1
shasum -a 256 --quiet --check freeze.sha256
work=$(mktemp -d "$base/recheck.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
mode="$1"
case "$mode" in --local|--moments|--full|--original) ;; *) exit 2 ;; esac
compile(){
    c++ -std=c++17 -Wall -Wextra -Werror -O3 "$1.cpp" -o "$work/$2"
}
compile ../selectors/squares squares
compile moments moments
compile check check
cd "$work"
./squares >tails
python3 -B "$base/tests.py"
if [[ "$mode" == --moments ]]; then
    python3 -B "$base/tests.py" --moments | diff -u "$base/moments.log" -
    echo 'Regenerated all 16 moment files, coefficient tables and probability calculations.'
    exit 0
fi
if [[ "$mode" == --original ]]; then
    mkdir v1 samples
    cp "$base/"*.hpp "$base/check.cpp" v1/
    ln -s "$base/../law" law
    (cd v1 && patch -s -p0 < "$base/initial.patch")
    compile v1/check check
    python3 -B "$base/run.py" samples fresh | diff -u "$base/fresh.jsonl" -
    for f in samples/*;do cmp "$f" "$base/$f";done
    echo 'Reproduced the four original passes and four incomplete certificates.'
    exit 0
fi
if [[ "$mode" == --full ]]; then
    mkdir draws stress
    python3 -B "$base/run.py" draws dev > full
    python3 -B "$base/run.py" draws fresh >> full
    python3 -B "$base/holdout.py" draws >> full
    diff -u "$base/results.jsonl" full
    for f in draws/*; do
        case "$(basename "$f")" in
            fresh1.*|fresh3.*) folder=additional ;;
            hold*) folder=holdout ;;
            *) folder=revised ;;
        esac
        cmp "$f" "$base/$folder/$(basename "$f")"
    done
    python3 -B "$base/controls.py" stress | diff -u "$base/controls.jsonl" -
    diff -rq "$base/controls" stress
    echo 'Verified all selected ranks, stress cases and probability calculations.'
fi
compile "$base/windows" windows
./windows >windows.tsv
cmp windows.tsv "$base/windows.tsv"
python3 -B "$base/activation.py" windows.tsv | diff -u "$base/activation.json" -
python3 -B "$base/count.py" | diff -u "$base/counts.jsonl" -
echo 'Verified the setup occupancy and the four-row activation bounds.'
compile "$base/construct" construct
compile "$base/correction_test" kernel
python3 -B "$base/root.py" 0
mkdir vectors
./construct fixture vectors | diff -u "$base/construction.log" -
python3 -B "$base/rebuild.py" vectors | diff -u "$base/rebuild.log" -
echo 'Verified nonzero early openings and the shared setup perturbation.'
for j in 0 3;do
    PYTHONPATH="$base" python3 -B -c "from run import instance,samples;instance(samples()[$j])"
    ./kernel "$j" | grep '^matched'
done
bash "$base/../lean-check.sh" moving/Placement.lean | diff -u "$base/lean.log" -
echo 'Lean checked all 14 finite lemmas with warnings treated as errors.'
