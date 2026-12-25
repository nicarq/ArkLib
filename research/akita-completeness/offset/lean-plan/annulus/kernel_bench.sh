#!/bin/bash
# Measures the Lean kernel on the inner loop of the annulus grid of annulus.md ("Finite cover"):
# 64-row Chebyshev steps and 64-term dot products at scale 2^80.  One grid corner of the d = 128
# grid costs one Chebyshev step per axis value (shared) and two 63-term products (m_1 and m_2).
# Usage: kernel_bench.sh <columns> [int].  Values are naturals offset by 2^80 unless `int` is given.
# Was: kernel_bench.sh <columns>.  Each column is one theorem with 125 corners (the sector of
# annulus.md is at most 126 cells high).  Prints the wall time of the `decide +kernel` calls.
set -eu
n=$1
f=$(mktemp -d)/Bench.lean
if [ "${2:-nat}" = int ]; then
cat > "$f" <<LEAN
namespace AnnulusBench
def Q : Int := 2 ^ 80
def cheb (c1 cur prev : List Int) : List Int :=
  List.zipWith (fun p cp => (2 * p.1 * p.2) / Q - cp) (List.zip c1 cur) prev
def dot (a b : List Int) : Int := (List.zipWith (· * ·) a b).foldl (· + ·) 0
def column (c1 x y : List Int) : Nat → List Int → List Int → Int → Int
  | 0, _, _, acc => acc
  | h + 1, cur, prev, acc =>
    column c1 x y h (cheb c1 cur prev) cur (acc + dot x cur / Q + dot y cur / Q)
def c1 : List Int := (List.range 64).map fun (j : Nat) => Q - (Int.ofNat j + 1) * 1234567890123456789
def xs : List Int := (List.range 64).map fun (j : Nat) => Q - (Int.ofNat j + 3) * 2345678901234567891
def ys : List Int := (List.range 64).map fun (j : Nat) => Q - (Int.ofNat j + 5) * 3456789012345678912
LEAN
else
cat > "$f" <<LEAN
namespace AnnulusBench
def Q : Nat := 2 ^ 80
def cheb (c1 cur prev : List Nat) : List Nat :=
  List.zipWith (fun p cp => (2 * p.1 * p.2) / Q + 2 * Q - 2 * p.1 - cp) (List.zip c1 cur) prev
def dot (a b : List Nat) : Nat := (List.zipWith (· * ·) a b).foldl (· + ·) 0
def column (c1 x y : List Nat) : Nat → List Nat → List Nat → Nat → Nat
  | 0, _, _, acc => acc
  | h + 1, cur, prev, acc =>
    column c1 x y h (cheb c1 cur prev) cur (acc + dot x cur / Q + dot y cur / Q)
def c1 : List Nat := (List.range 64).map fun j => Q - (j + 1) * 1234567890123456789
def xs : List Nat := (List.range 64).map fun j => Q - (j + 3) * 2345678901234567891
def ys : List Nat := (List.range 64).map fun j => Q - (j + 5) * 3456789012345678912
LEAN
fi
for k in $(seq 1 $n); do cat >> "$f" <<LEAN
theorem bench$k : (column c1 xs ys 125 c1 (List.replicate 64 (Q - $k)) 0) % 2 < 2 := by
  decide +kernel
LEAN
done
cat >> "$f" <<LEAN
end AnnulusBench
LEAN
lean=${LEAN_EXE:-"$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"}
/usr/bin/time -p "$lean" "$f" 2>&1 | grep -E "error|real"
