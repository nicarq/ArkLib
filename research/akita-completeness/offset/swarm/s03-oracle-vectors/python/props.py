"""Exact property checks of the offset derivation. Prints PASS/FAIL lines; exit 1 on any FAIL.

Usage: python3 -I props.py <path to soundness-final/final_checks.py>
"""
import ast
import hashlib
import itertools
import math
import os
import random
import re
import sys
from decimal import Decimal, getcontext
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import offset_ref as R  # noqa: E402

getcontext().prec = 80
FAILS = []
W = 2**32
Q = R.Q
RHO = F(W - Q, W)
D_DRAWS = 91_652_480


def check(name, ok):
    print(("PASS " if ok else "FAIL ") + name)
    if not ok:
        FAILS.append(name)


def log2(x):
    x = F(x)
    return (Decimal(x.numerator).ln() - Decimal(x.denominator).ln()) / Decimal(2).ln()


def closed_form(radix, q, cap):
    rej = radix - q
    accepted = sum(rej**i * radix**(cap - 1 - i) for i in range(cap))
    return [accepted + rej**(cap - 1) * sum(1 for w in range(q, radix) if w % q == x) for x in range(q)]


def enumerate_law(radix, q, cap, count=1):
    counts = {}
    for words in itertools.product(range(radix), repeat=cap * count):
        pos, out = 0, []
        for _ in range(count):
            v, used, _, _ = R.zq_from_words(words + (0,) * cap, pos, q, cap)
            out.append(v)
            pos += used
        counts[tuple(out)] = counts.get(tuple(out), 0) + 1
    return counts


print("## 1. Exact law of the capped sampler")
for radix, q, cap in [(4, 3, 8), (5, 3, 8), (8, 5, 4), (16, 13, 3), (11, 2, 5), (9, 4, 4)]:
    law = enumerate_law(radix, q, cap)
    check(f"exhaustive law over {radix}^{cap} word tuples (word range {radix}, q {q}, cap {cap}) equals the closed form",
          [law.get((x,), 0) for x in range(q)] == closed_form(radix, q, cap))
for radix, q, cap in [(5, 3, 3), (4, 3, 4), (7, 5, 3)]:
    joint, single = enumerate_law(radix, q, cap, 2), closed_form(radix, q, cap)
    check(f"two consecutive elements of one stream are independent (word range {radix}, q {q}, cap {cap}): "
          f"joint count = product of the single counts for all {q * q} pairs",
          all(joint.get((x, y), 0) == single[x] * single[y] for x in range(q) for y in range(q)))

rho8 = RHO**8
p_high = (1 - rho8) / Q
p_low = p_high + rho8 / 99
check("at q = 2^32 - 99: sum_{i<8} rho^i / 2^32 = (1 - rho^8)/q, the mass of every x >= 99", sum(RHO**i for i in range(8)) / W == p_high)
check("fallback word w in [q, 2^32) gives w mod q = w - q in [0, 98], one word per value (99 < q)",
      sorted(w % Q for w in range(Q, W)) == list(range(99)))
check("the law sums to 1: 99 values of mass (1-rho^8)/q + rho^8/99 and q - 99 of mass (1-rho^8)/q", 99 * p_low + (Q - 99) * p_high == 1)
tv = sum(abs(p - F(1, Q)) * n for p, n in ((p_low, 99), (p_high, Q - 99))) / 2
check("total variation from uniform on Z_q is exactly rho^8 (q - 99)/q", tv == rho8 * F(Q - 99, Q))
print(f"     log2 rho^8            = {log2(rho8):.9f}")
print(f"     log2 TV (one draw)    = {log2(tv):.9f}")
print(f"     log2 (rho^8 - TV)     = {log2(rho8 - tv):.4f}")
check("soundness-final.md E0 '(99/2^32)^8 = 2^-202.97' is rho^8 rounded to two places and bounds the exact TV",
      round(float(log2(rho8)), 2) == -202.97 and tv < rho8)
check("completeness-final.md 1.4 'rho^8 (q - 99)/q < 2^-202.965' holds", log2(tv) < Decimal("-202.965"))
ratio = p_low * Q
print(f"     max pointwise ratio p(x) q - 1 = 2^{log2(ratio - 1):.4f} (the 99 low residues); min ratio 1 - 2^{log2(rho8):.4f}")
eps = D_DRAWS * rho8
print(f"     log2 (D rho^8), D = {D_DRAWS:,} = {log2(eps):.6f}")
check("eps_samp: Pr[some draw falls back] = 1 - (1 - rho^8)^D <= D rho^8 (Bernoulli) = 2^-176.515 (documents' figure, to three places)",
      0 < rho8 < 1 and f"{log2(eps):.3f}" == "-176.515")
print(f"     log2 of the union-bound slack, at most C(D,2) rho^16 = {log2(F(D_DRAWS * (D_DRAWS - 1), 2) * rho8**2):.2f}")
check("D rho^8 also bounds D times the exact per-draw TV", D_DRAWS * tv < eps)
check("E1 table: 619,520 inner offsets per verification and D = 262,528 + 256 * 356,992",
      262_528 + 356_992 == 619_520 and 262_528 + 256 * 356_992 == D_DRAWS)

print("## 2. Totality")
M = W - 1
check("8 words all 2^32 - 1 give 98 after exactly 8 words", R.zq_from_words([M] * 8, 0) == (98, 8, 8, True))
check("7 rejected words then an accepted one give that word, no fallback", R.zq_from_words([M] * 7 + [3], 0) == (3, 8, 7, False))
rng = random.Random(20261224)
total_ok = True
for q in (1, 2, 97, 2**31 - 1, 2**31, Q - 1, Q, Q + 1, M):
    for _ in range(20000):
        mode = rng.randrange(4)
        words = [M if mode == 1 else min(M, q + rng.randrange(99)) if mode == 2 else max(0, q - rng.randrange(3)) if mode == 3
                 else rng.randrange(W) for _ in range(8)]
        v, used, rej, fb = R.zq_from_words(words, 0, q)
        total_ok &= 0 <= v < q and 1 <= used <= 8 and fb == (rej == 8)
check("180,000 random and adversarial 8-word inputs over 9 moduli: output in Z_q, 1 to 8 words read", total_ok)

print("## 3. Low digits after adding the offset")


def low_digit(b, x):
    return (x + b // 2) % b - b // 2


for level, base, ndig in ((2, 16, 2), (3, 32, 1), (4, 64, 1), (5, 64, 1)):
    span, low = R.WINDOWS[level]
    offs = [low + (b % span) for b in range(256)]
    exact = sorted(offs) == sorted(list(range(low, low + span)) * (256 // span))
    uniform = True
    for z in range(-5000, 5001):
        cells = {}
        for o in offs:
            y, cell = z + o, []
            for _ in range(ndig):
                dgt = low_digit(base, y)
                cell.append(dgt)
                y = (y - dgt) // base
            cells[tuple(cell)] = cells.get(tuple(cell), 0) + 1
        uniform &= len(cells) == span and set(cells.values()) == {256 // span}
    check(f"L{level}: the 256 byte values give each offset of [{low}, {low + span - 1}] exactly {256 // span} times, and for every "
          f"z in [-5000, 5000] the {ndig} low balanced base-{base} digit(s) of z + o take each of the {span} values {256 // span} times",
          exact and uniform and span == base**ndig)

HALFQ = Q // 2
for b in (8, 16, 32, 64):
    depth = 1
    while b**depth < Q:
        depth += 1
    reach = (b // 2 - 1) * (b**depth - 1) // (b - 1)
    hi = min(reach, HALFQ)
    lo = hi - Q + 1
    counts = [0] * b
    for r in range(b):
        dgt = low_digit(b, r)
        first = lo + ((dgt - lo) % b)
        counts[r] = 0 if first > hi else (hi - first) // b + 1
    assert sum(counts) == Q
    tv_digit = sum(abs(F(c, Q) - F(1, b)) for c in counts) / 2
    r = Q % b
    check(f"base {b} (depth {depth}, lift [{lo}, {hi}]): low field digit of a uniform Z_q element is not uniform; "
          f"exact TV = r(b - r)/(bq) with r = q mod b = {r}, = 2^{log2(tv_digit):.3f}; with the capped sampler at most 2^{log2(tv_digit + tv):.3f}",
          tv_digit == F(r * (b - r), b * Q) and tv_digit > 0)
check("x + u mod q is a bijection of u, so x + u has the law of u shifted: same TV from uniform for every x (checked on q = 13 by enumeration)",
      all(sorted((x + u) % 13 for u in range(13)) == list(range(13)) for x in range(13)))

print("## 4. Address encoding")


def comparable(a, b):
    return a.startswith(b) or b.startswith(a)


edge = [0, 1, 2, 5, 7, 255, 256, 65536, 2**24, 2**32 - 1]
digests = [R.digest_init(), bytes(32), bytes([255]) * 32]
inputs = {R.xof_input(d, R.site_tag(lv, ob, gr), j) for d in digests for lv in edge for ob in edge for gr in edge for j in edge}
check("H_off inputs: 30,000 addresses (d, level, object, group, chunk) give 30,000 distinct inputs, all 84 bytes, so none is a "
      "proper prefix of another", len(inputs) == 30000 and {len(x) for x in inputs} == {84})
messages = [b"", b"\0", bytes(8), bytes(16), (1).to_bytes(8, "little"), bytes(8) + b"x", b"ab", b"abc", bytes([7]) * 136]
steps = [R.T_DIG + d + R.le64(len(m)) + m for d in digests for m in messages]
check("H_dig step inputs for 27 distinct (d, m), including messages that are prefixes of each other, are pairwise not prefix-comparable",
      all(not comparable(a, b) for a, b in itertools.combinations(steps, 2)))
check("FINDING O1: the creation input T_DIG (32 bytes) is a proper prefix of every H_dig step input (>= 72 bytes); "
      "the H_dig input set is not prefix-free", all(s.startswith(R.T_DIG) and len(s) >= 72 for s in steps))
diff = next(i for i in range(32) if R.T_DIG[i] != R.T_OFF[i])
check(f"T_DIG and T_OFF first differ at byte {diff} ('d' against 'x'), so no H_dig input is prefix-comparable with an H_off input",
      diff == 17 and not any(comparable(s, x) for s in steps + [R.T_DIG] for x in list(inputs)[:200]))
d0 = R.digest_init()
split = R.digest_step(R.digest_step(d0, b"hello "), b"world")
joined = R.digest_step(d0, b"hello world")
with_empty = R.digest_step(R.digest_step(R.digest_step(d0, b"hello "), b""), b"world")
check("FINDING O2/O3: d depends on message boundaries and on empty absorbs, which the sponge does not see "
      "(split, joined and split-with-empty give three digests)", len({split, joined, with_empty}) == 3)
d1 = R.digest_step(d0, b"statement")
long_w = R.window_offsets(d1, 3, 0, 9000)
long_z = R.zq_offsets(d1, R.site_tag(1, 2, 0), 9000, 2**31)[0]
check("offsets of a site do not depend on the requested length (window and Z_q, lengths 0, 1, 4095, 4096, 4097, 8192 of 9000)",
      all(R.window_offsets(d1, 3, 0, n) == long_w[:n] and R.zq_offsets(d1, R.site_tag(1, 2, 0), n, 2**31)[0] == long_z[:n]
          for n in (0, 1, 4095, 4096, 4097, 8192)))
check("FINDING O6: with sequential word use, a rejection moves every later element of the chunk "
      "(fixed 8-word slots would not): the known-answer chunk reads 4,097 words for 4,096 elements",
      R.zq_from_words([Q, 5, 6], 0)[:2] == (5, 2))

print("## 5. Agreement with the documents' own script")
path = sys.argv[1]
tree = ast.parse(open(path).read())
wanted_funcs = {"protocol_tag", "digest_step", "digest_chain", "site_tag", "chunk_stream", "window_offsets", "zq_element", "zq_offsets"}
wanted_names = {"EDIT_TAG_NAMES", "CHUNK", "ZQ_CAP", "OBJ", "Q32"}
ns = {"hashlib": hashlib, "math": math, "re": re, "os": os}
for node in tree.body:
    if isinstance(node, ast.FunctionDef) and node.name in wanted_funcs:
        exec(compile(ast.Module([node], []), path, "exec"), ns)
    elif isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id in wanted_names for t in node.targets):
        exec(compile(ast.Module([node], []), path, "exec"), ns)
ns["T_DIG"], ns["T_OFF"] = (ns["protocol_tag"](n) for n in ns["EDIT_TAG_NAMES"])
check("final_checks.py defines all eight derivation functions and Q32 = 2^32 - 99", wanted_funcs <= set(ns) and ns.get("Q32") == Q)
msgs = [bytes(rng.randrange(256) for _ in range(n)) for n in (0, 1, 8, 40, 136, 500)]
dd = R.digest_init()
for m in msgs:
    dd = R.digest_step(dd, m)
check("side digest: same chain value as final_checks.py digest_chain on six messages", ns["digest_chain"](msgs) == dd)
check("window offsets: same as final_checks.py at L2 (131,072), L3 (65,536), L4 (32,768), L5 (16,384)",
      all(ns["window_offsets"](dd, ns["site_tag"](lv, 1), n, R.WINDOWS[lv][1], bits) == R.window_offsets(dd, lv, 0, n)
          for lv, n, bits in ((2, 131072, 8), (3, 65536, 5), (4, 32768, 6), (5, 16384, 6))))
check("Z_q offsets: same as final_checks.py on (level 1, t, 225,280), (level 0, e, 262,144) and the known-answer chunk with a rejection",
      all(ns["zq_offsets"](dd, ns["site_tag"](lv, ob), n) == R.zq_offsets(dd, R.site_tag(lv, ob, 0), n)[0]
          for lv, ob, n in ((1, 2, 225280), (0, 5, 262144)))
      and ns["zq_element"]([Q, 5, 6, 7, 8, 9, 10, 11]) == (5, 2))

print(f"\n{'ALL PASS' if not FAILS else 'FAILURES: ' + str(len(FAILS))}")
sys.exit(1 if FAILS else 0)
