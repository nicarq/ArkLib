"""Numerical experiment for rowhash.md section 5: a T1 row with one active entry.

Ring R = F_p[X]/(X^d + 1). The map is F_c(u) = D(u) * (u - c), where D(u) is the
digit polynomial of coefficient 0 of u (one "native group" out of d): balanced
base-b digits d_0 + d_1 X of that coefficient. This is the shape of T1[k] when
the only nonzero S1 entry of row k is a single digit slot of an image
t = x_j + c and that slot sits in column j. Exhaustive over u, exact counts.
"""
import math
import sys
from collections import Counter


def digit_poly(v, p, b, d):
    v = (v + p // 2) % p - p // 2
    d0 = (v + b // 2) % b - b // 2
    out = [d0 % p, ((v - d0) // b) % p] + [0] * (d - 2)
    return out


def mul(a, c, p, d):
    out = [0] * d
    for i, ai in enumerate(a):
        if ai:
            for j, cj in enumerate(c):
                if i + j < d:
                    out[i + j] = (out[i + j] + ai * cj) % p
                else:
                    out[i + j - d] = (out[i + j - d] - ai * cj) % p
    return tuple(out)


def law(p, d, c):
    b = math.isqrt(p) + 1
    cnt = Counter()
    dp = [digit_poly(v, p, b, d) for v in range(p)]
    u = [0] * d
    for idx in range(p ** d):
        t = idx
        for i in range(d):
            u[i] = t % p
            t //= p
        cnt[mul(dp[u[0]], [(a - e) % p for a, e in zip(u, c)], p, d)] += 1
    return cnt


def tv(a, b, n):
    return 0.5 * sum(abs(a.get(k, 0) - b.get(k, 0)) for k in set(a) | set(b)) / n


if __name__ == '__main__':
    print("p d | image/space | TV(law, uniform) | TV(law at c=0, law at c) | max multiplicity | 1/e =", f"{math.exp(-1):.4f}")
    for p, d in [(31, 2), (101, 2), (307, 2), (1009, 2), (13, 4), (31, 4)]:
        n = p ** d
        l0 = law(p, d, [0] * d)
        c = [(7 * i + 3) % p for i in range(d)]
        lc = law(p, d, c)
        unif_tv = 0.5 * (sum(abs(v - 1) for v in l0.values()) + (n - len(l0))) / n
        marg = Counter(k[d - 1] for k in l0.elements())
        marg_tv = 0.5 * sum(abs(marg.get(v, 0) / n - 1 / p) for v in range(p))
        print(f"{p} {d} | {len(l0)/n:.4f} | {unif_tv:.4f} | {tv(l0, lc, n):.4f} | {max(l0.values())} | "
              f"top-coefficient marginal TV {marg_tv:.4f}")
    sys.exit(0)
