"""Prescribed-row version of the foldlaw count for one response block.

Reads foldlaw/coverage.py without changing it. For a block type, a readable
height h and an observation dimension D it computes the largest row
projection v for which one of the three foldlaw entropy routes pays for the
list of a single prescribed row, and the number of rows of the block that
can exceed it (the sum of the row projections is at most D + 64 t).
"""
import os
import sys
from functools import lru_cache

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "foldlaw"))
from coverage import entropy, list_bits, possible, window  # noqa: E402

ROW = 131072
TYPES = (("0 3", 0, 8), ("1 2 4 5 10 11", 1, 9))


def certified(h, d, v, bounds, slack):
    m, _, _, loss, saved = bounds
    target = list_bits(v)+slack
    if entropy(h) >= 2*target+1:
        return "one"
    if 32*d-loss >= m*target+1:
        return "all"
    if h == 10 and 2*entropy(8) >= 3*target+1 and 32*d-loss+saved >= m*target+1:
        return "pair"
    return None


def largest(test):
    lo, hi = -1, ROW
    while lo < hi:
        mid = (lo+hi+1)//2
        if test(mid):
            lo = mid
        else:
            hi = mid-1
    return lo


def vstar(h, d, bounds, slack):
    return largest(lambda v: certified(h, d, v, bounds, slack) is not None)


def scan(rows, k, slack):
    """Per h: one-route cap, and the runs of D by number of guaranteed rows."""
    out = {}
    for h in range(1, 12):
        bounds = possible(rows, h)
        _, upper, extra, _, _ = bounds
        one = largest(lambda v: entropy(h) >= 2*(list_bits(v)+slack)+1)
        runs, worst, hist = [], 10, [0]*11
        gaps = []
        for d in range(upper+1):
            v = vstar(h, d, bounds, slack) if d % 1 == 0 else None
            fail = min(10, (d+extra)//(v+1))
            keep = 10-fail
            hist[keep] += 1
            worst = min(worst, keep)
            if not runs or runs[-1][0] != keep:
                runs.append([keep, d, d])
            runs[-1][2] = d
            miss = certified(h, d, (d+extra)//(k-1), bounds, slack) is None
            if miss and (not gaps or gaps[-1][1] != d-1):
                gaps.append([d, d])
            elif miss:
                gaps[-1][1] = d
        out[h] = (one, vstar(h, upper, bounds, slack), upper, extra, worst, hist, runs, gaps)
    return out


def mask_only(slack):
    print("mask entropy alone: largest row projection paid by rho independent masks")
    print("rho  v(98 bits per mask)  v(129 bits per mask)")
    for rho in (1, 2, 8, 22, 44, 45, 65, 109, 110):
        vs = [largest(lambda v: list_bits(v)+slack <= bits*rho) for bits in (98, 129)]
        print(rho, *vs)


def report():
    for slack in (130, 24):
        print("exception exponent", slack)
        for name, b, k in TYPES:
            rows = window(b)
            res = scan(rows, k, slack)
            print("blocks", name, "foldlaw keeps", 11-k)
            print("h max_D added one_route_v all_route_v_at_max_D worst_rows D_count_by_rows[0..10]")
            for h, (one, top, upper, extra, worst, hist, runs, gaps) in res.items():
                assert slack != 130 or worst >= 11-k
                print(h, upper, extra, one, top, worst, *hist)
            print("gaps when one more row is asked (k-1):")
            for h, r in res.items():
                if r[7]:
                    print(" h", h, *(f"[{a},{b}]" for a, b in r[7]))
            print("runs of D with fewer than five guaranteed rows:")
            for h, r in res.items():
                short = [f"{keep}@[{a},{b}]" for keep, a, b in r[6] if keep < 5]
                if short:
                    print(" h", h, *short)
    mask_only(130)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    report()
