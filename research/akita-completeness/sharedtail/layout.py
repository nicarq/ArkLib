"""Integer bounds for the eight-group layout, restricted to the identity-root full rows."""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"columnlaw/eqweights"))
from fullsize import block_weights, q, Q

M = 8**8
BITS = (96, 96, 96, 96, 96, 96, 96, 93, 71)


def product_bound():
    counts, p = block_weights()
    assert counts == [5, 11, 5, 7, 7, 7, 7, 7, 7, 7, 3, 0]
    c = [F(499, 500)*sum(p[j+2:]) for j in range(9)]
    for corner in product((0, 1), repeat=9):
        left = sum(mass*F(47, 54)**sum(corner[:max(0, j-1)]) for j, mass in enumerate(p))
        right = F(1)
        for b, weight in zip(corner, c, strict=True):
            right *= 1-b*weight*F(7, 54)
        assert left <= right
    for cost, weight in zip(BITS, c, strict=True):
        assert (1-weight*F(7, 108))**1000 * 2**cost <= 1
    print("word corners", 2**9, "millibits per atom", *BITS)


def layout(row, interior=False):
    terms = [dict() for _ in range(8)]
    start = (row*256-16768)*8
    stop = start+256*8
    assert 0 <= start < stop <= 710*8*11
    if interior:
        start_in = -(-start//88)*88
        stop = stop//88*88
    else:
        start_in = start
    for plane in range(-(-start_in//11)*11, stop-10, 11):
        for j in range(9):
            h, kind = divmod(plane+j-start, 8)
            assert h not in terms[kind] and h+(kind == 7) < 256
            terms[kind][h] = BITS[j]
    if interior:
        assert all(len(row) == 9*((stop-start_in)//88) for row in terms)
    return terms


@cache
def wrap_codimensions(slots):
    values = {(a-M*b) % q for a, b in product((-1, 0, 1), repeat=2)}-{0}
    ratios = {a*pow(b, -1, q) % q for a in values for b in values} | {0}
    assert len(ratios) == 27
    result = []
    edges = set(slots)
    for bit in range(8):
        for scale in [None, *sorted(ratios)]:
            basis = {}
            for h in range(256):
                if h & (1 << bit):
                    continue
                high = h+(1 << bit)
                row = {}
                for j, coeff in ([(h, 1)] if scale is None else [(high, 1), (h, -scale)]):
                    for t, factor in [(j-1, 1), (j, -M)]:
                        if t in edges:
                            row[t] = (row.get(t, 0)+coeff*factor) % q
                while row:
                    pivot = min(row)
                    value = row[pivot]
                    if not value:
                        del row[pivot]
                    elif pivot not in basis:
                        inv = pow(value, -1, q)
                        basis[pivot] = {k: v*inv % q for k, v in row.items()}
                        break
                    else:
                        for k, v in basis[pivot].items():
                            row[k] = (row.get(k, 0)-value*v) % q
            result.append(16*len(basis))
    return result


def mass(bits):
    return F(1, 1 << (bits//1000))


def comparison(terms, wrap):
    costs = sorted(list(terms.values())*16)
    total = sum(costs)
    worst = max(costs)
    bad = 4*4*mass(total//2)
    if wrap:
        bad += sum(mass(sum(costs[:rank])) for rank in wrap_codimensions(tuple(sorted(terms))))
    else:
        for bit in range(8):
            low = 16*sum(c for h, c in terms.items() if not h & (1 << bit))
            bad += 4*mass(min(low, total-low))
    for k in range(2, 6):
        bad += comb(12, k)*9**(2**k)*mass(total-worst*2**(12-k))
    bad += (comb(12, 6)//2)*2*mass(total//2-32*worst)
    return (Q-1)*mass(total)+12*bad, total


def report():
    assert 2**32-99 == q and Q == q**4
    product_bound()
    totals = [comparison(terms, k == 7) for r in range(66, 93)
              for k, terms in enumerate(layout(r))]
    correction = max(c for c, _ in totals)
    bits = correction.denominator.bit_length()-correction.numerator.bit_length()
    if correction*2**bits > 1:
        bits -= 1
    assert len(totals) == 27*8 and bits >= 131
    print("row/type checks", len(totals), "minimum total millibits", min(t for _, t in totals))
    print("per-type correction at most 2^-"+str(bits))
    combined = (1+2**41)*16*sum(F(110, Q)+c for c, _ in totals)
    assert combined**50*2**3423 < 1
    print("432 blocks combined below 2^(-3423/50)")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    report()
