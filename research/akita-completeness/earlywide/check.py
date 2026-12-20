import json
import sys
from collections import defaultdict
from fractions import Fraction as F
from math import comb
from pathlib import Path

Q = 2**32 - 99
MASK_BITS = 128 * 1024


def layout(root):
    catalog = json.loads((root / "witness/input/fp32_dense.aks").read_text())
    (schedule,) = [
        r["schedule"]
        for r in catalog["rows"]
        if r["schedule"]["root"]["input_witness_len"] == 2**30
    ]
    params = schedule["root"]["params"]
    assert params["source_encoding"] == "CanonicalCoefficientTable"
    (g,) = params["groups"]["entries"]
    (h,) = schedule["recursive_folds"][0]["params"]["groups"]["entries"]
    assert g["profile"]["inner"]["digits"] == {"log_basis": 7, "num_digits": 5}
    assert g["profile"]["blocks"]["live_blocks"] == 1024
    assert g["profile"]["blocks"]["positions_per_block"] == 512
    assert g["profile"]["inner"]["matrix"]["input_width"] == 2560
    assert h["profile"]["inner"]["matrix"]["input_width"] == 256
    assert g["opening"]["num_digits_fold"] == 6 and g["opening"]["log_basis_open"] == 3
    assert (
        g["opening"]["opening_method"]["SubringCoefficientPacking"][
            "challenge_subring_dimension"
        ]
        == 64
    )
    assert (
        h["opening"]["opening_method"]["SubringCoefficientPacking"][
            "challenge_subring_dimension"
        ]
        == 128
    )
    assert g["opening"]["fold_challenge_config"] == {"count_pm1": 31, "count_pm2": 10}
    assert (comb(64, 31) * comb(33, 10)).bit_length() - 1 + 41 == 128
    assert 1024 * 512 * 2048 == 2**30
    assert 1024 * 51 * 64 < Q // 2 and 2 * 7**2 < Q and 2560 * 6 == 256 * 60
    assert 128 * 512 * 2048 == 2**27 and 128 * 512 == 65536
    print("schedule and masks", 2**30, MASK_BITS)


def cyclic_peak(m):
    period = 4 * m
    center = 64 * (m - 1)

    def coeff(j):
        return sum(
            (-1) ** i * comb(128, i) * comb(j - m * i + 127, 127)
            for i in range(j // m + 1)
        )

    count = sum(coeff(j) for j in range(center % period, 2 * center + 1, period))
    v = [1] + [0] * (period - 1)
    for _ in range(128):
        acc = sum(v[-m:])
        nxt = []
        for j in range(period):
            acc += v[j] - v[j - m]
            nxt.append(acc)
        v = nxt
    assert count == v[center % period] == max(v) and sum(v) == m**128
    assert (period * count - m**128) * 2**18 < m**128
    print("interval and period", m, period, "relative excess below 2^-18")


def early():
    least = 10**6
    for r in range(60):
        candidates = [
            c
            for c in range(2560)
            if 30 * (c // 5) >= 256 * r and 6 * c + 6 <= 256 * (r + 1)
        ]
        p = sum(c % 5 < 4 for c in candidates)
        t = len(candidates) - p
        assert len({c // 5 for c in candidates}) <= 9
        least = min(least, 7 * p + 4 * t - 3 * r)
        for c in candidates:
            assert all((30 * (c // 5) + i) // 256 >= r for i in range(30))
            assert all((6 * c + i) // 256 == r for i in range(6))
    assert least == 79
    print("minimum early margin per coefficient", least)
    return least


def projection(start, stop, local):
    lanes = 1 if local else 16
    forward = defaultdict(list)
    count = [0, 0, 0]
    for c in range(2560):
        for u in range((3 - int(local)) - int(c % 5 == 4)):
            row, j = divmod(6 * c + u, 256)
            if row in range(start, stop):
                forward[j].append((row, c, u))
    for j in range(256):
        found = []
        for row in range(start, stop):
            c, u = divmod(256 * row + j, 6)
            if c % 5 == 4:
                keep = u < (1 if local else 2)
            else:
                keep = u < (2 if local else 3)
            if keep:
                found.append((row, c, u))
        assert forward[j] == found
        for _, c, u in found[1:]:
            count[u] += lanes
    assert (
        len({(16 * t + l) % 2048 for t in range(128) for l in range(lanes)})
        == 128 * lanes
    )
    assert {16 * t % 32 for t in range(128)} == {0, 16}
    print(
        "rows", start, stop - 1, "lanes", lanes, "differences", count, "sum", sum(count)
    )
    return sum(count)


def apply_mask(x, n, mask):
    y = 0
    for i in range(n):
        if mask >> i & 1:
            y ^= (x << i) | (x >> (n - i))
    return y % (1 << n)


def controls():
    assert 2**32 < 2 * Q
    assert F(2**32, Q) ** 65536 < 2
    assert F(2**32, Q) ** (9 * 2048) < 2
    assert F(99 * 2**24, 2**32) < F(1, 2)
    assert 2**27 // 2**24 == 8
    assert 2**32 == 16 * 128**4
    assert F(1, 1) + F(1, 2**18) < F(2**18, 2**18 - 1)
    assert 2560 * 2048 == 40 * 2**17
    assert F(1, 1) - F(2**17, 2**18) == F(1, 2)
    print("large density below 2^8 times 2^40")
    for period in (64, 512):
        seen = set()
        for n in range(period):
            x = n
            digits = []
            for _ in range(2 if period == 64 else 3):
                d = (x + 4) % 8 - 4
                x = (x - d) // 8
                digits.append(d)
            seen.add(tuple(digits))
        assert len(seen) == period
    for n in (4, 8):
        for mask in range(1 << n):
            assert (len({apply_mask(x, n, mask) for x in range(1 << n)}) == 1 << n) == (
                mask.bit_count() % 2 == 1
            )
    print("radix-eight maps and small even/odd mask controls passed")


def main():
    root = (
        Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[1]
    )
    layout(root)
    for m in [16, 128]:
        cyclic_peak(m)
    controls()
    margin = early()
    for local in (True, False):
        w = 128 if local else 2048
        n = min(projection(0, 32, local), projection(32, 60, local))
        assert n == (1893 if local else 49408)
        rank = F(240, 2 ** (margin * w))
        density = 2 if local else 2**48
        opening = F(2 * 128 * density, 8 ** (n - 127))
        fee = rank + opening
        if local:
            assert fee * 2**64 < F(1, 2**5220)
            print("local exception at 2^-64 below 2^-5220")
        else:
            assert fee * 2**MASK_BITS < F(1, 2**16714)
            assert fee * 2**64 < F(1, 2**147722)
            print(
                "large exception at 2^-64 below 2^-147722 and all masks below 2^-16714"
            )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    main()
