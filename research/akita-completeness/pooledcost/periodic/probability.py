import json
import os
import sys
from fractions import Fraction as F
from hashlib import sha256
from math import factorial
from pathlib import Path

if not __debug__:
    raise RuntimeError("Use assertions")
src = Path(os.environ["SRC"])
sys.path.insert(0, str(src / "pairedlanes"))
prices = Path(os.environ["TARIFF"])
assert (
    sha256(prices.read_bytes()).hexdigest()
    == "e9b60fa3d5c00275d11807389955fd828d6cc5c4ee4845892864f555720c132e"
)
import prices_mean as p

q = 2**32 - 99
(schedule,) = [
    a["schedule"]
    for a in json.loads((src / "witness/input/fp32_dense.aks").read_bytes())["rows"]
    if a["schedule"]["root"]["input_witness_len"] == 2**30
]
levels = [schedule["root"], *schedule["recursive_folds"][:2]]
assert [l["input_witness_len"] for l in levels] == [2**30, 57546368, 3908608]
entries = [l["params"]["groups"]["entries"] for l in levels]
assert all(len(e) == 1 for e in entries)
opening = [e[0]["opening"] for e in entries]
assert [(1 << o["log_basis_open"], o["num_digits_fold"]) for o in opening] == [
    (8, 6),
    (16, 3),
    (16, 3),
]
assert [o["opening_method"] for o in opening] == [
    {"SubringCoefficientPacking": {"challenge_subring_dimension": d}} for d in [64, 128]
] + ["EvaluationTrace"]
assert [e[0]["profile"]["group"]["num_vars"] for e in entries] == [30, 26, 22]
assert 2**31 < q < 2**32
assert p.t.DENSITY == F(201, 200)
assert F(251, 250) * F(2**32, q) ** 3072 < p.t.DENSITY
assert p.t.S == 512 * 10**9
assert p.quote.G == p.t.S - F(3, 5) * 509958579976
assert p.LOW[:3] == (1, 0, 314704)
assert p.kernel("pairs", 0, 2)[2] == 314704
assert F(43, 2) * 2 * 448 == 19264
assert F(1513, 4) * 2 * 832 == 629408


def exp_minus(x):
    return 1 / sum(x**j / factorial(j) for j in range(151))


def union(n, r, left, right):
    def side(t):
        return exp_minus(F(t**2, 2 * r))

    return n * (side(left) + side(right))


def show(k, x):
    print(k, "%.12g" % float(x), flush=True)


def history():
    l1 = union(256 * 2048, 110 * 31 * 16, 2185, 1912)
    assert l1 < F(15, 10**10)
    full = union(2560 * 2048, 1024 * 71 * 64**2, 149797, 112348)
    assert full < F(32792826, 10**10)
    constant = 128 * exp_minus(F(1756**2, 2 * 1024 * 71))
    assert 1755 * 64 == 112320 and 1756 * 64 > 112347
    assert constant < F(8, 10**8)
    lone = 0
    assert 1024 * 51 < 112348
    pow_fail = 2**64 * exp_minus(F(128))
    codec = F(2**64, 2**161)
    tensor = F(22, q**4)
    others = pow_fail + codec + tensor
    assert others < F(1, 2**96)
    for k, v in [
        ("L0 general", full),
        ("L0 constant", constant),
        ("L0 at one", lone),
        ("L1 general", l1),
        ("remaining stops", others),
    ]:
        show(k, v)
    return dict(
        general=others + full + l1,
        constant=others + constant + l1,
        ones=others + l1,
        selected=others + F(2, 2**28672),
    )


def moments(kind):
    p.KIND = kind
    p.signed_mean.cache_clear()
    upper = p.bound(kind, F(1))[0]
    signed = p.signed_mean(F(1))
    eps2 = upper[1] - 629408
    second, fourth, _ = signed
    assert eps2 <= 127181 and second <= 715612 and fourth <= 1582698534560
    print(kind, "absolute moments", upper)
    print(kind, "signed second and fourth", second, fourth)
    return eps2, fourth


def witness_probability(m, eps2, fourth, c):
    a = 629408 * m - eps2
    den = (2293**2 - c) ** 2
    return m - (fourth - 2 * c * a + c * c * m) / den


def report():
    stops = history()
    norms = p.quote.total_cost(True)
    for k in (2, 24):
        show(f"guard norm {k}", norms[k])
    assert norms[24] <= F(216700, 10**6)
    split = p.norms(4, True)[24]
    assert split <= F(227616, 10**6)
    for k, x in [("whole", norms[24]), ("split", split)]:
        tail = (x / F(99, 100)) ** 24
        show(f"guard {k} exclusion", tail)
        assert tail < F(5, 10**16)
    image_loss = F(5, 10**12)
    loss = image_loss + F(1, 2**39) + F(5, 10**16)
    for name, z in stops.items():
        show(f"{name} guard exclusion with all reserves", z + loss)
    assert stops["general"] + loss < F(328, 10**5)
    assert stops["constant"] + loss < F(8047, 10**11)
    for kind, removed, floor in (
        ("pairs", F(6573, 10**9), 944433193),
        ("triple", F(2592, 10**12), 948728258),
    ):
        ep, fourth = moments(kind)
        m = 1 - removed
        d = 2293**2
        a = 629408 * m - ep
        c = (d * a - fourth) / (m * d - a)
        assert 0 < c < min(d, 2 * 629408)
        val = witness_probability(m, ep, fourth, c)
        assert val > F(floor, 10**9)
        print(
            kind, "removed", removed, "shift", c, "lower billionths", val * 10**9 // 1
        )


if __name__ == "__main__":
    report()
