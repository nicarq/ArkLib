import itertools
import random
import runpy
import subprocess
from fractions import Fraction as F
from pathlib import Path
from tempfile import TemporaryDirectory

import dense
import physical
import shift_budget
import shift_moments as moments
from polynomial import Q
from shared import _digest, _read

assert __debug__
HERE = Path(__file__).resolve().parent
PREFIX = "83290459c1c94400b2b1008638c03d0d238a4b675e5f5c190da3a3683249ea9e"


def _fixture():
    setup, request = dense.fixture()
    marker = (-8 * sum(16**j for j in range(8) if j != 2)) % Q
    rng = random.Random(15)
    for i, v in enumerate(setup):
        if v == marker:
            setup[i] = sum(rng.randrange(-8, 8) * 16**j for j in range(8) if j != 2) % Q
    return setup, request


def _trace(work, setup, request):
    (work / "setup.bin").write_bytes(setup.tobytes())
    subprocess.run([work / "trace"], cwd=work, input=request, text=True, check=True)
    assert (
        _digest(work / "first.i8") == dense.FIRST
        and _digest(work / "prefix.i8") == PREFIX
    )
    return _read(work / "images.i64", "q")


def _candidates(work, request, check_profile=False):
    x = _read(work / "prefix.i8", "b")
    y = _read(work / "third.i8", "b")
    taps = [t + i for t in dense.STARTS for i in (0, 1)] + list(range(36, 53))
    mask = physical.later(
        physical.word_from_support(taps, sum(1 << j for j in range(1, 14, 2)))
    )
    assert list(map(int, request.split()[-5 * 128 : -4 * 128])) == mask

    def col(h, k):
        i = (h * 1024 + k) * 128
        return x[i : i + 128]

    def cap(a):
        return sum(sorted(map(abs, a))[-31:])

    other = [sum(cap(col(h, k)) for h in range(30) if h != 25) for k in range(1024)]
    assert max(b + cap(col(25, k)) for k, b in enumerate(other)) == 298

    def response(a):
        return [
            sum(a[i - j] * mask[j] * (1 if i >= j else -1) for j in taps)
            for i in range(128)
        ]

    images = [response(col(25, k)) for k in range(1024)]
    if check_profile:
        shift_budget.profile(col, images, other)
    eligible = {}
    for j in range(272, 512):
        cells = {}
        for h in range(6):
            k, d = divmod(512 * h + j, 3)
            z = images[k]
            if d < 2:
                if other[k] or not any(col(25, k)):
                    break
                if d:
                    z = [(u + 8) // 16 for u in z]
                row = dense.pack([(u + 8) % 16 - 8 for u in z])
            else:
                if max(map(abs, z)) + other[k] > 119:
                    break
                row = [0] * 128
            i = (512 * h + j) * 128
            assert row == y[i : i + 128].tolist()
            cells[h] = row
        if len(cells) == 6:
            eligible[j] = cells
    assert len(eligible) == 71
    return eligible


def _targets(columns):
    rng = random.Random(387)
    targets = []
    fixed = 0
    top = 7 * (16**8 - 1) // 15
    for p in range(300):
        start = (3312 + 8 * p) % 512
        z = -8 * sum(16**d for d in range(8) if start + d in columns)
        if z:
            assert top - Q < z <= top
            fixed += 1
            targets.extend([z % Q] * 128)
        else:
            targets.extend(rng.randrange(Q) for _ in range(128))
    assert fixed == 115 and Q**5 > 2**140
    print("fixed", fixed, "free", 300 - fixed)
    return targets


def _rest():
    distribution = runpy.run_path(str(HERE.parent.parent / "reference/prices.py"))[
        "distribution"
    ]
    table = [
        tuple(map(int, line.split()))
        for line in (HERE.parent / "l3/direct11.txt").read_text().splitlines()
    ]
    scale = 512 * 10**9
    assert all(a < c and b <= d for (a, b), (c, d) in itertools.pairwise(table))
    assert dict(table)[86050] < scale
    total = 0
    for n, k, c in [(5, 14336, 80), (4, 14560, 160), (5, 224, 272 - 34)]:
        law = distribution(table, n, k)
        assert max(b for b, _ in law) < scale
        total += F(c * sum(b * y for b, y in law), scale * 2 ** (512 * n)) * F(
            2**32, Q
        ) ** (128 * n)
    print("remaining mean upper, billionths", -(-total * 10**9 // 1))
    return total


def _check(eligible):
    order = sorted(
        eligible, key=lambda j: -sum(v * v for row in eligible[j].values() for v in row)
    )
    base, intercepts = moments.envelope(dense.pack([-8] * 128), 5, [49, 53, 56, 59, 63])
    for n in (33, 34, 35):
        cells = [[eligible[j][h] for j in order[:n]] for h in range(6)]
        results = {
            v: (mu, var, cost) for v, mu, var, cost in moments.gap(cells, intercepts)
        }
        print(
            "columns",
            n,
            "baseline up, millionths",
            -(-n * base * 10**6 // 1),
            "saving up, millionths",
            {v: -(-t * 10**6 // 1) for v, (_, _, t) in results.items()},
            flush=True,
        )
        if n == 33:
            assert all(t > F(25, 1000) for _, _, t in results.values())
        if n == 35:
            assert n * base > F(1, 2)
        if n == 34:
            mu, var, cost = results[56]
            assert 1 < mu < F(1003, 1000) and var < F(1007, 10**6)
            assert cost < F(1453, 100000) and n * base < F(487, 1000)
    residual = _rest()
    assert residual < F(101, 10000)
    good = 1 - residual / (F(1, 2) - 34 * base)
    assert good > F(1, 4)
    assert F(1, 4) * F(2, 5) / 2**129 > F(25792, 10000) / 2**136
    return set(order[:34])


def replay(work):
    moments.reduced()
    physical.build(HERE.parent, work, HERE / "dense.cpp")
    setup, request = _fixture()
    actual = _trace(work, setup, request)
    cert = dense.directions(work)
    eligible = _candidates(work, request, check_profile=True)
    columns = _check(eligible)
    target = _targets(columns)
    for t, z in dense.lift(cert, actual, target).items():
        for j, v in enumerate(z):
            setup[128 * t + j] = (setup[128 * t + j] + v) % Q
    assert _trace(work, setup, request).tolist() == target
    assert _candidates(work, request) == eligible
    y = _read(work / "third.i8", "b")
    for j in columns:
        for h in range(6, 11):
            i = 512 * h + j
            assert 3312 <= i < 5712 and y[
                i * 128 : (i + 1) * 128
            ].tolist() == dense.pack([-8] * 128)
        assert 11 * 512 + j >= 5904
    print("chosen", sorted(columns), "third", _digest(work / "third.i8"))


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        replay(Path(tmp))
