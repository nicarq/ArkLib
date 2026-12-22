import hashlib
from collections import Counter
from fractions import Fraction as F
from math import ceil, comb, factorial
from pathlib import Path

from support import D, Q, cos, root, rs


def check_source():
    digest = hashlib.sha256(
        (Path(__file__).resolve().parents[1] / "Statement.lean").read_bytes()
    ).hexdigest()
    print("Statement.lean", digest)
    assert digest == "0da1e9c570275d54f19a5f0abcb4e2fd7933ac2f49b7409eee527780c66e59b0"


def check_packing():
    cap = 0
    for r in range(1, 128, 2):
        for phase in range(256):
            a = [max(abs(x) for x in cos(2 * r * k - phase)) for k in range(128)]
            b = sum(a[:16]) + sum(a[64:80])
            for j in (1, 2, 3):
                for k in range(16):
                    b += 2 * max(a[k + 16 * j], a[k + 64 + 16 * (4 - j)])
            cap = max(cap, b)
    peak = ceil((F(8 * cap, D) / (1 - F(22, 7) ** 2 / (2 * 512**2))) ** 2)
    assert 32 * 14336 <= peak <= 64 * 14336
    assert peak**2 + (64 * 14336 - peak) ** 2 <= 64 * 103000**2
    assert 384 * 64 + 512 <= 416 * F(7766, 1000) ** 2
    assert 384 * 103000**2 + 512 * 14336**2 <= 416 * 100230**2
    print("packing", peak, 103000, "weighted", 100230)


def upper_exp(x):
    z = abs(x)
    assert z <= 31
    t = F(1)
    u = t
    for k in range(1, 121):
        t = t * z / k
        u += t
    if x < 0:
        upper = 1 / u
    else:
        upper = u + t * z / 121 / (1 - z / 122)
    return ceil(2**100 * upper)


def colex():
    layers = []
    rank = 2**98
    for k in range(31, 0, -1):
        if rank == 0:
            break
        n = max(i for i in range(k, 129) if comb(i, k) <= rank)
        cnt = comb(n, k)
        assert n >= 4
        layers.append((n, k, cnt))
        rank -= cnt
    assert not rank
    verts = sorted({0, 121} | {121 - n for n, _, _ in layers if n < 121})
    for t in verts:
        cost = sum(
            cnt * upper_exp(F(245 * t, 1000) - F(k, n) * max(0, t - max(0, 121 - n)))
            for n, k, cnt in layers
        )
        assert cost <= 2**198
    print("colex layers, vertices", len(layers), len(verts))


def power_product(a, b):
    out = Counter()
    for (k, i), v in a.items():
        for (l, j), w in b.items():
            if k + l <= 4:
                out[k + l, i + j] += v * w
    return out


def eighth_t():
    terms = {
        (k, i): F(factorial(2 * k) * comb(2 * k, i), factorial(i) * factorial(k))
        for k in range(1, 5)
        for i in range(2 * k + 1)
    }
    work = {(0, 0): F(1)}
    log = Counter()
    for d in range(1, 5):
        work = power_product(work, terms)
        for k, x in work.items():
            log[k] += (-1) ** (d - 1) * x / d
    assert min(log.values()) >= 0
    v = F(352, 7)
    lam = 56 / (2 * v)
    m = {(0, 0): F(1)}
    for (k, i), x in terms.items():
        m[k, 0] = m.get((k, 0), F(0)) + x * lam**i
    bulk = {(k, 0): F(factorial(2 * k), factorial(k)) for k in range(5)}
    for i in range(63):
        m = power_product(m, bulk)
    upper = F(2**32, Q) ** 1024 * factorial(4) * (16 * v) ** 8 * m[4, 0] + F(
        218 * 103000**8, 2**289
    )
    assert upper <= 9729**8
    print("T spectral eighth norm", float(root(upper, 8, 1000)))


def check_marginals():
    rho = F(2**32, Q) ** 1024
    exc = F(218, 2**289)

    def rank(d):
        return F(2**32, Q) ** 512 * sum(F(1, 4 ** (16 - i)) for i in range(1, d + 1))

    width = 65536
    assert (64 + 2 * F(150, 4) * 24) * 27 <= width
    bias = F(11, Q**4)
    var = 416 * (F(sum(i**4 for i in range(-8, 8)), 16) - F(43, 2) ** 2)
    assert var == 157352
    assert 4816 * rho + 14336 * (exc + bias) <= 4817
    energy = (
        rho * var
        + 9520**2 * exc
        + 2 * rank(2) * (224 * 43) ** 2
        + bias * (224 * width) ** 2
    )
    assert energy <= 397**2
    spec = 2 * 4760**2 + 4 * 56 * 4760 + 56 * 3584
    moment = (
        rho * spec
        + 103000**2 * exc
        + 128 * 416**2 * (bias * width**4 + 2 * rank(4) * 8**4)
    )
    assert moment <= 6827**2
    print("live U centered and R second norms", float(rs(energy)), float(rs(moment)))
    eighth_t()


def indices():
    for slot in range(11):
        digits = [divmod(8 * slot + i, 11) for i in range(8)]
        assert len({j for j, d in digits}) <= 2
        assert sum(d == 10 for j, d in digits) <= 1
        words = {
            (g, p, 16 * t + l) for g, p in digits for t in range(16) for l in range(16)
        }
        assert len(words) == 2048
    assert 256 * 66 >= 16768 and 256 * 109 <= 16768 + 11 * 1024
    for cell in range(3520):
        data = set()
        for i in range(128 * cell, 128 * cell + 128):
            group, y = divmod(i, 2048)
            plane, k = divmod(y, 256)
            word = 256 * group + k
            row, v = divmod(word, 512)
            coord, j = divmod(v, 128)
            data.add((row, coord, plane))
            assert row == cell // 32 and j == i % 128
        assert len(data) == 1
    for row in range(109):
        for half in range(2):
            first = 15808 + 128 * row + 64 * half
            for slot in range(first, first + 64):
                assert (slot - 15808) // 64 == 2 * row + half
                assert slot < 29760
    assert 29760 == 15808 + 109 * 128
    assert len({171 * (j - 2) % 512 for j in range(512)}) == 512
    print("checked E1, T1 half positions and permutation")


if __name__ == "__main__":
    check_source()
    check_packing()
    colex()
    check_marginals()
    indices()
