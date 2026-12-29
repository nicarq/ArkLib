from fractions import Fraction as R
from itertools import product

from phasegrid import Q, explow, price

assert __debug__


def check():
    colors = [
        i % 3
        for i in range(18)
        for _ in range(3 if i in {0, 2, 4, 6, 8, 10, 12, 16} else 4)
    ]
    assert len(colors) == 64 and all(
        colors[i] != colors[(i + z) % 64] for i in range(64) for z in range(4, 8)
    )
    for i in range(1024):
        rows = [3 * ((16768 + 11 * i + j) % 256) // 64 for j in range(11)]
        present = set(rows)
        assert len(present) <= 2
        major = max(present, key=rows.count)
        partial = {j for j, r in enumerate(rows) if r != major}
        chunks = {(8 * j + l) // 11 for j in partial for l in range(8)}
        assert len(partial) <= 5 and len(chunks) <= 4
        assert all((x + 4) % 8 not in chunks for x in chunks)
    assert all(3 * c // 64 == 6 for c in range(129, 141))
    assert all(
        sum(1 for r in range(12) if (64 * r + u) % 3 == 0) == 4 for u in range(64)
    )
    assert all(
        sum(1 for u in range(64) if u % 3 == i) == [22, 21, 21][i] for i in range(3)
    )
    v = [5911, 4411, 3407, 2729, 2265, 1945]
    for j, n in enumerate(range(7, 13)):
        assert price(n, 40) * Q < explow(R(v[j], 1000))
    fee = R("1.01") * R("1.05") * R("1.000000005") * R("1.004")
    assert fee * Q < explow(R(".064"))
    for m, limits in [
        (7, [5397, 5557, 5790, 6135, 6651, 6803]),
        (8, [5077, 5187, 5347, 5580, 5925, 6030]),
    ]:
        for d, lim in enumerate(limits):
            scores = [
                sum(w * v[m + 4 - h - 7] for w, h in zip((22, 21, 21), loss))
                for loss in product(range(5), repeat=3)
                if sum(loss) <= d
            ]
            assert max(scores) <= 64 * (lim - 3132)
    print("response projections and phase prices ok")


if __name__ == "__main__":
    check()
