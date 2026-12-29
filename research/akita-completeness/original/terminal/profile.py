import sys
from pathlib import Path

from law import F, Q, cache, ceil, comb, log2, rec, rr, sqrt_up

if __name__ == "__main__" and len(sys.argv) > 1:
    sys.path.insert(0, str(Path(sys.argv[1])))
else:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "precursor"))
from verify import A, C, anatomy, compare, expo, rho, weight


def cell(r, live, a=0, b=256):
    if r == 7:
        return tuple(
            int(j < 180 and j % 64 not in live and a <= j < b) for j in range(256)
        )

    def valid(i):
        if not 1108 <= i < 1780:
            return 0
        k = (i - 1108) % 7
        if k >= 5:
            return 0
        g = i - k
        return int(
            all(h % 64 not in live for h in range(g, g + 7))
            and a <= i % 256 < b
            and g // 256 == (g + 6) // 256
        )

    return tuple(valid(r * 256 + j) for j in range(256))


def endpointcheck():
    total = 0
    for r in (4, 5, 6):
        c = cell(r, range(12, 24))
        for i in range(256):
            if c[i]:
                idx = r * 256 + i
                start = idx - (idx - 1108) % 7
                assert 1108 <= start < 1780 and all(
                    j // 256 == r and j % 64 not in range(12, 24)
                    for j in range(start, start + 7)
                )
        for i in range(-1, 8):
            for z in range(1 if i == -1 else 2):
                cs = tuple(c[j] for j in range(256) if i == -1 or j >> i & 1 == z)
                mean = (Q - 1) * F(Q - 1, Q - 2) ** 8 * rec(cs, 1, 16)
                assert mean < F(1, 2 ** (199 if i == -1 else 88))
                total += 32 * mean / (1 if i == -1 else Q)
    assert total < F(1, 2**192)
    assert 4 * comb(8, 2) * F(1, Q**2) + total < F(1, 2**191)
    print("endpoint cost below 2^-191")


@cache
def tight(x, k, a=4):
    if len(x) == 1:
        return F(1, 2 ** (a * k)) if x[0] else F(1)
    left, right = x[: len(x) // 2], x[len(x) // 2 :]
    if not any(left):
        return tight(right, k, a)
    if not any(right):
        return tight(left, k, a)
    h = sqrt_up(tight(left, 2 * k, a) * tight(right, 2 * k, a))
    if k > 1:
        h += (
            comb(k, 2)
            * F(1, 2**127)
            * min(tight(left, k - 1, a), tight(right, k - 1, a))
        )
    return h


def best(c):
    d = (F(2), [])
    n = len(c).bit_length() - 1
    for a in range(n):
        order = [(j + a) % n for j in range(n)]
        for o in (order, order[::-1]):
            pat = tuple(
                c[sum((j >> k & 1) << i for k, i in enumerate(o))]
                for j in range(len(c))
            )
            d = min(d, (tight(pat, 1), o))
    return d


def endpoint7():
    c = cell(7, range(12, 24))
    acc = 0
    for i in range(-1, 8):
        for z in range(1 if i == -1 else 2):
            cs = tuple(c[j] for j in range(256) if i == -1 or j >> i & 1 == z)
            b, o = best(cs)
            mean = (Q - 1) * F(Q - 1, Q - 2) ** 8 * b
            print(i, z, o, -log2(mean))
            acc += 32 * mean / (1 if i == -1 else Q)
    print("total", -log2(acc))
    return acc


def alt(j, e):
    top, _, _ = anatomy(j)
    top += j % 6 == 5
    l = 7 - top - 4
    return sum(
        C[g][l] * (1 + A[g] * F(e, 512)) ** 124 * (1 + 7 * A[g]) ** (31 * top)
        for g in range(2)
    )


def stats(r0, r1):
    arr = []
    for folder in sys.argv[2:]:
        for f in Path(folder).glob("iid*/L5_n0_input.i8"):
            src = memoryview(f.read_bytes()).cast("b")[: 560 * 128]
            a = [sum(t * t for t in src[i * 128 : i * 128 + 128]) for i in range(560)]
            e0 = sum(a) - sum(a[512 + 6 * r0 : 512 + 6 * r1])
            v = [
                ceil(weight(j, sum(a[j:560:128])) * 10**12)
                for j in range(128)
                if not r0 * 6 <= j < r1 * 6
            ]
            b = [
                ceil(alt(j, sum(a[j:512:128])) * 10**12) for j in range(6 * r0, 6 * r1)
            ]
            arr.append((e0, sum(v), max(v), sum(b), max(b), sum(v + b), max(v + b)))
    ceilings = [max(t) for t in zip(*arr)]
    assert (
        ceilings[0] <= {6: 22600000, 7: 22250000, 8: 22000000}[r1]
        and ceilings[5] <= 3300000000
        and ceilings[6] <= 235000000
    )
    print(r0, r1, ceilings)


def replay():
    endpointcheck()
    delta = endpoint7() + F(1, 2**191)
    assert delta < F(1, 2**151)
    delta = F(1, 2**151)
    for m, h in [(2, 22600000), (3, 22250000), (4, 22000000)]:
        k = 56 + m
        u = F(10001, 10000)
        cutoff = 47009140 - h - 896 * k
        assert u**10000 > F(2718, 1000)
        q = [
            F(ceil(10**25 * sum(u ** (j * x * x) for x in range(-32, 32)) / 64), 10**25)
            for j in (1, 2)
        ]
        energy_cost = (q[0] ** 32 * q[1] ** 96) ** (5 * k) / F(2718, 1000) ** (
            cutoff // 10000
        )
        a, _ = compare(F(3300, 10**6), F(235, 10**6))
        assert energy_cost < F(1, 2**200)
        price = F(ceil(2**180 * (a / rho + F(1, 2**200)) * rr ** (128 * k)), 2**180)
        total = (
            40 * rr ** (96 * 128 + 768) * (price + sqrt_up(2 * delta * price) + delta)
        )
        print(
            m,
            "energy 2^-",
            expo(energy_cost),
            "overall 2^138 times",
            float(total * 2**138),
        )
        assert total < F(62, 100 * 2**138)
        if len(sys.argv) > 2:
            stats(4, 4 + m)


if __name__ == "__main__":
    replay()
