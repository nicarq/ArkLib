import sys
from fractions import Fraction as F
from hashlib import sha256
from math import ceil, isqrt
from pathlib import Path

from certificate import CAPS, prices


def energies(path, count):
    data = memoryview(path.read_bytes()).cast("b")
    assert len(data) == 128 * count
    result = [sum(z * z for z in data[i : i + 128]) for i in range(0, len(data), 128)]
    assert max(result) <= 14336
    return result


def fourth_root(x):
    return isqrt(isqrt(ceil(x) - 1)) + 1 if x else 0


def image_prices(e, rates, bands):
    groups = [
        [e[k] for k in range(j, 6144, 512) if 3312 <= k < 5712] for j in range(512)
    ]
    avg = [sum(g) // len(g) for g in groups]
    weights = []
    for j, i in enumerate(bands):
        g = groups[j]
        assert len(g) == (4 if i == 1 else 5)
        w = min(len(g) * rates[i][avg[j]], sum(rates[i][x] for x in g))
        assert w >= len(g) * (rates[i][avg[j]] - 1)
        weights.append(w)
    return weights, avg


def high_bounds(s2):
    u = [sum(s2[(171 * (j - 2) % 512) :: 512]) for j in range(512)]
    assert all(
        sum(s2[p::1024]) + sum(s2[p + 512 :: 1024]) == u[(3 * p + 2) % 512]
        for p in range(512)
    )
    return [14 + F(2424 * x, 10**6) + max(0, F(1286 * x, 10**6) - 104) for x in u]


def packed(xs):
    n = 0
    for x in reversed(xs):
        n = (n << 16) + x
    return n


def response(cells, masks):
    mask = memoryview(masks[-3840:]).cast("b")
    shifts = [mask[i : i + 128] for i in range(0, 3840, 128)]
    assert all(
        sum(x * x for x in m) == 31 and all(abs(x) <= 1 for x in m) for m in shifts
    )
    multipliers = list(map(packed, shifts))
    output = []
    modulus = (1 << 2048) + 1
    for p in range(1024):
        v = (
            sum(m * c for m, c in zip(multipliers, cells[p::1024], strict=True))
            % modulus
        )
        if 2 * v > modulus:
            v -= modulus
        digits = [0, 0]
        for i in range(128):
            v, x = divmod(v + 32768, 65536)
            x -= 32768
            assert abs(x) <= 30 * 31 * 16
            for d in (0, 1):
                x, w = divmod(x + 8, 16)
                digits[d] += (2 - int(i % 4 == 0)) * (w - 8) ** 2
        assert v == 0
        output.extend(digits)
    return output


def examples(path, folder, log, hashes):
    sys.path.insert(0, str(Path(hashes).resolve().parents[1] / "denseb"))
    from masks import challenges

    _, rates, bands = prices(path)
    charges = {}
    for line in Path(log).read_text().splitlines()[2:]:
        i, cap, scale, *delta = map(int, line.split())
        charges[i, cap, scale] = delta
    digests = [
        (name, int(seed), digest)
        for line in Path(hashes).read_text().splitlines()
        for name, seed, digest in [line.split()]
    ]
    assert len(digests) == 12
    for n, target in [(6, 434311194872), (17, 488864325852), (56, 491810895904)]:
        label = f"scatter{n}"
        s2 = energies(folder / f"{label}.s2", 30720)
        bound = high_bounds(s2)
        data = memoryview((folder / f"{label}.s2").read_bytes()).cast("b")
        cells = [packed(data[k : k + 128]) for k in range(0, len(data), 128)]
        assert fourth_root(F(81)) == 3 and fourth_root(F(8101, 100)) == 4
        for d in range(4):
            path = folder / f"{label}-{d}.bin"
            name, seed, expected = digests.pop(0)
            assert (name, expected) == (label, sha256(path.read_bytes()).hexdigest())
            e = energies(path, 6144)
            w, avg = image_prices(e, rates, bands)
            assert sum(w) == target
            kmin = 8
            delta = 0
            for j in range(0, 240, 8):
                size = sum(w[j : j + 8]) // max(w[j : j + 8])
                cap = next(x for x in CAPS if max(avg[j : j + 8]) <= x)
                kmin = min(size, kmin)
                delta += charges[bands[j], cap, 1600][size - 1] * sum(w[j : j + 8])
            delta = F(delta, target)
            h4 = sum(a * b**4 for a, b in zip(w, bound, strict=True)) / target
            lm = [
                sum(e[r] for r in range(j, 3072, 512) if r % 3 < 2) for j in range(512)
            ]
            assert response(cells, challenges(seed)) == [
                e[k] for k in range(3072) if k % 3 < 2
            ]
            assert all(
                sum(
                    e[3 * (171 * (j - d) % 512 + t) + d]
                    for t in (0, 512)
                    for d in (0, 1)
                )
                == lm[j]
                for j in range(512)
            )
            z4 = F(
                sum(a * max(0, b - 19264) ** 4 for a, b in zip(w, lm, strict=True)),
                target,
            )
            t = delta + F(1480 * 1580**3, 1600**4) * (z4 / 1100**3 + h4 / 480**3)
            assert t <= 1480
            print(
                n,
                d,
                target,
                max(avg[:240]),
                kmin,
                ceil(delta),
                fourth_root(h4),
                fourth_root(z4),
                ceil(t),
            )
    assert not digests


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    examples(sys.argv[1], Path(sys.argv[2]), sys.argv[3], sys.argv[4])
