from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, gcd, prod

from polynomial import Q

assert __debug__


def _digits(value, base, planes):
    result = []
    for _ in range(planes):
        value, digit = divmod(value + base // 2, base)
        result.append(digit - base // 2)
    assert not value
    return tuple(result)


def _interval(q, base, planes):
    top = (base // 2 - 1) * sum(base**i for i in range(planes))
    return range(top - q + 1, top + 1)


def _image_steps(cols, base, size):
    remaining = cols
    steps = []
    for i in range(size):
        step = gcd(base, *(v[i] for v in remaining))
        steps.append(step)
        if step == base:
            continue
        pivot = next(v for v in remaining if gcd(v[i], base) == step)
        unit = pow(pivot[i] // step, -1, base // step)
        pivot = [(unit * x) % base for x in pivot]
        kernel = [
            [(a - v[i] // step * p) % base for a, p in zip(v, pivot, strict=True)]
            for v in remaining
        ]
        kernel.append([(base // step * x) % base for x in pivot])
        remaining = [v for v in kernel if any(v)]
    return steps


def _small_images():
    for cols in product(product(range(4), repeat=2), repeat=2):
        steps = _image_steps(list(cols), 4, 2)
        images = Counter(
            tuple((x * a + y * b) % 4 for a, b in zip(*cols, strict=True))
            for x, y in product(range(4), repeat=2)
        )
        assert len(set(images.values())) == 1 and len(images) == prod(
            4 // s for s in steps
        )
        for a, b in images:
            assert {z for u, z in images if u == a} == {
                (b + k) % 4 for k in range(0, 4, steps[1])
            }
    assert _image_steps([[2, 1]], 4, 2) == [2, 2]
    print(
        "subgroup projections",
        256,
        "nonunit pivot control",
        _image_steps([[2, 1]], 4, 2),
    )


def _row(v, coeffs):
    return sum(a * b for a, b in zip(v, coeffs, strict=True))


def _small_response():
    base, planes, q = 4, 2, 13
    field = _interval(q, base, planes)
    grid = _interval(base**planes, base, planes)
    cases = 0
    coarse = 0
    collision = False
    for a, b, c in product(range(-2, 3), range(-2, 3), range(-2, 3)):
        matrix = ((1, 0), (0, 1), (a, b))
        for rank in (0, 1, 2):
            rows = [v[:rank] for v in matrix]
            points = list(product(field, repeat=rank))
            data = []
            for u in points:
                x = tuple(_row(u, h) + k for h, k in zip(rows, (0, 0, c), strict=True))
                wraps = tuple((v - field.start) // q for v in x)
                y = tuple(v - q * j for v, j in zip(x, wraps, strict=True))
                data.append((u, y, wraps))
            labels = {w for _, _, w in data}
            assert len(labels) <= 1 + sum(map(abs, (a, b)[:rank]))
            for mask in [(1, 1, 1), (-1, 2, 1), (2, 0, 2), (0, 0, 0)]:
                steps = _image_steps(
                    [[_row(col, mask)] for col in zip(*rows, strict=True)], base, 1
                )
                observed = Counter()
                for _, y, _ in data:
                    observed[
                        tuple(
                            _row(letters, mask) % base
                            for letters in zip(
                                *(_digits(v, base, planes) for v in y), strict=True
                            )
                        )
                    ] += 1
                paths = Counter()
                exact = Counter()
                per_atom = (base**rank // (base // steps[0])) ** planes
                for wraps in labels:
                    for words in product(grid, repeat=rank):
                        carry = [
                            k - q * w for k, w in zip((0, 0, c), wraps, strict=True)
                        ]
                        out = []
                        value = [0] * len(rows)
                        for j in range(planes):
                            u = [_digits(v, base, planes)[j] for v in words]
                            z = [
                                _row(u, h) + k for h, k in zip(rows, carry, strict=True)
                            ]
                            carry = [(v + base // 2) // base for v in z]
                            current = [
                                v - base * w for v, w in zip(z, carry, strict=True)
                            ]
                            value = [
                                v + base**j * t
                                for v, t in zip(value, current, strict=True)
                            ]
                            out.append(_row(current, mask) % base)
                        paths[tuple(out)] += 1
                        if not any(carry) and all(v in field for v in value):
                            exact[tuple(out)] += 1
                assert observed == exact and sum(exact.values()) == q**rank
                assert all(n <= len(labels) * per_atom for n in paths.values())
                assert all(n <= paths[t] for t, n in exact.items())
                coarse += max(exact.values()) < len(labels) * per_atom
                collision |= max(exact.values()) > per_atom
                cases += 1
    assert collision
    print(
        "affine comparisons",
        cases,
        "strict upper bounds",
        coarse,
        "wrap omission fails",
        collision,
    )


def _signed_projection():
    q = 13
    words = _interval(q, 4, 2)
    digits = {v: _digits(v, 4, 2) for v in words}

    def lift(z):
        return words.start + (z - words.start) % q

    @cache
    def fibers(c):
        f = defaultdict(lambda: defaultdict(set))
        for p in product(words, repeat=len(c)):
            target = tuple(
                sum(a * digits[v][j] for a, v in zip(c, p, strict=True)) % 4
                for j in range(2)
            )
            f[target][_row(c, p) % q].add(p[0])
        return {r: (len(y), max(map(len, y.values()))) for r, y in f.items()}

    corrections = {
        tuple(2 * sum(z) % 4 for z in planes)
        for planes in product(product(range(4), repeat=2), repeat=2)
    }
    assert corrections == set(product((0, 2), repeat=2))

    def mass(c, target, offset, pivots):
        value = 1
        for i, h in enumerate(pivots):
            residue = tuple((target[j][i] - offset[j]) % 4 for j in range(2))
            value *= fibers(c).get(residue, (0, 0))[h]
        return value

    tested = missed = useful = 0
    for c in ((1, 1), (1, -1), (1, 1, -1)):
        for rank in range(3):
            for a, b in product(range(-1, 2), repeat=2):
                pivots = [int(1 + c[1] * m == 0) for m in (a, b)[:rank]]
                for extra in (0, 1):
                    hist = Counter()
                    for seed in product(words, repeat=rank):
                        u, v = seed + (0,) * (2 - rank)
                        x, y = lift(a * u - 1), lift(b * v + 2)
                        packet = [(u, v), (x, y)]
                        if len(c) == 3:
                            packet[1] = (lift(x + 2 * v), lift(y + u))
                            packet.append((lift(2 * v), lift(u)))
                        out = []
                        for j in range(2):
                            z, w = (digits[x][j] for x in packet[1])
                            residual = (2 * extra * (z - w), 2 * extra * (z + w))
                            out.append(
                                tuple(
                                    (
                                        _row(c, [digits[p[i]][j] for p in packet])
                                        + residual[i]
                                    )
                                    % 4
                                    for i in range(2)
                                )
                            )
                        hist[tuple(out)] += 1
                    for target, freq in hist.items():
                        plain = mass(c, target, (0, 0), pivots)
                        bound = (
                            sum(mass(c, target, r, pivots) for r in corrections)
                            if extra
                            else plain
                        )
                        assert freq <= bound
                        tested += 1
                        missed += freq > plain
                        useful += len(c) == 3 and extra and bound < q**rank
    assert (tested, missed, useful) == (4691, 37, 501)
    print(
        "signed target counts",
        tested,
        "omitted correction fails",
        missed,
        "informative three-mask corrections",
        useful,
    )


def _pair_cut():
    pairs = comb(30, 2) * 128
    rho = Fraction(1 << 32, Q) ** 128
    k = 46341
    assert 2 * k * (k + 1) + 1 > Q
    width = 2 * k + 1

    def direct(v):
        return rho * width**128 / 2 ** (8 * (464 - v))

    def reverse(v):
        return Fraction(2 ** (8 * (128 + 48 + 512 - v)), Q**128)

    assert direct(188) < Fraction(1, 2**95) and reverse(189) < Fraction(1, 2**103)
    generic = direct(127) + Fraction(1, 2**98) * max(direct(188), reverse(189))
    scalar = Fraction(9**8, Q) ** 32
    assert scalar < Fraction(1, 2**212)
    signed = rho * 2**128 / 2 ** (8 * (464 - 255))
    assert pairs * (generic + signed + scalar) < Fraction(1, 2**178)
    near = pairs * comb(32, 12) * Fraction(9**8, Q) ** 12 / 2**129
    density = Fraction(1 << 32, Q)
    reserve = sum(Fraction(1, 2**bits) for bits in (161, 268, 320, 178, 167))
    images = (7 * density**2560 + 3 * density**38400) / 2**176
    earlier = 1744 * 6 * rho / 2**184
    assert reserve + near + images + earlier < Fraction(1, 2**160)
    print("combined reserve with 512 group tests below 2^-160")
    print("pair cases", pairs, "width", width, "all-eight union below 2^-178")
    for v in (127, 160, 180, 188, 189, 196, 224, 256):
        best = min(direct(v), reverse(v))
        print(
            "valuation",
            v,
            "fixed-target bits down",
            (best.denominator // best.numerator).bit_length() - 1,
        )


def _sum_fibers():
    digits = range(-8, 8)
    for sign in (-1, 1):
        count = Counter(x + sign * y for x, y in product(digits, repeat=2))
        for t in digits:
            choices = [v for v in count if (v - t) % 16 == 0]
            assert len(choices) <= 2 and sum(count[v] for v in choices) == 16
            if t == -8:
                assert max(count[v] for v in choices) <= 9
    print("sum and difference fibers", 32)


if __name__ == "__main__":
    _small_images()
    _small_response()
    _sum_fibers()
    _signed_projection()
    _pair_cut()
