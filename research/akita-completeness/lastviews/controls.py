from cmath import exp, pi
from itertools import product

from layout import fixture


def rank(columns, p):
    piv = {}
    for col in columns:
        x = list(col)
        for i in range(len(x)):
            if x[i] % p == 0:
                continue
            if i in piv:
                x = [(a - x[i] * b) % p for a, b in zip(x, piv[i])]
            else:
                piv[i] = [a * pow(x[i], -1, p) % p for a in x]
                break
    return len(piv)


def remainder(poly, divisor, degree):
    r = list(poly)
    for i in range(len(r) - 1, degree - 1, -1):
        for j in range(degree + 1):
            r[i - degree + j] = (r[i - degree + j] - divisor[j] * r[i]) % 5
    return r[:degree]


def degree_check():
    n = 4
    polys = list(product(range(2), repeat=n))
    checks = 0
    for a in polys[1:]:
        d = max(i for i, x in enumerate(a) if x)
        for b, c in product(polys, repeat=2):
            columns = [
                (0,) * i + v + (0,) * (n - 1 - i) for v in [a, b, c] for i in range(n)
            ]
            dimension = rank(columns, 5)
            assert dimension >= n + rank([remainder(v, a, d) for v in columns], 5)
            reduced = [
                tuple((v[i] - (v[i + n] if i < n - 1 else 0)) % 5 for i in range(n))
                for v in columns
            ]
            assert dimension - rank(reduced, 5) >= dimension - n
            checks += 1
    print("ordinary and reduced toy maps", checks)


def polar():
    q = 7
    z = exp(2j * pi / q)
    total = 0
    pairs = list(product(range(q), repeat=2))
    for first, second in product(range(q), repeat=2):
        phase = {
            (u, v): z
            ** ((u * first + v * second + (u * u * v + v * v + 2 * u) % q) % q)
            for u, v in pairs
        }
        coefficients = {
            (b, c): sum(phase[u, v] * z ** ((b * u + c * v) % q) for u, v in pairs)
            / q**2
            for b, c in pairs
        }
        slope = (first * second + first) % q
        offset = (first**2 + second) % q
        lhs = sum(phase[u, (slope * u + offset) % q] for u in range(q)) / q
        rhs = sum(
            coefficients[(-slope * c) % q, c] * z ** ((-offset * c) % q)
            for c in range(q)
        )
        assert abs(lhs - rhs) < 1e-12
        assert (
            abs(lhs) ** 4
            <= q**3 * sum(abs(v) ** 4 for v in coefficients.values()) + 1e-12
        )
        total += sum(abs(v) ** 4 for v in coefficients.values())
    print("adaptive toy character sums", len(pairs), "fourth total", round(total, 7))


def geometry():
    rows, cols, anchors, complete = fixture(118)
    assert len(cols) == 2373 and len(anchors) == 22
    forbidden = {14, 41, 59, 69}
    for i in range(1024):
        used = {divmod(16768 + 11 * i + d, 256) for d in range(11)}
        used.update(divmod(15360 + (11 * i + d) // 8, 256) for d in range(11))
        touches = any(c == 118 or r in forbidden for r, c in used)
        touches |= 118 in range(11 * (i % 128), 11 * (i % 128 + 1))
        touches |= any(8 * 118 <= 11 * i + d < 8 * 119 for d in range(11))
        assert (i in rows) == (not touches)
    for h in range(512):
        assert (h in complete) == (
            118 not in range(5 * h, 5 * h + 5)
            and all(
                u // 256 not in forbidden and u % 256 != 118
                for u in range(30 * h, 30 * h + 30)
            )
        )
    assert [(b + 118 // 8, 118 % 8) for b in (0, 27, 55, 82)] == [
        (14, 6),
        (41, 6),
        (69, 6),
        (96, 6),
    ]
    assert 118 // 2 == 59 and 118 % 64 * 16 >= 840
    print("independent address and polynomial tests", len(complete), len(rows))


if __name__ == "__main__":
    geometry()
    degree_check()
    polar()
