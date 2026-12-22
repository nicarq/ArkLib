from functools import cache
from math import ceil

from certify import fourier, series
from certify_low import D, S, prior, sectors
from cosine_rates import upper
from phasegrid import C, R, up

assert __debug__


@cache
def coeff(a, k):
    return min(R, max(abs(C[16 * ((k * x) % 16)]) + 1 for x in a))


@cache
def reduced(k, a, n):
    return up(((1533 * R + 467 * coeff(a, k)) ** n) * D, (2000 * R) ** n)


@cache
def directional(n, d, k):
    if k == 0:
        return D
    if k == 8:
        power = up(533 ** min(n, 128 - n) * D, 1000 ** min(n, 128 - n))
    else:
        power = up(reduced(k, (1, 3), n) * reduced(k, (2,), d), D)
    return min(D, 606001 + up(999394 * power, 10**6), ceil(fourier(n, d, k) * D))


@cache
def scalar_coeff(j):
    return tuple(ceil(D * x) for x in series(j))


def levels2(n, d, base):
    row = base.copy()
    c = [directional(n, d, k) for k in range(9)]
    for j in range(8):
        value = up(
            S * sum(x * y for x, y in zip(scalar_coeff(j), c, strict=True)), D**2
        )
        improved = up(S * upper(n, d, c, scalar_coeff(j)), D**2)
        assert improved <= value
        row[j * j] = min(row[j * j], value, improved)
    return sorted(row.items())


def make(step):
    assert step in (1, 2, 4, 8)
    old = {(n, d): dict(v) for n, d, v in sectors}
    lines = []
    for n, t, z in prior:
        assert t == n + 1
        for d in range(step, 129 - n, step):
            initial = old.get((n, d // 8 * 8), dict(z))
            lines.append([n, d, levels2(n, d, initial)])
    return [[n, d, levels2(n, 0, dict(v))] for n, d, v in prior], lines
