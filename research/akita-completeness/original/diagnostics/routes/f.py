from fractions import Fraction as Q
from math import comb

_N = 4096
_U = Q(1, 2**136)
_E = Q(1, 8192)
_THIRD = Q(13, 5) + _E
_FOURTH = Q(145, 2) + _E
_LATER = (_FOURTH, _FOURTH + 8, _FOURTH + 20 + _E)
_ALL = _FOURTH + 8 + 20 + _E


def _interval(exhaustion, paid):
    grid = 2**44
    left, right = 0, grid * (_N - 40) // (40 * (_N - 1))
    while left + 1 < right:
        mid = (left + right) // 2
        if paid * (grid - mid) ** _N <= exhaustion * 40 * mid * grid ** (_N - 1):
            right = mid
        else:
            left = mid
    t = Q(right, grid)
    miss = (1 - t) ** _N
    d = 1 + (_N - 1) * t
    alpha = Q(_N, 40) / d
    beta = (1 - t) / (miss * d) - 1
    assert alpha >= 1 and beta >= 0
    upper = alpha * paid + beta * exhaustion
    mass = paid / (40 * t)
    assert mass * _U <= 1 and mass * miss <= exhaustion
    assert 40 * t < 1 - miss
    lower = mass * (1 - miss)
    assert 0 <= upper - lower < Q(1, 10**5)
    return lower, upper


def _main():
    assert (3 * _E + _ALL) * _U < Q(1, 2**129)
    assert (3 * _E + _N * _ALL / 40) * _U < Q(1, 2**122)
    p = Q(1, 2**128)
    assert _ALL * _U / (40 * p) < Q(1, 100)
    assert comb(_N, 2) * p / 40 < Q(1, 2**110)
    t = Q(_N - 40, 40 * (_N - 1))
    price = (1 - 40 * t) / (1 - t) ** _N
    assert price / 2**277 < _THIRD * _U < price / 2**276
    for label, exhaustion in [
        ("current", _THIRD),
        *((str(bits), Q(1, 2**bits) / _U) for bits in (160, 192, 224, 256, 274, 275)),
    ]:
        bounds = [_interval(exhaustion, paid) for paid in (*_LATER, _ALL)]
        print(label, *(-(-1000 * upper // 1) for _, upper in bounds))
        if label == "current":
            assert 3 * _E + exhaustion + sum(u for _, u in bounds[:3]) < 2**12
        if label == "274":
            assert all(lo > c + _THIRD for (lo, _), c in zip(bounds[:3], _LATER, strict=True))
        if label == "275":
            assert all(hi < c + _THIRD for (_, hi), c in zip(bounds[:3], _LATER, strict=True))


if __name__ == "__main__":
    _main()
