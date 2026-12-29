from rich import cost
from twobudgets import newcuts, options2

from middle import geometry

assert __debug__


def case(rows, k, v, cut):
    a, *b = cut
    b += [100] * (12 - len(b))
    assert a >= 100 and sorted(b) == b and 0 <= min(b) <= max(b) <= 100
    return (
        a * v
        + sum(
            n
            * max(
                100 * d + sum(b[l] * z for l, z in w) - a * e
                for d, w, e in options2(p, k)
            )
            for p, n in rows.items()
        )
    ) // 3200


def layout():
    return {
        tuple((l, t, int(0 < l < 11 and l == t)) for l, t in p): n
        for p, n in geometry(2).items()
    }


def stair(rows, step, stop):
    d = 190464
    while d > stop:
        a = (d + min(d // 4, 4608)) // step
        saving = 4 * a // 5
        k = cost(a) + 163 - saving
        low = min(case(rows, k, 125611 + 5 * saving, c) for c in newcuts)
        assert low < d
        d = low
    return d


if __name__ == "__main__":
    assert 6 * 31 > 151 + 9
    assert 2 * 98 > 151 + 9
    assert 128 + 128 + 384 <= 1024
    assert 44 < 128 // 2
    assert 151 + 9 + 1 <= 163
    for a in range(2, 24384):
        assert cost(a) - 4 * a // 5 >= cost(a - 1) - 4 * (a - 1) // 5
    print(stair(layout(), 8, 34700))
