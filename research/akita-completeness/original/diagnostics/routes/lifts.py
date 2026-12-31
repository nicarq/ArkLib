from collections import Counter
from fractions import Fraction as Q
from math import comb

assert __debug__


def _middle(y):
    return ((y + 136) // 16 % 16 - 8)**2


def _low(y):
    return ((y + 8) % 16 - 8)**2


def _table(price):
    return [max(price(y) + price(y + z) for y in range(256)) for z in range(256)]


def _marginal(table, step, full):
    values = table if full else [max(table[i::16]) for i in range(16)]
    return max(Q(sum(values[a::step]), 2 * (len(values) // step)) for a in range(step))


def _law(c):
    values = Counter({0: 1})
    for a in c:
        if a:
            target = Counter()
            for z, count in values.items():
                for u in range(-8, 8):
                    target[(z + a*u) % 256] += count
            values = target
    return values


def _pairs(tables):
    assert comb(62, 31) < 2**98
    for name, change in (
        ("one", [2] + [0]*127),
        ("opposite", [2]*31 + [0]*97),
        ("disjoint", [1]*31 + [-1]*31 + [0]*66),
    ):
        c = list(reversed(change))
        coeffs = c[:16] + c[64:80]
        for i in range(16, 64):
            p = 64 + 16*(4 - i//16) + i%16
            coeffs.extend([c[i]-c[p], c[i]+c[p]])
        assert len(coeffs) == 128
        law = _law(coeffs)
        mass = 16**sum(a != 0 for a in coeffs)
        assert sum(law.values()) == mass
        costs = [Q(sum(n*table[z] for z, n in law.items()), 2*mass) for table in tables]
        print(name, *(float(x) for x in costs))
        yield costs


def _check():
    for y in range(-8, 8):
        assert _middle(y - 128) == 64 and _low(y - 128) == y*y
    tables = list(map(_table, (_low, _middle, lambda y: _low(y)+_middle(y))))
    for step in (4, 8):
        for full in (False, True):
            bounds = [_marginal(t, step, full) for t in tables]
            print(step, full, *(float(x) for x in bounds))
            assert bounds[1] == (Q(179, 4) if full else 64)
    one, opposite, disjoint = _pairs(tables)
    assert Q(4739, 100) < opposite[1] < Q(4740, 100)
    assert Q(5177, 100) < disjoint[1] < Q(5178, 100)
    assert one[1] == Q(3961, 64)


if __name__ == "__main__":
    _check()
