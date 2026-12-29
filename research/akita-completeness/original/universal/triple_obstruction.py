import sys
from fractions import Fraction as Q
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "l3"))

import obstruction
from certificate import P, exp_up
from earlier import G
from pair_obstruction import HIGH, LOW, smoothing

assert __debug__


def check():
    assert comb(126, 31) <= 2**98 and obstruction.CAP == HIGH
    d = obstruction.D
    assert sum(d ** (i * i) for i in range(-126, 127)) < 13
    assert d**24 * 22 > 13 and 31 * (126 - 31) < 24 * 126
    assert 2 * sum(60 if (3 * p + 1) % 512 < 240 else 25 for p in range(512)) == 42400
    masks = (7, 2, 2, 1)
    counts = [1] + [0] * HIGH
    for m in masks:
        a = obstruction.signed_sites(m)
        counts = [
            sum(counts[j] * a[i - j] for j in range(i + 1)) for i in range(HIGH + 1)
        ]
    denom = 22 ** (sum(masks) - len(masks)) * 2 ** (129 * sum(masks))
    c = smoothing()
    loss = Q(14336 * len(masks) * 128 * 99, 2**32)
    prob = Q(0)
    for s in range(LOW, HIGH + 1):
        p = Q(counts[s], denom)
        first = Q(224 * 261 * 998, 10 * 1000) * Q(P, exp_up(Q(7, 4) * c * s))
        rise = first - 224 * 16 * G ** (12 * s) - loss
        hit = max(Q(0), (rise - 1028) / (9520 - 1028))
        prob += p * hit
        if hit * p:
            print(s, float(rise), float(p * hit * 2**136))
    assert prob > Q(143, 10 * 2**136)
    print("triple AM-GM charge times 2^136", float(prob * 2**136))


if __name__ == "__main__":
    check()
