import io
from contextlib import redirect_stdout
from math import log

import law
import split

from terminal import F

assert __debug__
BASE = 1580000
ROWS = {
    32: (4976, 4927, 4926),
    40: (6030, 5981, 5979),
    50: (7188, 7138, 7136),
    60: (8167, 8118, 8115),
    70: (8968, 8918, 8915),
    80: (9589, 9539, 9536),
    90: (10030, 9981, 9977),
    100: (10291, 10242, 10238),
    103: (10335, 10285, 10281),
}
RATES = {
    32: 4650,
    40: 5654,
    50: 6746,
    60: 7653,
    70: 8377,
    80: 8916,
    90: 9271,
    100: 9440,
    103: 9452,
}


def test():
    for st, vals in ROWS.items():
        s = F(st, 10**6)
        with redirect_stdout(io.StringIO()):
            for i, v in enumerate(vals, 4):
                split.evalsplit(i, False, st, F(v, 100))
        q = F(sum(vals), 300) - F(RATES[st], 100) - F(".19") - BASE * s
        M = lambda u, hi: law.image(u, hi) ** 32 * law.image(2 * u, hi) ** 96
        print(st, float(q) + 7 * log(M(s, False)) - log(M(3 * s, True)) - log(2.5))
        assert q < 0 and F(5, 2) * M(3 * s, True) * law.exp(-q, True) < M(s, False) ** 7


if __name__ == "__main__":
    test()
