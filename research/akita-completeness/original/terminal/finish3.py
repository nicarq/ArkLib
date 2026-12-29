from math import comb, log

from bias import herm, wiener
from e4 import bigexp
from entropy3 import boolean, endpoint
from tail3 import q, run

from terminal import F, Q, explow


def verify():
    assert __debug__
    assert wiener(32) < 16000
    herm(32, 6, 89, 705000, 1050000, 52)
    endpoint()
    boolean()
    run()
    assert (
        3 * bigexp(F(89, 10**6) * (1050000 - 705000 + 344960 - 115248)) * 1000 < Q * q
    )
    assert 4 * comb(9, 2) * bigexp(150) < Q * q * q
    for rate in [F("96.25"), F("96.33")]:
        amount = (
            F(1002, 1000) * F(Q, explow(rate))
            + F(1, 2**162)
            + sum(F(Q, explow(i)) for i in [105, 115, 150])
            + F(1, 2**530)
        )
        assert amount * bigexp(96) < Q
        print(
            "base",
            float(rate),
            "total ignoring earlier donor exception",
            -log(float(amount)),
        )


if __name__ == "__main__":
    verify()
