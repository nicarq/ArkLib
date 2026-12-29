from e4 import bigexp

from terminal import F, Q, explow

assert __debug__


def exp(x):
    return F(bigexp(x), Q) if x >= 0 else F(Q, explow(-x))


def check():
    for cut, a, d in (
        (730000, 4, 7),
        (730000, F("4.1"), 1),
        (720000, 5, 36),
        (705000, 6, 539),
        (705000, F("6.5"), 275),
    ):
        total = exp(-99 + F(108, 10**6) * (cut - 705000)) * (
            1 + F("1.01") * exp(a) + d
        ) + exp(-94)
        assert total < 1 / exp(92)
        print(cut, float(a), d)


if __name__ == "__main__":
    check()
