from common_report import BALANCED, compare
from estimates import FULL, Request, integrate
from last_column import last
from observations import SPECIAL, WIDE


def one(r, ends):
    rows = tuple(i for i in FULL if i != r and i not in ends)
    return Request(rows, (r,) + ends, 63, 33 - 3 * len(ends), 29 - 7 * len(ends))


if __name__ == "__main__":
    assert WIDE
    for ends in ((65, 109), (), (65,), (109,)):
        if SPECIAL:
            last(one(108, ends), 20)
        else:
            values = [
                integrate(one(r, ends), 12, limits=BALANCED) for r in range(66, 109)
            ]
            compare("one47_" + str(sum(ends)), values)
