from common_report import TIGHT, compare
from estimates import FULL, Request, integrate
from observations import SPECIAL

if __name__ == "__main__":
    assert not SPECIAL
    for h, b in ((7, 32), (8, 44), (10, 63), (12, 78), (13, 63), (6, 20)):
        compare(
            f"slots{h}",
            [integrate(Request(FULL, (), b, -h, -1), 24, limits=TIGHT, verbose=True)],
        )
