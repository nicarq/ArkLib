from common_report import BALANCED, TIGHT, compare
from estimates import FULL, Request, integrate, interior, ordinary
from observations import SPECIAL


def main():
    assert not SPECIAL
    compare(
        "full", [integrate(Request(FULL, (), 63, 0, 1), 24, limits=TIGHT, verbose=True)]
    )
    for d, b in ((36, 44), (35, 53), (34, 63), (31, 63), (23, 63)):
        v = [
            integrate(ordinary(d, False, b), 20, limits=TIGHT, verbose=True),
            integrate(ordinary(d, True, 63), 20, limits=TIGHT, verbose=True),
        ]
        compare("ends" + str(d), v)
    for end in (None, 65, 109):
        results = [
            integrate(interior(r, 36, end), 10, limits=BALANCED) for r in range(66, 109)
        ]
        compare("interior36/" + str(end), results)
    for d in (31, 23):
        v = [integrate(interior(r, d), 10, limits=BALANCED) for r in range(66, 109)]
        compare("interior" + str(d), v)


if __name__ == "__main__":
    main()
