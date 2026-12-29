import sys

from coherentcheck import calculate
from outerplane import F, grade, inflation


def check(files, charge=inflation):
    assert __debug__ and files
    rows = {}
    for name in files:
        seen = set()
        with open(name) as source:
            for line in source:
                r, h, i, *z = map(int, line.split())
                k = (r, h, i)
                assert (
                    r in (0, 1)
                    and h in (0, 1)
                    and 1 <= i <= (8 if h else 10)
                    and k not in seen
                )
                assert len(z) == 4 and min(z[1], z[3]) >= 1000 and min(z) >= 0
                seen.add(k)
                rows[k] = list(map(max, z, rows.get(k, z)))
        assert len(seen) == 36
    for k, z in rows.items():
        value, budget = calculate(*k, z)
        value += charge(grade(k[2], k[1])[0]) + F(".45")
        assert value < budget
        print(
            *k, *z, round(float(value), 4), round(float(budget - value), 4), flush=True
        )


if __name__ == "__main__":
    if sys.argv[-1] == "--high":
        from highplane import inflation as high_cost

        check(sys.argv[1:-1], high_cost)
    else:
        check(sys.argv[1:])
