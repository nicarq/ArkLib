import sys
from fractions import Fraction
from pathlib import Path

assert __debug__
base = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent
sys.path.insert(0, str(base))
from smallbill import UNIT, H, costs, pen, price, scale, t

for _ in range(2):
    a = costs[-1]
    costs.append(
        [
            min(
                a[k - j] + pen[j]
                for j in range(max(0, k - len(a) + 1), min(k + 1, len(pen)))
            )
            for k in range(len(a) + len(pen) - 1)
        ]
    )
assert (
    max(
        sum(
            (30 + 10 * r + j) % 64 == a
            for r in (0, 1, 2, 3, 4, 5, 10, 11)
            for j in range(10)
        )
        for a in range(64)
    )
    == 2
)
assert Fraction(3, 2) ** 21 > 4 * 3**6
assert Fraction(48, 2**149) + Fraction(3003, 1000) * (
    Fraction(1104, 2**160) + Fraction(1, 2 * 2**147)
) + Fraction(39, 40) ** 4096 < Fraction(1, 2**143)
fee = Fraction(21 * 147 * scale + 1104 * H, t * 512 * scale)
print("138 covered images")
for n in range(6):
    stop = next(
        i for i in range(2000) if fee + Fraction(price(i, n), UNIT) > Fraction(39, 40)
    )
    assert (stop - 1) * 50 == [51550, 46750, 41950, 37100, 32100, 26300][n]
    print(n, (stop - 1) * 50)
