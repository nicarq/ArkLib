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
        sum((30 + 10 * r + j) % 64 == a for r in (0, 2, 3, 5, 11) for j in range(10))
        for a in range(64)
    )
    == 2
)
assert Fraction(13, 10) ** 18 > 4 * 27
assert Fraction(1, 2**146) + Fraction(3003, 1000) * (
    Fraction(1000, 2**160) + Fraction(13, 30 * 2**144)
) + Fraction(39, 40) ** 4096 < Fraction(1, 2**143)
fee = Fraction(18 * 144 * scale + 1000 * H, t * 512 * scale)
print("125 covered images")
for n in range(6):
    stop = next(
        i for i in range(2000) if fee + Fraction(price(i, n), UNIT) > Fraction(39, 40)
    )
    assert (stop - 1) * 50 == [51900, 47100, 42250, 37450, 32200, 26350][n]
    print(n, (stop - 1) * 50)
