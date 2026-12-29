import sys
from fractions import Fraction
from pathlib import Path

assert __debug__
base = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent
sys.path.insert(0, str(base))
from smallbill import UNIT, H, costs, pen, price, scale, t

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
assert len({(30 + 10 * r + j) % 64 for r in (0, 3) for j in range(10)}) == 20
assert Fraction(11, 10) ** 15 > 4
assert Fraction(1, 2**147) + Fraction(2002, 1000) * (
    Fraction(976, 2**160) + Fraction(11, 20 * 2**144)
) + Fraction(39, 40) ** 4096 < Fraction(1, 2**143)
fee = Fraction(15 * 144 * scale + 976 * H, t * 512 * scale)
print("122 covered images")
for n in range(5):
    stop = next(
        i for i in range(2000) if fee + Fraction(price(i, n), UNIT) > Fraction(39, 40)
    )
    assert (stop - 1) * 50 == [52150, 47300, 42500, 37650, 32300][n]
    print(n, (stop - 1) * 50)
