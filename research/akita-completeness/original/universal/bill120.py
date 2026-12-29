import sys
from fractions import Fraction
from pathlib import Path

assert __debug__
base = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent
sys.path.insert(0, str(base))
from smallbill import UNIT, H, price, scale, t

fee = Fraction(13 * 144 * scale + 960 * H, t * 512 * scale)
print("120 covered images")
for n in range(4):
    stop = next(
        i for i in range(2000) if fee + Fraction(price(i, n), UNIT) > Fraction(39, 40)
    )
    assert (stop - 1) * 50 == [52300, 47450, 42650, 37750][n]
    print(n, (stop - 1) * 50)
