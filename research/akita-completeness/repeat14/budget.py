"""Block-14 collision and resampling arithmetic on the archived fp32 schedule."""
from fractions import Fraction as F
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"freshrow"))
from bounds import BASE, DEN, L, M, Q, price, q


def geometry():
    assert q == 2**32-99 and q % 8 == 5 and Q == q**4
    assert pow(2, (q-1)//2, q) == q-1
    assert 2*30**2 < q
    for j in range(710):
        r, h = divmod(16768+11*j, 256)
        assert 65 <= r <= 95 and 0 <= h < 256
        for a in range(10):
            positions = [64*a+2*(r-64)+l for l in range(2)]
            assert all(64*a <= k < 64*(a+1) for k in positions)
    for slot in range(32):
        half, i = divmod(slot, 16)
        t = {((p//2048)*256+p%256)//128 for p in range(slot*128, (slot+1)*128)}
        assert t == {2*half+(i%2)}
        assert sum(j % 16 >= 8 for j in range(128)) == 64
    for shift in range(0, 2048, 256):
        offset = -shift % 2048
        assert all((offset+i+shift) % 2048 == i for i in range(128))
        for i in range(2048):
            assert ((i+shift) % 2048) % 256 == i % 256
    print("710 image starts, 10 output bands, 32 entries per opening, 8 aligned shifts")


def report():
    geometry()
    atom = F((q+8**8-1)//8**8, q)
    assert atom == F(256, q)
    deficient = 8*(29*atom)**7
    assert deficient*2**130 < 1
    slope = F(11, Q)+q**2*F(11, Q)*F(1, q**2)+F(1, Q)
    assert slope == F(23, Q)
    eps = deficient+slope
    assert eps*2**123 < 1
    assert (16**64) == (2**128)**2
    assert L*2**128 <= M*(2**42)**4
    fee = M*2**42*8*eps
    assert price(10*fee/DEN) == 1 and 10*fee*10**13*F(251, 250) < DEN
    assert price((BASE+10*fee)/DEN) == 17
    print("one group collision below 2^-123")
    print("resampling correction below 10^-13 after selection")
    print("reached score upper ppb", price((BASE+10*fee)/DEN))
    print("combined trial upper ppb before the remaining score", 26+price((BASE+10*fee)/DEN))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    report()
