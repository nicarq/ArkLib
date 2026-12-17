from collections import Counter
from fractions import Fraction as F
from math import comb
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "shifts"))
from risks import levels, combined, prices
from window_rows import pieces
from charges import CUTOFF, FULL, IMAGE, MASS, MIXED, square_cdf

Q = 2**32-99
CLASSES = ((9, 2), (4, 1), (2, 0))
SCALE = 1 << 4096


def row_shapes():
    for b in range(23, 29):
        slots = range(1024*b, 1024*(b+1))
        lengths = Counter((i-15808)//128 for i in slots)
        rows = sorted(lengths)
        assert rows == list(range(8*b-124, 8*b-115))
        assert list(lengths.values()) == [64]+[128]*7+[64] and max(rows) <= 108
        full = Counter()
        for row in rows:
            src = pieces(row)
            full.update(src)
            n = sum(x == 11 for x in src.values())
            partial = sum(x for x in src.values() if x < 11)
            assert 32*n + 3*partial <= 3*249
        assert len(full) <= 211 and sum(x < 11 for x in full.values()) <= 2
        for i in full:
            middle = [pieces(r)[i] for r in rows[1:-1]]
            if max(middle) == 1:
                assert sum(middle) == 1 and (middle[0] or middle[-1])
        print("layout", b, len(full), sum(x == 11 for x in full.values()))


def packed_signs():
    i = pow(2, (Q-1)//4, Q)
    assert (i*i+1) % Q == 0
    for sigma in (i, -i):
        assert len({(x+sigma*y) % Q for x in range(-8, 8) for y in range(-8, 8)}) == 256
        for col in range(128):
            raw = [int(k == col) for k in range(128)]
            z = [0]*128
            for k in range(16):
                z[k], z[64+k] = raw[4*k], raw[64+4*k]
                for j in (1, 2, 3):
                    a, b = raw[4*k+j], raw[64+4*k+4-j]
                    z[k+16*j], z[64+k+16*(4-j)] = a+b, b-a
            y = [z[k]+sigma*z[64+k] for k in range(64)]
            for k in range(16):
                assert y[k] == raw[4*k]+sigma*raw[64+4*k]
                for j in (1, 2, 3):
                    w = y[k+16*j]+sigma*y[k+16*(4-j)]
                    assert (w-2*(raw[4*k+j]+sigma*raw[64+4*k+j])) % Q == 0
        assert pow(sigma, 32, Q) == 1
        assert pow(sigma, 30, Q) == Q-1
    print("packed signs and shift checks", 256)


def rank_minima():
    for n, p in CLASSES:
        floors = []
        for d in range(17):
            counts = []
            for t in range(d, min(d+2, 2*d, 2*n)+1):
                delta = t-d
                for r in range(423):
                    den = 3*(n-delta)
                    need = 32*r-128-(747+den)*t
                    if not den and need > 0:
                        continue
                    c = max(0, (need+den-1)//den) if den else 0
                    if c > r:
                        continue
                    assert 32*r <= 128+747*t+den*(t+c)
                    assert not c or 32*r > 128+747*t+den*(t+c-1)
                    e = max(1, d, p+delta)
                    high = 6-(r-c)//(8*e-1)
                    joint = 10-(r+t)//(8*max(1, d)-1) if d else 0
                    assert max(high, joint) >= 3
                    counts.append(max(high, joint))
            if counts:
                floors.append(min(counts))
        print("rank minimum by d", n, p, *floors)


def coding():
    assert 2 * 422 * 1024 * 99 < Q
    assert 6*2*512*2 < 2**14
    assert 2048-14 > 2030
    for e in range(1, 17):
        k = 8*e-2
        num = (Q**128+2*Q**64) * 16**(1024*k)
        assert (num << 4095) < Q**(1024*e)
        assert Q**128 * 16**(1024*(k+1)) >= Q**(1024*e)
        assert 256**(512*k) == 16**(1024*k)
    assert 6*(10+16*6) < 2**10
    print("rank code exception below 2^-2030, list union below 2^-4085")


def up(n, d):
    return (n+d-1)//d


def power(x, m):
    y = SCALE
    while m:
        if m & 1:
            y = up(y*x, SCALE)
        x = up(x*x, SCALE)
        m //= 2
    return y


def tail(n, cap, tilt, bits):
    x = F(65536+tilt, 65536)
    def upper(z):
        return up(SCALE*z.numerator, z.denominator)
    bound = power(upper(1/x), cap)
    for w, count in ((1, 32), (2, 96)):
        mgf = sum(x**(w*i*i) for i in range(-8, 8))/16
        bound = up(bound*power(upper(mgf), 8*n*count), SCALE)
    bound = F(bound, SCALE)*F(2**32, Q)**(128*n)
    assert bound < F(1, 2**bits)
    a, b = 65536+tilt, 65536
    left, right = 1 << (bits+32*128*n), Q**(128*n)
    for w, count in ((1, 32), (2, 96)):
        z = sum(a**(w*i*i)*b**(w*(64-i*i)) for i in range(-8, 8))
        left *= z**(8*n*count)
        right <<= (4+16*w*64)*8*n*count
    assert left*b**cap < right*a**cap
    print("energy", n, cap, tilt, bits)
    return bound


def risk():
    a = tail(10, 445000, 295, 196)
    b = tail(3, 149000, 533, 200)
    prior = levels()[-1]
    new = F(1, 2**2030)+F(1, 2**4085)
    rank = prior+9*F(1, 2**19450)+new
    transfer = F(1009, 1000)
    assert transfer*rank < F(1, 2**285)
    assert 9*10+6*3 == 108 and 9*445000+6*149000 == 4899000
    assert transfer*(rank+9*a+6*b) < F(1, 2**192)
    assert transfer*(rank+9*F(1, 2**196)+6*F(1, 2**200)) < F(1, 2**192)
    assert IMAGE+CUTOFF == 7616
    miss = 1-F(square_cdf(1)[7616], MASS)
    fees = sum(F(15, 2**x.plan.exponent) for x in (MIXED, FULL))
    assert fees == F(30, 2**34)
    price_risk = transfer*(rank+F(Q, Q-99*1280)*(864*miss+fees))
    assert price_risk < F(10001, 10**12)
    print("joint price test below 10001/10^12")
    ((_, low, images, cutoff, r), (_, other, more, same, s)), previous = combined()
    assert previous[-1] == 896324 and cutoff == same
    mass = low+images+other+more-cutoff+prior+new
    ratio = 8*comb(2**23, 3)*F(Q, 2**64)**3
    total = transfer*(4*mass+ratio)+sum(prices())+max(r, s)
    assert total < F(896324, 10**12)
    print("108 images, total cap 4899000, joint tail below 2^-192")
    print("two-score additive term below 896324/10^12")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions for the numerical checks.")
    row_shapes()
    packed_signs()
    rank_minima()
    coding()
    risk()
