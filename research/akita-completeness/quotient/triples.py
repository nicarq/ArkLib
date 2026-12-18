from fractions import Fraction as F
from itertools import combinations, product

from estimates import TRANSFER, cost
from quotient.controls import rank
from words import SIGNED, cap


def degrees():
    a, b = F(3, 40), F(59, 100)
    pairs = [w for w in combinations(SIGNED, 2) if sum(w)]
    triples = list(combinations(SIGNED, 3))
    assert max(map(cap, pairs)) < a < b**2
    assert max(map(cap, triples)) < b
    assert all(any(p in pairs for p in combinations(w, 2)) for w in triples)
    print(len(pairs), "non-opposite pairs below 3/40 and", len(triples), "triples below 59/100")
    minimum = (256-33)+(256-52)-33
    assert minimum == 394
    first = a**33
    second = b**(52*3)
    common = 2**255*a**(34*3)
    residue = {n: 2**n*b**(4*min(256, n-224)) for n in range(minimum, 511)}
    assert max(residue, key=residue.get) == 394
    final = max(residue.values())
    for risk, bits in zip([first, second, common, final], [123, 118, 126, 123], strict=True):
        assert risk < F(1, 2**bits)
    assert first+second+common+final < F(1, 2**118)
    print("top coefficients 33 and 52, common degree at most 33, reduced modulus 394..510")
    print("four losses under 2^-123, 2^-118, 2^-126, 2^-123, combined under 2^-118")


def budgets():
    for m, r, e, d, bits in ((12, 8, 448, 0, 159), (12, 8, 0, None, 927),
                             (12, 8, 511, 64, 163), (14, 4, 448, 0, 143),
                             (14, 4, 0, None, 911)):
        g, h, u, w, risk = cost(m, 3, 1, r, d, e, 225)
        assert risk < F(1, 2**bits)
        print("m,r,e,d", m, r, e, d, "gain short full paired", g, h, u, w, "under 2^-"+str(bits))
    assert cost(12, 3, 1, 8, None, 448, 225)[-1] > 1
    assert cost(12, 3, 1, 8, 0, 511, 225)[-1] > 1
    assert cost(14, 3, 1, 5, None, 0, 225)[-1] > 1
    assert cost(12, 2, 1, 8, None, 0, 255)[-1] > F(1, 2**25)
    print("insufficient opening, fifth local class and two-weight controls miss the target")
    exception = F(1,2**118)+F(1,2**124)+F(1,2**128)+10*F(1,2**143)
    assert 10*exception < F(1,2**114)
    assert TRANSFER*(F(1,2**95)+10*exception) < F(1,2**94)
    print("ten separate exceptions under 2^-114, block tail under 2^-94")


def residue_spaces():
    def multiply_by_z(v, modulus):
        result = v << 1
        return result if result < 16 else result ^ modulus

    def gcd_polys(a, b):
        while b:
            while a and a.bit_length() >= b.bit_length():
                a ^= b << (a.bit_length()-b.bit_length())
            a, b = b, a
        return a

    def bits(v):
        return tuple((v >> i) & 1 for i in range(4))

    count = 0
    for h in range(16, 32):
        for a, b in product(range(16), repeat=2):
            d = gcd_polys(h, gcd_polys(a,b))
            assert 0 < d <= h
            total = 5-d.bit_length()
            rows = []
            for j in range(1,5):
                rows.extend([bits(a),bits(b)])
                a, b = multiply_by_z(a,h), multiply_by_z(b,h)
                observed = rank(rows, 2)
                assert min(total,j) <= observed <= total
                if observed < j:
                    assert observed == total
                count += 1
    print(count, "binary shift spans compared with polynomial gcd, including repeated factors")


if __name__ == "__main__":
    degrees()
    budgets()
    residue_spaces()
