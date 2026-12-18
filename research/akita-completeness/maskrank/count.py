from hashlib import sha256
from math import comb
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"reference"))
from model import schedule

Q = 2**32 - 99
N = 2**30
MASKS = 128*1024
TESTS = 2*4*60


def check_profile():
    assert schedule() == [(8,6), (16,3), (16,3), (32,2)]
    rows = json.loads((ROOT/"witness/input/fp32_dense.aks").read_text())["rows"]
    profile, = (v["schedule"]["root"] for v in rows if v["schedule"]["root"]["input_witness_len"] == N)
    params = profile["params"]
    assert params["source_encoding"] == "CanonicalCoefficientTable"
    group, = params["groups"]["entries"]
    assert group["profile"]["group"] == {"num_vars":30, "num_polynomials":1}
    assert group["opening"]["opening_method"]["SubringCoefficientPacking"]["challenge_subring_dimension"] == 64
    assert group["opening"]["fold_challenge_config"] == {"count_pm1":31, "count_pm2":10}
    assert 1024*512*2048 == N and 1024*51*64 < Q//2
    assert (comb(64,31)*comb(33,10)).bit_length()-1+41 == 128
    assert 2*127**2 < Q
    entry = (ROOT/"refs/schedule-catalog.tsv").read_text().splitlines()[93].split("\t")
    size = entry[5]
    assert entry[:2] == ["fp32_dense","final=30:1;precommitted="] and size == "73231"
    assert entry[7] == "72231dab449978914ca8bf983bab3345095a939b5f54b14bde61af0b4c1a2e29"
    print("root entries, L0 mask bits, proof bytes", N, MASKS, size)


def slots(a, r):
    visible = {256*r+j for j in range(16,256) if not 14 <= j-64*a < 53}
    return tuple(c for c in range(256*r//6, (256*r+256)//6)
                 if 30*(c//5) >= 256*r and all(6*c+t in visible for t in range(6)))


def peak(m):
    n = 1024
    k = n*(m-1)//2
    return sum((-1)**i*comb(n,i)*comb(k-i*m+n-1,n-1) for i in range(k//m+1))


def bits(m):
    count = peak(m)
    k = (m.bit_length()-1)*1024 - count.bit_length()
    assert 2**k*count < m**1024 < 2**(k+1)*count
    assert 1024*(m-1) < Q
    print("alphabet, upper probability exponent and central coefficient digest", m, -k,
          sha256(str(count).encode()).hexdigest())
    return k


def geometry():
    low, high = bits(128), bits(16)
    assert (low,high) == (11,8)
    assert 2*99*9*1024*2048 < 2**32
    margins = []
    for a in range(4):
        cuts = []
        for r in range(60):
            cols = slots(a,r)
            assert len({c//5 for c in cols}) <= 9 and 0 <= min(cols) <= max(cols) < 2560
            p = sum(c%5 != 4 for c in cols)
            t = len(cols)-p
            cuts.append((p+t, 7*p+4*t-3*r, low*p+high*t-3*r))
        m = tuple(map(min, zip(*cuts)))
        margins.extend(cuts)
        print("output, minimum columns, one-row and all-row bit margins", a, *m)
    assert len(margins)*2 == TESTS
    one = min(c[1] for c in margins)
    all_rows = min(c[2] for c in margins)
    assert (one,all_rows) == (25,149)
    assert TESTS*2*2**(45+1500) <= 2**(64*one)
    assert TESTS*2*2**(45+305010) <= 2**(2048*all_rows)
    assert TESTS*2*2**(MASKS+174010) <= 2**(2048*all_rows)
    assert TESTS*2*2**MASKS > 2**(2048*one)
    print("early exceptions, small set, whole space, all masks", -1500, -305010, -174010)
    print("discarding the gain from repeated differences fails the all-mask union")


def tail():
    assert 5*282 == 1410 and 512-282 == 230
    assert 4*230 == 920 and 1023-920 == 103
    assert 2**498*128**920*17**103 < Q**230
    assert 2**499*128**920*17**103 > Q**230
    assert (1+128+128**2+128**3)*64 + Q//2 < 9*128**4
    assert 2*1024 == 2**11
    free = 1023*230 + 512*64
    assert free == 268058 and free*4000 < N
    assert set(range(45,50)) <= set(range(43,170))
    assert Q**64 > 2**1500
    assert 2**(1500-487)+1+1 < 2**(1500-486)
    assert 498*2048-11 > 305010 and 31*2048*1024 > 305010
    print("free and fixed entries", free, N-free)
    print("tail exception after union, small set and whole space", 11-498, 11-498*2048)
    print("combined exception ceilings, small set, whole space, all masks", -486, -305000, -174000)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check_profile()
    geometry()
    tail()
