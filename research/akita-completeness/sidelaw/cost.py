from fractions import Fraction as F
from math import ceil
from itertools import product, combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
Q = 2**32 - 99


def support_count():
    late = []
    early = []
    for s in product(range(4), repeat=4):
        if s == (0,0,0,0):
            continue
        first = s[0] | s[1]
        if not first:
            stable = (78-13)*2048
            bits = 8*(stable//2+8192) if (s[2] | s[3]) < 3 else 4*(stable+16384)
            late.append((20480-512)*31999 - 1000*bits)
            continue
        if first < 3:
            v, bits = 1, 8*(78*1024+764)
        elif 3 in s[:2]:
            v, bits = 1, 4*(78*2048+764)
        else:
            v, bits = 2, 8*(78*2048+764)
        early.append(((v*27-12)*2048-764-1024)*31999 - 1000*bits)
    assert len(late) == 15 and len(early) == 240
    assert min(late) > 40939000 and min(early) > 280700000
    assert (20480-512)*32 == 8*((78-8)*1024+8192)
    print("Late-only and early-active cases and certified bit margins",
          len(late), len(early), min(late)//1000, min(early)//1000)
    price = 4857+13*2048
    failure = F(384*2**price, Q**(1024-23))
    assert failure < F(1, 2**542)
    assert F(8*2**price, Q**(1024-64)) > 1
    print("Residual rank per field 13, scalar cost",price,"window bits 542. Half comparison fails.")
    return F(1,2**40939)+F(1,2**280700)+failure


def quotient():
    cuts = set(range(129,141)) | {151,152} | set(range(184,195))
    assert 15808*128+110*8*2048+(512+2048)*8 == 29*1024*128+22*2048
    grids = []
    for a in range(4):
        fixed = set(range(64*a,64*a+53))
        sites = set(range(16,216))-fixed-cuts
        for j in sites:
            assert 8*(j//8) <= j < 216 and 82+j//8 < 109 and j//2 < 109
        remaining = min(len(sites-set(range(8*i,8*i+8))-set(range(8*j,8*j+8)))
                        for i,j in combinations(range(27),2))
        grids.append(remaining)
    assert grids == [122,106,120,138]
    gap = min(grids)-78
    assert gap == 28 and 2047+511+255+2047+511+3*511 == 6904
    assert 99*27*2048 < 2**31
    assert 2*32**2 < Q and 2*34 < 256
    charge = sum(F(8*Q**(2*r), 16**(8*r*gap-6904)) for r in range(35,257))
    assert charge < F(1, 2**1500)
    assert 128+3*34-255 == -25 and 2**800 < 4*Q**25
    print("Retained addresses after two deletions",*grids,"Hankel cutoff 34, TV bits 400")
    return charge+F(4,2**400)


def ledger():
    assert Q**1000 > 2**31999
    assert Q**10000 > 2**319999 and 384**4 < 2**35
    count = support_count()
    leak = quotient()
    losses = F(1,2**119)+F(1009,1000)*(F(1,2**46)+F(2,2**128)+F(1,2**1384)+count+leak)
    assert losses < F(1,2**45) < F(1,2**30)
    print("Rank, comparison and transfer costs below 2^-45, within 2^-30.")
    for target,path in [(6057173873,"partialrank/estimate.log"),(6513366020,"earlyspan/prices.log")]:
        rows = (ROOT/path).read_text().splitlines()
        line, = [s for s in rows if str(target) in s.split()]
        assert int(line.split()[-1]) == ceil(F(target,10**6))
        print(line)
    price = (ROOT/"earlyspan/direct.log").read_text()
    assert "conservative 23 1 6513366015 6513366020" in price
    assert ceil(F(6513366015, 10**6)) == 6514
    assert (ROOT/"refs/schedule-catalog.tsv").read_text().splitlines()[93].split("\t")[5] == "73231"
    print("Unchanged proof size 73231 bytes.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    ledger()
