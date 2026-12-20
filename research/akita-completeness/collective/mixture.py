"""Average the image cost over one of the 160 remaining positions."""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import ceil, comb, isqrt
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "halfrows"))
from prices140 import BLOCKS, UNIT, half_grid, prior, t

COEFFICIENTS = (
    (364449842473, 114127452044, 15042460219, 1007761968, 32328084),
    (212966067335, 59505508419, 7260410543, 458190698, 21983534),
    (156343692543, 56055983181, 8711112934, 707806167, 34233712),
    (150011867241, 54080190891, 8468750757, 692213209, 34361309),
)
DEN = 1000 * 400**4
THRESHOLD = F(623, 625)
SCALE = 512 * UNIT
BUDGET = 510 * UNIT
GAP = THRESHOLD * SCALE - prior.ALPHA * BUDGET
BETA = prior.BETA * prior.TRANSFER
P = BETA * BUDGET / GAP
C = BETA * THRESHOLD * SCALE / (prior.ALPHA * GAP)
H = prior.ALPHA / GAP
D_RATE = 5 * BETA * UNIT / GAP
X_RATE = 5 * SCALE / GAP
ORDERS = range(9)
PPB = 10**9


def quartic(i, energy):
    x = energy - 4816
    return sum(a * x**k * 400**(4-k) for k, a in enumerate(COEFFICIENTS[i]))


@cache
def grid():
    cdf = t.square_cdf(1)
    values = (cdf[0], *(b-a for a, b in zip(cdf, cdf[1:])))
    assert len(values) == 14337 and sum(values) == 16**128
    return values


@cache
def plane(kind, band):
    counts = half_grid() if kind == "half" else grid()
    prices = prior.rates(band)
    if kind == "residual":
        values = [quartic(band, e) for e in range(len(counts))]
        assert min(v - DEN*p for v, p in zip(values, prices, strict=True)) >= 0
        den = DEN
    else:
        assert kind in ("half", "whole")
        values, den = prices, 1
    mass = sum(counts)
    pairs = [(v, n) for v, n in zip(values, counts, strict=True) if n]
    mu = ceil(F(sum(v*n for v, n in pairs), den*mass))
    def moment(k):
        return ceil(abs(F(sum(n*(v-mu*den)**k for v, n in pairs), mass*den**k)))
    moments = tuple(moment(k) for k in ORDERS)
    assert moments[0] == 1 and moments[1] <= 1 and prices[0] <= mu
    return mu, moments


def combine(left, right):
    return tuple(sum(comb(k, j)*left[j]*right[k-j] for j in range(k+1)) for k in ORDERS)


@cache
def group(kind, bands):
    result = (1,)+(0,)*8
    for i in bands:
        for _ in range(8):
            result = combine(result, plane(kind, i)[1])
    return result


@dataclass(frozen=True)
class Part:
    block: int
    kind: str
    index: int
    options: tuple

    def size(self):
        return 1+isqrt(max(group(self.kind, choice)[2] for choice in self.options))

    def bound(self, weight):
        def price(bands):
            z = group(self.kind, bands)
            h = H/weight
            return weight*(P+C*(h*z[1]+F(4, 3)*h**2*z[2])+F(5, 4)*h**8*z[8])
        return max(map(price, self.options))


def lanes(block):
    bands = []
    for row in range(10):
        band, = {t.position(80*block+8*row+j) for j in range(8)}
        bands.append(band)
    assert bands == sorted(bands) or set(bands) == {0, 3}
    return bands


def counts(block):
    full = 4 if 23 <= block <= 28 else t.SIZES.get(block, 0)
    half = int(block in BLOCKS)
    return full, half, 10-full-half


def parts():
    for block in range(30):
        bands = lanes(block)
        n, half, unknown = counts(block)
        if n:
            choices = {tuple(sorted(x)) for x in combinations(bands, n)}
            yield Part(block, "whole", 0, tuple(sorted(choices)))
        if half:
            yield Part(block, "half", 0, tuple((i,) for i in sorted(set(bands))))
        possible = {tuple(sorted(x)) for x in combinations(bands, unknown)}
        for j in range(unknown):
            yield Part(block, "residual", j, tuple((i,) for i in sorted({x[j] for x in possible})))


def inventory():
    base = sum(plane("whole", t.position(i))[0] for i in range(2400))
    for part in parts():
        if part.kind != "whole":
            base += 8*max(plane(part.kind, i)[0]+int(part.kind == "half")-plane("whole", i)[0]
                          for i, in part.options)
    return base


@cache
def weights():
    sizes = {g: g.size() for g in parts()}
    total = sum(sizes.values())
    out = {g: F(size, total) for g, size in sizes.items()}
    assert min(out.values()) > 0 and sum(out.values()) == 1
    assert sum(g.kind == "residual" for g in out) == 160 and len(out) == 191
    return out


def boundaries():
    fees = {g: g.bound(w) for g, w in weights().items()}
    prior_part = sum(v for g, v in fees.items() if g.kind != "residual")
    one_image = sum(v for g, v in fees.items() if g.kind == "residual")
    fixed = prior.START*prior.DENSITY*prior_part + THRESHOLD**4096 + F(1, 2**76)
    marginal = prior.START*F(2**32-99, 2**32-99-99*128)*one_image
    return fixed, marginal


def report():
    assert GAP > 0 and P >= C/5 and F(3, 500) <= C <= F(13, 2000)
    assert inventory() <= BUDGET
    print("inventory", inventory(), "cap", BUDGET)
    for i in range(4):
        print("band", i, "whole / half / residual means",
              *(plane(k, i)[0] for k in ("whole", "half", "residual")))
    fixed, marginal = boundaries()
    residual_share = sum(w for part, w in weights().items() if part.kind == "residual")
    print("residual share", residual_share)
    print("fixed ppb", ceil(PPB*fixed), "marginal reference ppb", ceil(PPB*marginal))
    print("joint reference ppb", ceil(PPB*(fixed+marginal)))
    print("source ppb per billion", ceil(PPB*D_RATE), "successor rate millionths", ceil(10**6*X_RATE))
    print("residual allowance at zero source excess ppb", (F(4, 1000)-fixed)*PPB//1)
    print("source allowance at reference images in price units",
          (F(4, 1000)-fixed-marginal)*UNIT//D_RATE)
    assert fixed + marginal < F(4, 1000)
    a, l = H*UNIT, residual_share
    assert F(5, 4)*l*(250*a/l)**8 >= 1
    print("clipped moment targets, residual ppb, ppb including one source unit")
    for mean, rms, eighth in [(5, 25, 55), (9, 12, 25)]:
        fee = l*P+C*a*mean+F(4, 3)*C*a*a*rms**2/l+F(5, 4)*(a*eighth)**8/l**7
        assert fixed+fee+D_RATE < F(1, 250)
        print(mean, rms, eighth, ceil(PPB*fee), ceil(PPB*(fixed+fee+D_RATE)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    report()
