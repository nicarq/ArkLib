from contextlib import redirect_stdout
from io import StringIO

from tariffs import ev, multiply

from reference import (
    PPB,
    F,
    bill,
    cache,
    ceil,
    convolve,
    cost,
    earlier,
    h,
    half,
    p,
    prices,
    profile,
    quad,
    whole,
    whole_density,
)
from reference import report as reference


@cache
def signed(kind, i):
    grid = half if kind == "half" else whole
    n = sum(grid)
    step = 2 if kind == "half" else 1
    values = prices[i][::step]
    assert len(grid) == len(values)
    center = ceil(F(sum(v * x for x, v in zip(grid, values)), n))
    terms = [(v - center, x) for x, v in zip(grid, values) if x]
    moments = tuple(F(sum(x * v**k for v, x in terms), n) for k in range(9))
    assert -1 < moments[1] <= 0
    for _ in range(3):
        moments = convolve(moments, moments)
    return moments


radical = multiply(multiply([F(-1, 100), 0, 1], [F(3, 10), 1]), [F(-7, 20), 1])
square = multiply(radical, radical)


def revised(kind, w, placement):
    z = (1,) + (0,) * 8
    for i in placement:
        z = convolve(z, signed(kind, i))
    u = [m * (h / w) ** j for j, m in enumerate(z)]
    low = p + cost * (u[1] + u[2] + u[3] + 2 * u[4])
    g = low + 2 * sum(t * v for t, v in zip(square, u))
    assert g >= p
    return w * whole_density * g


def report():
    slots, w = profile()
    with redirect_stdout(StringIO()):
        simple = reference()
    s = F(99, 100)
    top = F(9, 5) * ev(quad, s)
    slope = F(9, 5) * sum(j * t * s ** (j - 1) for j, t in enumerate(quad) if j)
    assert top == F("1.0081273562128125") and slope == F("6.7253729909625")
    assert p - 3 * cost / 16 > F(1, 1000)
    assert top + p - 3 * cost / 16 > F("1.0081273562128126")
    old = new = 0
    for key, opts in slots.items():
        _b, kind, k = key
        if kind == "res":
            continue
        a = max(bill(kind, w[key], x)[0] for x in opts)
        t = max(revised(kind, w[key], x) for x in opts)
        print(
            key,
            "new trillionths",
            ceil(earlier * t * 10**12),
            "saving trillionths",
            int(earlier * (a - t) * 10**12),
        )
        old += earlier * a
        new += earlier * t
    assert 2 * 140 * 8 * earlier * whole_density / 16**64 < F(1, 2**190)
    bound = simple - old + new + F(1, 2**190)
    amount = ceil(bound * PPB)
    print("known original and revised ppb", ceil(PPB * old), ceil(PPB * new))
    print("saving at least ppb", int((old - new) * PPB))
    print("reference ppb", amount, "remaining", 4000000 - amount)
    gain = F(200, 199) * 512 * PPB * h * F(5, 3)
    for excess in (0, 25000, 50000, 75000, 100000):
        quote = F(amount + excess, PPB)
        k = 1 + (quote - p) / cost
        limits = []
        for shift in (0, 10000, 20000, 30000, 40000, 45000):
            r = ((4000000 - amount - excess) / gain - k * shift) // (5 * earlier)
            if r >= 0:
                assert amount + excess + gain * (shift * k + 5 * earlier * r) <= 4000000
                limits.append((shift, r))
        print("sufficient raw (shift, tail) ppb at image excess ppb", excess, limits)
    return bound


if __name__ == "__main__":
    report()
