from contextlib import redirect_stdout
from io import StringIO

from reduction import report as previous

from reference import (
    BLOCKS,
    J2,
    PPB,
    F,
    abs_sum,
    bill,
    cache,
    ceil,
    coeff,
    combinations,
    cost,
    count,
    d,
    density,
    dotpoly,
    earlier,
    eps,
    eta,
    ev,
    exact,
    h,
    lanes,
    mag,
    mass,
    p,
    polypowers,
    profile,
    quad,
)

small = F(20, 17)
large = F(32, 51)


@cache
def lowest(i):
    a = coeff(i)[0]
    return min(ev(a, F(x - 4816, 400)) for x in range(14337))


@cache
def compare(w, i):
    a, b, k = coeff(i)
    ya = list(polypowers(a, 3))
    yb = list(polypowers(b, 6))
    s = h / (1000 * w)
    assert 8 * s * lowest(i) >= F(-9, 8)
    assert w * 7 * k * s * ev(J2, F(-4816, 400)) > 1
    alphas = (0, 1, small, large)

    def base(vals, absolute):
        return cost * sum(
            t * s**j * dotpoly(vals, x, absolute)
            for j, (t, x) in enumerate(zip(alphas, ya))
        )

    def sextic(vals, absolute):
        coeffs = tuple(map(abs, quad)) if absolute else quad
        return F(9, 5) * sum(
            t * s**j * dotpoly(vals, x, absolute)
            for j, (t, x) in enumerate(zip(coeffs, yb))
        )

    ref = (
        p
        + base(exact, False)
        + sextic(exact, False)
        + 7 * 8 * k * s * sum(v * exact[(j,) if j else ()] for j, v in enumerate(J2))
    )
    assert ref >= p + F(9, 5) * quad[0]
    paired = base(mass, True) + sextic(mass, True) + 7 * 8 * k * s * abs_sum(J2, mass)
    value, inner = s * mag(a), s * mag(b)
    old = (
        p
        + cost * (value + F(4, 3) * value**2)
        + F(9, 5) * ev(tuple(map(abs, quad)), inner)
        + 7 * k * s * mag(J2)
    )
    full = old + cost * ((small - F(4, 3)) * value**2 + large * value**3)
    assert full < 2**75 and 2 * paired < 48
    assert earlier * full < d * old
    return w * density * ref, w * (2 * eta * paired + eps * full), full, old, paired


def report():
    slots, w = profile()
    with redirect_stdout(StringIO()):
        prev = previous()
    cases = {
        (w[key], i)
        for key, options in slots.items()
        if key[1] == "res"
        for (i,) in options
    }
    for u, i in sorted(cases):
        _standard, fee, full, old, paired = compare(u, i)
        print(
            "band",
            i,
            "weight",
            u,
            "minimum v millionths",
            8 * h * 1000 * lowest(i) // u,
            "one sign millionths",
            ceil(paired * 10**6),
            "full norm ceil",
            ceil(full),
        )
    windows = original = 0
    known = endpoints = 0
    for key, opts in slots.items():
        b, kind, k = key
        if kind != "res" or b not in (15, 29, *range(23, 29)):
            continue
        old = max(bill(kind, w[key], x)[0] for x in opts)
        options = [compare(w[key], i) for (i,) in opts]
        new = max(u[0] for u in options)
        assert new < old
        if b in (15, 29):
            endpoints += earlier * (old - new)
        else:
            known += earlier * (old - new)
            windows += 10 * earlier * w[key] * max(u[2] for u in options)
            original += 10 * d * w[key] * max(u[3] for u in options)
    assert windows < original and ceil(original) == 30537415881180805870270
    print("weighted window norms original revised", ceil(original), ceil(windows))
    savings = 0
    for b in BLOCKS:
        n = count(b)
        r = 9 - n
        options = {tuple(sorted(x)) for x in combinations(lanes(b), r)}
        prices = []
        for values in options:
            corresponding = []
            for j, v in enumerate(values):
                key = b, "res", j
                old, fee = bill("res", w[key], (v,))
                new, updated, *_ = compare(w[key], v)
                cap = d * max(bill("res", w[key], x)[0] for x in slots[key])
                corresponding.append(
                    (cap - earlier * (old + fee), cap - earlier * (new + updated))
                )
            prices.append(tuple(sum(sorted(t)[: r - 4]) for t in zip(*corresponding)))
        gain = min(x[1] for x in prices) - min(x[0] for x in prices)
        assert gain >= 0
        savings += gain
    print(
        "saving in trillionths 36 windows, 20 successes, 22 responses",
        *(int(x * 10**12) for x in (known, endpoints, savings)),
    )
    bound = prev - savings - known - endpoints
    amount = ceil(PPB * bound)
    print("joint upper reference ppb", amount, "remaining", 4000000 - amount)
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
