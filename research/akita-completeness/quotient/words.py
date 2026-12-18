from fractions import Fraction

Q = 2**32 - 99
SIGNED = (-4, -3, -2, -1, 1, 2, 3, 4)
CASES = (
    SIGNED,
    (1, 2, 3, 4, 5, 6, 7, 8),
    (-4, -3, -2, -1, 1, 2, 3, 5),
    (-1, 1, 2, 3, 4, 5, 6, 7),
    (-1, -2, -3, 1, 2, 3, -5, 5),
    (1, 2, 3, 4, 6, 8, 10, 12),
    (1, 2, 4, 8, 16, 32, -1, -2),
)


def cells(weights, start, stop, modulus, shifts):
    def floors(x):
        return tuple((a*x+b)//modulus for a, b in zip(weights, shifts, strict=True))

    cuts = {start, stop}
    for a, b, lo, hi in zip(weights, shifts, floors(start), floors(stop-1), strict=True):
        if a > 0:
            cuts.update(-((b-k*modulus)//a) for k in range(lo+1, hi+1))
        elif a < 0:
            cuts.update((k*modulus-b)//a+1 for k in range(hi+1, lo+1))
    points = sorted(cuts)
    assert points[0] == start and points[-1] == stop
    for left, right in zip(points, points[1:]):
        row = floors(left)
        assert row == floors(right-1)
        yield left, right, row


def extend(basis, row, q):
    v = [x % q for x in row]
    for pivot, other in basis:
        if v[pivot]:
            v = [(x-v[pivot]*y) % q for x, y in zip(v, other, strict=True)]
    if not any(v):
        return basis
    j = next(j for j, x in enumerate(v) if x)
    inv = pow(v[j], -1, q)
    return basis+[(j, [(inv*x) % q for x in v])]


def minimum_miss(weights, rows, q):
    rows = sorted(((mass, row) for mass, row in rows if mass), reverse=True)
    best = sum(mass for mass, _ in rows)
    width = len(weights)+1

    def visit(i, basis, missed):
        nonlocal best
        if len(basis) == width or missed >= best:
            return
        if i == len(rows):
            best = missed
            return
        mass, row = rows[i]
        larger = extend(basis, (*row, 1), q)
        visit(i+1, larger, missed)
        if len(larger) > len(basis):
            visit(i+1, basis, missed+mass)

    visit(0, extend([], (*weights, 0), q), 0)
    return best


def cap(weights, q=Q, levels=(2, 4, 6, 8), verbose=False):
    assert q > 2 and q % 2 and any(a % q for a in weights)
    half = q//2
    total = 0
    for lo, hi, wrap in cells(weights, -half, half+1, q, [half]*len(weights)):
        previous = 1
        possible = 1
        misses = []
        for level in levels:
            modulus = 8**level
            assert modulus > previous
            shifts = [4*((modulus-1)//7)-w*q for w in wrap]
            intervals = cells(weights, 0, modulus, modulus, shifts)
            rows = [((b-a)//previous, v) for a, b, v in intervals]
            miss = minimum_miss(weights, rows, q)
            misses.append(miss)
            possible *= modulus//previous-miss
            previous = modulus
        lifts = (hi-lo+previous-1)//previous
        total += min(hi-lo, possible*lifts)
        if verbose:
            print("wrap", wrap, "length", hi-lo, "excluded", misses, "lifts", lifts)
    return Fraction(max(1, total), q)


def report():
    for weights in CASES:
        p = cap(weights, verbose=weights == SIGNED)
        assert p < Fraction(18, 25)
        if weights == SIGNED:
            assert p < Fraction(59, 100)
        print("weights", weights, "max atom at most", p)
    assert cap((1, 1)) == 1
    assert cap((0, 1)) == 1
    print("zero or repeated coefficient permits a deterministic test")


if __name__ == "__main__":
    report()
