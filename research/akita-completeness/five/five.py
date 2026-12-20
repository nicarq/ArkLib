from array import array
from bisect import bisect_left
from decimal import MAX_EMAX, MAX_PREC, Decimal, Inexact, localcontext
from fractions import Fraction as F
from math import factorial, isqrt, prod
from subprocess import run

Q = 1 << 32
q = Q - 99
M = 1 << 18
D = 1 << 16
T = 76657
P = 9 * D // 8
H = 1 << 132
B = 1 << 36
NORM = 1 << 30
GAMMA = 8192
PI = 3141592653589793238
UNIT = 10**18
A = (0, 31397, 3295, -2261, -2297, -1518, -869, -456, -221)
S = (0, 42238, 28200, 14960, 7909, 4280, 2350, 1291, 701)
C = 74700


def trillionths(x):
    return -(-x * 10**12 // 1)


def check_pi():
    def arctangent(x, terms):
        return sum(F((-1) ** j, (2 * j + 1) * x ** (2 * j + 1)) for j in range(terms))

    lower = 16 * arctangent(5, 20) - 4 * arctangent(239, 21)
    upper = 16 * arctangent(5, 21) - 4 * arctangent(239, 20)
    assert PI < UNIT * lower < UNIT * upper < PI + 1
    assert B * (F(1, UNIT) + F(8, 5) ** 22 / factorial(22)) < 1


def power_table(length, d=D):
    low, high = [H], [H]
    for _ in range(length):
        low.append(low[-1] - (low[-1] + d - 1) // d)
        high.append(high[-1] - high[-1] // d)
    return low, high


def cosine_upper(length, degree):
    z = (length * UNIT) ** 2
    factor = factorial(2 * degree)
    coeffs = [
        (-1) ** j * (factor // factorial(2 * j)) * z ** (degree - j)
        for j in range(degree + 1)
    ]
    for j in range(length // 2 + 1):
        x = (PI * j) ** 2
        a = coeffs[-1]
        for c in coeffs[-2::-1]:
            a = c + x * a
        yield a, coeffs[0]


def circles():
    quarter = [B * v // d for v, d in cosine_upper(P // 2, 10)]
    cosine = quarter[:-1] + [-x for x in quarter[:0:-1]]
    cosine += [-x for x in cosine]
    sine = cosine[-P // 4 :] + cosine[: -P // 4]
    assert len(cosine) == len(sine) == P
    return cosine, sine


def check_majorant(low, high, cosine, sine):
    margins = []
    for j in range(P):
        v = B * C + 2 * sum(
            a * cosine[k * j % P] + s * sine[k * j % P] - 2 * (abs(a) + s)
            for k, (a, s) in enumerate(zip(A, S))
        )
        needed = max(high[7 * j] - low[15 * j], high[7 * (j + P)])
        margins.append(v * H - 10**6 * B * needed)
    print("majorant margin floor", min(margins) * 10**6 // (B * H), flush=True)
    assert min(margins) > 0


def levels(low):
    cosines = [(-(-v * H // d)) for v, d in cosine_upper(M, 6)]
    bins = low[::8][::-1]
    values = []
    for i in range(M // 2):
        upper = prod(
            cosines[min(z, M - z - k)] for k in (1, 2, 4, 8) for z in [i * k % M]
        )
        j = len(bins) - 1 - bisect_left(bins, -(-upper // H**3))
        assert j >= 0 and upper <= low[8 * j] * H**3
        values.append(j)
    return values + values[::-1]


def convolution(a, b):
    width = len(str(max(a) * max(b) * min(len(a), len(b))))

    def pack(v):
        return Decimal("".join(str(t).zfill(width) for t in v[::-1]))

    with localcontext() as ctx:
        ctx.prec = MAX_PREC
        ctx.Emax = MAX_EMAX
        ctx.traps[Inexact] = True
        x = pack(a)
        y = x if a is b else pack(b)
        result = format(x * y, "f").zfill(width * (len(a) + len(b) - 1))
    return [int(result[k - width : k]) for k in range(len(result), 0, -width)]


def main_terms(indices, low, high):
    counts = [0] * T
    for j in indices:
        if j < T:
            counts[j] += 1
    for _ in range(4):
        counts = convolution(counts, counts)[:T]
    weight = F(Q, M * q) ** 16
    total = F(sum(high[16 * j] for j in indices), H) ** 16
    tail = total - F(
        sum(n * (low[16 * j] - high[16 * T]) for j, n in enumerate(counts)), H
    )
    mass = F(sum(n * (high[8 * j] - low[8 * T]) for j, n in enumerate(counts)), H)
    diagonal = Q**4 * weight * tail / q**2
    retained = Q**2 * weight * mass
    print("diagonal", trillionths(diagonal), "mass", trillionths(retained), flush=True)
    return diagonal, retained


def correlation(a, b):
    v = convolution(a[::-1], b)
    return [v[M - 1 + i] + (v[i - 1] if i else 0) for i in range(M)]


def build_table(indices, high, cosine, sine, n):
    digit = [-(-high[8 * j] * B // H) for j in indices]
    shifted = [max(a, b) for a, b in zip(digit, digit[1:] + digit[:1])]

    def part(circle):
        a = [B + high[15 * j] * circle[n * j % P] // H for j in indices]
        z = B * sum(shifted)
        return [t - z for t in correlation(a, shifted)]

    re = part(cosine)
    im = part(sine) if n else [0] * M
    result = []
    for a, b in zip(re, im):
        cap = isqrt(a * a + b * b) + 1 + 10 * M * B
        result.append(-(-16 * Q * NORM * cap // (M * q * B * B)))
    return [max(x, y) for x, y in zip(result, reversed(result))]


def scan(table, glow, ghigh):
    levels = [x * NORM // H for x in glow[:65536]][::-1]
    assert max(table) <= NORM and min(table) > 0
    payload = array("H", (65535 - bisect_left(levels, x) for x in table))
    output = run(
        ["./aliases"], input=payload.tobytes(), capture_output=True, check=True
    )
    counts = array("I")
    counts.frombytes(output.stdout)
    assert len(counts) == 2**20 and 4 * sum(counts) == q - 1
    return F(4 * sum(x * y for x, y in zip(counts, ghigh)), H)


def main():
    check_pi()
    print("Scale 10^12, upper bounds except the margin floor")
    lo, hi = power_table(36 * D)
    cos, sin = circles()
    check_majorant(lo, hi, cos, sin)
    indices = levels(lo)
    diagonal, mass = main_terms(indices, lo, hi)
    assert diagonal < F(163058, 10**6) and mass < 607
    gl, gh = power_table((1 << 20) - 1, GAMMA)
    alias = 0
    for n, (a, s) in enumerate(zip(A, S)):
        table = build_table(indices, hi, cos, sin, n)
        val = scan(table, gl, gh)
        coefficient = C if n == 0 else 2 * (isqrt(a * a + s * s) + 1)
        alias += F(H, lo[7 * T]) * val * F(coefficient, 10**6) * F(Q, q) ** 4
        print("alias", n, trillionths(val), trillionths(alias), flush=True)
    assert alias < F(29106, 10**6)
    e0 = diagonal + 2 * alias + F(15 * 198, q)
    assert e0 < F(22127, 10**5) < F(471, 1000) ** 2
    assert 99 * 6400**2 < q
    e = e0 + 2 * F(471, 1000) * F(3, 6400) + F(3, 6400) ** 2
    cross = 434 * mass**2 / q
    bound = F(1, 4) + 2 * (e + F(3, 5) * cross)
    assert e < F(22172, 10**5) and cross < F(37232, 10**6)
    assert bound < F(739, 1000)
    print(
        "pair error",
        trillionths(e),
        "cross",
        trillionths(cross),
        "mean square",
        trillionths(bound),
    )
    assert F(739, 1000) ** 512 * 84 * (1024 * q) ** 2 * 2**133 < 1
    print("five halves, including all slope choices, below 2^-133")


if __name__ == "__main__":
    main()
