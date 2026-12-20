from bisect import bisect_left
from fractions import Fraction as F

Q = 2**32
FIELD = Q - 99
CELLS = 2**16
LEVELS = 1080
SCALE = 2**60
WIDTH = 32768
THRESHOLD = SCALE // 2048
DEN = (CELLS * 100000) ** 2
COMMON = 40320 * DEN**4


def upper_cosine(i):
    n = (i * 314159) ** 2
    return COMMON + n * (-20160 * DEN**3 + n * (1680 * DEN**2 + n * (-56 * DEN + n)))


def histogram():
    lower = [SCALE]
    upper = [SCALE]
    for _ in range(LEVELS):
        lower.append(lower[-1] * 63 // 64)
        upper.append(upper[-1] - upper[-1] // 64)
    lower.reverse()
    cosines = [upper_cosine(i) for i in range(CELLS // 2 + 1)]
    counts = [0] * (LEVELS + 1)
    for i in range(CELLS // 2):
        cap = SCALE
        for k in (1, 2, 4, 8):
            j = k * i % CELLS
            cap *= cosines[min(j, CELLS - j - k)]
        rounded = -(-cap // COMMON**4)
        index = LEVELS - bisect_left(lower, rounded)
        assert 0 <= index <= LEVELS and rounded <= upper[index]
        counts[index] += 2 * Q // CELLS
    assert sum(counts) == Q
    return counts, upper


def square(counts):
    result = [0] * (LEVELS + 1)
    for i, a in enumerate(counts):
        if not a:
            continue
        for j, b in enumerate(counts[:i]):
            result[min(i + j, LEVELS)] += 2 * a * b
        result[min(2 * i, LEVELS)] += a * a
    return result


def profile():
    counts, caps = histogram()
    mean = F(sum(n * x for n, x in zip(counts, caps)), SCALE * FIELD)
    assert 16 * mean < F(2131, 1000)
    assert Q * mean**8 + 10 < 434
    assert 2 * (WIDTH - 1) ** 2 < FIELD
    assert (16 * mean + F(120, WIDTH)) ** 8 + 10 + F(99 * 21, WIDTH) < 448
    print("one digit unnormalized mean below 2.131")
    print("eight-digit masses below 434 singly and 448 with matched coefficients")
    full = square(square(square(counts)))
    assert sum(full) == Q**8
    mass = sum(n * max(0, x - THRESHOLD) for n, x in zip(full, caps))
    tail = sum(n * min(x, THRESHOLD) ** 2 for n, x in zip(full, caps))
    retained = Q * F(mass, SCALE * FIELD**8)
    energy = F(Q**2, FIELD) * F(tail, SCALE**2 * FIELD**8)
    assert retained < 68
    assert F(99, FIELD) < F(1, 5000) ** 2
    assert energy < (F(193, 1000) - F(1, 5000)) ** 2
    print("retained mean upper", retained)
    print("discarded squared norm before the 99 boundary words", energy)
    print("retained mass below 68, RMS error below 0.193")


def costs():
    assert 434**3 * 50 < FIELD
    error = F(193, 1000) * (2 + F(1, 5000))
    assert error + F(68**2 * 434**2, FIELD) < F(3, 5)
    assert 2 * 4 * 16**4 * (1024 * FIELD) ** 3 < 2**180
    assert 2 ** (180 + 197) * 3**512 < 5**512
    print("one line, up to four halves, all choices below 2^-197")
    for t in range(1, 9):
        h = min(16, 7 * t // 2)
        labels = 80 + 42 * 9 * t
        assert 448 ** (1024 * h) * 2 ** (labels + 1568) < FIELD ** (1024 * t)
    print(
        "at most 7 halves per two rank units, all monomial charts below 2^-1568 per rank"
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    profile()
    costs()
