from collections import Counter
from fractions import Fraction as Q

assert __debug__

q = 2**32 - 99
eta = Q(2**32, q)
MAX_PLANE = 224 * 64
BITS = 167
CENTERS = (0, 7, 25, 30, 42, 45, 51, 52)


def address(r, j, i):
    v = 1024 * r + j - 15808
    b, k = divmod(v, 16)
    return b * 256 + (k % 2) * 128 + i, k // 2


def faces():
    stars = [{x, *(x ^ (1 << i) for i in range(6))} for x in CENTERS]
    assert len(set.union(*stars)) == sum(map(len, stars)) == 56
    for r in range(16, 29):
        for start in range(0, 1024, 64):
            for g in range(8):
                indices = [
                    4 * g + offs + l for offs in (0, 32, 64, 96) for l in range(4)
                ]
                positions = {
                    address(r, j, i) for j in range(start, start + 64) for i in indices
                }
                words = {w for w, _ in positions}
                assert len(positions) == 1024 and len(words) == 128
                assert len({w // 2048 for w in words}) == 1
                assert 0 <= min(words) <= max(words) < 109 * 2048
                assert [1 + (i % 4 != 0) for i in (g, g + 8, g + 16, g + 24)] == [
                    1 + (g % 4 != 0)
                ] * 4
    assert 16 * sum(1 + (g % 4 != 0) for g in range(8)) == 224
    assert Q(1, 2**320) + 13 * 8 * 16 * eta**128 * (Q(64, 16**12)) ** 8 < Q(1, 2**319)


def upper(n, bits):
    vec = [1]
    step = Counter(i * i for i in range(-8, 8))
    caps = []
    for i in range(n):
        for _ in range(16):
            v = [0] * (len(vec) + 64)
            for j, r in enumerate(vec):
                if r:
                    for a, w in step.items():
                        v[j + a] += w * r
            vec = v
        cut = 0
        for y, w in reversed(list(enumerate(vec))):
            if (cut + w) * 2**bits > 2 ** (64 * (i + 1)):
                break
            cut += w
        caps.append(y * 14)
    return caps


CAPS = upper(8, BITS)
ROWS = range(16, 29)
CRITICAL = Q(len(ROWS) * 8 * 36, q**4)
ORDINARY = Q(len(ROWS) * 8 * 255 * 24, 2**BITS) * eta**16

if __name__ == "__main__":
    faces()
    assert ORDINARY < Q(1, 2**146)
    assert CRITICAL < Q(1, 2**116)
    assert CAPS == [14336, 28672, 41958, 52444, 61922, 70784, 79226, 87346]
    bill = Q(85, 100 * 2**136) + Q(1, 2**139) + Q(1, 2**146) + Q(1, 2**319)
    assert bill * 2**136 < Q(98425, 100000)
    print("opening caps", CAPS, "joint cost × 2^136", float(bill * 2**136))
