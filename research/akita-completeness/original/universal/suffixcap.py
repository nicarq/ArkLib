import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "l3"))
from certificate import cos_range

assert __debug__
nradix = 32 + 128 + 64 + 16 + 2 * 8 + 2 * 4
nbit = 256 + 64 + 32 + 32
assert (nradix, nbit) == (264, 384)
assert 29888 + nradix + nbit == 30536
assert 15808 + 4 * 128 <= 16 * 1024
assert max(h - l for l, h in (cos_range(4 * i) for i in range(256))) <= 11


def quartet():
    for f in range(1, 64, 2):
        costs = [0] * 4
        for p in range(128):
            y = [0] * 128
            for i in range(128):
                x = cos_range(4 * (f * i - p))[0]
                j = i // 16 % 4
                z = i % 16 * 4
                if j == 0:
                    y[z + i // 64 * 64] += x
                elif i < 64:
                    y[z + j] += x
                    y[z + 64 + 4 - j] += x
                else:
                    y[z + 64 + j] += x
                    y[z + 4 - j] -= x
            for r in range(4):
                costs[r] = max(
                    costs[r],
                    sum(abs(x) for i, x in enumerate(y) if i // 4 % 4 == r) + 56 * 11,
                )
        assert 4 * 64 * sum(t * t for t in costs) <= 818745 * cos_range(4)[0] ** 2


def bound(extra=0):
    return 7 * (nradix + extra) * 818745 // 4 + 2 * nbit * 14336


assert bound() < 405000000
assert nradix * 14336 + nbit * 224 + 105 * 687165 + 1835008 <= 80300000

if __name__ == "__main__":
    quartet()
    print(bound(), bound(128))
