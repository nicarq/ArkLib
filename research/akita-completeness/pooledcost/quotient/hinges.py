import counts
from counts import histogram, S, F
from math import ceil
import json


def loss(t, h):
    cap = 64 - h
    for a in range(t + 1):
        for b in range(t - a + 1):
            for c in range(t - a - b + 1):
                hist = histogram(a, b, c, t - a - b - c)
                for z in range(9):
                    yield sum(
                        n * min(cap, 64 - ((j + z + 8) % 16 - 8) ** 2)
                        for j, n in enumerate(hist)
                    )


def table(h):
    cap = 64 - h
    counts.G = [F(64 * min(loss(t, h)) * 2 ** (31 - t), cap) for t in range(13)] + [
        32 * S
    ] * 19
    counts.contribution.cache_clear()
    counts.floor_gain.cache_clear()
    B = [min(counts.floor_gain(t - m, 0, m) for m in range(t + 1)) for t in range(33)]
    assert all(B[t + 1] >= B[t] for t in range(32))
    return [ceil(F(cap * (14336 - b), 64)) for b in B]


if __name__ == "__main__":
    data = {}
    for k in range(8):
        h = k * k
        row = table(h)
        t = 224 * h
        data[t] = row
        print(
            t,
            " ".join(str(row[i]) for i in [0, 1, 2, 4, 8, 12, 16, 24, 32]),
            flush=True,
        )
    data[14336] = [0] * 33
    with open("hinges.json", "w") as f:
        json.dump(data, f)
