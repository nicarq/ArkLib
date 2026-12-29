from collections import Counter


def energy(z, a):
    for i in range(4):
        for j in range(i):
            d = (z[i] - z[j]) % 256
            if d in [64, 192]:
                continue
            d = min(d, 256 - d)
            u = min(d, 128 - d)
            a[u] += 1 if d < 64 else -1
    return 16 + 2 * sum(e * e for e in a)


def counts():
    vals = {}
    for d in [1, 2, 4, 8, 16, 32, 64]:
        ct = Counter()
        for k in range(256):
            if k % 128 in (0, d):
                continue
            for l in range(256):
                if l % 128 in (0, d, k % 128):
                    continue
                ct[energy((0, d, k, l), [0] * 64)] += 1
        vals[d] = ct
    return vals


if __name__ == "__main__":
    print(counts())
