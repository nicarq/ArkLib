from math import comb
from hashlib import sha256
from gains import ROOT, S, layers


def lock():
    d = sha256((ROOT / "pooledcost" / "Statement.lean").read_bytes()).hexdigest()
    assert d == "0da1e9c570275d54f19a5f0abcb4e2fd7933ac2f49b7409eee527780c66e59b0"
    print("locked statement", d)


def orbitlist():
    pairs = []
    for k in range(16):
        pairs.extend([(4 * k,), (64 + 4 * k,)])
        for j in (1, 2, 3):
            pairs.append((4 * k + j, 64 + 4 * k + 4 - j))
    assert len(pairs) == 80 and sorted(i for p in pairs for i in p) == list(range(128))
    return pairs


def rank(rows):
    piv = {}
    for x in rows:
        while x:
            k = x.bit_length()
            if k not in piv:
                piv[k] = x
                break
            x ^= piv[k]
    return len(piv)


def windows():
    pairs = orbitlist()
    for s in range(1, 1 << 15):
        bits = [g - 3 for g in range(15) if s >> g & 1]
        times = [u for u in range(8) if all(0 <= u + g < 16 for g in bits)]
        w = len(times)
        rows = [sum(1 << (g + u) for g in bits) for u in times]
        assert rank(rows) == w
        assert w == 8 - max(0, -min(bits)) - max(0, max(bits) - 8)
        keep = [p for p in pairs if all(i // 16 in times for i in p)]
        assert sum(len(p) == 1 for p in keep) == 4 * w
        assert sum(len(p) == 2 for p in keep) == 12 * max(0, w - 4)
    assert sum(any(i >= 64 for i in p) for p in pairs) == 64
    print("32767 nonempty sign-difference patterns, clean packing and parity ranks")


def high():
    n = 2048
    for j in range(128):
        u = 16 * j
        for h in range(64, 128):
            for i in range(n):
                a = 0
                if u > h:
                    t = n + h - u - i
                    a = (t % n + 1) * (1 if t >= 0 else -1)
                if i > h:
                    t = n + h - i - u
                    a -= (t % n + 1) * (1 if t >= 0 else -1)
                b = (
                    (n + h - u - i + 1 if i <= h else 0)
                    if u > h
                    else (-(n + h - u - i + 1) if i > h else 0)
                )
                assert a == b
    assert comb(64, 3) == 41664
    print(
        "A1 high formal coefficient identities for 128 shifts, 64 outputs, 2048 inputs"
    )


def flags():
    def bitset(ps):
        z = 0
        for p in ps:
            z |= 1 << (p % 1024)
        return z

    masks0 = bitset(
        list(range(64))
        + list(range(96, 160))
        + list(range(352, 384))
        + list(range(416, 752))
        + list(range(768, 832))
        + list(range(840, 1024))
    )
    masks1 = bitset(range(192, 224))
    maska = bitset([p for p in range(224, 352) if p // 16 in (15, 18, 21)])
    t109 = bitset(range(64, 192))
    b0 = bitset(range(352, 368))
    b1 = bitset(range(368, 384))
    t = [bitset(range(15808 + 128 * j, 15808 + 128 * (j + 1))) for j in range(109)]
    best = [10**10, 10**10]
    for i in range(1024):
        f = bitset(
            48 * (128 + (50688 + 2048 * j + 256 * (i // 128)) // 2048) + k
            for j in range(32)
            for k in range(16)
        )
        a = b = c = 0
        for h in range(16768 + 11 * i, 16768 + 11 * i + 11):
            r, j = divmod(h, 256)
            a |= bitset(range(48 * j, 48 * j + 16))
            if r < 109:
                b |= t[r]
            c |= bitset(range(12288 + 32 * r, 12288 + 32 * (r + 1)))
        for r in range(60):
            m = b | t[r] | (b0 if r < 27 else b1 if r < 55 else 0)
            for j in (0, 1):
                z = m if j == 0 else m | b0 | t[3] | t[4]
                values = [
                    (masks1, 1377),
                    (masks0, 1474),
                    (maska, 1662),
                    (f, 6991),
                    (c, 8231),
                    (t109 if j == 0 else 0, 9333),
                    (a, 9494),
                    (z, 9519),
                ]
                cost = 0
                union = 0
                for k in range(len(values) - 1, -1, -1):
                    bits, v = values[k]
                    union |= bits
                    cost += union.bit_count() * (v - (values[k - 1][1] if k > 0 else 0))
                best[j] = min(best[j], cost)
    print("individual-position threshold unions over 122880 placements", best)
    assert min(best) == 5215360


def layers_check():
    rem = S
    expected = []
    n, k = 128, 31
    while rem:
        if comb(n, k) == rem:
            expected.append((n, k, rem))
            break
        if comb(n - 1, k) <= rem:
            expected.append((n - 1, k, comb(n - 1, k)))
            rem -= comb(n - 1, k)
            k -= 1
        n -= 1
    assert expected == layers()
    assert all(
        (comb(128, k) // (2 ** (7 - (k & -k).bit_length() + 1))) % 2
        for k in range(1, 128)
    )
    print("colex layers and repeated-root binomial valuations")


if __name__ == "__main__":
    lock()
    windows()
    high()
    flags()
    layers_check()
