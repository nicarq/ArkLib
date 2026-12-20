from collections import defaultdict
from itertools import product

Q = 4294967197
BAND = 640 * 8


def locations():
    root = {}
    for r in range(60):
        poly = frozenset((128 * r + 33 * k) % 2048 for k in range(4))
        for tap in range(8):
            root[(1 + 43 * r) * 8 + tap] = (poly, tap)
    b = defaultdict(list)
    d = {}
    for i in range(1024):
        pm = int((i * i * i + i) % 1031 <= 515) * 2 - 1
        k, j = divmod(i, 128)
        for native, plane in product(range(8), range(11)):
            b[88 * j + 11 * native + plane].append((k, native, plane, pm))
        e = 128 * pm
        for plane in range(11):
            digit = ((e + 4) % 8) - 4
            if digit:
                d[11 * i + plane] = digit
            e = (e - digit) // 8
        assert e == 0
    return root, b, d


def basis(cols):
    echelon = {}
    for i, w in cols:
        z = {i: 1}
        for p, (v, h) in echelon.items():
            c = w[p]
            if c:
                w = [(a - c * b) % Q for a, b in zip(w, v)]
                for k, x in h.items():
                    z[k] = (z.get(k, 0) - c * x) % Q
        pivot = next((p for p, x in enumerate(w) if x), None)
        if pivot is not None:
            t = pow(w[pivot], -1, Q)
            echelon[pivot] = (
                [x * t % Q for x in w],
                {k: x * t % Q for k, x in z.items()},
            )
    return echelon


def witness(root, b, d):
    by_entry = defaultdict(list)
    for i in b:
        by_entry[tuple((k, u, x) for k, u, x, y in b[i])].append(i)
    assert len(by_entry) == 88
    repairs = {w: i for i, w in root.items() if i >= 1408 * 8}
    proof = []

    def coords(i):
        return [1] + [y for k, u, x, y in b[i]] + [d.get(i, 0)]

    for ids in by_entry.values():
        echelon = basis((i, coords(i)) for i in ids if i >= BAND and i not in root)
        assert len(echelon) == 9 + int(any(i in d for i in ids))
        for i in ids:
            if i >= BAND:
                continue
            z = {i: 1}
            if i in root:
                z[repairs[root[i]]] = -1
            w = coords(i)
            for p, (v, h) in echelon.items():
                c = w[p]
                w = [(a - c * b) % Q for a, b in zip(w, v)]
                for k, x in h.items():
                    z[k] = (z.get(k, 0) - c * x) % Q
            assert not any(w)
            proof.append(z)
    return proof


def valid(root, b, d, z):
    total = defaultdict(int)
    for i, m in z.items():
        if i in root:
            total["T", root[i]] += m
        for entry in b.get(i, ()):
            total["B", entry] += m
        total["D"] += d.get(i, 0) * m
    return all(t % Q == 0 for t in total.values())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions.")
    r, b, d = locations()
    u = witness(r, b, d)
    assert sorted(i for z in u for i in z if i < BAND) == list(range(BAND))
    inv = 0
    for z in u:
        assert valid(r, b, d, z)
        for i, x in z.items():
            if i >= BAND and x:
                assert not valid(r, b, d, {**z, i: 0})
                inv += 1
    assert inv > 0
    print("formal tap witnesses, omitted corrections rejected", len(u), inv)
