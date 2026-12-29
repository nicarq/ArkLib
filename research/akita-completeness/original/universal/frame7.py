from collections import defaultdict, deque
from functools import cache

from rich import cost

assert __debug__
SCALE = 10000
SLOPE = {8: 23, 4: 18}
BASE = {8: 1194, 4: 959}


@cache
def millibits(b, m):
    assert b in (4, 8) and m in range(2, 45, 2)
    h = [1]
    for _ in range(m):
        h = [sum(h[max(0, j + 1 - b) : j + 1]) for j in range(len(h) + b - 1)]
    assert sum(h) == b**m
    return 1000 * m * (b.bit_length() - 1) - (max(h) ** 1000 - 1).bit_length()


def rate(b, m):
    if m == 1:
        return 5 * millibits(b, 2)
    if m % 2:
        return 5 * (millibits(b, m - 1) + millibits(b, m + 1)) // m
    return 10 * millibits(b, m) // m


def layout(r):
    start = 64 * r // 3
    occ = defaultdict(set)
    for u in range(16768, 28032):
        t, raw = divmod(u, 256)
        if raw not in range(start, start + 22):
            continue
        g, j = divmod(u - 16768, 11)
        s = 16768 + 11 * g - 256 * t - start
        occ[s].add((g, t))
        assert raw - start == s + j
    assert set(occ) == set(range(-10, 22))
    assert all(len(x) == 4 for x in occ.values())
    assert len({g for x in occ.values() for g, _ in x}) == 128
    return {
        c
        for c in range(22)
        if (3 * (start + c)) // 64 == r == (3 * (start + c) + 2) // 64
    }


TYPES = range(-10, 22)


def groups(i):
    out = defaultdict(list)
    for j in range(88):
        c = i + j // 8
        if 0 <= c < 22:
            out[j // 11].append((c, 4 if j % 11 == 10 else 8))
    assert max(out) - min(out) + 1 == len(out)
    return out.values()


def charge(i):
    n = len(groups(i))
    return 256 * n + 64 * (n != 8)


def present(i, F):
    return F.intersection(range(i, i + 11))


class Cut:
    def __init__(self):
        self.adj = defaultdict(lambda: defaultdict(int))
        self.s, self.t = "source", "sink"
        self.base = 0

    def add(self, u, v, k):
        assert k >= 0
        if k and u != v:
            self.adj[u][v] += k
            self.adj[v][u] += 0

    def weight(self, u, k):
        if k > 0:
            self.add(u, self.t, k)
        else:
            self.add(self.s, u, -k)
            self.base += k

    def bound(self):
        s, t = self.s, self.t
        while True:
            predecessor = {s: s}
            q = deque([s])
            while q and t not in predecessor:
                u = q.popleft()
                for v, w in self.adj[u].items():
                    if w and v not in predecessor:
                        predecessor[v] = u
                        q.append(v)
            if t not in predecessor:
                return self.base
            path = []
            v = t
            while v != s:
                u = predecessor[v]
                path.append((u, v))
                v = u
            sent = min(self.adj[u][v] for u, v in path)
            self.base += sent
            for u, v in path:
                self.adj[u][v] -= sent
                self.adj[v][u] += sent


def dense(F, anchor):
    net = Cut()
    net.base = 400 * 28 * SCALE
    for i in TYPES:
        linear = -charge(i) * SCALE
        if i <= anchor <= i + 10:
            linear -= 400 * SCALE
        for word in groups(i):
            cells = F.intersection(c for c, b in word)
            if not cells:
                continue
            for c, b in word:
                if c not in F:
                    continue
                linear += 256 * BASE[b]
                for j in range(max(cells) - 10, min(cells) + 1):
                    assert j in TYPES and all(j <= u <= j + 10 for u in cells)
                    net.add(i, j, 16 * 256 * SLOPE[b])
        net.weight(i, 4 * linear)
    return net.bound() // SCALE


def light(F, m, anchor):
    gaps = {
        i: -charge(i) * SCALE
        + 256 * sum(rate(b, m) for w in groups(i) for c, b in w if c in F)
        for i in TYPES
    }
    deficit = 4 * sum(min(0, x) for x in gaps.values())
    paid = sorted(
        max(0, gaps[i]) for i in range(anchor - 10, anchor + 1) for _ in range(4)
    )
    assert len(paid) == 44
    return (deficit + sum(paid[:m])) // SCALE


def sparse(F):
    assert all(not present(i, F) or sum(len(w) for w in groups(i)) >= 8 for i in TYPES)
    assert sum(charge(i) * 4 for i in TYPES if not present(i, F)) <= 8 * 320
    assert all(charge(i) <= 576 * len(present(i, F)) for i in TYPES if present(i, F))
    assert all(sum(4 for i in TYPES if present(i, F) == {c}) <= 4 for c in F)
    worst = 10**10

    for m in range(1, 6):
        exp = m
        cell = (256 * (rate(4, exp) + 7 * rate(8, exp)) // SCALE) if m > 1 else 23 * 256
        for n in range(m + int(m == 5), m * len(F) + 1):
            surplus = cell * n - 1 - cost((576 * n + 8 * 320) // 4)
            worst = min(worst, surplus)
    return worst


def main():
    for m in range(1, 45):
        assert all(rate(b, m) >= BASE[b] + SLOPE[b] * (44 - m) for b in (8, 4))
        assert rate(8, m) >= rate(4, m) and (
            m == 1 or all(rate(b, m) <= rate(b, m - 1) for b in (8, 4))
        )
    assert sum(charge(i) * 4 for i in TYPES) == 195072
    assert max(cost(a) - 4 * a for a in range(48769)) == 1777
    assert 4 * 255 < 1024
    assert 256 * 23 - 1 - cost(320 * 8 // 4) > 171 + 32 * 26
    assert 2 * 127 < 2 * 128 and 2 + 2 + 2 < 8
    for r in (0, 1, 2, 3, 4, 5, 10, 11):
        F = layout(r)
        assert F == layout(r % 3)
        if r >= 3:
            continue
        low = sparse(F)
        mid = min(light(F, m, c) for m in range(6, 28) for c in F)
        high = min(dense(F, c) for c in F)
        print(r, low, mid, high)
        assert min(low, mid - 1778, high - 1778) > 171 + 32 * 26


if __name__ == "__main__":
    main()
