from itertools import product


def packed(x):
    out = [0] * 128
    for k in range(16):
        out[k] = x[4 * k]
        out[k + 64] = x[4 * k + 64]
        for j in (1, 2, 3):
            a = x[4 * k + j]
            b = x[4 * k + 64 + 4 - j]
            out[16 * j + k] = a + b
            out[64 + 16 * (4 - j) + k] = b - a
    return out


def mul(v, a):
    p = [0] * 128
    for i, x in enumerate(v):
        for k, y in enumerate(a):
            for j in [0] if k == 0 else [16 * k, -16 * k]:
                p[(i + j) % 128] += x * y * (1 - 2 * int(i + j < 0 or i + j >= 128))
    return p


def energy(v):
    return sum(
        (2 - int(i % 4 == 0)) * (((x + 8) % 16) - 8) ** 2 for i, x in enumerate(v)
    )


def cells(flip=False):
    x = [1] * 31 + [2] * 10 + [0] * 23
    if flip:
        x[17] *= -1
    y = [a for a in x for _ in range(2)]
    z = [
        sum(y[(i - k) % 128] * (1 if i >= k else -1) for k in range(31))
        for i in range(128)
    ]
    r = [i for i in z for _ in range(16)]
    rows = []
    for _ in range(3):
        d = [((v + 8) % 16) - 8 for v in r]
        rows.extend(packed(d[i : i + 128]) for i in range(0, 2048, 128))
        r = [(v - a) // 16 for v, a in zip(r, d)]
    assert not any(r)
    assert all(not any(w) for w in rows[32:])
    return rows


def rank(rows):
    q = 2**32 - 99
    basis = {}
    for row in rows:
        u = list(row)
        for j in range(len(u)):
            x = u[j]
            if x % q == 0:
                continue
            if j not in basis:
                basis[j] = [y * pow(x, -1, q) % q for y in u]
                break
            u = [(a - x * b) % q for a, b in zip(u, basis[j])]
    return len(basis)


def verify():
    assert {(16768 + 11 * 512 + k) % 256 for k in range(11)} == set(range(128, 139))
    assert {(11 * 512 + k) // 8 % 256 for k in range(11)} == {192, 193}
    assert 3 * 31 * 4 < 1912
    rows = cells()
    assert all(v[k] == v[k // 4 * 4] for v in rows for k in range(128))
    top = 0
    data = ()
    for j, v in enumerate(rows[:32]):
        values = [mul(v, [int(a == b) for a in range(4)]) for b in range(4)]
        assert all(w[k] == w[k // 4 * 4] for w in values for k in range(128))
        for d in product(range(-2, 3), repeat=4):
            out = [sum(a * b for a, b in zip(d, w)) for w in zip(*values)]
            price = energy(out)
            if price > top:
                top = price
                data = (j, d)
    print("maximum tested low energy, slot, extension", top, data)
    assert top > 4816
    j, d = data
    assert j + 64 < 1024 and j + 64 >= 48
    out = mul(rows[j], d)
    assert top == energy(out) and max(map(abs, out)) < 1000
    print("projected values in steps of four", out[::4])
    assert top == 12544 and j == 19 and d == (0, 0, -2, 0)
    matrix = [mul(v, [int(a == b) for a in range(4)]) for b in range(4) for v in rows]
    assert all(any(col) for col in zip(*matrix))
    assert all(v[k] == v[k // 4 * 4] for v in matrix for k in range(128))
    reduced = rank([row[::4] for row in matrix])
    assert reduced == 24 and rank(matrix) == 24
    print("active physical columns, compressed rank", 128, reduced)
    revised = cells(True)
    assert revised[19] == rows[19] and not any(revised[32])
    matrix = [
        mul(v, [int(a == b) for a in range(4)]) for b in range(4) for v in revised
    ]
    assert all(v[k] == v[k // 4 * 4] for v in matrix for k in range(128))
    assert rank(matrix) == rank([row[::4] for row in matrix]) == 32
    print(
        "sign 17 flipped, active physical columns, compressed rank, squared weights",
        128,
        32,
        32 * 7**2,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    verify()
