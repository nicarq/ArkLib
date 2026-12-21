import hashlib
import itertools
import operator
import random
import struct
import subprocess
import sys
from collections import Counter
from pathlib import Path

Q = 4294967197
CASES = ((1, 1372603), (9, 928153), (48, 210749))


def signed_shift(v, k):
    return [v[(j - k) % 8] * (1 if 0 <= j - k < 8 else -1) for j in range(8)]


def basis(v, k):
    if not k:
        return list(v)
    return list(map(operator.add, signed_shift(v, k), signed_shift(v, -k)))


def product(x, y):
    z = [u * y[0] for u in x[:4]] + [0] * 4
    for i in range(1, 4):
        z[8 - i] -= x[i] * y[0]
    a = list(x) + [0, -x[3], -x[2], -x[1]]
    for k in range(1, 4):
        z = [u + y[k] * v for u, v in zip(z, basis(a, k))]
    assert z[4] == 0 and z[5:] == [-z[3], -z[2], -z[1]]
    return [t % Q for t in z[:4]]


def weights(data):
    coords = list(struct.iter_unpack("<4I", data))[85:95]
    for h in range(1024):
        t = [1, 0, 0, 0]
        for j, x in enumerate(coords):
            y = x if (h >> j) & 1 else (1 - x[0], -x[1], -x[2], -x[3])
            t = product(t, y)
        yield [v if v <= Q // 2 else v - Q for v in t]


def extend(terms, row, p):
    for pivot, vector in terms.items():
        if row[pivot]:
            row = [(x - row[pivot] * y) % p for x, y in zip(row, vector)]
    for j, x in enumerate(row):
        if x % p:
            inv = pow(x, -1, p)
            terms[j] = [(v * inv) % p for v in row]
            return


def span(differences, p):
    terms = {}
    for v in differences:
        if any(v):
            for k in range(4):
                extend(terms, basis(v, k), p)
            if len(terms) == 8:
                break
    return list(terms.values())


def free(rows, positions, p):
    live = [j for j in positions if any(v[j] for v in rows)]
    terms = {}
    for v in rows:
        extend(terms, [v[j] for j in live], p)
    return len(terms) == len(live)


def test(rows, p):
    candidates = [[0, 2, 4, 6]] + [
        [0, 1, 2 * i, 2 * j + 1] for i, j in itertools.product([1, 2], repeat=2)
    ]
    for n, a in enumerate(candidates):
        if free(rows, a, p) and free(rows, set(range(8)) - set(a), p):
            return len(rows), n
    raise ArithmeticError((p, rows))


def differences(data, a):
    initial = data[a:128:16]
    for start in range(128, len(data), 128):
        yield [u - v for u, v in zip(data[start + a : start + 128 : 16], initial)]


def read_case(folder, deck):
    raw = (folder / "s2").read_bytes()
    vertices = memoryview(raw).cast("b")
    digits = memoryview((folder / "digits").read_bytes()).cast("b")
    stream = iter(map(int, (folder / "open").read_text().split()))
    w = list(weights((folder / "points").read_bytes()))
    assert w == [[next(stream) for _ in range(4)] for _ in range(1024)]
    assert len(vertices) == 30 * 1024 * 128 and len(digits) == 30 * 8 * 128
    cols = list(zip(*w))
    if folder.name == "trace1":
        line = vertices[12 * 131072 : 13 * 131072]
        assert all(
            line[128 * h + 2 + 16 * i] == 0
            for h in range(1024)
            for i in range(8)
            if i != 4
        )
        assert (line[66], line[32 * 128 + 66]) == (0, -3)
    stat = Counter()
    for b in range(30):
        block = vertices[b * 131072 : (b + 1) * 131072]
        for a in range(16):
            stat[test(span(differences(block, a), Q), Q)] += 1
            j = (251 * b + 89 * a + 1) % 1023 + 1
            plain = list(block[:128]) + list(block[j * 128 : (j + 1) * 128])
            delta = [plain[128 + t] - plain[t] for t in range(a, 128, 16)]
            expected = [x for k in range(4) for x in basis(delta, k)]
            print(a, j, *plain, *expected, file=deck)
        trace = [0] * 128
        for k in range(4):
            v = [sum(map(operator.mul, block[t::128], cols[k])) for t in range(128)]
            for a in range(16):
                for i, x in enumerate(basis(v[a::16], k)):
                    trace[a + 16 * i] += x
        for i, t in enumerate(trace):
            x = next(stream)
            assert x == ((t + Q // 2) % Q - Q // 2)
            ds = digits[b * 1024 + i : (b + 1) * 1024 : 128]
            assert len(ds) == 8 and all(-8 <= u < 8 for u in ds)
            assert sum(u << (4 * d) for d, u in enumerate(ds)) % Q == t % Q
    assert next(stream, None) is None
    print(folder.name, hashlib.sha256(raw).hexdigest(), sorted(stat.items()))


def stress():
    cases = Counter()
    for v in itertools.product(range(3), repeat=8):
        cases[test(span([v], 3), 3)] += 1
    print("F3 exhaustive one difference", sorted(cases.items()))
    rand = random.Random(67321091)
    for p in [5, 11, Q]:
        cases.clear()
        for s in range(1, 256):
            v = tuple((s >> j) & 1 for j in range(8))
            cases[test(span([v], p), p)] += 1
        for i in range(4000):
            deltas = [[rand.randrange(p) for _ in range(8)] for _ in range(1 + i % 3)]
            cases[test(span(deltas, p), p)] += 1
        print(p, "sparse and fresh", sorted(cases.items()))


def capture():
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "moving"))
    from root import instance

    for rows, seed in CASES:
        instance(seed, seed + 207, rows)
        subprocess.run(["./capture"], check=True)
        folder = Path(f"trace{rows}")
        folder.mkdir(exist_ok=True)
        for name in ["s2", "open", "digits", "points"]:
            (folder / name).write_bytes(Path(name).read_bytes())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    if "--fresh" in sys.argv:
        capture()
    with Path("deck").open("w") as deck:
        for rows, seed in CASES:
            read_case(Path(f"trace{rows}"), deck)
    stress()
