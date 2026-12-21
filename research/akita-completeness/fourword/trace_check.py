from hashlib import sha256, shake_256
from operator import mul
from pathlib import Path
from struct import iter_unpack
from sys import argv

from independent import Q, repack


def multiply(a, b):
    z = [0] * 8
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            d = i + j
            z[d % 8] += (1 if d < 8 else -1) * x * y
    return [x % Q for x in z]


def weights(seed):
    data = shake_256(f"fp32-n30/ideal-opening/test/{seed}".encode()).digest(2048)
    words = [x for (x,) in iter_unpack("<I", data) if x < Q]
    w = [[1] + [0] * 7]
    for j in range(94, 84, -1):
        a, b, c, d = words[4 * j : 4 * j + 4]
        point = [a, b, c, d, 0, -d, -c, -b]
        complement = [1 - a, -b, -c, -d, 0, d, c, b]
        w = [multiply(u, r) for u in w for r in (complement, point)]
    assert [sum(v) % Q for v in zip(*w)] == [1] + [0] * 7
    assert all(v[4] == 0 and all((v[j] + v[-j]) % Q == 0 for j in (1, 2, 3)) for v in w)
    return list(zip(*w))


def evaluate(data, w):
    for start in range(0, len(data), 131072):
        block = data[start : start + 131072]
        out = [0] * 128
        for i in range(128):
            column = block[i::128]
            terms = [sum(map(mul, column, coeff)) for coeff in w[:4]]
            ring = terms + [0, -terms[3], -terms[2], -terms[1]]
            for k, v in enumerate(ring):
                j = i + k * 16
                out[j % 128] += v if j < 128 else -v
        yield [(v + Q // 2) % Q - Q // 2 for v in out]


def encode(blocks):
    result = bytearray()
    for block in blocks:
        words = [(v + 8 * 0x11111111) % Q for v in block]
        for _ in range(8):
            result.extend((x % 16 - 8) % 256 for x in words)
            words = [x // 16 for x in words]
        assert not any(words)
    return result


def check(folder):
    recorded = [s.split() for s in (folder / "fresh.log").read_text().splitlines()]
    assert len(recorded) == 12
    for row, (name, seed, digest) in enumerate(recorded):
        n, first = [(6, 910371), (17, 310489), (56, 751871)][row // 4]
        i = row % 4
        assert name == f"scatter{n}" and int(seed) == first + 409 * (i + 1)
        data = memoryview((folder / f"{name}.s2").read_bytes()).cast("b")
        physical = (folder / f"{name}-{i}.bin").read_bytes()
        assert sha256(physical).hexdigest() == digest
        w = weights(seed)
        blocks = list(evaluate(data, w))
        if i == 0:
            saved = list(map(int, (folder / f"{name}.open").read_text().split()))
            expected = [(v + Q // 2) % Q - Q // 2 for r in zip(*w[:4]) for v in r]
            assert saved[:4096] == expected
            assert saved[4096:] == [x for block in blocks for x in block]
        assert repack(encode(blocks)) == physical[3072 * 128 : 3312 * 128]
        print(name, i, "verified", digest, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    check(Path(argv[1]))
