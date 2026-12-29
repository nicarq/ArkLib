import hashlib
import json
import shutil
import struct
import sys
import tempfile
from pathlib import Path

STUDY = Path(__file__).resolve().parents[2]
sys.dont_write_bytecode = True
sys.path.insert(0, str(STUDY / "independent"))
import audit

DEGREE = 128
MODULUS = 4294967197
WORD_BITS = 64
BASE = 2**WORD_BITS
DIGEST = "03fb07d4d5a45cab9f5e388b7fc481e148644ec36d84028a4a2e3d343a1f9933"


def recover():
    coins = (STUDY / "reachability/coins.json").read_bytes()
    assert (
        hashlib.sha256(coins).hexdigest()
        == "9e159684e18765063bdc703162d428c08fbd83941d8aac6b6a0127ea0b802637"
    )
    data = json.loads(coins)
    with tempfile.TemporaryDirectory() as temp:
        here = Path(temp)
        for name in (
            "independent/model.rs",
            "independent/sources/akita-types/src/field_reduction.rs",
        ):
            target = here / name
            target.parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(STUDY / name, target)
        audit.P = here / "independent"
        trace, known, _, _ = audit.replay(data)
        assert hashlib.sha256(known).hexdigest() == DIGEST
        assert trace.splitlines() == audit.read("independent/verified.json")["trace"]
    return struct.unpack("<227840h", known), {
        int(i): v for i, v in data["setup"].items()
    }


def pack(xs, inverse=False):
    assert len(xs) % DEGREE == 0
    out = [0] * len(xs)
    for start in range(0, len(xs), DEGREE):
        for k in range(16):
            for sign in (0, 64):
                a, b = start + k + sign, start + 4 * k + sign
                if inverse:
                    out[b] = xs[a]
                else:
                    out[a] = xs[b]
            for j in range(1, 4):
                a, b = start + 4 * k + j, start + 4 * k + 64 + 4 - j
                c, d = start + k + 16 * j, start + k + 64 + 16 * (4 - j)
                if inverse:
                    assert (xs[c] - xs[d]) % 2 == 0
                    out[a] = (xs[c] - xs[d]) // 2
                    out[b] = (xs[c] + xs[d]) // 2
                else:
                    out[c], out[d] = xs[a] + xs[b], xs[b] - xs[a]
    return out


def cells(xs):
    assert len(xs) % DEGREE == 0
    return [xs[i : i + DEGREE] for i in range(0, len(xs), DEGREE)]


def encode(xs):
    assert len(xs) == DEGREE
    return sum(x << (WORD_BITS * j) for j, x in enumerate(xs))


def decode(t):
    coeff = []
    for _ in range(2 * DEGREE):
        x = (t + BASE // 2) % BASE - BASE // 2
        coeff.append(x)
        t = (t - x) // BASE
    assert not t and not coeff[-1]
    return coeff


def matrix(u, rows, xs):
    assert max(map(abs, xs)) <= 16
    assert len(xs) * 16 * MODULUS < BASE // 2
    src = [encode(c) for c in cells(xs)]
    result = []
    for i in range(rows):
        acc = 0
        for j, x in enumerate(src):
            if x:
                k = i * len(xs) + j * DEGREE
                acc += x * encode([u.get(k + s, 0) for s in range(DEGREE)])
        poly = decode(acc)
        result.extend((poly[j] - poly[j + DEGREE]) % MODULUS for j in range(DEGREE))
    return result


def negbits(xs):
    return [-(((-x % MODULUS) >> j) & 1) for j in range(32) for x in xs]


def complete(first, u):
    raw = pack(first, inverse=True)
    assert tuple(pack(raw)) == first
    assert not any(raw[131072:141824])
    y = matrix(u, 2, raw[141824:])
    assert len(y) == 256 and all(y)
    f = negbits(y)
    f_next = negbits(matrix(u, 1, f))
    suffix = f + [0] * 8192 + f_next + [0] * 4096
    assert len(suffix) == 192 * DEGREE
    full = list(first) + pack(suffix)
    assert len(full) == 252416
    return full


def correlations(rows, columns, source):
    assert len(source) <= rows * columns * DEGREE
    assert max(map(abs, source)) ** 2 * columns * DEGREE < BASE // 2
    vectors = cells(list(source) + [0] * (rows * columns * DEGREE - len(source)))
    left = [encode(x) for x in vectors]
    right = [encode(x[::-1]) for x in vectors]
    result = {}
    for i in range(rows):
        for j in range(i + 1):
            poly = decode(
                sum(
                    left[i * columns + p] * right[j * columns + p]
                    for p in range(columns)
                )
            )
            result[i, j] = [poly[DEGREE - 1]] + [
                poly[DEGREE - 1 + k] - poly[k - 1] for k in range(1, DEGREE)
            ]
    return result
