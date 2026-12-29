"""Independent F-map check in Python with exact integer polynomial products."""

from pathlib import Path

Q = 4294967197


def prod(tape, x, rows):
    assert len(x) % 128 == 0 and len(tape) >= rows * len(x)
    X = 1 << 64
    assert max(abs(a) for a in x) * len(x) * Q < X // 2

    def encode(v):
        a = 0
        for c in reversed(v):
            a = (a << 64) + c
        return a

    cols = len(x) // 128
    b = [encode(x[j * 128 : (j + 1) * 128]) for j in range(cols)]
    out = []
    for r in range(rows):
        total = sum(
            encode(tape[(r * cols + j) * 128 : (r * cols + j + 1) * 128]) * b[j]
            for j in range(cols)
        )
        c = []
        for _ in range(256):
            v = (total + X // 2) % X - X // 2
            total = (total - v) // X
            c.append(v)
        assert total == 0 and c[-1] == 0
        out.extend((c[i] - c[i + 128]) % Q for i in range(128))
    return out


def bits(v):
    return [-(((-a) % Q >> k) & 1) for k in range(32) for a in v]


def check(root, h, offset):
    pre = root / f"L{h}_g0_t_hat.i8"
    d = memoryview(pre.read_bytes()).cast("b")
    w = memoryview((root / f"L{h}_built_witness.i8").read_bytes()).cast("b")
    tape = memoryview((root / "tape.u32").read_bytes()).cast("I")
    y = prod(tape, d, 2)
    assert len(y) == 256
    f0 = bits(y)
    f1 = bits(prod(tape, f0, 1))
    assert f0 == list(w[offset : offset + 8192])
    assert f1 == list(w[offset + 16384 : offset + 20480])
    alt = bits(y[:128]) + bits(y[128:])
    wrong = sum(a != b for a, b in zip(alt, f0))
    assert wrong > 0
    z = memoryview((root / f"L{h + 1}_src_committed.i8").read_bytes()).cast("b")
    assert f0 != list(z[offset : offset + 8192])
    print(
        root.name,
        h,
        offset,
        offset + 16384,
        "matched F0/F1",
        len(f0),
        len(f1),
        "split halves wrong",
        wrong,
    )


for fixture in ("random", "sparse"):
    for h, offset in [(2, 731136), (3, 227840)]:
        check(Path("runs") / fixture, h, offset)
