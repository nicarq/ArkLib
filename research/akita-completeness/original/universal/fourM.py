import importlib.util
from pathlib import Path


def load():
    path = Path(__file__).with_name("throughO.py")
    spec = importlib.util.spec_from_file_location("opening", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


assert __debug__
q = 2**32 - 99
J = range(208, 240)
C = {(r * 512 + j) // 3 for j in J for r in range(6)}
R = {divmod(64 * r + j // 8 - 414, 10) for r in range(7, 11) for j in J}
assert R == {(6, b) for b in range(4)} | {(12, b) for b in range(4, 8)} | {
    (18, b) for b in range(8, 10)
} | {(19, b) for b in range(2)} | {(25, b) for b in range(2, 6)}
assert all(5840 <= 11 * 512 + j < 5872 and 26 <= j // 8 <= 29 for j in J)
W = set(range(256)) - {
    (1024 * r + c) // 48 for r in range(12) for c in range(1024) if r == 6 or c in C
}
assert len(W) == 160
load().certify(W, "24075163", 0)
for a in (82, 83):
    G = {
        g
        for g in range(8192)
        if set(
            range(
                16768 + 11 * g // 8 - 256 * a, 16768 + (11 * g + 10) // 8 - 256 * a + 1
            )
        )
        <= W
    }
    assert len(G) >= 54 and min(G) // 8 >= 384 and max(G) // 8 < 512
    assert 54 * 256 - 2558 - 256 - 512 - 2048 >= 1024
raw = set(range(15808 + 128 * 82 - 25 * 1024, 15808 + 128 * 84 - 25 * 1024))
assert raw == set(range(704, 960))
visible = {(c - 704) // 2 for c in C & raw}
assert len(visible) <= 13
keys = [set(range(16))] + [{64 * b + c // 16 for c in raw} for b in range(2, 6)]
assert all(len(x) == 16 for x in keys) and len(set.union(*keys)) == 80
assert 4 * (128 - len(visible)) - 64 >= 396
assert 2 ** (512 * len(C & raw) + 30000) < q ** (4096 - 511 - 512)
print(len(C & raw), len(visible))
