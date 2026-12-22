import json
import os
import sys
from dataclasses import dataclass
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from typing import Optional

if not __debug__:
    raise RuntimeError("Use assertions")
src = Path(os.environ["SRC"])
tariff = Path(os.environ["TARIFF"])
assert (
    sha256(tariff.read_bytes()).hexdigest()
    == "e9b60fa3d5c00275d11807389955fd828d6cc5c4ee4845892864f555720c132e"
)
levels, cells, bands = json.loads(tariff.read_text())
assert bands == [0] * 80 + [1] * 160 + [2] * 32 + [3] * 240
Path("levels.txt").write_text("".join(f"{50 * i} {p}\n" for i, p in enumerate(levels)))
sys.path.insert(0, str(src / "collective"))
import mixture

inventory = 509958579976
alpha = F(3, 5)
beta = F(37, 25000)
gamma = F(200, 199)
scale = 512 * 10**9
gap = scale - alpha * inventory
cut = scale - gap / 100
mu = [
    tuple(map(int, line.split()[-3:]))
    for line in (src / "collective/mixture.log").read_text().splitlines()[1:5]
]
fees = [
    list(map(int, line.strip("|").split("|")))
    for line in (src / "fourword/residual/README.md").read_text().splitlines()
    if line.startswith(("| 0 |", "| 1 |"))
]
assert len(fees) == 12
assert all(len(row) == 10 for row in fees)
first = tuple(
    "".join(tag * n for tag, n in zip("WHR", mixture.counts(b))) for b in range(30)
)


def split(v):
    a = sum(x * x for x in v[:16])
    b = sum(x * x for x in v[64:80])
    for t in (1, 2, 3):
        for i in range(16):
            x, y = v[16 * t + i], v[64 + 16 * (4 - t) + i]
            assert (x - y) % 2 == 0 and -16 <= x - y <= 14 and -16 <= x + y <= 14
            a += (x - y) ** 2 // 2
            b += (x + y) ** 2 // 2
    assert a + b == sum(x * x for x in v) and 0 <= a <= 7168 and 0 <= b <= 7168
    return a, b


def center(data, assignment):
    assert len(assignment) == 30
    den = mixture.DEN
    v, budget = 0, 0
    for b, row in enumerate(assignment):
        assert (
            tuple(row.count(tag) for tag in "WHR") == mixture.counts(b)
            and len(row) == 10
        )
        for r, tag in enumerate(row):
            pos = 3312 + 80 * b + 8 * r
            i = bands[pos % 512]
            assert all(bands[k % 512] == i for k in range(pos, pos + 8))
            expectation = mu[i]["WHR".index(tag)]
            budget += 8 * (expectation + (tag == "H"))
            if not any(data[128 * pos : 128 * (pos + 8)]):
                continue
            p = cells[i]
            for k in range(pos, pos + 8):
                a, c = split(data[128 * k : 128 * k + 128])
                if tag == "W":
                    v += den * p[a + c]
                elif tag == "H":
                    v += (den // 2) * (p[2 * a] + p[2 * c])
                else:
                    v += mixture.quartic(i, a + c)
                v -= den * expectation
    assert budget <= inventory
    return F(v, den)


def branches(V, offset):
    a = alpha * V
    x = alpha * offset / gap
    mult = 0 if x >= F(99, 100) else 5 if x > F(4, 5) else 1 / (1 - x)
    return a <= cut, x, mult


def tariff_bands(groups):
    out = []
    for i, energies in zip(bands, groups, strict=True):
        p = cells[i]
        m = len(energies)
        assert m == (4 if i == 1 else 5)
        out.append(min(sum(p[e] for e in energies), m * p[sum(energies) // m]))
    return out


def comparisons(energy, weights, groups, s2):
    L, M = [[0] * 512 for _ in range(2)]
    for i, e in enumerate(energy[:3072]):
        if i % 3 == 0:
            L[i % 512] += e
        if i % 3 == 1:
            M[i % 512] += e
    Y = [l + m for l, m in zip(L, M, strict=True)]
    Z = sum(w * max(0, y - 19264) ** 4 for w, y in zip(weights, Y, strict=True))
    U = [0] * 512
    for k in range(30 * 1024):
        U[(3 * k + 2) % 512] += sum(x * x for x in s2[128 * k : 128 * k + 128])
    H = sum(
        w * (14_000_000 + 2424 * u + max(0, 1286 * u - 104_000_000)) ** 4
        for w, u in zip(weights, U, strict=True)
    )
    bfee = 0
    for j in range(0, 240, 8):
        part = weights[j : j + 8]
        k = sum(part) // max(part)
        cap = max(sum(g) // len(g) for g in groups[j : j + 8])
        fee = next(row[1 + k] for row in fees if row[0] == bands[j] and row[1] >= cap)
        bfee += sum(part) * fee
    V = sum(weights)
    T = F(bfee, V) + F(1480 * 1580**3, 1600**4 * V) * (
        F(Z, 1100**3) + F(H, 480**3 * 10**24)
    )
    return Y, T


@dataclass
class Trace:
    reached: bool
    valid: bool
    enabled: bool = False
    x: Optional[F] = None
    mult: F = F(0)
    V: int = 0
    P: F = F(0)
    cost: int = 0
    max_event: bool = False
    T: F = F(0)
    Y: Optional[list] = None
    offset: Optional[F] = None
    weights: Optional[list] = None
    groups: Optional[list] = None
    rest: Optional[list] = None
    identity: bytes = b""
    nonce_identity: bytes = b""


def evaluate(name, assignment, *, earlier_ok, proposal_ok, tensor_required):
    pass0, pass1, tensor, pass2 = map(int, Path(name + ".status").read_text().split())
    if not (earlier_ok and pass0 and pass1):
        return Trace(False, False)
    reached = bool(tensor or not tensor_required)
    valid = bool(reached and proposal_ok and pass2)
    raw = Path(name + ".bin").read_bytes()
    s2 = Path(name + ".s2").read_bytes()
    assert len(raw) == 6144 * 128 and len(s2) == 30 * 1024 * 128
    data = memoryview(raw).cast("b")
    groups = [[] for _ in range(512)]
    rest = [0] * 512
    energy = []
    for k in range(6144):
        e = sum(x * x for x in data[128 * k : 128 * k + 128])
        energy.append(e)
        if 3312 <= k < 5712:
            groups[k % 512].append(e)
        else:
            rest[k % 512] += e
    W = tariff_bands(groups)
    V = sum(W)
    offset = center(data, assignment)
    enabled, x, mult = branches(V, offset)
    assert V <= inventory + offset and (not mult or enabled)
    total = sum(
        levels[min(2850, (sum(g) + e + 49) // 50)]
        for g, e in zip(groups, rest, strict=True)
    )
    cost = min(scale, total) if valid and enabled else 0
    P = max(F(0), cost - alpha * V)
    Y, T = comparisons(energy, W, groups, memoryview(s2).cast("b"))
    identity = sha256(s2 + raw[3312 * 128 : 5712 * 128]).digest()
    nonce_identity = sha256(identity + raw[3072 * 128 : 3312 * 128]).digest()
    return Trace(
        reached,
        valid,
        enabled,
        x,
        mult,
        V,
        P,
        cost,
        bool(reached and enabled and mult and max(Y) > 16971),
        T if reached and enabled else F(0),
        Y,
        offset,
        W,
        groups,
        rest,
        identity,
        nonce_identity,
    )


def conditional(proposals, *, fixed_point):
    assert sum(weight for _, weight in proposals) == 1
    t = proposals[0][0]
    assert t.identity
    EP = F(0)
    for v, weight in proposals:
        assert isinstance(weight, F) and weight >= 0
        assert t.identity == v.identity and (t.V, t.offset, t.x) == (v.V, v.offset, v.x)
        if fixed_point:
            assert v.reached and t.nonce_identity == v.nonce_identity
        EP += weight * v.P
    return gamma * t.mult / gap * max(F(0), EP - beta * t.V)


def validate():
    sys.path.insert(0, str(src / "pooledcost"))
    import replay

    tables = replay.prices(tariff)
    flags = dict(earlier_ok=True, proposal_ok=True, tensor_required=True)
    traces = {}
    for name in ("one", "same", "other", "mask", "tensor", "stopped", "full", "empty"):
        h = evaluate(name, first, **flags)
        traces[name] = h
        if not h.identity:
            print(name, "stopped before L2")
            continue
        data = memoryview(Path(name + ".bin").read_bytes()).cast("b")
        assert replay.centered(data, cells, bands) == h.offset
        ref = replay.original(
            replay.case(h.groups, [h.rest] * 4, h.offset, [h.valid] * 4), tables
        )
        assert ref[0] == h.weights and ref[-3][:3] == [h.V, h.x, h.mult]
        assert ref[-2] == [h.P] * 4 and ref[-1] == [h.cost] * 4
        assert ref[-3][8] == conditional([(h, F(1))], fixed_point=False)
        print(
            name,
            "reach",
            h.reached,
            "pass",
            h.valid,
            "enabled",
            h.enabled,
            "x",
            float(h.x),
            "V",
            h.V,
            "Y range",
            min(h.Y),
            max(h.Y),
            "guarded max",
            h.max_event,
            "T",
            float(h.T),
            "bill",
            h.cost,
            "P",
            h.P,
            flush=True,
        )
    assert traces["one"] == traces["same"]
    assert (
        traces["one"].identity == traces["other"].identity == traces["tensor"].identity
    )
    assert (
        not traces["tensor"].reached
        and not traces["tensor"].max_event
        and traces["tensor"].P == 0
    )
    assert not traces["stopped"].reached
    assert traces["empty"].offset == 0 and traces["empty"].mult == 1
    assert all(traces[k].max_event for k in ("one", "other", "full"))
    assert evaluate("one", first, **(flags | {"earlier_ok": False})).P == 0
    assert evaluate("one", first, **(flags | {"proposal_ok": False})).P == 0
    assert (
        conditional(
            [(traces["one"], F(1, 2)), (traces["other"], F(1, 2))], fixed_point=False
        )
        == 0
    )
    assert (
        conditional(
            [(traces["one"], F(1, 2)), (traces["mask"], F(1, 2))], fixed_point=True
        )
        == 0
    )
    assert traces["other"].nonce_identity != traces["mask"].nonce_identity
    for z, expected in [
        (F(-1), F(1, 2)),
        (F(4, 5), 5),
        (F(989, 1000), 5),
        (F(99, 100), 0),
        (F(1), 0),
    ]:
        assert branches(0, z * gap / alpha) == (True, z, expected)
    assert not branches((cut + 1) / alpha, 0)[0] and branches(cut / alpha, 0)[0]
    credit = beta * 7726610880
    h = Trace(True, True, mult=1, V=7726610880, P=2 * credit, identity=b"synthetic")
    z = Trace(True, False, mult=1, V=h.V, identity=h.identity)
    assert conditional([(h, F(1, 4)), (z, F(3, 4))], fixed_point=False) == 0
    assert conditional(
        [(h, F(3, 4)), (z, F(1, 4))], fixed_point=False
    ) == gamma * credit / (2 * gap)
    print("PASS exact reference and branch tests")


if __name__ == "__main__":
    validate()
