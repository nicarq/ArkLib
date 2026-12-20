import json
from fractions import Fraction as F
from functools import cache
from math import comb
from pathlib import Path

q = 2**32 - 99


def layout(root):
    data = json.loads((root / "witness/input/fp32_dense.aks").read_text())
    (plan,) = [
        r["schedule"]
        for r in data["rows"]
        if r["schedule"]["root"]["input_witness_len"] == 2**30
    ]
    layers = [plan["root"]] + plan["recursive_folds"][:2]
    groups = [r["params"]["groups"]["entries"][0] for r in layers]
    assert [g["opening"]["num_digits_fold"] for g in groups] == [6, 3, 3]
    assert [g["profile"]["inner"]["matrix"]["input_width"] for g in groups] == [
        2560,
        256,
        1024,
    ]
    assert [g["profile"]["blocks"]["live_blocks"] for g in groups] == [1024, 110, 30]
    assert groups[2]["profile"]["inner"]["matrix"]["output_rank"] == 10
    assert (
        groups[1]["opening"]["log_basis_open"],
        groups[1]["opening"]["num_digits_open"],
    ) == (4, 8)
    start = 256 * 2048 * 3 + 110 * 512 * 8
    assert (16 * 1024 * 128 - start) // 8 == 9216
    first = (start + 110 * 2048 * 8) - 29 * 1024 * 128
    assert first == 192 * 128
    pos = first + 512 * 8
    widths = [2048] + [256] * 5
    pos += sum(widths) * 8
    assert pos == 432 * 128
    for d, y, h, mid, end in [(128, 1024, 256, 752, 768), (64, 128, 128, 832, 840)]:
        pos += (y + h) * 32
        assert pos == mid * 128
        widths.extend([d, d])
        pos += 2 * d * 8
        assert pos == end * 128
    assert 29 * 1024 * 128 + pos == layers[1]["output_witness_len"] == 3908608
    assert sum(w - 1 for w in widths) == 3702
    assert sum(w - 1 for w in widths[6:]) == 380
    assert sum(w - 1 for w in widths[8:]) == 126
    assert widths == [2048] + [256] * 5 + [128, 128, 64, 64]
    print("High widths", widths)
    for w in (256, 2048, 128, 64):
        seen = set()
        for j in range(w):
            for plane in range(8):
                cell, idx = divmod(plane * w + j, 128)
                side, slot = divmod(idx, 64)
                key = (cell, slot, side)
                assert key not in seen
                seen.add(key)
                partner, offset = divmod(cell * 128 + slot + 64 * (1 - side), w)
                if w == 64:
                    assert (partner, offset) == (plane ^ 1, j)
                else:
                    assert (partner, offset) == (plane, j ^ 64)
        assert len(seen) == 8 * w
    sigma = 983270775
    assert (sigma**2 + 1) % q == 0
    for i in range(8):
        a, b = ([int(i == j) for j in range(n, n + 4)] for n in (0, 4))
        lo, hi = a.copy(), b.copy()
        for j in range(1, 4):
            lo[j] = a[j] + b[4 - j]
            hi[4 - j] = b[4 - j] - a[j]
        for j in range(1, 4):
            assert lo[j] - hi[4 - j] == 2 * a[j]
            assert hi[j] + lo[4 - j] == 2 * b[j]
        for root in (sigma, -sigma):
            projected = [(v + root * z) % q for v, z in zip(lo, hi)]
            assert projected[0] == (a[0] + root * b[0]) % q
            for j in range(1, 4):
                pair = projected[j] + root * projected[4 - j]
                assert (pair - 2 * (a[j] + root * b[j])) % q == 0
    print("Packing pair checks passed")


@cache
def moment(k):
    c = sum(
        (-1) ** i * comb(2 * k, i) * comb(17 * k - 16 * i - 1, 2 * k - 1)
        for i in range(15 * k // 16 + 1)
    )
    a = [1]
    for _ in range(2 * k):
        a = [sum(a[max(0, j - 15) : j + 1]) for j in range(len(a) + 15)]
    assert c == a[15 * k]
    assert 2 * (15 * k) ** 2 < q
    return F(c**8, q ** (2 * k - 1))


GRAPH = (
    (15, 1, 9216, 7, 284, 105),
    (29, 1, 3702, 6, 238, 107),
    (29, 1, 3322, 6, 233, 107),
    (29, 1, 380, 4, 144, 107),
    (29, 1, 126, 3, 105, 107),
    (29, 1, 2047, 5, 215, 110),
    (29, 5, 255, 3, 134, 111),
    (29, 2, 127, 3, 108, 111),
)
FREE = (
    (15, 1, 9216, 10, 105),
    (29, 1, 3702, 10, 111),
    (29, 1, 380, 9, 114),
    (29, 1, 126, 8, 107),
    (29, 5, 255, 9, 117),
    (29, 2, 127, 9, 121),
)


def price(prices):
    from math import ceil

    layout(Path(__file__).resolve().parents[1])
    assert sum(comb(128, i) * (q - 1) ** i for i in range(1, 13)) < 2**450
    assert F(2**32, q) ** 9216 < 2
    transfer = F(251, 250)
    forward = transfer * 20 * 2**450 * 2 * F(1, 2**528)
    assert forward < F(1, 2**72)
    bias = {15: F(0), 29: F(0)}
    for block, count, n, k, m, bits in GRAPH:
        factor = moment(k)
        assert comb(n, m) * factor**m < F(1, 2 ** (2 * k * bits))
        assert comb(n, m - 1) * factor ** (m - 1) >= F(1, 2 ** (2 * k * bits))
        bias[block] += F(count, 2**bits)
        print(
            "graph block copies n k surplus rank bits",
            block,
            count,
            n,
            k,
            m,
            (n + m + 1) // 2,
            bits,
        )
    for block, count, n, m, bits in FREE:
        assert F(comb(n, m), q**m) < F(1, 2 ** (2 * bits))
        assert F(comb(n, m - 1), q ** (m - 1)) >= F(1, 2 ** (2 * bits))
        bias[block] += F(count, 2**bits)
        print("free block copies n words bits", block, count, n, m, bits)
    values = prices.levels()
    terms = {15: [], 29: []}
    for part, w in prices.cost.ref.weights().items():
        if part.block not in terms:
            continue
        band = 3 if part.block == 15 else 0
        assert part.kind == "residual" and part.options == ((band,),)
        terms[part.block].append((part.index, w * prices.bound(band, w, values)))
    total = forward
    for block, offers in terms.items():
        assert sorted(index for index, _ in offers) == list(range(10))
        weight = sum(fee for _, fee in offers)
        charge = weight * bias[block] * transfer
        print(
            "block mass ceiling and fee in quadrillionths",
            block,
            ceil(weight),
            ceil(charge * 10**15),
        )
        total += charge
    print("including forward in quadrillionths", ceil(total * 10**15))
    assert total < F(9, 10**11)
    return total
