#!/usr/bin/env python3
"""Sample stage inputs S_3 and S_5 under the offset design's cell laws (measured inputs, not bounds).

Usage: python3 gen_inputs.py OUTDIR NSAMPLES
Writes s3_<i>.bin (12 x 512 x 128 int8) and s5_<i>.bin (7 x 128 x 128 int8), packed cells,
row-major [row][position][coefficient]. Laws (budget.md, layout table):
  S_3 rows 0-5: L2 response planes; plane (n mod 3) = 0,1 uniform [-8,7] (two-level L2 offset),
                plane 2 = top base-16 digit of z2+u, z2 ~ round N(0, 180^2), u uniform [-136,119];
  S_3 rows 6-11: n < 5712 digit (n-3072) mod 8 of a uniform Z_q element (Z_q offset),
                 n < 5904 bits uniform in {0,-1}, then zero padding;
  S_5 rows 0-3: even n uniform [-32,31] (L4 offset), odd n top base-64 digit of z4+u, z4 ~ round N(0, 149^2);
  S_5 rows 4-6: digit (n-512) mod 6 of a uniform Z_q element.
Packing is pack_tensor_base_lift_i8_digits with D=128, K=width=4 (field_reduction.rs:362).
"""
import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "budget"))
import budget as b  # noqa: E402

D, K = 128, 4


def pack(logical):
    """Rust tensor packing of 128 logical digits (32 tails x 4 coordinates) into 128 entries."""
    half = step = D // (2 * K)
    out = [0] * D
    for idx in range(D // K):
        c = logical[K * idx:K * idx + K]
        if idx < half:
            s = idx
            out[s] += c[0]
            for j in range(1, K):
                out[s + j * step] += c[j]
                out[s + D - j * step] -= c[j]
        else:
            s = idx - half + D // 2
            out[s] += c[0]
            for j in range(1, K):
                out[s + j * step] += c[j]
                out[s - j * step] += c[j]
    return out


def sampler(law):
    vals = sorted(law)
    weights = [law[v] for v in vals]
    return lambda rng, n: rng.choices(vals, weights=weights, k=n)


def balanced(x, base, depth):
    h = base // 2
    out = []
    for _ in range(depth - 1):
        d = ((x + h) % base) - h
        out.append(d)
        x = (x - d) // base
    out.append(x)
    return out


def top_digits(rng, n, sigma, base, depth, ulo, uhi):
    res = []
    for _ in range(n):
        z = round(rng.gauss(0, sigma))
        res.append(balanced(z + rng.randint(ulo, uhi), base, depth)[-1])
    return res


def s3(rng):
    field = [sampler(law) for law in b.field_stats(16, 8)[2]]
    uni = lambda n: [rng.randint(-8, 7) for _ in range(n)]
    cells = []
    for r in range(12):
        row = []
        for p in range(512):
            n = 512 * r + p
            if n < 3072:
                d = n % 3
                lg = uni(128) if d < 2 else top_digits(rng, 128, 180, 16, 3, -136, 119)
            elif n < 5712:
                lg = field[(n - 3072) % 8](rng, 128)
            elif n < 5904:
                lg = [rng.choice((0, -1)) for _ in range(128)]
            else:
                lg = [0] * 128
            row.append(pack(lg))
        cells.append(row)
    return cells


def s5(rng):
    field = [sampler(law) for law in b.field_stats(64, 6)[2]]
    cells = []
    for r in range(7):
        row = []
        for p in range(128):
            n = 128 * r + p
            if n < 512:
                lg = [rng.randint(-32, 31) for _ in range(128)] if n % 2 == 0 else top_digits(rng, 128, 149, 64, 2, -32, 31)
            else:
                lg = field[(n - 512) % 6](rng, 128)
            row.append(pack(lg))
        cells.append(row)
    return cells


def write(path, cells):
    flat = bytes((v & 0xFF) for row in cells for poly in row for v in poly)
    Path(path).write_bytes(flat)


def main():
    out, n = Path(sys.argv[1]), int(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    for i in range(n):
        rng = random.Random(20261223 + i)
        a, c = s3(rng), s5(rng)
        assert all(-16 <= v <= 16 for row in a for poly in row for v in poly)
        assert all(-64 <= v <= 64 for row in c for poly in row for v in poly)
        write(out / f"s3_{i}.bin", a)
        write(out / f"s5_{i}.bin", c)
        e3 = sum(v * v for row in a for poly in row for v in poly)
        e5 = sum(v * v for row in c for poly in row for v in poly)
        print(f"sample {i}: E_3 = {e3:,}  E_5 = {e5:,}")


if __name__ == "__main__":
    main()
