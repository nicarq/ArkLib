#!/usr/bin/env python3
"""Check layout premises L1 to L17 of completeness-final.md against dumps of a real prove.

usage: analyze.py DUMP_DIR
The dumps come from the s11_layout example (instrument.patch) at Akita 999b59f0. Nothing here
imports prover code: every identity is recomputed from the raw dumps with numpy and integers.
Fold level h is 0..6 (6 is the terminal fold T). S_h is the source of fold h.
"""
import math
import os
import re
import sys
from decimal import Decimal, getcontext
from math import comb

import numpy as np

Q = 2**32 - 99
D = sys.argv[1]
FAILS = []


def say(*a):
    print(*a)


def verdict(tag, ok, text):
    say(f"{'HOLDS' if ok else 'FAILS'} [{tag}] {text}")
    if not ok:
        FAILS.append((tag, text))


def kv(line):
    cols = line.rstrip("\n").split("\t")
    out = {"_seq": int(cols[0]), "_tag": cols[1]}
    for c in cols[2:]:
        k, _, v = c.partition("=")
        out[k] = v
    return out


LOG = [kv(l) for l in open(f"{D}/log_prover.tsv")]
FULL = [kv(l) for l in open(f"{D}/log.tsv")]


def rows(tag, level=None, log=LOG):
    return [r for r in log if r["_tag"] == tag and (level is None or r.get("level") == str(level))]


def rng(text):
    a, b = text.split("..")
    return int(a), int(b)


def i8(name):
    return np.fromfile(f"{D}/{name}", dtype=np.int8)


def exists(name):
    return os.path.exists(f"{D}/{name}")


KEPT = {int(r["level"]): int(r["nonce"]) for r in rows("KEPT")}
LEVELS = sorted(KEPT)
PROBE = {}
for r in rows("PROBE"):
    if int(r["nonce"]) == KEPT[int(r["level"])]:
        PROBE[int(r["level"])] = {k: int(v) for k, v in r.items() if not k.startswith("_")}
GROUP = {int(r["level"]): {k: int(v) for k, v in r.items() if not k.startswith("_")} for r in rows("GROUP")}
UNIT = {int(r["level"]): r for r in rows("UNIT")}
LAYOUT = {int(r["level"]): r for r in rows("LAYOUT")}
ACCEPT = {int(r["level"]): r for r in rows("ACCEPTPLAN")}
NAME = {0: "L0", 1: "L1", 2: "L2", 3: "L3", 4: "L4", 5: "L5", 6: "T"}


def masks_of(level, nonce=None):
    nonce = KEPT[level] if nonce is None else nonce
    out = []
    for line in open(f"{D}/L{level}_n{nonce}_chal.txt"):
        out.append([(int(p), int(c)) for p, c in (e.split(":") for e in line.strip().split(","))])
    return out


def z_of(level, nonce=None):
    nonce = KEPT[level] if nonce is None else nonce
    return np.fromfile(f"{D}/L{level}_n{nonce}_z.i32", dtype=np.int32).astype(np.int64)


def fold(cells, masks, positions):
    """z[p] = sum_r c_r * S[r*P + p] in Z[X]/(X^d + 1); cells has shape (R*P, d)."""
    d = cells.shape[1]
    out = np.zeros((positions, d), dtype=np.int64)
    for r, mask in enumerate(masks):
        block = cells[r * positions:(r + 1) * positions].astype(np.int64)
        for pos, coeff in mask:
            if pos == 0:
                out += coeff * block
            else:
                out[:, pos:] += coeff * block[:, :d - pos]
                out[:, :pos] -= coeff * block[:, d - pos:]
    return out


def digits_of(values, log_b, count):
    """Balanced digits, low first; returns (digits[count, ...], final carry)."""
    b = 1 << log_b
    v = values.astype(np.int64).copy()
    out = []
    for _ in range(count):
        dgt = np.mod(v, b)
        dgt = np.where(dgt >= b // 2, dgt - b, dgt)
        out.append(dgt)
        v = (v - dgt) >> log_b
    return np.stack(out), v


def source_cells(level, tag, ring):
    flat = i8(f"L{level}_src_{tag}.i8")
    p = PROBE[level]
    need = p["masks"] * p["positions_per_block"] * ring
    padded = np.zeros(need, dtype=np.int8)
    padded[:len(flat)] = flat
    return padded.reshape(-1, ring), len(flat)


say(f"# dump {D}")
say(open(f"{D}/stdout.log").read().split("\n")[0])
say("kept nonces per fold level:", KEPT)
say("attempts per level:", {l: len(rows("ATTEMPT", l)) for l in LEVELS})

# ---------------------------------------------------------------- L1, L16: fold kernel
say("\n## L1 / L16  fold kernel: z_h[p] = sum_r c_r * S_h[r*P + p] over the committed cells")
CELLS = {}
claimed_shape = {2: (30, 1024), 3: (12, 512), 4: (8, 256), 5: (7, 128), 6: (5, 128), 1: (110, 256)}
for h in LEVELS:
    if h == 0:
        continue
    p = PROBE[h]
    ring, P, R = p["D"], p["positions_per_block"], p["masks"]
    tag = "committed" if exists(f"L{h}_src_committed.i8") else "logical"
    cells, live = source_cells(h, tag, ring)
    CELLS[h] = cells
    masks = masks_of(h)
    z = z_of(h).reshape(P, ring)
    mine = fold(cells, masks, P)
    bad = int((mine != z).sum())
    verdict("L1" if h > 1 else "L16", bad == 0 and (R, P) == claimed_shape[h],
            f"{NAME[h]}: rows R={R}, positions P={P}, ring {ring}, source={tag} live={live} of {R*P*ring} coefficients "
            f"(tail zero), mismatching response coefficients {bad} of {z.size}; cells in [{cells.min()}, {cells.max()}]; "
            f"z in [{z.min()}, {z.max()}]")
    # controls
    if tag == "committed":
        logical, _ = source_cells(h, "logical", ring)
        bad_logical = int((fold(logical, masks, P) != z).sum())
        say(f"   control {NAME[h]}: same sum over the logical (unpacked) cells mismatches {bad_logical} of {z.size}")
        verdict("L1-control", bad_logical > 0, f"{NAME[h]}: the logical cells do not reproduce z (the fold reads the packed cells)")
    bad_rev = int((fold(cells, masks[::-1], P) != z).sum())
    say(f"   control {NAME[h]}: masks in reversed row order mismatch {bad_rev} of {z.size}")
    if R > 1:
        verdict("L1-control", bad_rev > 0, f"{NAME[h]}: reversed row order fails")
    acc = ACCEPT.get(h)
    if acc:
        say(f"   admission interval read by the probe: [-{acc['neg']}, {acc['pos']}], l2 cap {acc['l2_cap']}")

# ---------------------------------------------------------------- L2, L3: packing map
say("\n## L2 / L3  packing map: committed cell = PK * logical cell")
PK = None
for h in LEVELS:
    if not exists(f"L{h}_src_committed.i8"):
        say(f"{NAME[h]}: no packed variant of the source was built (the fold reads the logical cells)" if h else "L0: root table")
        continue
    com = i8(f"L{h}_src_committed.i8").astype(np.float64).reshape(-1, 128)
    logi = i8(f"L{h}_src_logical.i8").astype(np.float64).reshape(-1, 128)
    sol, _, rank, _ = np.linalg.lstsq(logi, com, rcond=None)
    M = np.rint(sol.T).astype(np.int64)  # committed = M @ logical
    exact = bool((logi.astype(np.int64) @ M.T == com.astype(np.int64)).all())
    say(f"{NAME[h]}: {len(com)} cells, logical rank {rank}, fitted integer matrix reproduces every cell exactly: {exact}")
    if rank == 128:
        if PK is None:
            PK = M
        verdict("L2", exact and bool((M == PK).all()), f"{NAME[h]}: one fixed 128x128 integer map packs every cell, same matrix at every level")
    else:
        say(f"   {NAME[h]}: logical cells do not span Z^128 (rank {rank}); checking the matrix fitted at an earlier level instead")
        if PK is not None:
            ok = bool((logi.astype(np.int64) @ PK.T == com.astype(np.int64)).all())
            verdict("L2", ok, f"{NAME[h]}: committed = PK * logical with the matrix fitted elsewhere")
if PK is not None:
    nz = [np.nonzero(PK[x])[0].tolist() for x in range(128)]
    singles = [x for x in range(128) if len(nz[x]) == 1]
    pairs = [x for x in range(128) if len(nz[x]) == 2]
    say(f"rows of PK with one nonzero entry: {len(singles)}; with two: {len(pairs)}; other: {128 - len(singles) - len(pairs)}")
    say(f"entry values of PK: {sorted(set(PK.flatten().tolist()))}")
    def runs(xs):
        out, start, prev = [], None, None
        for x in xs:
            if start is None:
                start = prev = x
            elif x == prev + 1:
                prev = x
            else:
                out.append((start, prev + 1)); start = prev = x
        if start is not None:
            out.append((start, prev + 1))
        return out
    say(f"single rows occupy committed indices {runs(singles)} with entries {sorted(set(int(PK[x, nz[x][0]]) for x in singles))}")
    say(f"single rows read logical indices {runs(sorted(nz[x][0] for x in singles))}")
    sums = [x for x in pairs if sorted(PK[x, nz[x]].tolist()) == [1, 1]]
    diffs = [x for x in pairs if sorted(PK[x, nz[x]].tolist()) == [-1, 1]]
    say(f"pair rows of type a+b at committed indices {runs(sums)}; of type b-a at {runs(diffs)}")
    partner_gap = {}
    okpair = True
    for x in sums:
        mates = [y for y in diffs if nz[y] == nz[x]]
        if len(mates) != 1:
            okpair = False
            continue
        y = mates[0]
        a, b = nz[x]
        okpair &= PK[y, b] == 1 and PK[y, a] == -1
        partner_gap[y - x] = partner_gap.get(y - x, 0) + 1
    say(f"each a+b row x has exactly one b-a partner x' on the same two logical coordinates (b the larger index): {okpair}; x'-x histogram {partner_gap}")
    say(f"a+b rows by partner gap: " + ", ".join(
        f"gap {g}: x in {runs(sorted(x for x in sums if [y for y in diffs if nz[y] == nz[x]][0] - x == g))}" for g in sorted(partner_gap)))
    G = PK @ PK.T
    W = PK.T @ PK
    omega, w = np.diag(G), np.diag(W)
    claim_single = singles == list(range(0, 16)) + list(range(64, 80))
    claim_pairs = len(sums) == 48 and sums == list(range(16, 64)) and set(partner_gap) <= {32, 64, 96} and okpair
    claim_diag = bool((G == np.diag(omega)).all()) and bool((W == np.diag(w)).all())
    claim_w = w.tolist() == [1 if j % 4 == 0 else 2 for j in range(128)]
    verdict("L2", claim_single, "32 single coordinates at committed [0,16) and [64,80), entry +1 (omega = 1)")
    verdict("L2", claim_pairs, "48 pairs (x, x') with x in [16,64), x' - x in {32, 64, 96}, holding (a+b, b-a) (omega = 2)")
    verdict("L2", claim_diag, f"PK PK^T is diagonal (omega values {sorted(set(omega.tolist()))}) and PK^T PK is diagonal")
    verdict("L2", claim_w, f"PK^T PK = diag(w), w_j = 1 if j = 0 mod 4 else 2 (measured w values {sorted(set(w.tolist()))}, count of 1s {int((w == 1).sum())})")
    A = [int(sum(w[k] * omega[(k - j) % 128] for k in range(128))) for j in range(128)]
    verdict("L3", set(A) == {392}, f"A_j = sum_k w_k omega_(k-j) over all 128 cyclic shifts: values {sorted(set(A))}")
    A2 = [int(sum(omega[k] * w[(k - j) % 128] for k in range(128))) for j in range(128)]
    say(f"   (the other orientation, sum_k omega_k w_(k-j): values {sorted(set(A2))})")

# ---------------------------------------------------------------- L4: response planes
say("\n## L4  response planes in the next witness")
BUILT = {}
for h in LEVELS:
    if not exists(f"L{h}_built_witness.i8"):
        continue
    Wn = i8(f"L{h}_built_witness.i8")
    BUILT[h] = Wn
    g = GROUP[h]
    z0, z1 = rng(UNIT[h]["z"])
    da, delta, logb = g["d_a"], g["digits_fold"], g["log_basis_open"]
    z = z_of(h).reshape(-1, da)
    dg, carry = digits_of(z, logb, delta)            # [delta, n, da]
    want = np.transpose(dg, (1, 0, 2)).reshape(-1)    # cell n*delta + d, coefficient c
    got = Wn[z0:z1].astype(np.int64)
    bad = int((got != want).sum()) if got.size == want.size else -1
    recomposed = sum(dg[i] << (logb * i) for i in range(delta))
    wrong_major = np.transpose(dg, (0, 1, 2)).reshape(-1)
    bad_major = int((got != wrong_major).sum()) if got.size == wrong_major.size else -1
    verdict("L4", bad == 0 and int(np.abs(carry).max()) == 0 and bool((recomposed == z).all()) and z0 == 0,
            f"S_{h+1}: z range [{z0}, {z1}) = {z.shape[0]} ring elements x {delta} digits x {da}; index (n*{delta}+d)*{da}+c holds digit d "
            f"(base 2^{logb}, low first) of z_{h}[n][c]: mismatches {bad} of {got.size}; dropped final carry max |.| = {int(np.abs(carry).max())}; "
            f"digits in [{dg.min()}, {dg.max()}]")
    say(f"   control: digit-major order (d*n_elems+n) mismatches {bad_major} of {got.size}")
    if delta > 1 and bad_major >= 0:
        verdict("L4-control", bad_major > 0, f"S_{h+1}: digit-major order fails")

# ---------------------------------------------------------------- L5, L6: field planes and window
say("\n## L5 / L6  field planes and the decomposition window")


def threshold(log_b, levels):
    """The premise's rule: T = min(T_delta, floor(q/2)), T_delta = (b/2 - 1)(b^delta - 1)/(b - 1)."""
    b = 1 << log_b
    t_delta = (b // 2 - 1) * ((b**levels - 1) // (b - 1))
    assert levels == math.ceil(math.log(Q, b)), "delta = ceil(log_b q)"
    return (t_delta, "T_delta") if t_delta < Q // 2 else (Q // 2, "q/2")


def check_field(label, field, hat, ring, delta, logb, perm=None):
    """hat[(f*delta + l)*ring + c] = digit l of the centered field[f*ring + c]."""
    T, which = threshold(logb, delta)
    x = field.astype(np.int64)
    centered = np.where(x <= T, x, x - Q)
    dg, carry = digits_of(centered.reshape(-1, ring), logb, delta)
    want = np.transpose(dg, (1, 0, 2)).reshape(-1)
    bad = int((hat.astype(np.int64) != want).sum()) if hat.size == want.size else -1
    planes = hat.astype(np.int64).reshape(-1, delta, ring)
    rec = sum(planes[:, i, :] << (logb * i) for i in range(delta)).reshape(-1)
    mod_ok = bool(((rec - x) % Q == 0).all())
    window_ok = bool(((rec == x) == (x <= T)).all())
    between = int(((x > min(T, Q // 2)) & (x <= Q // 2)).sum()) if which == "T_delta" else 0
    alt_T = Q // 2 if which == "T_delta" else None
    alt = ""
    if alt_T is not None:
        alt_bad = int(((rec == x) != (x <= alt_T)).sum())
        alt = f"; control threshold q/2 misclassifies {alt_bad} values ({between} samples lie in (T_delta, q/2])"
    ok = bad == 0 and mod_ok and window_ok and int(np.abs(carry).max()) == 0
    verdict("L5/L6", ok,
            f"{label}: {x.size // ring} field ring elements x {delta} digits base 2^{logb}, ring {ring}; plane f*{delta}+l, coefficient c "
            f"holds digit l of coefficient c: mismatches {bad} of {hat.size}; recomposition = x mod q: {mod_ok}; "
            f"recomposed value is x iff x <= T ({which} = {T}): {window_ok}; recomposed range [{rec.min()}, {rec.max()}] "
            f"(window [{T + 1 - Q}, {T}]); digits in [{hat.min()}, {hat.max()}]{alt}")
    return ok


for h in LEVELS:
    if h not in BUILT:
        continue
    g = GROUP[h]
    Wn = BUILT[h]
    e0, e1 = rng(UNIT[h]["e"])
    t0, t1 = rng(UNIT[h]["t"])
    ehat = i8(f"L{h}_g0_e_hat_build.i8")
    that = i8(f"L{h}_g0_t_hat.i8")
    verdict("L5", bool((Wn[e0:e1] == ehat).all()) if e1 - e0 == ehat.size else False,
            f"S_{h+1}: witness [{e0}, {e1}) is the E digit stream in order ({ehat.size // g['e_stride']} planes of {g['e_stride']})")
    verdict("L5", bool((Wn[t0:t1] == that).all()) if t1 - t0 == that.size else False,
            f"S_{h+1}: witness [{t0}, {t1}) is the T digit stream in order ({that.size // g['t_stride']} planes of {g['t_stride']})")
    tfield = np.fromfile(f"{D}/L{h}_g0_t_field.u64", dtype=np.uint64)
    if g["d_a"] == g["d_b"]:
        check_field(f"S_{h+1} T (commitment images t, fold {NAME[h]})", tfield, that, g["d_b"], g["digits_outer"], g["log_basis_outer"])
    else:
        sub = g["d_a"] // g["d_b"]
        ring_el = tfield.reshape(-1, g["d_a"])
        # subcolumn s of a D_A element: coefficients s, s+sub, s+2*sub, ... (stride) or s*d_b .. (block)
        stride = ring_el.reshape(-1, g["d_b"], sub).transpose(0, 2, 1).reshape(-1)
        block = ring_el.reshape(-1)
        for name, arr in (("subcolumn s = coefficients s mod %d (stride)" % sub, stride), ("subcolumn s = coefficients [s*%d, (s+1)*%d) (block)" % (g["d_b"], g["d_b"]), block)):
            x = arr.astype(np.int64)
            T, which = threshold(g["log_basis_outer"], g["digits_outer"])
            dg, _ = digits_of(np.where(x <= T, x, x - Q).reshape(-1, g["d_b"]), g["log_basis_outer"], g["digits_outer"])
            want = np.transpose(dg, (1, 0, 2)).reshape(-1)
            bad = int((that.astype(np.int64) != want).sum())
            say(f"   S_{h+1} T at D_A={g['d_a']}, D_role={g['d_b']}, S={sub}: {name}: mismatches {bad} of {that.size} (threshold {which})")
    # E field values are dumped one level tag early (they are prepared before fold h sets the tag)
    if exists(f"L{h-1}_e_field.u64"):
        efield = np.fromfile(f"{D}/L{h-1}_e_field.u64", dtype=np.uint64)
        check_field(f"S_{h+1} E (opening rows e, fold {NAME[h]})", efield, ehat, g["d_d"], g["digits_open"], g["log_basis_open"])
    else:
        say(f"   S_{h+1} E: the field values behind the E digits are not dumped at fold {NAME[h]} (coefficient-packing path)")

# ---------------------------------------------------------------- L7 - L10, L13: layouts and compositions
say("\n## L7 - L10, L13  cell layout of S_3, S_4, S_5, S_T and witness compositions")
claims = {
    3: dict(shape=(12, 512), resp=(0, 3072), field=(3072, 5712), binary=(5712, 5904), zero=(5904, 6144), comp=(393216, 337920, 24576), tag="L7"),
    4: dict(shape=(8, 256), resp=(0, 1024), field=(1024, 1780), binary=(1780, 1972), zero=(1972, 2048), comp=(131072, 96768, 24576), tag="L8"),
    5: dict(shape=(7, 128), resp=(0, 512), field=(512, 896), binary=(896, 896), zero=(896, 896), comp=(65536, 49152, 0), tag="L9"),
    6: dict(shape=(5, 128), resp=(0, 256), field=(256, 634), binary=(634, 634), zero=(634, 640), comp=(32768, 48384, 0), tag="L10"),
}
for s, c in claims.items():
    h = s - 1          # S_s is built after fold h
    Wn = BUILT[h]
    z0, z1 = rng(UNIT[h]["z"]); e0, e1 = rng(UNIT[h]["e"]); t0, t1 = rng(UNIT[h]["t"])
    comp = [rng(r["range"]) for r in rows("COMPF", h) + rows("COMPH", h)]
    rrows = rows("RROW", h)
    align = rows("ALIGN", h)
    live = int(LAYOUT[h]["live"])
    R, P = PROBE[s]["masks"], PROBE[s]["positions_per_block"]
    binary = (min(a for a, _ in comp), max(b for _, b in comp)) if comp else (live, live)
    bin_len = sum(b - a for a, b in comp)
    measured = dict(shape=(R, P), resp=(z0 // 128, z1 // 128), field=(e0 // 128, t1 // 128),
                    binary=(binary[0] // 128, binary[1] // 128), zero=(live // 128, R * P))
    all128 = all(v % 128 == 0 for v in (z0, z1, e0, e1, t0, t1, live, *binary))
    contiguous = z1 == e0 and e1 == t0 and t1 == binary[0] and binary[1] == live and bin_len == binary[1] - binary[0]
    name = "S_T" if s == 6 else f"S_{s}"
    say(f"{name}: fold shape R x P = {R} x {P}; live coefficients {live} = {live // 128} cells; ranges z [{z0},{z1}) e [{e0},{e1}) t [{t0},{t1}) "
        f"compression spans {comp}; quotient rows {len(rrows)}; alignment gaps {len(align)}; relation mode {LAYOUT[h]['mode']}")
    ok = all(measured[k] == (c[k] if k != "zero" or c["zero"][0] != c["zero"][1] else measured[k]) for k in ("shape", "resp", "field", "binary", "zero"))
    verdict(c["tag"], ok and all128 and contiguous,
            f"{name} cells: response {measured['resp']}, field {measured['field']}, binary {measured['binary']}, zero {measured['zero']} "
            f"(claimed {c['resp']}, {c['field']}, {c['binary']}, {c['zero']}); regions cell-aligned {all128}, contiguous {contiguous}")
    counts = (z1 - z0, t1 - e0, bin_len)
    verdict("L13", counts == c["comp"] and len(rrows) == 0,
            f"{name} composition: response digits {counts[0]}, field digits {counts[1]}, binary digits {counts[2]} (claimed {c['comp']}); "
            f"quotient-row digits {sum(rng(r['range'])[1] - rng(r['range'])[0] for r in rrows)}")
    if comp:
        seg = Wn[binary[0]:binary[1]]
        vals, cnt = np.unique(seg, return_counts=True)
        verdict(c["tag"], set(vals.tolist()) <= {-1, 0}, f"{name} binary region values {dict(zip(vals.tolist(), cnt.tolist()))}")
    # committed (packed) cells beyond the live length are absent, so the fold reads zeros there (checked by the L1 identity)
    say(f"   {name}: cells [{live // 128}, {R * P}) lie past the stored witness; the L1 identity above holds with zeros there")

# literal index formulas of L7 and L9
h = 2; Wn = BUILT[h]; z = z_of(h).reshape(-1, 128); dg, _ = digits_of(z, GROUP[h]["log_basis_open"], 3)
bad = 0
for r in range(6):
    for e in range(512):
        i = 512 * r + e
        bad += int((Wn[i * 128:(i + 1) * 128] != dg[(2 * r + e) % 3, i // 3]).sum())
verdict("L7", bad == 0, f"S_3 rows 0-5: cell 512r+e holds digit (2r+e) mod 3 of y_2 element floor((512r+e)/3): mismatching coefficients {bad}")
ehat = i8("L2_g0_e_hat_build.i8"); that = i8("L2_g0_t_hat.i8")
fieldplanes = np.concatenate([ehat, that]).reshape(-1, 8, 128)
bad = 0; cells_checked = 0
for r in range(6, 12):
    for e in range(512):
        i = 512 * r + e
        if i >= 5712:
            continue
        f, l = divmod(i - 3072, 8)
        bad += int((l != e % 8)) + int((Wn[i * 128:(i + 1) * 128] != fieldplanes[f, l]).sum())
        cells_checked += 1
verdict("L7", bad == 0 and cells_checked == 2640, f"S_3 rows 6-10 and row 11 (e < 80): cell holds digit e mod 8 of field element floor((cell-3072)/8): mismatches {bad} over {cells_checked} cells")
say(f"   S_3 field elements: {ehat.size // 1024} opening rows then {that.size // 1024} commitment images = {fieldplanes.shape[0]} elements x 8 digits")
h = 3; say(f"   S_4 field elements: {i8('L3_g0_e_hat_build.i8').size // (7*128)} + {i8('L3_g0_t_hat.i8').size // (7*128)} = "
          f"{(i8('L3_g0_e_hat_build.i8').size + i8('L3_g0_t_hat.i8').size) // (7*128)} elements x 7 digits (claimed 108 x 7)")
verdict("L8", (i8('L3_g0_e_hat_build.i8').size + i8('L3_g0_t_hat.i8').size) // (7 * 128) == 108, "S_4 field region is 108 elements x 7 digits")
h = 4; Wn = BUILT[h]; z = z_of(h).reshape(-1, 128); dg, _ = digits_of(z, GROUP[h]["log_basis_open"], 2)
bad = 0
for r in range(4):
    for p in range(128):
        i = 128 * r + p
        want = dg[0, 64 * r + p // 2] if p % 2 == 0 else dg[1, 64 * r + (p - 1) // 2]
        bad += int((Wn[i * 128:(i + 1) * 128] != want).sum())
verdict("L9", bad == 0, f"S_5 rows 0-3: even p holds the low digit and odd p the top digit of y_4 element 64r + floor(p/2): mismatching coefficients {bad}")
ehat = i8("L4_g0_e_hat_build.i8"); that = i8("L4_g0_t_hat.i8")
fieldplanes = np.concatenate([ehat, that]).reshape(-1, 6, 128)
bad = 0
for r in range(4, 7):
    for p in range(128):
        i = 128 * r + p
        f, l = divmod(i - 512, 6)
        bad += int(l % 2 != p % 2) + int((Wn[i * 128:(i + 1) * 128] != fieldplanes[f, l]).sum())
verdict("L9", bad == 0, f"S_5 rows 4-6: even p holds field digits {{0,2,4}}, odd p digits {{1,3,5}}, of field element floor((cell-512)/6): mismatches {bad}")

# ---------------------------------------------------------------- L11, L17: masks decoded from the message
say("\n## L11 / L17  masks: weights, values, and independent decode of the squeezed message")


def bits(message, start, count):
    value = int.from_bytes(message, "little")
    return (value >> start) & ((1 << count) - 1)


def unrank_colex(rank, n, k):
    """Positions (ascending) of the rank-th k-subset of [0, n) in colexicographic order."""
    out = []
    for i in range(k, 0, -1):
        c = i - 1
        while comb(c + 1, i) <= rank:
            c += 1
        out.append(c)
        rank -= comb(c, i)
    assert rank == 0
    return out[::-1]


def opnorm(mask, d):
    v = np.zeros(d)
    for p, c in mask:
        v[p] = c
    k = np.arange(d)
    tw = np.exp(1j * np.pi * k / d)
    return float(np.abs(np.fft.fft(v * tw)).max())


SIGNSTAT = {}
for h in LEVELS:
    msgrow = [r for r in rows("MSG", h) if int(r["nonce"]) == KEPT[h]][0]
    m = {k: int(v) for k, v in msgrow.items() if not k.startswith("_")}
    message = open(f"{D}/L{h}_n{KEPT[h]}_msg.bin", "rb").read()
    masks = masks_of(h)
    ring = PROBE[h]["D"]
    stride = ring // m["ring_d"]
    a, b, K, w = m["pm1"], m["pm2"], m["candidate_bits"], m["pm1"] + m["pm2"]
    whole = int.from_bytes(message, "little")
    cands = []
    for j in range(m["candidates"]):
        R_ = (whole >> (j * K)) & ((1 << K) - 1)
        signs = R_ & ((1 << w) - 1)
        rank = R_ >> w
        if rank >= m["rank_space"]:
            cands.append(None)
            continue
        ra = rank % m["pm1_rank_space"] if b else rank
        rb = rank // m["pm1_rank_space"] if b else 0
        pos1 = unrank_colex(ra, m["ring_d"], a)
        rest = [x for x in range(m["ring_d"]) if x not in set(pos1)]
        pos2 = [rest[i] for i in unrank_colex(rb, m["ring_d"] - a, b)] if b else []
        cands.append((pos1, pos2, signs))
    def render(c, order):
        pos1, pos2, signs = c
        p1 = pos1[::order]; p2 = pos2[::order]
        out = []
        for i, p in enumerate(p1 + p2):
            mag = 1 if i < a else 2
            out.append((p * stride, -mag if (signs >> i) & 1 else mag))
        return out
    matched = None
    for order in (1, -1):
        idx, j = [], 0
        for mask in masks:
            while j < len(cands) and (cands[j] is None or render(cands[j], order) != mask):
                j += 1
            if j == len(cands):
                idx = None
                break
            idx.append(j); j += 1
        if idx is not None:
            matched = (order, idx)
            break
    weights = sorted({(sum(1 for _, c in mk if abs(c) == 1), sum(1 for _, c in mk if abs(c) == 2), len(mk)) for mk in masks})
    values = sorted({c for mk in masks for _, c in mk})
    distinct_pos = all(len({p for p, _ in mk}) == len(mk) for mk in masks)
    on_stride = all(p % stride == 0 for mk in masks for p, _ in mk)
    sq = sorted({sum(c * c for _, c in mk) for mk in masks})
    say(f"{NAME[h]}: {len(masks)} masks; (count of +-1, count of +-2, weight) = {weights}; coefficient values {values}; squared weight {sq}; "
        f"positions distinct within a mask {distinct_pos}; sampled in ring {m['ring_d']}, embedded with stride {stride} into ring {ring} (all positions multiples of {stride}: {on_stride})")
    say(f"   message {len(message)} bytes = {m['message_len']}; candidates {m['candidates']} x K={K} bits (sign bits w={w}, rank bits {m['rank_bits']}); "
        f"rank space {m['rank_space']} = 2^{math.log2(m['rank_space']):.3f}; operator-norm rejection {'on' if m['rejection'] else 'off'}")
    claimed_w = (31, 10, 41) if h == 0 else (31, 0, 31)
    verdict("L11", weights == [claimed_w] and set(values) <= ({-2, -1, 1, 2} if h == 0 else {-1, 1}) and distinct_pos,
            f"{NAME[h]}: every mask has exactly {claimed_w[0]} entries +-1 and {claimed_w[1]} entries +-2")
    if matched is None:
        verdict("L11", False, f"{NAME[h]}: the masks are NOT reproduced by decoding disjoint K-bit ranges of the message")
        continue
    order, idx = matched
    in_order = all(x < y for x, y in zip(idx, idx[1:]))
    verdict("L11", in_order,
            f"{NAME[h]}: mask c is the decode of bits [jK, (j+1)K) of the one message for a strictly increasing j "
            f"(low {w} bits = signs in output order, 0 is +; rest = colex rank, positions {'ascending' if order == 1 else 'descending'}); "
            f"candidate indices used {idx if len(idx) <= 12 else str(idx[:6]) + ' ... ' + str(idx[-3:])}")
    if not m["rejection"]:
        verdict("L11/L17", idx == list(range(len(masks))) and m["candidates"] == len(masks) and all(c is not None for c in cands),
                f"{NAME[h]}: no rejection: candidates = masks = {len(masks)}, mask c uses exactly bits [cK, (c+1)K), every candidate rank < rank space")
        top = max(bits(message, j * K + w, m["rank_bits"]) for j in range(m["candidates"]))
        say(f"   largest rank read {top} = 2^{math.log2(top):.3f} (rank bits {m['rank_bits']}, so ranks < 2^{m['rank_bits']} <= rank space: {(1 << m['rank_bits']) <= m['rank_space']})")
        used_bits = m["candidates"] * K
        say(f"   bits used {used_bits} of {8 * len(message)} (the remaining {8 * len(message) - used_bits} bits are ignored)")
    else:
        used = set(idx)
        skipped = [j for j in range(idx[-1] + 1) if j not in used]
        out_of_range = [j for j in skipped if cands[j] is None]
        acc_norm = [opnorm(render(cands[j], order), ring) for j in idx]
        rej_norm = [opnorm(render(cands[j], order), ring) for j in skipped if cands[j] is not None]
        say(f"   rejection on: {len(skipped)} candidates skipped before the last used one ({len(out_of_range)} with rank >= rank space); "
            f"operator norm of used masks max {max(acc_norm):.4f}; of skipped in-range candidates min {min(rej_norm) if rej_norm else float('nan'):.4f}")
        verdict("L11", max(acc_norm) < 13 and all(x >= 13 - 1e-3 for x in rej_norm),
                f"{NAME[h]}: used masks have operator norm < 13 and every skipped in-range candidate has norm >= 13 (first-accepted rule)")
    plus = sum(1 for mk in masks for _, c in mk if c > 0)
    total = sum(len(mk) for mk in masks)
    zscore = (plus - total / 2) / math.sqrt(total / 4)
    SIGNSTAT[h] = (plus, total, zscore)
    say(f"   signs: {plus} plus of {total} ({plus / total:.4f}), z = {zscore:+.2f}")
    if h in (0, 1):
        # per sign-bit slot and lag-1 agreement inside a mask
        slot = np.array([[1 if c > 0 else 0 for _, c in mk] for mk in masks])
        per_slot = slot.mean(axis=0)
        agree = (slot[:, 1:] == slot[:, :-1]).mean()
        say(f"   per sign-bit slot plus-rate min {per_slot.min():.3f} max {per_slot.max():.3f} over {slot.shape[1]} slots x {slot.shape[0]} masks; "
            f"adjacent-slot agreement {agree:.4f} (0.5 if independent); row-to-row agreement {(slot[1:] == slot[:-1]).mean():.4f}")

# ---------------------------------------------------------------- L12: order of events
say("\n## L12  order of transcript events (prover stream; the verifier stream is byte-identical per stdout.log)")
FAM = {1: "Sumcheck", 2: "ExtOpeningReduction", 3: "Stage2", 4: "Stage1", 5: "PhysicalL2", 6: "Stage3", 7: "FoldChallenge", 8: "OpeningPayload",
       9: "FoldBinding", 10: "NextWitness", 11: "RootStatement", 12: "Terminal", 13: "Instance", 100: "g:EvaluationBatch",
       101: "g:ExtOpeningPoint", 102: "g:ExtOpeningClaimBatch", 103: "g:SumcheckRound", 104: "g:FoldResponse", 105: "g:FoldChallengeGroup",
       106: "g:RingSwitchAlpha", 107: "g:Tau0Point", 108: "g:Tau1Point", 109: "g:Stage1InterstageBatch", 110: "g:L2SubclaimBatch",
       111: "g:L2NormMerge", 112: "g:L2VirtualBatch", 113: "g:CompressionBinary", 114: "g:Stage2Batch", 115: "g:FoldChallengeWork",
       116: "g:SetupBatch"}
ev = [l.rstrip("\n").split("\t") for l in open(f"{D}/events_prover.tsv")][1:]
seq = [(e[1], int(e[2]), int(e[4]), int(e[10]), int(e[11]), int(e[12])) for e in ev]
condensed = []
for kind, fam, level, atoms, nbytes, cb in seq:
    key = (kind, FAM.get(fam, str(fam)), level)
    if condensed and condensed[-1][0] == key:
        condensed[-1][1] += 1; condensed[-1][2] += nbytes; condensed[-1][3] += cb
    else:
        condensed.append([key, 1, nbytes, cb])
with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), f"events.{os.path.basename(D.rstrip('/'))}.condensed.txt"), "w") as fh:
    for (kind, fam, level), n, nbytes, cb in condensed:
        fh.write(f"level {level:<2} {kind:<18} {fam:<24} x{n:<4} bytes={nbytes:<7} challenge_bytes={cb}\n")
say(f"   {len(seq)} events; run-length condensed listing written to events.{os.path.basename(D.rstrip('/'))}.condensed.txt")
nonce_idx = [i for i, e in enumerate(seq) if e[0] == "FoldResponseNonce"]
ok12 = True
for i in nonce_idx:
    level = seq[i][2]
    window = seq[i + 1:i + 6]
    # after the nonce: proof-of-work nonce(s)/checks for the fold response, then the fold challenge message, nothing else
    j = i + 1
    between = []
    while j < len(seq) and not (seq[j][0] == "Challenge" and seq[j][1] == 7):
        between.append((seq[j][0], FAM.get(seq[j][1], str(seq[j][1]))))
        j += 1
    chal = seq[j] if j < len(seq) else None
    after = (seq[j + 1][0], FAM.get(seq[j + 1][1], str(seq[j + 1][1])), seq[j + 1][2]) if j + 1 < len(seq) else None
    expect_bytes = int([r for r in rows("MSG", level) if int(r["nonce"]) == KEPT[level]][0]["message_len"])
    absorbs_between = [b for b in between if b[0] in ("PublicValue", "ProofAtoms", "ProofLength")]
    good = chal is not None and chal[2] == level and chal[5] == expect_bytes and not absorbs_between
    ok12 &= good
    say(f"   fold {NAME[level]}: nonce at event {i}; before the challenge message: {between}; challenge message {chal[5]} bytes "
        f"(= decoded message length {expect_bytes}); next event {after}")
verdict("L12", ok12 and len(nonce_idx) == len(LEVELS),
        "per fold: FoldResponseNonce, then proof-of-work records only, then one fold-challenge squeeze of exactly the decoded message length, with no absorb in between")
for level in LEVELS:
    first_nonce = [i for i in nonce_idx if seq[i][2] == level][0]
    tail = seq[max(0, first_nonce - 9):first_nonce]
    say(f"   last events before fold {NAME[level]}'s nonce: " + "; ".join(f"{e[0]}/{FAM.get(e[1], str(e[1]))}@{e[2]}[{e[4]}B]" for e in tail))
    absorbs_after = [(seq[i][0], FAM.get(seq[i][1], str(seq[i][1]))) for i in range(first_nonce + 1, len(seq))
                     if seq[i][2] == level and seq[i][0] in ("PublicValue", "ProofAtoms", "ProofLength")]
    payload_before = [i for i in range(first_nonce) if seq[i][2] == level and seq[i][1] == 8]
    binding_before = [i for i in range(first_nonce) if seq[i][2] == level and seq[i][1] == 9]
    chal_before = [FAM.get(seq[i][1], str(seq[i][1])) for i in range(first_nonce) if seq[i][2] == level and seq[i][0] == "Challenge"]
    say(f"      level-{level} records before its nonce: FoldBinding at {binding_before}, OpeningPayload at {payload_before}, challenges {chal_before}; "
        f"first level-{level} absorb after the challenge message: {absorbs_after[0] if absorbs_after else None}")
attempt_counts = {l: len(rows("ATTEMPT", l)) for l in LEVELS}
say(f"   attempts probed per level {attempt_counts}; FoldResponseNonce records in the transcript: {len(nonce_idx)} (one per level: only the kept attempt is absorbed)")
msgs_per_attempt = {}
for r in rows("MSG"):
    msgs_per_attempt.setdefault((int(r["level"]), int(r["nonce"])), 0)
    msgs_per_attempt[(int(r["level"]), int(r["nonce"]))] += 1
say(f"   challenge-message decodes per (level, nonce) in the prover (preview, plus the live replay for the kept nonce): {msgs_per_attempt}")

# ---------------------------------------------------------------- retries
retried = [l for l in LEVELS if len(rows("ATTEMPT", l)) > 1]
if retried:
    say("\n## Retries (attempts discarded by the env-gated S11_FORCE_REJECT hook; the retry path itself is the prover's)")
    for h in retried:
        nonces = [int(r["nonce"]) for r in rows("ATTEMPT", h)]
        p = PROBE[h]
        msgs = {n: open(f"{D}/L{h}_n{n}_msg.bin", "rb").read() for n in nonces}
        distinct = len(set(msgs.values())) == len(nonces)
        okfold = True
        for n in nonces:
            z = z_of(h, n).reshape(p["positions_per_block"], p["D"])
            okfold &= bool((fold(CELLS[h], masks_of(h, n), p["positions_per_block"]) == z).all())
        srcs = len(rows("SRC", h))
        verdict("L11/L12", distinct and okfold and nonces == list(range(len(nonces))) and KEPT[h] == nonces[-1],
                f"{NAME[h]}: attempts with nonces {nonces}, kept {KEPT[h]}; each attempt squeezed its own message (all {len(nonces)} messages distinct: {distinct}); "
                f"each attempt's response is the L1 sum of the same source cells with that attempt's masks: {okfold}; "
                f"decodes per nonce {[msgs_per_attempt[(h, n)] for n in nonces]} (only the kept nonce is replayed live)")
    verdict("L12", len(nonce_idx) == len(LEVELS), f"the transcript holds {len(nonce_idx)} FoldResponseNonce records for {sum(len(rows('ATTEMPT', l)) for l in LEVELS)} probed attempts: discarded attempts leave no record")

# ---------------------------------------------------------------- L14: terminal
say("\n## L14  terminal encoding (decoder calls made by the example on real and altered payloads)")
for line in open(f"{D}/stdout.log"):
    if line.startswith("L14"):
        say("   " + line.rstrip())
vrows = rows("DECODEZ", log=FULL)
say(f"   decoder calls logged: prover-side {vrows[0]}")
ver = [r for r in vrows if r["caller_level"] == "9999"][0]
kept = rows("KEPT", 6)[0]
same = (ver["z_linf_cap"] == kept["linf_cap"] and ver["z_rice_low_bits"] == kept["rice_low_bits"]
        and ver["z_payload_bytes"] == kept["payload_bytes"] and ver["z_coords"] == kept["z_coords"])
verdict("L14", same and kept["payload_bytes"] == "24576",
        f"verifier's decoder layout (cap {ver['z_linf_cap']}, rice {ver['z_rice_low_bits']}, budget {ver['z_payload_bytes']}, coords {ver['z_coords']}) "
        f"equals the prover's admission-probe layout; budget is 24,576 bytes")
l2 = rows("VERIFYTERMINALL2", log=FULL)[0]
zT = z_of(6)
own = int((zT * zT).sum())
verdict("L14", l2["norm_of_decoded_values"] == f"Some({own})" and l2["cap"] == kept["l2_cap"],
        f"verifier's l2 check reads the decoded values: its norm {l2['norm_of_decoded_values']} = ||z_T||^2 of the prover dump {own}; cap {l2['cap']} = prover's cap {kept['l2_cap']}")
say(f"   z_T range [{zT.min()}, {zT.max()}] (i16 range [-32768, 32767])")

# ---------------------------------------------------------------- L15 - L17 and rho
say("\n## L15 - L17  L0 and L1 carry layout, and rho_0, rho_1 recomputed from the measured layout")
for line in open(f"{D}/stdout.log"):
    if line.startswith("L15"):
        say("   " + line.rstrip())
s1 = i8("L1_src_logical.i8")
vals, cnt = np.unique(s1, return_counts=True)
say(f"   S_1 (source of fold L1, logical, no packed variant built: {not exists('L1_src_committed.i8')}): {s1.size} digits, values {dict(zip(vals.tolist(), cnt.tolist()))}")
verdict("L16", int(s1.min()) >= -4 and int(s1.max()) <= 3 and not exists("L1_src_committed.i8"),
        f"S_1 cells are single digits in [{s1.min()}, {s1.max()}] (claimed [-4, 3]); fold L1 reads the unpacked table")
getcontext().prec = 60
cited = {0: Decimal("3.279282523e-3"), 1: Decimal("1.478524806e-9")}
measured_cell = {}
for line in open(f"{D}/stdout.log"):
    mm = re.search(r"max_abs=(\d+)", line)
    if mm:
        measured_cell[0] = int(mm.group(1))
measured_cell[1] = int(np.abs(s1.astype(np.int64)).max())
alphabet = {0: 64, 1: 4}
for h in (0, 1):
    p = PROBE[h]
    masks = masks_of(h)
    rows_ = len(masks)
    weight2 = max(sum(c * c for _, c in mk) for mk in masks)
    terms = max(len(mk) for mk in masks)
    coords = p["z_len"]
    upper, lower = int(ACCEPT[h]["pos"]) + 1, int(ACCEPT[h]["neg"]) + 1
    var = rows_ * weight2 * alphabet[h] ** 2
    rho = Decimal(coords) * ((-(Decimal(upper) ** 2) / (2 * Decimal(var))).exp() + (-(Decimal(lower) ** 2) / (2 * Decimal(var))).exp())
    z = z_of(h)
    say(f"   {NAME[h]}: measured rows {rows_}, mask squared weight {weight2} ({terms} terms), digit alphabet bound {alphabet[h]} "
        f"(largest |cell| seen in this input {measured_cell.get(h)}), coordinates {coords}, admission interval [-{lower - 1}, {upper - 1}]; "
        f"terms per coordinate <= {rows_ * terms}; sum of squared weights <= {var}")
    say(f"   {NAME[h]}: rho_{h} = {coords} * (exp(-{upper}^2/(2*{var})) + exp(-{lower}^2/(2*{var}))) = {rho:.12e}; cited {cited[h]:.9e}")
    verdict(f"L{15 + h}", abs(rho - cited[h]) / cited[h] < Decimal("1e-9") and measured_cell.get(h, 0) <= alphabet[h],
            f"rho_{h} recomputed from the measured layout = {rho:.10e} agrees with {cited[h]:.9e} to 9 digits")
    say(f"   {NAME[h]}: observed z range [{z.min()}, {z.max()}], ||z||^2 = {int((z * z).sum())}, mean z^2 = {float((z * z).mean()):.2f}")
    if h == 1:
        energy = int((s1.astype(np.int64) ** 2).sum())
        say(f"   L1: E(S_1) = {energy}; ||z_1||^2 / (31 * E(S_1)) = {int((z * z).sum()) / (31 * energy):.5f} (1 in expectation under fair signs)")
for line in open(f"{D}/stdout.log"):
    mm = re.search(r"digit square sum per plane = \[(.*)\]", line)
    if mm:
        energy = sum(int(x) for x in mm.group(1).split(","))
        z = z_of(0)
        say(f"   L0: E(S_0) = {energy}; ||z_0||^2 / (71 * E(S_0)) = {int((z * z).sum()) / (71 * energy):.5f} (1 in expectation under fair signs)")
for h in (0, 1):
    m = [r for r in rows("MSG", h)][0]
    verdict("L17", m["rejection"] == "0" and m["candidates"] == m["count"] and int(m["candidate_bits"]) - int(m["rank_bits"]) == (41 if h == 0 else 31),
            f"{NAME[h]}: rejection off, candidates = count = {m['count']}, sign bits per candidate = {int(m['candidate_bits']) - int(m['rank_bits'])}; "
            f"signs {SIGNSTAT[h][0]} plus of {SIGNSTAT[h][1]} (z = {SIGNSTAT[h][2]:+.2f})")

say(f"\n## summary: {len(FAILS)} failing checks")
for tag, text in FAILS:
    say(f"FAILS [{tag}] {text}")
