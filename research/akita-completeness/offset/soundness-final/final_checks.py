"""Checks for soundness-final.md (edited Akita, fp32_dense direct schedule, configuration C1).

Run: python3 -I final_checks.py > final_checks.log
Exit status 0 means every check passed.

Part 1  G1: reference implementation of the offset derivation (side digest H_dig, XOF H_off, samplers), and the
        domain strings extracted from the pristine sources against the two tags of the unimplemented edit.
Part 2  G3: toy shifted norm check with a real sum-check of (90'), the binding (92), the four conventions, the
        k = 2 acceptance that breaks hypothesis C1 literally, and the sibling difference that does not see k.
Part 3  G3: lift bounds and integer ranges at L4, L5 and T for C1.
Part 4  G2: interactive error bracket from (188)-(194), (195) and (211) against Q_max, S2, the 7.78-bit figure, and the
        same figures per hash query against the 128-bit target of (146).
Part 5  W3: compression binding chain (47'), (48) under equal and unequal offsets.
Part 6  Module-SIS inventory at C1.
"""

import hashlib
import importlib.util
import math
import os
import random
import re
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
OFFSET_DIR = os.path.dirname(HERE)
Q32 = 2**32 - 99
LOG_E = 4 * math.log2(Q32)
RNG = random.Random(20261224)


def check(name, cond):
    if not cond:
        raise AssertionError(name)
    print("PASS", name)


def protocol_tag(name):
    """jolt_transcript::protocol_tag: the name zero-padded to 32 bytes."""
    assert len(name) <= 32
    return name + bytes(32 - len(name))


# ---------------------------------------------------------------------------
print("## 1. G1: offset derivation")

EDIT_TAG_NAMES = (b"akita-pcs/offset-digest/v9", b"akita-pcs/offset-xof/v9")
T_DIG, T_OFF = (protocol_tag(name) for name in EDIT_TAG_NAMES)
SOURCE_ROOTS = {
    "akita": os.path.expanduser("~/.cargo/git/checkouts/akita-deccb47facf8d8da/999b59f/crates"),
    "jolt-transcript": os.path.expanduser("~/.cargo/git/checkouts/jolt-bc4943ecdf5f6930/25d87ba/crates/jolt-transcript/src"),
    "spongefish": os.path.expanduser("~/.cargo/registry/src/index.crates.io-1949cf8c6b5b557f/spongefish-0.8.0/src"),
}
DOMAIN_LITERAL = re.compile(rb'b"((?:akita|a16z|irtf)[^"]*)"')


def code_domains():
    """Every byte-string literal naming an akita, a16z or irtf domain in the sources, as {name: [root:file:line]}."""
    found = {}
    for label, root in SOURCE_ROOTS.items():
        for dirpath, dirnames, filenames in os.walk(root):
            dirnames[:] = sorted(d for d in dirnames if d not in ("tests", "benches", "examples", "target"))
            for fn in sorted(filenames):
                if not fn.endswith(".rs") or fn.endswith("tests.rs"):
                    continue
                path = os.path.join(dirpath, fn)
                with open(path, "rb") as fh:
                    for number, line in enumerate(fh, 1):
                        if line.lstrip().startswith(b"//"):
                            continue
                        for m in DOMAIN_LITERAL.finditer(line):
                            name = m.group(1).replace(b"\\0", b"\0")
                            found.setdefault(name, []).append(f"{label}:{os.path.relpath(path, root)}:{number}")
    return found


def tag_forms(name):
    """The bytes a domain name can take when absorbed: as written, and zero-padded by protocol_tag."""
    return {name, protocol_tag(name)} if len(name) <= 32 else {name}


def prefix_comparable(a, b):
    return a.startswith(b) or b.startswith(a)


CODE_DOMAINS = code_domains()
for name, sites in sorted(CODE_DOMAINS.items()):
    print(f"   code domain {name!r}: {', '.join(sites)}")
HAND_TYPED = {b"akita-pcs/transcript/v8/sha3", b"akita-pcs/transcript/v8/keccak", b"akita-pcs/standalone-session/v8",
              b"akita-pcs/commitment-digest/v8", b"akita-pcs/field-digest/v8", b"akita-pcs/native-context/v8\0\0\0\0\0",
              b"akita/grinding-plan/v1", b"akita/commitment/public-field-stream"}
check(f"{len(CODE_DOMAINS)} domain names extracted from the Akita, jolt-transcript and spongefish sources; they include "
      f"the 8 of the earlier hand-typed list and {len(set(CODE_DOMAINS) - HAND_TYPED)} it missed",
      HAND_TYPED <= set(CODE_DOMAINS) and len(CODE_DOMAINS) > len(HAND_TYPED))
check("neither edit tag name (offset-digest/v9, offset-xof/v9) occurs in the code: both belong to the unimplemented edit",
      not any(name in CODE_DOMAINS for name in EDIT_TAG_NAMES))
V9_RENAMES = {name.replace(b"/v8", b"/v9") for name in CODE_DOMAINS if name.startswith(b"akita-pcs/") and b"/v8" in name}
check(f"the {len(V9_RENAMES)} v9 renamings of the akita-pcs/*/v8 tags (R10: the tags become v9) are not in the code either",
      not any(name in CODE_DOMAINS for name in V9_RENAMES))
others = set().union(*(tag_forms(name) for name in set(CODE_DOMAINS) | V9_RENAMES))
check("T_DIG and T_OFF differ from each other and neither is prefix-comparable with any extracted domain or its v9 "
      "renaming, written or zero-padded",
      T_DIG != T_OFF and not any(prefix_comparable(t, d) for t in (T_DIG, T_OFF) for d in others))


def digest_step(d, message):
    """One absorb of the transcript: d <- SHA3-256(T_DIG || d || LE64(len) || message). Squeezes do not step."""
    return hashlib.sha3_256(T_DIG + d + len(message).to_bytes(8, "little") + message).digest()


def digest_chain(messages):
    d = hashlib.sha3_256(T_DIG).digest()
    for m in messages:
        d = digest_step(d, m)
    return d


CHUNK = 4096


def site_tag(level, obj, group=0):
    return level.to_bytes(4, "little") + obj.to_bytes(4, "little") + group.to_bytes(4, "little") + bytes(4)


OBJ = {"resp": 1, "t": 2, "F1": 3, "F2": 4, "e": 5, "H1": 6, "H2": 7}


def chunk_stream(d, tag, chunk, nbytes):
    return hashlib.shake_256(T_OFF + d + tag + chunk.to_bytes(4, "little")).digest(nbytes)


def window_offsets(d, tag, count, low, width_bits):
    """Response offsets: coordinate i reads byte (i mod 4096) of chunk i div 4096, keeps width_bits low bits, adds low."""
    out = []
    for chunk in range((count + CHUNK - 1) // CHUNK):
        n = min(CHUNK, count - chunk * CHUNK)
        out += [(b & ((1 << width_bits) - 1)) + low for b in chunk_stream(d, tag, chunk, n)]
    return out


ZQ_CAP = 8


def zq_element(words):
    """First word below q among at most ZQ_CAP words; if all ZQ_CAP are >= q, the last one mod q. Returns (value, used)."""
    for k, w in enumerate(words[:ZQ_CAP]):
        if w < Q32:
            return w, k + 1
    return words[ZQ_CAP - 1] % Q32, ZQ_CAP


def zq_offsets(d, tag, count):
    """Inner offsets: elements of one chunk consume the chunk's 32-bit LE words in order."""
    out = []
    for chunk in range((count + CHUNK - 1) // CHUNK):
        n = min(CHUNK, count - chunk * CHUNK)
        stream = chunk_stream(d, tag, chunk, 4 * ZQ_CAP * n)
        words = [int.from_bytes(stream[4 * i:4 * i + 4], "little") for i in range(ZQ_CAP * n)]
        pos = 0
        for _ in range(n):
            value, used = zq_element(words[pos:pos + ZQ_CAP])
            out.append(value)
            pos += used
    return out


check("window sampler on [-32, 31] (L4, L5) is exact: the 256 byte values give each offset 4 times",
      sorted((b & 63) - 32 for b in range(256)) == sorted(list(range(-32, 32)) * 4))
check("window sampler on [-136, 119] (L2) is exact: the 256 byte values give each offset once",
      sorted(b - 136 for b in range(256)) == list(range(-136, 120)))
check("window sampler on [-16, 15] (L3) is exact: 5 low bits give each offset 8 times",
      sorted((b & 31) - 16 for b in range(256)) == sorted(list(range(-16, 16)) * 8))
check("Z_q sampler is total: on 8 words all >= q it returns (last word mod q) in Z_q after 8 words",
      zq_element([2**32 - 1] * ZQ_CAP) == ((2**32 - 1) % Q32, ZQ_CAP))
check("Z_q sampler on an accepting word returns it after one word", zq_element([5] + [2**32 - 1] * 7) == (5, 1))
tv = Fraction(99, 2**32) ** ZQ_CAP
check(f"Z_q sampler distance from uniform per element <= (99/2^32)^8 = 2^{math.log2(tv):.2f}", math.log2(tv) < -202)

preamble = [protocol_tag(b"akita-pcs/transcript/v8/sha3"), b"schedule-digest".ljust(32, b"\0"), b"root-handle".ljust(32, b"\0")]
level4 = [b"tensor message v~".ljust(64, b"\0"), b"v_pub".ljust(96, b"\0")]
d_E4 = digest_chain(preamble + level4[:1])
fold4_key = preamble + level4 + [(17).to_bytes(8, "little"), (4242).to_bytes(8, "little")]
d_F4 = digest_chain(fold4_key)
o4 = window_offsets(d_F4, site_tag(4, OBJ["resp"]), 32768, -32, 6)
u_t5 = zq_offsets(d_F4, site_tag(5, OBJ["t"]), 7168)
u_e4 = zq_offsets(d_E4, site_tag(4, OBJ["e"]), 1024)
check("o^(4) has N_A = 32,768 coordinates in W_4 = [-32, 31]", len(o4) == 32768 and all(-32 <= x <= 31 for x in o4))
check("u_t^(5) (key F_4 = T_5) has 7,168 elements and u_e^(4) (key E_4) has 1,024, all in Z_q",
      len(u_t5) == 7168 and len(u_e4) == 1024 and all(0 <= x < Q32 for x in u_t5 + u_e4))


def fold_child(cw_bytes):
    """A child of the fold-4 node: the fold challenge is squeezed (no digest step), then C_W(5) is absorbed."""
    return fold4_key + [cw_bytes]


child_a, child_b = fold_child(b"C_W(5) of child a".ljust(32, b"\0")), fold_child(b"C_W(5) of child b".ljust(32, b"\0"))
check("siblings of the fold-4 node read the same o^(4) and u_t^(5): both offsets are keyed by the shared prefix",
      digest_chain(child_a[:len(fold4_key)]) == digest_chain(child_b[:len(fold4_key)]) == d_F4)
check("a key taken after the C_W(5) absorb would differ between the siblings (the late-key counterfactual)",
      digest_chain(child_a) != digest_chain(child_b))
other_attempt = preamble + level4 + [(18).to_bytes(8, "little"), (4242).to_bytes(8, "little")]
check("another attempt nonce gives other response offsets (fresh offsets per attempt, completeness side)",
      window_offsets(digest_chain(other_attempt), site_tag(4, OBJ["resp"]), 32768, -32, 6) != o4)
check("canonical indexing (R3): coordinate i of a site does not depend on how many coordinates are requested",
      window_offsets(d_F4, site_tag(4, OBJ["resp"]), 5000, -32, 6) == o4[:5000]
      and zq_offsets(d_F4, site_tag(5, OBJ["t"]), 5000) == u_t5[:5000])
check("tags separate the sites that share one key (o^(4) and u_t^(5) at F_4)",
      chunk_stream(d_F4, site_tag(4, OBJ["resp"]), 0, 32) != chunk_stream(d_F4, site_tag(5, OBJ["t"]), 0, 32))
check("length framing: splitting one absorbed byte string differently changes the digest",
      digest_chain([b"ab", b"c"]) != digest_chain([b"a", b"bc"]))

# ---------------------------------------------------------------------------
print()
print("## 2. G3: toy shifted norm check")
P = 2**61 - 1
NV = 4
NA = 1 << NV
B = 8
SEGS = [range(0, 8), range(8, 16)]
PAIRS = [(t, a, ap) for t in range(len(SEGS)) for a in range(2) for ap in range(a, 2)]
B0_TOY, B1_TOY = 12, 4


def eq_weights(r):
    w = [1]
    for ri in r:
        w = [x * (1 - ri) % P for x in w] + [x * ri % P for x in w]
    return w


def mle(table, r):
    return sum(v * e for v, e in zip(table, eq_weights(r))) % P


def lagrange4(vals, x):
    acc = 0
    for i in range(4):
        num, den = 1, 1
        for j in range(4):
            if j != i:
                num = num * (x - j) % P
                den = den * (i - j) % P
        acc = (acc + vals[i] * num * pow(den, P - 2, P)) % P
    return acc


def segment_indicator(t):
    return [1 if u in SEGS[t] else 0 for u in range(NA)]


def sumcheck_prove(terms, planes, rng):
    """Honest degree-3 sum-check of sum_x sum_terms coef * 1_It(x) * Z_a(x) * Z_a'(x)."""
    tabs = [[segment_indicator(t), [v % P for v in planes[a]], [v % P for v in planes[ap]], c] for c, (t, a, ap) in terms]
    rounds, point = [], []
    for _ in range(NV):
        evals = []
        for X in range(4):
            s = 0
            for ind, za, zb, c in tabs:
                for k in range(len(ind) // 2):
                    f = lambda tab: (tab[2 * k] + X * (tab[2 * k + 1] - tab[2 * k])) % P
                    s += c * f(ind) * f(za) * f(zb)
            evals.append(s % P)
        r = rng.randrange(P)
        rounds.append(evals)
        point.append(r)
        for entry in tabs:
            for j in range(3):
                tab = entry[j]
                entry[j] = [(tab[2 * k] + r * (tab[2 * k + 1] - tab[2 * k])) % P for k in range(len(tab) // 2)]
    return rounds, point


def centered(x):
    x %= P
    return x - P if x > P // 2 else x


def run_norm_check(z0, z1, o, s_max, bind_shift, leaf_sub, prover_k, virtual_shift, seed):
    """One run of the digit-expanded norm check (86)-(92) on a toy field; the range leaf is omitted.

    Verifier convention: bind_shift = 1 puts P_bind of (92) on w - u_bar; leaf_sub = 1 subtracts o~(r_virt) at the leaf of (90).
    Prover: sends claims (86) and runs (90) on plane 0 := z0 - prover_k * o; sends v_0 := z0~(r_virt) - virtual_shift * o~(r_virt).
    Returns (accepted, E_resp sent).
    """
    rng = random.Random(seed)
    planes = [[x - prover_k * y for x, y in zip(z0, o)], z1]
    claims = {(t, a, ap): sum(planes[a][u] * planes[ap][u] for u in SEGS[t]) % P for t, a, ap in PAIRS}
    e_resp = sum((planes[0][u] + B * planes[1][u]) ** 2 for u in range(NA))
    if not 0 <= e_resp <= s_max:
        return False, e_resp
    lifted = {k: centered(v) for k, v in claims.items()}
    bound = {0: B0_TOY, 1: B1_TOY}
    if any(abs(v) > len(SEGS[t]) * bound[a] * bound[ap] for (t, a, ap), v in lifted.items()):
        return False, e_resp
    rec = sum(B ** (2 * a) * lifted[(t, a, a)] for t in range(len(SEGS)) for a in range(2)) + \
        2 * sum(B ** (a + ap) * lifted[(t, a, ap)] for t, a, ap in PAIRS if a < ap)
    if rec != e_resp:
        return False, e_resp
    zeta = rng.randrange(P)
    terms = [(pow(zeta, idx, P), key) for idx, key in enumerate(PAIRS)]
    claim = sum(c * claims[key] for c, key in terms) % P
    rounds, r = sumcheck_prove(terms, planes, rng)
    for evals, ri in zip(rounds, r):
        if (evals[0] + evals[1]) % P != claim:
            return False, e_resp
        claim = lagrange4(evals, ri)
    o_r = mle(o, r)
    v = [(mle(z0, r) - virtual_shift * o_r) % P, mle(z1, r)]
    leaf = [(v[0] - leaf_sub * o_r) % P, v[1]]
    if sum(c * mle(segment_indicator(t), r) * leaf[a] * leaf[ap] for c, (t, a, ap) in terms) % P != claim:
        return False, e_resp
    eta = rng.randrange(P)
    lhs = (eta * v[0] + eta * eta * v[1]) % P
    rhs = (sum(e * (eta * x + eta * eta * y) for e, x, y in zip(eq_weights(r), z0, z1)) - bind_shift * eta * o_r) % P
    return lhs == rhs, e_resp


def digits():
    return [RNG.randrange(-B // 2, B // 2) for _ in range(NA)]


def energy(z0, z1, o, k):
    return sum((x - k * w + B * y) ** 2 for x, y, w in zip(z0, z1, o))


CONVENTIONS = {(0, 1): "binding unshifted, leaf subtracts (chosen)", (1, 0): "binding shifted, leaf plain (sound alternative)",
               (1, 1): "binding shifted, leaf subtracts (k = 2, not C1 as written)",
               (0, 0): "neither (k = 0, not C1 as written)"}
for (bs, ls), label in CONVENTIONS.items():
    k = bs + ls
    ok = True
    for trial in range(6):
        z0, z1, o = digits(), digits(), [RNG.randrange(-4, 4) for _ in range(NA)]
        accepted, e = run_norm_check(z0, z1, o, 10**9, bs, ls, prover_k=k, virtual_shift=bs, seed=trial)
        ok &= accepted and e == energy(z0, z1, o, k)
    check(f"{label}: the matching prover is accepted and E_resp = ||G y - {k} o||^2", ok)

found = None
for _ in range(4000):
    z0, z1, o = digits(), digits(), [RNG.randrange(-4, 4) for _ in range(NA)]
    if energy(z0, z1, o, 2) < energy(z0, z1, o, 1):
        found = (z0, z1, o)
        break
z0, z1, o = found
e1, e2 = energy(z0, z1, o, 1), energy(z0, z1, o, 2)
s_max = e2
acc, _ = run_norm_check(z0, z1, o, s_max, 1, 1, prover_k=2, virtual_shift=1, seed=99)
check(f"k = 2 accepts one response whose rows' value has ||G y - o||^2 = {e1} > S_max = {s_max}: hypothesis C1 fails "
      f"for that response as written (no extraction step reads a single response; see the sibling check below)",
      acc and e1 > s_max)
acc, _ = run_norm_check(z0, z1, o, s_max, 0, 1, prover_k=1, virtual_shift=0, seed=99)
check("the chosen convention rejects the same response: its true energy exceeds S_max", not acc)
cheats = [run_norm_check(z0, z1, o, s_max, 0, 1, prover_k=2, virtual_shift=vs, seed=99)[0] for vs in (0, 1, 2)]
check("the chosen convention rejects a prover running (90') on z0 - 2o, whatever virtual value it sends", not any(cheats))
cheats = [run_norm_check(z0, z1, o, s_max, 1, 0, prover_k=2, virtual_shift=vs, seed=99)[0] for vs in (0, 1, 2)]
check("the shifted-binding alternative rejects the same prover, whatever virtual value it sends", not any(cheats))
acc, ey = run_norm_check(z0, z1, o, energy(z0, z1, o, 0), 0, 0, prover_k=0, virtual_shift=0, seed=7)
check("no subtraction certifies ||G y||^2, not ||G y - o||^2", acc and ey == energy(z0, z1, o, 0) != e1)
sibling_ok = {k: True for k in (0, 1, 2)}
for k in (0, 1, 2):
    for trial in range(6):
        o = [RNG.randrange(-4, 4) for _ in range(NA)]
        pair = [(digits(), digits()) for _ in range(2)]
        s_max = max(energy(a, b, o, k) for a, b in pair)
        accepted = all(run_norm_check(a, b, o, s_max, k // 2 if k != 1 else 0, 1 if k else 0, prover_k=k,
                                      virtual_shift=k // 2 if k != 1 else 0, seed=100 + trial)[0] for a, b in pair)
        rows = [[x + B * y - w for x, y, w in zip(a, b, o)] for a, b in pair]
        certified = [[x + B * y - k * w for x, y, w in zip(a, b, o)] for a, b in pair]
        diff_rows = [u - v for u, v in zip(rows[1], rows[0])]
        diff_cert = [u - v for u, v in zip(certified[1], certified[0])]
        sibling_ok[k] &= accepted and diff_rows == diff_cert and sum(x * x for x in diff_rows) <= 4 * s_max
check("siblings sharing o, both accepted under k = 0, 1 or 2: the rows' difference (G y^1 - o) - (G y^0 - o) equals "
      "the certified difference (G y^1 - k o) - (G y^0 - k o), so its squared norm is at most 4 S_max for every k",
      all(sibling_ok.values()))
honest_rejected = True
for trial in range(6):
    z0, z1, o = digits(), digits(), [RNG.randrange(-4, 4) for _ in range(NA)]
    s_honest = energy(z0, z1, o, 1)
    for bs, ls in ((1, 1), (0, 0)):
        honest_rejected &= not run_norm_check(z0, z1, o, s_honest, bs, ls, prover_k=1, virtual_shift=0, seed=200 + trial)[0]
check("the honest convention-N prover (claims on z0 - o, unshifted v_0) is rejected by the k = 2 and k = 0 verifiers in "
      "6 of 6 trials each", honest_rejected)
check("multilinear linearity used at the leaf: (z0 - o)~(r) = z0~(r) - o~(r)",
      all(mle([x - y for x, y in zip(z0, o)], r) == (mle(z0, r) - mle(o, r)) % P
          for r in ([RNG.randrange(P) for _ in range(NV)] for _ in range(5))))

# ---------------------------------------------------------------------------
print()
print("## 3. G3: lift bounds and integer ranges at C1")
half_q = Q32 // 2
CAPS = {"L4": 776026197, "L5": 1603011704, "T": 1135350370}
b0 = max(abs(dg - w) for dg in range(-32, 32) for w in range(-32, 32))
check("B'_0 = max |d - o| over d in A_64 = [-32, 31] and o in W = [-32, 31] is 63", b0 == 63)
code_block = min((half_q - 1) // (32 * 32), 1 << 12)
for lv, n_a in (("L4", 32768), ("L5", 16384)):
    block = min(code_block, n_a)
    worst = {"(0,0)": block * 63 * 63, "(0,1)": block * 63 * 32, "(1,1)": block * 32 * 32}
    check(f"{lv}: block_len = min(no-wrap limit, 4096, N_A) = {block}; (87') worst lifts {worst} < q/2 = {half_q}",
          block == 4096 and all(v < half_q for v in worst.values()))
    check(f"{lv}: the edited no-wrap limit {(half_q - 1) // (63 * 63)} is above 4096, so block_len and N_pair are unchanged",
          (half_q - 1) // (63 * 63) >= 4096)
    zmax = max(abs(d0 + 64 * d1 - w) for d0 in (-32, 31) for d1 in (-32, 31) for w in (-32, 31))
    check(f"{lv}: |z_u^Z| <= {zmax} < q/2, so z_u^Z is the centred representative of (G y - o)_u", zmax < half_q)
    u_dir = n_a * (63 + 64 * 32) ** 2
    check(f"{lv}: U_dir' = {u_dir} >= q, so the direct route stays inadmissible and LimbGram is used", u_dir >= Q32)
    check(f"{lv}: the reconstruction (88') is at most N_A * {zmax}^2 = {n_a * zmax * zmax} < 2^63", n_a * zmax * zmax < 2**63)
    check(f"{lv}: C1 cap {CAPS[lv]} < q and < 2^31 (published E_resp width)", CAPS[lv] < Q32 and CAPS[lv] < 2**31)
check("T: clear response, integer square sum over 16,384 i16 coordinates < 2^45, no lift, no offset", 16384 * 2**30 < 2**45)
for lv, n_a, key_log in (("L4", 32768, 43), ("L5", 16384, 44)):
    radius = 64 * 13 * 13 * CAPS[lv]
    single = (math.sqrt(CAPS[lv]) + 32 * math.sqrt(n_a)) ** 2
    print(f"{lv}: one response under k = 0 or 2 obeys only ||G y - o||^2 <= (sqrt(S_max) + 32 sqrt(N_A))^2 = {single:.4g}; "
          f"no Module-SIS instance of the reduction reads one response")
    check(f"{lv}: the l2 collision radius 64 * 13^2 * S_max = 2^{math.log2(radius):.3f} <= key 2^{key_log}; it reads S_max "
          f"only through the sibling difference, whose bound 4 S_max part 2 finds the same for k = 0, 1 and 2",
          radius <= 2**key_log)

# ---------------------------------------------------------------------------
print()
print("## 4. G2: interactive error, (195), (211), S2")
spec = importlib.util.spec_from_file_location("qmax", os.path.join(OFFSET_DIR, "soundness-fprime", "qmax.py"))
qmax = importlib.util.module_from_spec(spec)
spec.loader.exec_module(qmax)

log_c_l0 = math.log2(math.factorial(64) // (math.factorial(31) * math.factorial(10) * math.factorial(23))) + 41
log_c_d128 = math.log2(math.comb(128, 31)) + 31
print(f"|C| exact: L0 pm1:31,pm2:10 over d = 64: 2^{log_c_l0:.3f}; L1-L3 pm1:31 over d = 128: 2^{log_c_d128:.3f}; "
      "L4, L5, T filtered: certified 2^128, retained 2^128.563")
check("code set_bits: floor(log2 |C|) = 128 at L0 and 129 at L1-L3", math.floor(log_c_l0) == 128 and math.floor(log_c_d128) == 129)
# (name, W = blocks, log2|C| for the upper and the lower end of eps, k_ring, |w^(h+1)|, b_star, N_norm)
LEVELS = [
    ("L0", 1024, log_c_l0, log_c_l0, 2 * 2048, 57546368, 8, 0),
    ("L1", 110, log_c_d128, log_c_d128, 2 * 2048, 3908608, 16, 0),
    ("L2", 30, log_c_d128, log_c_d128, 128, 755712, 16, 0),
    ("L3", 12, log_c_d128, log_c_d128, 128, 252416, 32, 0),
    ("L4", 8, 128.0, 128.563, 128, 114688, 64, (32768 // 4096) * 3 + 2),
    ("L5", 7, 128.0, 128.563, 128, 81152, 64, (16384 // 4096) * 3 + 2),
]
RANGE_SHAPE = {8: ([4], []), 16: ([2, 4], [2]), 32: ([4, 4], [4]), 64: ([2, 4, 4], [2, 8])}
CAP_SHAPE = ([4, 4, 4], [4, 16])
B_TERM = 5
LOGN_CAP, TENSOR_CAP, GRP_CAP, N_RECV = 32, 3 * 32 + 15, 15, 6


def level_numerator(kr, mu, beta, logn, shape, nnorm):
    degs, fronts = shape
    return kr + logn + mu + beta * mu + sum(mu * (d + 1) for d in degs) + sum(m - 1 for m in fronts) + 1 + beta + nnorm + 3 * mu


fold_hi = sum(w / 2**lo for _, w, lo, *_ in LEVELS) + B_TERM / 2**128
fold_lo = sum(w / 2**hi for _, w, _, hi, *_ in LEVELS) + B_TERM / 2**128.563
num_lo = num_hi = 0
level_hi = {}
for name, w, lo, hi, kr, wlen, bstar, nnorm in LEVELS:
    mu_hi = (wlen - 1).bit_length()
    mu_lo = mu_hi - 2
    lo_n = level_numerator(kr, mu_lo, 0, 0, RANGE_SHAPE[bstar], nnorm)
    hi_n = level_numerator(kr, mu_hi, 1, LOGN_CAP, CAP_SHAPE, nnorm)
    num_lo += lo_n
    num_hi += hi_n
    level_hi[name] = hi_n
    print(f"{name}: W = {w}, k_ring = {kr}, mu' in [{mu_lo}, {mu_hi}], b* = {bstar}, N_norm = {nnorm}, (189) field numerator in [{lo_n}, {hi_n}]")
num_hi += N_RECV * (TENSOR_CAP + GRP_CAP)
eps_lo = fold_lo + num_lo / 2**LOG_E
eps_hi = fold_hi + num_hi / 2**LOG_E
lam_hi, lam_lo = -math.log2(eps_lo), -math.log2(eps_hi)
print(f"fold and terminal terms: [{fold_lo * 2**128:.1f}, {fold_hi * 2**128:.1f}] / 2^128; field numerators in [{num_lo}, {num_hi}] / |E|")
print(f"eps_int(sch) in [2^-{lam_hi:.3f}, 2^-{lam_lo:.3f}]; lambda_int := -log2 eps_int(sch) in [{lam_lo:.3f}, {lam_hi:.3f}]")
check("the bracket is narrow: its two ends differ by less than 0.5 bits", lam_hi - lam_lo < 0.5)

h256_arg, h256_code = math.log2(qmax.honest(256, qmax.EPLAN_ARGUED)), math.log2(qmax.honest(256, qmax.EPLAN_CODE))
hseq_arg, hseq_code = math.log2(qmax.sequential(qmax.EPLAN_ARGUED)), math.log2(qmax.sequential(qmax.EPLAN_CODE))
print(f"honest worst case: published sequential 2^{hseq_arg:.3f} (2^{hseq_code:.3f} code-only); "
      f"edited P_256 2^{h256_arg:.3f} (2^{h256_code:.3f} code-only)")
check(f"the 7.78-bit figure is log2 H(256) - log2 H_seq = {h256_arg - hseq_arg:.3f}", abs(h256_arg - hseq_arg - 7.781) < 0.001)
own_pub = lam_lo - math.log2(2**hseq_arg + 1)
own_edit = lam_lo - math.log2(2**h256_arg + 1)
print(f"each protocol at its own least admissible Q_max (argued counts): published {own_pub:.2f} bits at 2^{hseq_arg:.3f}, "
      f"edited {own_edit:.2f} bits at 2^{h256_arg:.3f}, difference {own_pub - own_edit:.3f}; "
      f"code-only counts: difference {math.log2(2**h256_code + 1) - math.log2(2**hseq_code + 1):.3f}")
check("pricing each protocol by (214) at its own least admissible Q_max reproduces the 7.78-bit gap",
      abs(own_pub - own_edit - (h256_arg - hseq_arg)) < 1e-6)
g_max = min(b for b in range(64) if 2 ** (min(LOG_E, log_c_l0) + b) >= 4095 * 2**128)
check(f"largest PoW target: least b with |C| 2^b >= 4095 * 2^128 over |C| >= 2^127.99 is {g_max}, so a search is < 2^{g_max + 7} hashes",
      g_max == 12)

eps_max_lo = 4095 / 2**LOG_E
eps_max_hi = max(max(level_hi.values()) / 2**LOG_E, 1 / 2**128)
print()
print("Q_max | S2 published | S2 edited (argued / code-only) | (195) lambda_eff, both protocols | edit cost | (211) bits, both")
rows = {}
for lq in (42, 64, 80, 128):
    q1 = math.log2(2**lq + 1)
    lam = (lam_lo - q1, lam_hi - q1)
    a211 = [-math.log2(e + 2**lq * m) if e + 2**lq * m < 1 else None for e, m in ((eps_hi, eps_max_hi), (eps_lo, eps_max_lo))]
    rows[lq] = (lam, a211)
    fmt = lambda x: "vacuous (> 1)" if x is None or x <= 0 else f"{x:.2f}"
    print(f"2^{lq} | {hseq_code <= lq} | {h256_arg <= lq} / {h256_code <= lq} | [{fmt(lam[0])}, {fmt(lam[1])}] | 0 | "
          f"[{fmt(a211[0])}, {fmt(a211[1])}]")
check("at Q_max = 2^42 S2 holds for the edited schedule only under the argued E_plan bound", h256_arg <= 42 < h256_code)
check(f"at Q_max = 2^64 S2 holds under the code-only bound with {64 - h256_code:.2f} bits of margin", 64 - h256_code > 21.9)
check("at Q_max = 2^128 (Q_max + 1) eps_int(sch) > 1 for both protocols", lam_hi - math.log2(2**128 + 1) < 0)
check(f"declared profile (lambda_FS, Q_max) = (50, 2^64) meets S3 at the upper end of eps_int: {rows[64][0][0]:.2f} >= 50",
      rows[64][0][0] >= 50)
check("(215) ceiling: the k_ring term 4096/|E| alone caps lambda_eff at 116 - log2(Q_max + 1)", LOG_E - math.log2(4096) < 116)
print(f"per hash query (Section 7.5): (195) gives -log2 eps_int in [{lam_lo:.2f}, {lam_hi:.2f}]; (211) gives "
      f"-log2 eps_max in [{-math.log2(eps_max_hi):.2f}, {-math.log2(eps_max_lo):.2f}]; both protocols alike")
check("per hash query: 4095/|E| = 2^-116.000, and a 12-bit work predicate makes it 2^-128.000, the per-query target of (146)",
      abs(-math.log2(eps_max_lo) - 116.0) < 5e-4 and abs(-math.log2(eps_max_lo / 2**12) - 128.0) < 5e-4)
with open(os.path.join(SOURCE_ROOTS["akita"], "akita-params", "src", "transcript_grinding.rs")) as fh:
    tsb_line = fh.read().splitlines()[15]
check("the code's per-query target: akita-params transcript_grinding.rs:16 is `pub const TRANSCRIPT_SECURITY_BITS: u16 = 128;`",
      tsb_line.strip() == "pub const TRANSCRIPT_SECURITY_BITS: u16 = 128;")

# ---------------------------------------------------------------------------
print()
print("## 5. W3: compression binding chain (47'), (48)")
QT = 12289
WIDTH = 14


def matvec(m, v):
    return [sum(a * b for a, b in zip(row, v)) % QT for row in m]


def gadget_neg2(digit_vec):
    return [sum(digit_vec[i * WIDTH + j] << j for j in range(WIDTH)) % QT for i in range(len(digit_vec) // WIDTH)]


def neg_binary(values):
    """Digits in {-1, 0} with sum_j d_j 2^j = v mod QT: take y = -v mod QT < 2^WIDTH and d_j = -bit_j(y)."""
    out = []
    for v in values:
        y = (-v) % QT
        assert y < 1 << WIDTH
        out += [-((y >> j) & 1) for j in range(WIDTH)]
    return out


n1, m1, n2 = 2, 6, 2
m2 = n1 * WIDTH
K1 = [[RNG.randrange(QT) for _ in range(m1)] for _ in range(n1)]
while True:
    kvec = [RNG.choice([-1, 0, 1]) for _ in range(m2)]
    if kvec[-1] != 0:
        break
K2 = []
for _ in range(n2):
    row = [RNG.randrange(QT) for _ in range(m2 - 1)]
    s = sum(a * b for a, b in zip(row, kvec[:-1])) % QT
    K2.append(row + [(-s * pow(kvec[-1] % QT, QT - 2, QT)) % QT])
check("planted short kernel vector of K_2 with entries in {-1, 0, 1}", matvec(K2, [x % QT for x in kvec]) == [0] * n2)
xi1 = [RNG.choice([-1, 0]) for _ in range(m1)]
u2 = [RNG.randrange(QT) for _ in range(n1)]
k1xi1 = matvec(K1, [x % QT for x in xi1])
xi2 = neg_binary([(a + b) % QT for a, b in zip(k1xi1, u2)])
check("honest chain: K_1 xi_1 - G_-2 xi_2 = -u^(2) (47')",
      [(a - b) % QT for a, b in zip(k1xi1, gadget_neg2(xi2))] == [(-x) % QT for x in u2])
p_pub = matvec(K2, [x % QT for x in xi2])
xi2_other = [a + b for a, b in zip(xi2, kvec)]
check("equal offsets, first branch: a second opening of p with xi_2' != xi_2 is the K_2 collision xi_2 - xi_2'",
      matvec(K2, [x % QT for x in xi2_other]) == p_pub and xi2_other != xi2)
check("equal offsets, second branch: xi_2' = xi_2 gives K_1 xi_1' = G_-2 xi_2 - u^(2) = K_1 xi_1, so a K_1 collision or xi_1' = xi_1",
      [(a - b) % QT for a, b in zip(gadget_neg2(xi2), u2)] == k1xi1)
u2_other = [(x + 1) % QT for x in u2]
residual = [(a - b + c) % QT for a, b, c in zip(k1xi1, gadget_neg2(xi2), u2_other)]
check("unequal offsets: the same digits under u'^(2) leave the residual u' - u, an inhomogeneous target, not a kernel vector",
      residual == [(a - b) % QT for a, b in zip(u2_other, u2)] and any(residual))

# ---------------------------------------------------------------------------
print()
print("## 6. Module-SIS inventory at C1")
bits = {}
with open(os.path.join(OFFSET_DIR, "completeness-v2", "planner", "L4x1_L5x1.1_Tx1.tsv")) as fh:
    for line in fh:
        m = re.match(r"sis\t(.+?)\t(\S+)\trank=(\d+)\twidth=(\d+)\tbits=(\S+)", line)
        if m:
            bits[m.group(1)] = (m.group(2), float(m.group(5)))
for name, (bound, b) in bits.items():
    print(f"planner C1: {name}: {bound}, {b:.3f} bits")
check("planner C1 minimum is 169.070 bits (root fold final group A)", min(b for _, b in bits.values()) == 169.070)
published = []
with open(os.path.join(OFFSET_DIR, "pricing", "security_published.txt")) as fh:
    for line in fh:
        cells = line.rstrip("\n").split("\t")
        if cells[0] == "instance" and cells[1].isdigit():
            published.append(cells)
check(f"published inventory: {len(published)} instances, minimum {min(float(r[9]) for r in published):.3f} bits, "
      f"{sum(float(r[9]) == 169.07 for r in published)} at 169.070",
      len(published) == 35 and min(float(r[9]) for r in published) == 169.07)
for lv, inst, planner_name in (("L4", 28, "recursive fold 3 final group A"), ("L5", 31, "recursive fold 4 final group A"),
                               ("T", 34, "terminal fold A")):
    eta_sq = 64 * 13 * 13 * CAPS[lv]
    key = int(published[inst][5].split(":")[1])
    check(f"{lv}: C1 radius 64 * 13^2 * {CAPS[lv]} = 2^{math.log2(eta_sq):.3f} <= key 2^{math.log2(key):.0f} "
          f"(instance {inst}, {float(published[inst][9]):.3f} bits; planner {bits[planner_name][1]:.3f})",
          eta_sq <= key and abs(float(published[inst][9]) - bits[planner_name][1]) < 1e-9)
check("the L5 C1 cap is 1.1 times the published L5 cap 1,457,283,367, rounded up", CAPS["L5"] == -(-1457283367 * 11 // 10))
print("all checks passed")
