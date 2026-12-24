"""Known-answer vectors of the offset derivation, from the hashlib reference. Prints to stdout."""
import hashlib
import struct

import offset_ref as R

MESSAGE_LENGTHS = [0, 1, 7, 8, 9, 32, 63, 64, 65, 71, 72, 135, 136, 137, 272, 4096]
XOF_SITES = [(0, 5, 0), (1, 2, 0), (2, 1, 0), (5, 7, 0), (3, 3, 1), (0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF)]
XOF_CHUNKS = [0, 1, 63, 0xFFFFFFFF]
RESPONSE_SITES = [(2, 131072), (3, 65536), (4, 32768), (5, 16384)]
SHORT_LENGTHS = [0, 1, 4095, 4096, 4097]
ZQ_SITES = [
    (0, 5, 262144), (0, 6, 256), (0, 7, 128),
    (1, 2, 225280), (1, 3, 1024), (1, 4, 128), (1, 5, 56320), (1, 6, 256), (1, 7, 128),
    (2, 2, 38400), (2, 3, 256), (2, 4, 128), (2, 5, 3840), (2, 6, 256), (2, 7, 128),
    (3, 2, 12288), (3, 3, 256), (3, 4, 128), (3, 5, 1536), (3, 6, 256), (3, 7, 128),
    (4, 2, 7168), (4, 5, 1024), (5, 2, 7168), (5, 5, 896),
]
M = 2**32 - 1
CORE_CASES = [
    [R.Q - 1],
    [0],
    [R.Q, 5],
    [M] * 8,
    [R.Q + k for k in range(8)],
    [R.Q] * 7 + [0],
    [M] * 7 + [R.Q + 50],
    [M] * 7 + [R.Q - 1],
    [R.Q] * 8 + [5],
    [M] * 8 + [M] * 8 + [R.Q] * 3 + [17],
]
TOY_MODULI = [2**31 - 1, 97, 1]


def message(k):
    return bytes((31 * k + 7 * t + 1) & 0xFF for t in range(MESSAGE_LENGTHS[k]))


def sha_i32(values):
    return hashlib.sha3_256(struct.pack(f"<{len(values)}i", *values)).hexdigest()


def sha_u32(values):
    return hashlib.sha3_256(struct.pack(f"<{len(values)}I", *values)).hexdigest()


def csv(values):
    return ",".join(str(v) for v in values)


def main():
    assert sum(n for _, _, n in ZQ_SITES) == 619520 and sum(n for _, n in RESPONSE_SITES) == 245760
    print(f"tag.dig = {R.T_DIG.hex()}")
    print(f"tag.off = {R.T_OFF.hex()}")
    d = R.digest_init()
    print(f"dig.0 = {d.hex()}")
    keys = {"A": d}
    for k in range(len(MESSAGE_LENGTHS)):
        d = R.digest_step(d, message(k))
        print(f"dig.{k + 1} = {d.hex()}")
    keys["B"] = d

    for name, key in keys.items():
        for level, obj, group in XOF_SITES:
            for j in XOF_CHUNKS:
                s = R.stream(key, R.site_tag(level, obj, group), j, 131072)
                print(f"xof.{name}.{level}.{obj}.{group}.{j}.head = {s[:48].hex()}")
                print(f"xof.{name}.{level}.{obj}.{group}.{j}.at131040 = {s[131040:].hex()}")

    for name, key in keys.items():
        for level, n in RESPONSE_SITES:
            o = R.window_offsets(key, level, 0, n)
            print(f"win.{name}.{level}.{n} = first:{csv(o[:12])} last:{csv(o[-4:])} sha3:{sha_i32(o)}")
    for n in SHORT_LENGTHS:
        o = R.window_offsets(keys["B"], 4, 3, n)
        print(f"win.B.4g3.{n} = sha3:{sha_i32(o)}")

    for level, obj, n in ZQ_SITES:
        v, words, rejects, fallbacks = R.zq_offsets(keys["B"], R.site_tag(level, obj, 0), n)
        print(f"zq.B.{level}.{obj}.{n} = first:{csv(v[:4])} last:{csv(v[-2:])} words:{words} "
              f"rejects:{rejects} fallbacks:{fallbacks} sha3:{sha_u32(v)}")

    tag = R.site_tag(0, 5, 0)
    j = 0
    while max(struct.unpack(f"<{R.CHUNK}I", R.stream(keys["B"], tag, j, 4 * R.CHUNK))) < R.Q:
        j += 1
    words = struct.unpack(f"<{R.CAP * R.CHUNK}I", R.stream(keys["B"], tag, j, 4 * R.CAP * R.CHUNK))
    values, pos, hit = [], 0, None
    for i in range(R.CHUNK):
        v, used, rej, _ = R.zq_from_words(words, pos)
        if rej and hit is None:
            hit = (i, words[pos])
        values.append(v)
        pos += used
    i, w = hit
    print(f"hunt.B.0.5.0 = chunk:{j} element:{i} rejected_word:{w} around:{csv(values[i - 1:i + 2])} "
          f"last:{values[-1]} words:{pos} sha3:{sha_u32(values)}")

    for k, case in enumerate(CORE_CASES):
        padded = list(case) + [0] * (2 * R.CAP)
        out, pos = [], 0
        while pos < len(case):
            v, used, _, fb = R.zq_from_words(padded, pos)
            out.append(f"{v}/{used}/{int(fb)}")
            pos += used
        print(f"core.{k} = {' '.join(out)}")

    for q in TOY_MODULI:
        v, words, rejects, fallbacks = R.zq_offsets(keys["B"], tag, 5000, q)
        print(f"toy.B.0.5.0.q{q}.5000 = first:{csv(v[:4])} last:{csv(v[-2:])} words:{words} "
              f"rejects:{rejects} fallbacks:{fallbacks} sha3:{sha_u32(v)}")


main()
