"""Python reference of the F' offset derivation (soundness-final.md E0), written from the text alone.

Every byte-level choice the text leaves open is fixed here as report.md Section 3 lists it (O1 to O14).
"""
import hashlib
import struct

Q = 2**32 - 99
CHUNK = 4096
CAP = 8
OBJECTS = {"resp": 1, "t": 2, "F1": 3, "F2": 4, "e": 5, "H1": 6, "H2": 7}
WINDOWS = {2: (256, -136), 3: (32, -16), 4: (64, -32), 5: (64, -32)}


def protocol_tag(name):
    if len(name) > 32:
        raise ValueError("tag name over 32 bytes")
    return name + bytes(32 - len(name))


T_DIG = protocol_tag(b"akita-pcs/offset-digest/v9")
T_OFF = protocol_tag(b"akita-pcs/offset-xof/v9")


def le32(x):
    return struct.pack("<I", x)


def le64(x):
    return struct.pack("<Q", x)


def digest_init():
    return hashlib.sha3_256(T_DIG).digest()


def digest_step(d, m):
    return hashlib.sha3_256(T_DIG + d + le64(len(m)) + m).digest()


def site_tag(level, obj, group):
    return le32(level) + le32(obj) + le32(group) + bytes(4)


def xof_input(d, tag, j):
    return T_OFF + d + tag + le32(j)


def stream(d, tag, j, nbytes):
    return hashlib.shake_256(xof_input(d, tag, j)).digest(nbytes)


def window_offsets(d, level, group, n):
    span, low = WINDOWS[level]
    tag = site_tag(level, OBJECTS["resp"], group)
    out = []
    for j in range((n + CHUNK - 1) // CHUNK):
        cnt = min(CHUNK, n - CHUNK * j)
        out.extend(low + (b % span) for b in stream(d, tag, j, cnt))
    return out


def zq_from_words(words, pos, q=Q, cap=CAP):
    """One element from words[pos:]. Returns (value, words used, rejected words, fell back)."""
    for k in range(cap):
        w = words[pos + k]
        if w < q:
            return w, k + 1, k, False
    return words[pos + cap - 1] % q, cap, cap, True


def zq_offsets(d, tag, n, q=Q):
    """Returns (values, words consumed, rejected words, fallbacks)."""
    out, used_total, rejects, fallbacks = [], 0, 0, 0
    for j in range((n + CHUNK - 1) // CHUNK):
        cnt = min(CHUNK, n - CHUNK * j)
        words = struct.unpack(f"<{CAP * cnt}I", stream(d, tag, j, 4 * CAP * cnt))
        pos = 0
        for _ in range(cnt):
            v, used, rej, fb = zq_from_words(words, pos, q)
            out.append(v)
            pos += used
            rejects += rej
            fallbacks += fb
        used_total += pos
    return out, used_total, rejects, fallbacks
