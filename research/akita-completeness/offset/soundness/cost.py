"""Offset lengths and extra verifier work for variant Q on the published fp32 schedule.

Parameters are copied from ../pricing/security_published.txt (the published
fp32_dense 30x1 schedule, catalog row digest 72231dab...). Line numbers refer
to that file. k = 4 (TensorSubfieldProjection extension_degree 4).

Cost model, in multiply-accumulates of an E element by a K element (E x K mac):
  scalar row, offset term:          one mac per offset coordinate of e
  fold-evaluation row, offset term: one mac per offset coordinate of e
  A rows, offset term:              one mac per offset coordinate of t
  compression rows, offset term:    one mac per offset coordinate
plus per-block E x E products and, on the quotient-free route, one residue kernel
(117) per block of d_A E x E products. Offsets are drawn by rejection from
32-bit words, so each costs 4 bytes of XOF output in expectation.
The baseline proxy is the setup-scan length N_active of (126) per level.
"""

from dataclasses import dataclass

K_EXT = 4


@dataclass
class Level:
    name: str
    route: str  # "lift" (QuotientLift) or "qf" (ReducedEvaluation)
    method: str  # "pack" or "et"
    blocks: int
    d_a: int
    d_car: int  # challenge-subring dimension at packing levels, else 0
    n_a: int
    m_a: int
    incoming_offset: bool  # False for the application root commitment
    compressed: bool
    slices: int
    n_b: int
    d_b: int
    m_b: int
    n_d: int
    d_d: int
    m_d: int
    f1_out: int  # coefficients of the first F (and H) compression image
    omega: int  # nonzero challenge coefficients


LEVELS = [
    # L0: lines 24-198 and instances 0-6
    Level("L0", "lift", "pack", 1024, 2048, 64, 1, 2560, False, True, 8, 1, 256, 11264, 1, 256, 11264, 128, 41),
    # L1: lines 231-405 and instances 7-13
    Level("L1", "lift", "pack", 110, 2048, 128, 1, 256, True, True, 4, 1, 256, 1792, 1, 256, 1760, 128, 31),
    # L2: lines 437-609 and instances 14-20
    Level("L2", "qf", "et", 30, 128, 0, 10, 1024, True, True, 1, 2, 128, 2400, 2, 128, 240, 128, 31),
    # L3: lines 643-815 and instances 21-27
    Level("L3", "qf", "et", 12, 128, 0, 8, 512, True, True, 1, 2, 128, 672, 2, 128, 84, 128, 31),
    # L4: lines 849-1026 and instances 28-30
    Level("L4", "qf", "et", 8, 128, 0, 7, 256, True, False, 1, 3, 128, 336, 2, 128, 48, 0, 31),
    # L5: lines 1060-1237 and instances 31-33
    Level("L5", "qf", "et", 7, 128, 0, 8, 128, True, False, 1, 3, 128, 336, 2, 128, 42, 0, 31),
]
TERMINAL_SCAN = 8 * 128 * 128  # instance 34, A_term rank 8, width 128, d 128


def offsets(lv):
    d_op = K_EXT * lv.d_car if lv.method == "pack" else lv.d_a
    n_e = lv.blocks * d_op
    n_t = lv.blocks * lv.n_a * lv.d_a if lv.incoming_offset else 0
    n_f = (lv.slices * lv.n_b * lv.d_b + lv.f1_out) if (lv.compressed and lv.incoming_offset) else 0
    n_h = (lv.n_d * lv.d_d + lv.f1_out) if lv.compressed else 0
    return n_e, n_t, n_f, n_h


def work(lv):
    n_e, n_t, n_f, n_h = offsets(lv)
    macs = 2 * n_e + n_t + n_f + n_h
    if lv.method == "pack":
        ee = lv.blocks * (2 + lv.n_a) + lv.d_a
        adds = lv.blocks * lv.omega
    else:
        ee = lv.blocks * lv.d_a + lv.d_a
        adds = 0
    return macs, ee, adds


def scan(lv):
    return max(lv.n_a * lv.m_a * lv.d_a, lv.n_b * lv.m_b * lv.d_b, lv.n_d * lv.m_d * lv.d_d)


DIGITS = {"L0": (11, 6), "L1": (8, 3), "L2": (8, 3), "L3": (7, 2), "L4": (6, 2), "L5": (6, 2)}
PUBLISHED_OUT = {"L0": 57546368, "L1": 3908608, "L2": 755712, "L3": 252416, "L4": 114688, "L5": 81152}
BIN = 32  # ceil(log2 q) for q = 2^32 - 99


def successor_segments(lv):
    """Segments of w^(h+1) per (75)-(76), in base-field digits."""
    d_open, d_fold = DIGITS[lv.name]
    d_op = K_EXT * lv.d_car if lv.method == "pack" else lv.d_a
    seg = {
        "z_hat": lv.m_a * lv.d_a * d_fold,
        "e_hat": lv.blocks * d_op * d_open,
        "t_hat": lv.blocks * lv.n_a * lv.d_a * d_open,
        "F_digits": (lv.slices * lv.n_b * lv.d_b + lv.f1_out) * BIN if lv.compressed else 0,
        "H_digits": (lv.n_d * lv.d_d + lv.f1_out) * BIN if lv.compressed else 0,
        "quotients": 0,
    }
    if lv.route == "lift":
        rows = d_op + lv.n_a * lv.d_a + lv.slices * lv.n_b * lv.d_b + lv.n_d * lv.d_d
        rows += 2 * (lv.f1_out + 64)  # F1, F2, H1, H2 rows; F2/H2 images have 64 coefficients
        seg["quotients"] = rows * d_open
    return seg


def coverage():
    print("level\tsum_segments\tpublished_out\tmatch\toffset_digits\tunoffset_nonresponse\tresponse")
    for lv in LEVELS:
        seg = successor_segments(lv)
        total = sum(seg.values())
        offset_digits = seg["e_hat"] + seg["H_digits"]
        unoffset = seg["quotients"]
        if lv.incoming_offset:
            offset_digits += seg["t_hat"] + seg["F_digits"]
        else:
            unoffset += seg["t_hat"] + seg["F_digits"]
        print(
            "\t".join(
                str(v)
                for v in (lv.name, total, PUBLISHED_OUT[lv.name], total == PUBLISHED_OUT[lv.name], offset_digits, unoffset, seg["z_hat"])
            )
        )
        assert total == PUBLISHED_OUT[lv.name], lv.name


def main():
    coverage()
    header =("level", "u_e", "u_t", "u_F", "u_H", "draws", "xof_KiB", "ExK_macs", "ExE", "scan", "macs/scan")
    print("\t".join(header))
    tot = dict(draws=0, macs=0, ee=0, scan=TERMINAL_SCAN)
    for lv in LEVELS:
        n_e, n_t, n_f, n_h = offsets(lv)
        draws = n_e + n_t + n_f + n_h
        macs, ee, _ = work(lv)
        sc = scan(lv)
        tot["draws"] += draws
        tot["macs"] += macs
        tot["ee"] += ee
        tot["scan"] += sc
        print("\t".join(str(v) for v in (lv.name, n_e, n_t, n_f, n_h, draws, f"{4 * draws / 1024:.0f}", macs, ee, sc, f"{macs / sc:.3f}")))
    print("T\t0\t0\t0\t0\t0\t0\t0\t0\t%d\t0" % TERMINAL_SCAN)
    print(
        "total\tdraws=%d\txof_KiB=%.0f\tExK_macs=%d\tExE=%d\tscan=%d\tmacs/scan=%.3f\tdraws/scan=%.3f"
        % (
            tot["draws"],
            4 * tot["draws"] / 1024,
            tot["macs"],
            tot["ee"],
            tot["scan"],
            tot["macs"] / tot["scan"],
            tot["draws"] / tot["scan"],
        )
    )


if __name__ == "__main__":
    main()
