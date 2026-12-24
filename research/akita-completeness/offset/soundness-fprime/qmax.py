"""Honest H_FS query counts under policy P with N root phases, against Q_max (Definition 9.2, S2).

Inputs (cited, not derived here):
  * 2^19 hash evaluations per proof-of-work search and 498 once-only sites (completeness.md 2.6, P1).
  * 1 + 6 * 4096 fold attempts per root phase (completeness.md 2.6).
  * fold blocks per level from planner/cstar_plan.tsv: L0 1024, L1 110, L2 30, L3 12, L4 8, L5 7, T 5.
  * P = 0.390794420 (completeness.md Theorem 4.1), H_R estimate pi ~ 0.10 (completeness.md line 38, inferred).
  * q = 2^32 - 99, E = F_{q^4} (paper Section 12, line 10901).
Run: python3 -I qmax.py > qmax.log
"""

import math
from fractions import Fraction

Q = 2**32 - 99
LOG_E = 4 * math.log2(Q)
POW_PROBES = 2**19
ONCE = 498
STAGE_TRIES = 4096
BLOCKS = {"L0": 1024, "L1": 110, "L2": 30, "L3": 12, "L4": 8, "L5": 7, "T": 5}
P_PROVED = 0.390794420
PI_EST = 0.10
EPLAN_ARGUED = 2**16
EPLAN_CODE = 2**32  # GrindingPlan::new rejects expanded_query_count >= u32::MAX


def attempts_per_phase():
    return 1 + 6 * STAGE_TRIES


def challenge_queries_per_phase():
    # multiplicity of a group run is coordinates + 1, and groups <= coordinates
    later = sum(2 * BLOCKS[lv] for lv in ("L1", "L2", "L3", "L4", "L5", "T"))
    return 2 * BLOCKS["L0"] + STAGE_TRIES * later


def honest(n, eplan):
    searches = n * (attempts_per_phase() + ONCE)
    return searches * POW_PROBES + n * challenge_queries_per_phase() + n * eplan


def sequential(eplan):
    searches = 7 * STAGE_TRIES + ONCE
    later = sum(2 * BLOCKS[lv] for lv in BLOCKS)
    return searches * POW_PROBES + STAGE_TRIES * later + eplan


def allowance(n):
    return 2 ** (-128 / n) - P_PROVED


def main():
    print(f"log2|E| = 4 log2(2^32 - 99) = {LOG_E:.9f} < 128")
    print("(215): any c/|E| term with c >= 1 gives lambda_eff <= log2|E| - log2(Q_max + 1) < 128 - log2(Q_max + 1)")
    print()
    print("## honest H_FS queries (PoW hashes + challenge-group queries + per-phase plan queries)")
    print(f"attempts per root phase: {attempts_per_phase()}, PoW searches per root phase: {attempts_per_phase() + ONCE}")
    print(f"challenge-group queries per root phase <= {challenge_queries_per_phase()} (2^{math.log2(challenge_queries_per_phase()):.2f})")
    hs_a, hs_c = sequential(EPLAN_ARGUED), sequential(EPLAN_CODE)
    print(f"sequential first-admitted prover: <= 2^{math.log2(hs_a):.3f} (E_plan <= 2^16, argued); <= 2^{math.log2(hs_c):.3f} (E_plan < 2^32, code bound)")
    print("N\tattempts\tsearches\tlog2 H (argued)\tlog2 H (code bound)\tbits over sequential\tallowance pi_max\tP+pi_est closes")
    for n in (1, 2, 95, 128, 192, 256, 512, 1024, 4096):
        h_a, h_c = honest(n, EPLAN_ARGUED), honest(n, EPLAN_CODE)
        closes = (P_PROVED + PI_EST) ** n <= 2**-128
        print(f"{n}\t{n * attempts_per_phase()}\t{n * (attempts_per_phase() + ONCE)}\t{math.log2(h_a):.3f}\t{math.log2(h_c):.3f}\t{math.log2(h_a) - math.log2(hs_a):.3f}\t{allowance(n):.5f}\t{closes}")
    print()
    n_proved = math.ceil(128 / -math.log2(P_PROVED))
    n_est = math.ceil(128 / -math.log2(P_PROVED + PI_EST))
    print(f"least N with P^N <= 2^-128 (pi = 0): {n_proved}; with P + 0.10: {n_est}")
    assert allowance(4096) > 0.58777 and abs(allowance(4096) - 0.58778) < 1e-4
    print()
    print("## largest N with H(N) <= Q_max (S2)")
    for label, log_q in (("Q_max = sequential worst case (argued count)", math.log2(hs_a)), ("2^40", 40), ("2^42", 42), ("2^48", 48), ("2^64", 64)):
        qmax = Fraction(2) ** int(log_q) if float(log_q).is_integer() else 2**log_q
        n = 0
        while honest(n + 1, EPLAN_ARGUED) <= qmax:
            n += 1
            if n > 10**7:
                break
        print(f"{label}:\tN_max = {n if n <= 10**7 else '>10^7'}")
    print()
    print("## lambda_eff penalty of raising Q_max from the sequential count to H(N) (214)")
    for n in (128, 256, 4096):
        print(f"N = {n}: {math.log2(honest(n, EPLAN_ARGUED)) - math.log2(hs_a):.2f} bits")


if __name__ == "__main__":
    main()
