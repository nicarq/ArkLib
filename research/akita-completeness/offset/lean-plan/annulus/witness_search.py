"""Find a production-parameter challenge c that the integer filter accepts while it does not
accept X^v c, and so show that the accepted set is not closed under c(X) -> X^v c(X^u).

Class searched: c_0 = 1 and 15 pairs (c_j, c_{128-j}) = (e, -e), j in 1..63, so every odd
frequency value is real up to table rounding.  The predicate accepts c iff the largest |R_k| is
at most about 13*2^48 - 31, while for X^32 c (every phase turned by an odd multiple of 45
degrees) the limit is about 13*2^48 - 43.84.

  python3 witness_search.py emit            prints the input of witness_search.c
  python3 witness_search.py check < hits    decodes the hits and runs the exact predicate
"""
import itertools, json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from opnorm_port import Table, act

D, Q, TH = 128, 48, 13
T = Table(D, Q)
assert T.C[0] == 1 << Q
LO = TH * (1 << Q) - 50 - (1 << Q)
HI = TH * (1 << Q) - 26 - (1 << Q)
GROUPS = [list(range(1, 22)), list(range(22, 43)), list(range(43, 64))]
COMBOS = list(itertools.combinations(range(21), 5))

def decode(g, idx):
    ci, s = divmod(idx, 32)
    return [(GROUPS[g][COMBOS[ci][t]], -1 if (s >> (4 - t)) & 1 else 1) for t in range(5)]

def challenge(pairs):
    pos, co = [0], [1]
    for j, e in pairs:
        pos += [j, 128 - j]; co += [e, -e]
    return pos, co

if sys.argv[1] == "emit":
    print(" ".join(str(T.C[j] - T.C[128 - j]) for j in range(1, 64)))
    print(LO, HI)
else:
    found, raw = [], 0
    for line in sys.stdin:
        i1, i2, i3 = map(int, line.split()); raw += 1
        pos, co = challenge(decode(0, i1) + decode(1, i2) + decode(2, i3))
        assert len(set(pos)) == 31
        dec = {v: T.decide(*act(1, v, pos, co, D), TH) for v in range(128)}
        r0 = T.accs(pos, co)[0]
        kinds = sorted(set(dec.values()))
        print(f"R_0 - 13*2^48 = {r0[0] - TH * (1 << Q)}, I_0 = {r0[1]}, decide(c) = {dec[0]}, over shifts: {kinds}")
        if "Accept" in kinds and len(kinds) > 1:
            vok = next(v for v in range(128) if dec[v] == "Accept")
            vbad = next(v for v in range(128) if dec[v] != "Accept")
            found.append({"positions": pos, "coeffs": co, "accepted_at_shift": vok,
                          "not_accepted_at_shift": vbad, "decision_there": dec[vbad]})
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "witness.json")
    with open(out, "w") as f:
        json.dump(found, f, indent=1)
    print(f"raw hits {raw}, witnesses {len(found)}")
