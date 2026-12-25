"""Re-run the exact predicate on the stored witnesses: shifts, automorphisms, negation, and the
true spectral radius in 200-digit arithmetic."""
import json, os, sys
from decimal import Decimal, getcontext
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from opnorm_port import Table, act

getcontext().prec = 80
def pi_dec():
    def atan_inv(x):
        x = Decimal(x); s = Decimal(0); t = 1 / x; n = 0
        while abs(t) > Decimal(10) ** -78:
            s += t / (2 * n + 1) if n % 2 == 0 else -t / (2 * n + 1); t /= x * x; n += 1
        return s
    return 16 * atan_inv(5) - 4 * atan_inv(239)
PI = pi_dec()
def cos_sin(x):
    c = Decimal(1); s = x; tc = Decimal(1); ts = x; n = 0
    while abs(ts) > Decimal(10) ** -78 or abs(tc) > Decimal(10) ** -78:
        n += 1
        tc = -tc * x * x / ((2 * n - 1) * (2 * n)); ts = -ts * x * x / ((2 * n) * (2 * n + 1))
        c += tc; s += ts
    return c, s
TRIG = [cos_sin(PI * t / 128) for t in range(256)]
def rho(pos, co):
    best = Decimal(0)
    for k in range(64):
        re = sum(c * TRIG[(2 * k + 1) * p % 256][0] for p, c in zip(pos, co))
        im = sum(c * TRIG[(2 * k + 1) * p % 256][1] for p, c in zip(pos, co))
        best = max(best, (re * re + im * im).sqrt())
    return best

T = Table(128, 48)
W = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "witness.json")))
unit = Decimal(2) ** -48
auto = shift = 0
for i, w in enumerate(W):
    pos, co = w["positions"], w["coeffs"]
    base = T.decide(pos, co, 13)
    assert T.decide(pos, [-c for c in co], 13) == base
    ds = {v: T.decide(*act(1, v, pos, co, 128), 13) for v in range(128)}
    da = {u: T.decide(*act(u, 0, pos, co, 128), 13) for u in range(1, 256, 2)}
    shift += len(set(ds.values())) > 1; auto += len(set(da.values())) > 1
    if i < 3:
        r = rho(pos, co)
        print(f"witness {i}: (13 - rho)/2^-48 = {float((13 - r) / unit):.3f}; shifts accepted {sum(d == 'Accept' for d in ds.values())}/128; "
              f"automorphisms accepted {sum(d == 'Accept' for d in da.values())}/128")
print(f"{len(W)} witnesses: decision varies over shifts for {shift}, over automorphisms X -> X^u for {auto}")
