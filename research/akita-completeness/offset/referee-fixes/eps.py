#!/usr/bin/env python3
"""Recompute epsilon(M_0) of completeness-final Theorem 8.1 in 80-digit decimal, from its stated terms."""
from decimal import Decimal as D, getcontext
getcontext().prec = 80
def log2(x):
    return x.ln() / D(2).ln()
searches = 256 * (1 + 6 * 4096 + 498)
pow_ = D(searches) * (D(-128)).exp()
B = D("0.451487605665") ** 256
samp = D(91652480) * (D(99) / D(2) ** 32) ** 8
Nd = D(256 * 75246 + 5 * 6291712)
coll = Nd ** 2 / D(2) ** 257
eps0 = B + pow_ + samp + coll
print("searches", searches, "Nd", Nd)
print("log2 eps_pow", log2(pow_))
print("log2 eps_samp", log2(samp), "log2 eps_coll", log2(coll), "log2 B^256", log2(B))
print("log2 eps(0)", log2(eps0), "below -162.05:", log2(eps0) < D("-162.05"))
for m0 in (1, 2, 2**20, 2**32 - 1):
    print(f"log2 eps(M_0={m0})", log2(eps0 + D(m0) * D(2) ** -161))
slack = D(2) ** D("-162.05") - B - pow_ - samp
print("largest N_d keeping 2^-162.05: 2^", log2((slack * D(2) ** 257).sqrt()))
