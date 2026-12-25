"""Float preview of the three early rows with the formulas that EarlyRows.lean proves."""
from decimal import Decimal as mpf, getcontext
from math import comb
getcontext().prec = 50
exp = lambda x: mpf(x).exp()
cosh = lambda x: (exp(x) + exp(-x)) / 2
ASTAR = [126,122,121,114,104,100,92,91,85,81,80,77,74,72,71,64,54,53,51,49,45,44,41,36,34,25,20,17,8,4,0]
CYL = [(i, a, 31 - i) for i, a in enumerate(ASTAR)]
assert sum(comb(a, k) for _, a, k in CYL) == 2**98

def hoeff(n, V, hi, lo):
    return n * (exp(-mpf(hi + 1) ** 2 / (2 * V)) + exp(-mpf(-lo + 1) ** 2 / (2 * V)))

print("rho0", hoeff(2560 * 2048, 1024 * 71 * 64**2, 112347, -149796))
print("rho1", hoeff(256 * 2048, 110 * 31 * 16, 1911, -2184))

def row(theta):
    c = cosh(16 * theta)
    return sum(comb(a, k) * c**nf * (1 + min(mpf(1), mpf(56) / a) * (c - 1)) ** k
               for nf, a, k in CYL if a > 0) / mpf(2) ** 98

def rho2(tu, td):
    up = (exp(-1792 * tu) - exp(-2048 * tu)) / (256 * (exp(tu) - 1)) * row(tu) ** 30
    dn = (exp(-2048 * td) - exp(-2304 * td)) / (256 * (exp(td) - 1)) * row(td) ** 30
    return 131072 * up, 131072 * dn

tu, td = mpf(7) / 400, mpf(39) / 2000
u, d = rho2(tu, td)
print("rho2", u, d, u + d, "target", mpf(1712285877) / (2 * 10**11))
