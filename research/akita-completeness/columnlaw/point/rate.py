"""Per-digit decay rate of the multiplier in Theorem C (point.md, section 5.3), small field.

Analogue field: p = 4093 with four balanced base-8 digits per word (8^4 = 4096 > p), the same
radix as the T0 digits.  For a word u uniform in F_p, one digit level l and a phase t in F_p,
    F_l(t) = max over kappa of |E_u psi((kappa u + t d_l(u)) / p)|
is the largest factor that one digit variable can contribute to the multiplier sum, whatever
the output functional is.  The script tabulates F_l over all t.
"""
import numpy as np

P, RADIX, PLANES = 4093, 8, 4
TOP = 3 * (RADIX**PLANES - 1) // (RADIX - 1)  # balanced strings cover [-4*585, 3*585]


def digits(x):
    v = np.where(x > TOP, x - P, x).astype(np.int64)
    out = []
    for _ in range(PLANES):
        d = ((v + RADIX // 2) % RADIX) - RADIX // 2
        out.append(d)
        v = (v - d) // RADIX
    assert not v.any()
    return out


def main():
    ds = digits(np.arange(P))
    print(f"p={P}, {PLANES} balanced base-{RADIX} digits")
    print("level  mean log2 F   share of t with F > 0.9   share with F > 0.99   max F (t != 0)")
    rates = []
    for l in range(PLANES):
        sup = np.empty(P)
        for t in range(P):
            g = np.exp(2j * np.pi * ((t * ds[l]) % P) / P)
            sup[t] = np.abs(np.fft.fft(g)).max() / P
        rate = np.mean(np.log2(sup[1:]))
        rates.append(rate)
        print(f"{l:5d}  {rate:11.3f}   {np.mean(sup[1:] > 0.9):23.4f}   "
              f"{np.mean(sup[1:] > 0.99):19.4f}   {sup[1:].max():.4f}")
    mean = float(np.mean(rates))
    print(f"\nmean rate over levels: {mean:.3f} bits per digit variable")
    for n in (372, 1024, 4096):
        print(f"{n} digit variables at that rate: 2^{n*mean:.0f}; "
              f"against 2^128 frequencies in one group: 2^{128+n*mean:.0f}")


if __name__ == "__main__":
    main()
