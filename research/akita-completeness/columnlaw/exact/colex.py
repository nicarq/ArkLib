"""Exact one-block expectations under the L2 support law of refs/stream.rs.

Pinned sampler (refs/stream.rs, schedule row refs/schedule-catalog.tsv#L94, L2 has sec=Linf,
so `rejection` is None): `SparseChallengeShell::validated` sets
    rank_bits = floor(log2 C(128, 31)) = 98,
`CandidateDecoder::candidate` reads the 31 sign bits and then a 98-bit rank, never rejects it
(rank < 2^98 <= rank_space) and calls `BinomialTable::unrank(rank, 128, 31)`: element i (from
the top) is the largest c below the previous element with C(c, i) <= rank, and rank -= C(c, i).
`unrank` below is that loop. Hence the support is uniform on the 31-subsets of [0, 128) of
colex rank sum_i C(p_i, i) < 2^98, and the signs are 31 independent fair bits.

Families. Writing R = 2^98 greedily as sum_f C(n_f, k_f), k_f = 31, 30, ..., with n_f the
largest n with C(n, k_f) <= remainder, the ranks below R split into the disjoint sets
    {T_f} + (any k_f-subset of [0, n_f)),   T_f = {n_g : g < f},
because the ranks in [sum_{g<f} C(n_g, k_g), sum_{g<=f} C(n_g, k_g)) are exactly those whose
top f elements are T_f and whose element number k_f is below n_f. So for any numbers x_s
    E prod_{s in S} x_s = 2^-98 sum_f prod_{t in T_f} x_t * e_{k_f}(x_0, ..., x_{n_f - 1}),
with e_k the elementary symmetric polynomial. `block` evaluates this in floating point,
`block_exact` in rationals.
"""
from fractions import Fraction
from math import comb

import numpy as np

K, N, BITS = 31, 128, 98


def rank_bits(n=N, k=K):
    return comb(n, k).bit_length()-1


def unrank(rank, n=N, k=K):
    """Port of BinomialTable::unrank (general branch) of refs/stream.rs."""
    out = [0]*k
    upper = n
    for i in reversed(range(k)):
        element = max(c for c in range(upper) if comb(c, i+1) <= rank)
        rank -= comb(element, i+1)
        out[i] = element
        upper = element
    assert rank == 0
    return out


def families(k=K, n=N, bits=BITS):
    rem, tops, out = 2**bits, [], []
    for kk in range(k, 0, -1):
        m = kk-1
        while comb(m+1, kk) <= rem:
            m += 1
        out.append((tuple(tops), m, kk))
        rem -= comb(m, kk)
        tops.append(m)
        if rem == 0:
            break
    assert rem == 0 and all(m < n for _, m, _ in out)
    return out


FAMILIES = families()


def block(x, fams=FAMILIES, k=K, bits=BITS):
    """x: array (..., n). Returns E_S prod_{s in S} x_s for the colex law of `fams`."""
    x = np.asarray(x, dtype=np.float64)
    n = x.shape[-1]
    want = {}
    for idx, (tops, m, kk) in enumerate(fams):
        want.setdefault(m, []).append(idx)
    e = np.zeros(x.shape[:-1]+(k+1,))
    e[..., 0] = 1.0
    total = np.zeros(x.shape[:-1])
    for s in range(n+1):
        for idx in want.get(s, ()):
            tops, m, kk = fams[idx]
            total += np.prod(x[..., list(tops)], axis=-1)*e[..., kk]
        if s < n:
            e[..., 1:] = e[..., 1:]+x[..., s:s+1]*e[..., :-1]
    return total/2.0**bits


def block_exact(x, fams=FAMILIES, k=K, bits=BITS):
    """The same sum for one vector of Fractions or integers, in exact arithmetic."""
    e = [Fraction(1)]+[Fraction(0)]*k
    total = Fraction(0)
    by_n = {}
    for tops, m, kk in fams:
        by_n.setdefault(m, []).append((tops, kk))
    for s in range(len(x)+1):
        for tops, kk in by_n.get(s, ()):
            p = Fraction(1)
            for t in tops:
                p *= x[t]
            total += p*e[kk]
        if s < len(x):
            for d in range(k, 0, -1):
                e[d] += x[s]*e[d-1]
    return total/2**bits


def inclusion(fams=FAMILIES, n=N):
    """Pr[s in S] * 2^98 as exact integers."""
    cnt = [0]*n
    for tops, m, kk in fams:
        for t in tops:
            cnt[t] += comb(m, kk)
        for s in range(m):
            cnt[s] += comb(m-1, kk-1)
    return cnt
