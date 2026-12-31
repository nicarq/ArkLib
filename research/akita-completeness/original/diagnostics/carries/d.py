import sys
from fractions import Fraction as Q
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "l3"))
from certificate import MASS, P, cos_range, exp_up, mag, up

assert __debug__

_TESTS = (
    (54, 64, 28, 3, (2991, 1229, 533, 654, 115, 388), (2420, 630, 188, 186, 27, 76), 3464),
    (54, 128, 32, 5, (2268, 966, 408, 565, 77, 325), (1847, 490, 137, 149, 17, 59), 2653),
    (56, 64, 30, 7, (4615, 1666, 767, 789, 196, 486), (3909, 985, 331, 275, 57, 118), 5565),
    (56, 128, 32, 11, (3322, 1283, 512, 704, 95, 402), (2833, 752, 209, 228, 26, 91), 4070),
    (58, 64, 28, 13, (6656, 2030, 1157, 766, 380, 535), (5881, 1361, 596, 322, 135, 158), 8252),
    (58, 128, 28, 19, (4759, 1374, 971, 465, 365, 369), (4230, 916, 479, 184, 122, 104), 5873),
    (60, 64, 26, 22, (9074, 2433, 1717, 485, 832, 420), (8328, 1826, 1041, 245, 358, 152), 11724),
    (60, 128, 24, 31, (3616, 3569, 493, 3, 1195, 1), (3334, 2674, 290, 1, 498, 0), 8028),
    (62, 64, 22, 35, (10335, 4954, 2, 2028, 602), (9809, 4121, 2, 1241, 318), 16327),
    (62, 128, 18, 44, (8220, 3949, 0, 1635, 494), (7810, 3281, 0, 992, 262), 13008),
    (64, 64, 16, 54, (59657,), (58511,), 89070),
    (64, 128, 12, 66, (34399,), (33737,), 73612),
)


def _distances():
    counts = [0]*125
    for shared in range(32):
        choices = comb(31, shared)*comb(97, 31-shared)*2**(31-shared)
        for flips in range(shared+1):
            counts[62-2*shared+4*flips] += choices*comb(shared, flips)
    assert counts[0] == 1 and sum(counts) == comb(128, 31)*2**31
    return [Q(c, MASS*2**31) for c in counts]


def _rates():
    rates = [Q(0)]
    best = 10**6
    for j in range(1, 256):
        def component(offset):
            terms = [cos_range(offset-j*x, 256) for x in range(-8, 8)]
            return tuple(map(sum, zip(*terms)))

        norm = mag(component(0), component(64))
        lo, hi = 0, best+1
        while hi-lo > 1:
            mid = (lo+hi)//2
            if norm*exp_up(Q(mid*j*j, 10**8)) <= 16*P*P:
                lo = mid
            else:
                hi = mid
        best = lo
        rates.append(Q(best, 10**8))
    return rates


def _cosine(z, coefficients, side):
    return Q(sum(c*cos_range(h*z, 256)[side]
                 for h, c in enumerate(coefficients, 1)), 10000*P)


def _spectrum(a):
    values = [(P*P//exp_up(-_cosine(z, a, 0)), exp_up(_cosine(z, a, 1)))
              for z in range(256)]
    result = []
    for h in range(129):
        total = 0
        for z, (lower, upper) in enumerate(values):
            c = cos_range(h*z, 256)[1]
            total += c*(upper if c >= 0 else lower)
        result.append(up(total, P*(256 if h in (0, 128) else 128)))
    assert min(result) >= 0
    return result


def _moments(rates, a):
    spectrum = _spectrum(a)
    moments = [sum(spectrum)**2*P]*249
    for h in range(64):
        for k in range(64-h):
            weight = spectrum[h]*spectrum[k]
            base = exp_up(-rates[4*(h+k)]*(h*h+k*k))
            power = P
            for w in range(1, 249):
                power = up(power*base, P)
                moments[w] -= weight*(P-power)
    return [Q(up(v, P*P), P) for v in moments]


def _check():
    rates = _rates()
    masses = _distances()
    density = Q(2**32, 2**32-99)**2048
    passage = 1-Q(47198061, 10**10)
    root = Q(1, 2**128)/(1-Q(32792826, 10**10))
    epsilon = Q(1, 4096)
    for s, m, cutoff, bits, a, b, slope in _TESTS:
        assert min(*a, *b, slope) >= 0 and all(x or not y for x, y in zip(a, b, strict=True))
        penalty = sum(Q(y*y, x*10000) for x, y in zip(a, b) if x)
        lower = min(2*_cosine(z+128, b, 0) + Q(slope*(s-((z+136)//16 % 16-8)**2), 200000)
                    for z in range(256)) - penalty
        beta = lower - epsilon*Q(sum(a), 10000)
        assert beta > 0
        moments = _moments(rates, a)
        pair = sum(masses[w]*(moments[w]*moments[2*w]**3)**(m//4) for w in range(cutoff, 125))
        square = pair*Q(exp_up(-beta), P)**(2*m)*density/(1-epsilon)
        charge = sum(masses[:cutoff])/epsilon
        target = Q(1, 2**bits)-root
        assert square+charge**2 < (target*passage)**2
        print(s, m, bits)


if __name__ == "__main__":
    _check()
