from collections import Counter
from itertools import product
from math import gcd
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"planes"))
from later import basis
from root import Q


def times(a, b, n, q):
    out = [0]*n
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            if x and y:
                out[i+j] = (out[i+j]+x*y) % q
    return tuple(out)


def spaces(n, q):
    all_spaces = {()}
    vectors = list(product(range(q), repeat=n))
    for d in range(n):
        for sub in list(all_spaces):
            if len(sub) == d:
                all_spaces.update(basis((*sub, v), q) for v in vectors)
    return sorted(all_spaces)


def images(W, U, n, q):
    return basis([times(a, b, 2*n-1, q) for a in W for b in U], q)


def lists(q, n):
    polys = spaces(n, q)
    full = max(polys, key=len)
    checks = 0
    winners = {}
    for h in range(1, n+1):
        kernels = {()}
        if h < n:
            kernels = {tuple(times(g, t, n, q) for t in full if t.index(1) < n-h)
                       for d in range(h+1) for c in product(range(q), repeat=d) for g in [(*c, 1)]}
        peaks = [0, 0]
        for W in polys:
            if not W:
                continue
            large = images(W, full, n, q)
            lines = [v for v in polys if len(v) == 1 and len(basis(W+v, q)) == len(W)]
            originals = [images(v, full, n, q) for v in lines]
            for K in kernels:
                ann = images(W, K, n, q)
                d = len(large)-len(ann)
                assert d <= 2*h-1
                peaks[0] = max(peaks[0], d)
                for A in originals:
                    d = len(large)-len(basis(A+ann, q))
                    assert d <= h
                    peaks[1] = max(peaks[1], d)
                    checks += 1
        winners[h] = peaks
    print("field", q, "width", n, "opening comparisons", checks, "largest list dimensions", winners)


def shifted(q, n):
    checks = 0
    width = n//2
    for v in product(range(q), repeat=n+2*width):
        e, first, second = v[:n], v[n:n+width], v[n+width:]
        rows = []
        for i in range(n):
            w = first if i < width else second
            rows.append((0,)*i+e+(0,)*(n-i-1)+(0,)*(i%width)+w+(0,)*(width-1-i%width))
        total = len(basis(rows, q))
        for c in range(q):
            constraints = [tuple((y-c*x) % q for x, y in zip(rows[i], rows[i+width//2], strict=True))
                           for i in range(0, n) if i%width < width//2]
            assert 2*(total-len(basis(constraints, q))) <= total
            checks += 1
    print("joint ordinary-product shift tests", checks)


def decode(value, length):
    digits = []
    for _ in range(length):
        x = (value+4)%8-4
        digits.append(x)
        value = (value-x)//8
    assert value == 0
    return digits


def carries():
    for a in range(2, 64):
        pairs = Counter(y-a*x for x in range(-4, 4) for y in range(-4, 4))
        assert max(pairs.values()) == 1+7//a
    for q, n in [(251, 3), (3253, 4)]:
        for a in range(2, 15):
            counts = Counter()
            for x in range(-q//2+1, q//2+1):
                y = (a*x+q//2)%q-q//2
                gap = tuple((v-a*u)%q for u, v in zip(decode(x,n), decode(y,n), strict=True))
                counts[gap] += 1
            assert max(counts.values()) <= (1+7//a)**n
            if a >= 8:
                assert len(counts) == q
            if a == 2:
                assert len(counts) < q
    print("62 ratio bounds and 26 wrapped balanced digit examples")
    assert 4*Q < 15*sum(8**i for i in range(11)) < 5*Q
    for k in (2, 3, 4):
        count = Counter(sum(x*8**i for i, x in enumerate(v)) % 8**k
                        for v in product(range(-8, 8), repeat=k))
        assert set(count.values()) == {2**k}
    values = {i+8*j for i in range(-8, 8) for j in range(-8, 8)}
    root = 983270775
    assert root**2 % Q == Q-1
    for unit in (root, -root):
        assert len({(i+unit*j)%Q for i in values for j in values}) == len(values)**2
    print("short pair recovery", len(values)**2, "ordered pairs in each factor")


def signed_scales():
    checked = 0
    for q, n in [(251, 3), (2039, 4)]:
        assert q < 4*8**(n-1)
        half = q//2
        values = range(-half, half+1)
        digits = {x: decode(x, n) for x in values}
        for a in range(-14, 15):
            for b in range(1, abs(a)):
                if gcd(a, b) > 1:
                    continue
                counts = Counter()
                alphabet = set()
                assert 7*(abs(a)+b) < q
                for x in values:
                    large = (a*x+half)%q-half
                    small = (b*x+half)%q-half
                    gap = tuple((b*y-a*z)%q for y, z in zip(digits[large], digits[small], strict=True))
                    counts[gap] += 1
                    alphabet.update(gap)
                assert len(alphabet) <= min(64, 1+7*(abs(a)+b))
                assert max(counts.values()) <= (1+7//abs(a))**(n-1)*(1+3//abs(a))
                checked += 1
    print("coprime signed scales with wrap", checked)


def affine_alphabets():
    q = 5
    sample = (0, 1, 3)
    checked = 0
    peak = [0]*4
    for rows in spaces(3, q):
        pivot = [v.index(1) for v in rows]
        counts = Counter()
        for word in product(sample, repeat=3):
            for i, v in zip(pivot, rows, strict=True):
                word = tuple((x-word[i]*y)%q for x, y in zip(word, v, strict=True))
            counts[word] += 1
        largest = max(counts.values())
        peak[len(rows)] = max(peak[len(rows)], largest)
        assert largest <= len(sample)**len(rows)
        checked += q**(3-len(rows))
    assert peak == [1, 3, 9, 27]
    print("affine spaces checked", checked, "peak intersections", peak)


def geometry():
    counts = []
    for r in range(4):
        for a in range(10):
            start = 8*(64*a+28+8*r)
            complete = [i for i in range(1024) if start <= 11*i and 11*i+10 < start+64]
            assert len(complete) >= 4
            counts.append(len(complete))
            if a == r == 0:
                assert complete == list(range(21, 26)) and start == 224
                assert [11*26+j-start for j in range(11) if 11*26+j < 288] == [62, 63]
                assert len([p for p in range(231,297) if p < 256])*256 == 6400
            else:
                assert min(complete)*11 >= 256
    print("whole chunks in the 40 strips", dict(sorted(Counter(counts).items())))


if __name__ == "__main__":
    lists(2, 2)
    lists(3, 3)
    shifted(3, 4)
    carries()
    signed_scales()
    affine_alphabets()
    geometry()
