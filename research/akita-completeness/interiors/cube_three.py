from collections import Counter
from functools import cache
from itertools import product


@cache
def transitions(state, base):
    i, j, k = state
    counts = Counter()
    for a, b, c, d in product(range(base), repeat=4):
        u, h = divmod(b + c - a + i, base)
        v, l = divmod(b + d - a + j, base)
        w, m = divmod(c + d - a + k, base)
        if 0 <= a - b - c - d + h + l + m < base:
            counts[u, v, w] += 1
    return counts


def bound(base, levels, gap):
    total = 0
    for wraps in product(range(-1, 2), repeat=3):
        states = {tuple(gap * i for i in wraps): 1}
        for _ in range(levels):
            next_states = Counter()
            for state, count in states.items():
                for step, w in transitions(state, base).items():
                    next_states[step] += count * w
            states = next_states
        total += states[wraps]
    q = base**levels - gap
    return total, q**4


if __name__ == "__main__":
    h, q = bound(16, 8, 99)
    assert h**10 * 2**63 < q**10
    assert h**24 * 2**151 < q**24
    print("hits upper", h, "denominator", q, "bits for 192 greater than 151")
