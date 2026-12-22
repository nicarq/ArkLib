from functools import cache
from itertools import combinations


def slot(c):
    return [
        (256 * r + c - 16768) // 11
        for r in range(65, 110)
        if 0 <= 256 * r + c - 16768 < 11264
    ]


def side(v):
    return [(1024 * b + v - 15808) // 128 for b in range(24, 29)]


def horizontal(v, i):
    return tuple(
        side(w)[i] for w in (v, v + 512, (v - 171) % 512, (v - 171) % 512 + 512)
    )


def minima(n, length):
    return min(len({i % n for i in slot(c)}) for c in range(256))


@cache
def touched(r):
    return tuple(
        i
        for i in range(1024)
        if 16768 + 11 * i < 256 * (r + 1) and 16768 + 11 * i + 11 > 256 * r
    )


@cache
def complete(r):
    return tuple(
        i
        for i in touched(r)
        if 16768 + 11 * i >= 256 * r and 16768 + 11 * i + 11 <= 256 * (r + 1)
    )


def test(n, length):
    counts = minima(n, length)
    if counts < 21:
        return None
    touch = {r: set(i % n for i in touched(r)) for r in range(68, 109)}
    whole = {r: set(i % n for i in complete(r)) for r in range(68, 109)}

    @cache
    def best(seq, dimension):
        minimum = 1 + 6 * (dimension + len(seq) - 1) // 64
        if not seq:
            return ()
        for r in seq:
            rest = tuple(x for x in seq if x != r)
            gain = len(whole[r] - set().union(*(touch[x] for x in rest)))
            if gain >= minimum and (prefix := best(rest, dimension)) is not None:
                return (*prefix, r)
        return None

    sides = {tuple(side(v)) for v in range(1024)}
    mix = {tuple(horizontal(v, i) for i in range(5)) for v in range(512)}
    selections = []
    for options in [*(tuple(combinations(seq, length)) for seq in sides), *mix]:
        chosen = next(
            (
                r
                for seq in options
                if (r := best(seq, len(set().union(*(touch[x] for x in seq)))))
                is not None
            ),
            None,
        )
        if not chosen:
            return None
        assert len(chosen) == len(set(chosen))
        past = set()
        for r in chosen:
            h = len(whole[r] - past)
            assert 64 * h > 6 * (
                len(set().union(*(touch[x] for x in chosen))) + chosen.index(r)
            )
            past |= touch[r]
        selections.append(chosen)
    return counts, len(sides), len(mix), selections


if __name__ == "__main__":
    for length in (4, 5):
        for n in range(21, 257):
            out = test(n, length)
            if out:
                counts, a, b, rows = out
                print(length, "repetition", n, "minimum slots", counts, "lists", a, b)
                for seq in rows:
                    print("projection", *seq)
                break
