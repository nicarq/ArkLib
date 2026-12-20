from bisect import bisect_right
from contextlib import redirect_stdout
from functools import lru_cache
from io import StringIO
from itertools import combinations, product
from pathlib import Path

import thin
import three_short
import two_short


def masks(n, e):
    return (
        x + z for x in combinations(range(1, 8), n - e) for z in combinations([0, 8], e)
    )


def grid(live, b, band):
    start = (8 * b - 124) * 256
    target = set()
    for j in live:
        for offset in range(8):
            position = 8 * j - 4 + offset
            if position in range(64):
                target.add(64 * band + position)
    data = [[] for _ in range(9)]
    origin = 16768
    for label in range(
        max(0, (start - origin) // 11), ((start + 2304 - origin) + 10) // 11
    ):
        entries = []
        for address in range(origin + 11 * label, origin + 11 * (label + 1)):
            relative = address - start
            if relative in range(2304):
                entries.append(divmod(relative, 256))
        used = {i for i, j in entries}
        if not used <= live:
            continue
        for i in used:
            neighbor = next(iter(used - {i}), i) - i
            local = [j for r, j in entries if r == i]
            data[i].append((neighbor, len(local), sum(j not in target for j in local)))
    result = []
    for i, parts in enumerate(data):
        full = [d for k, l, d in parts if l == 11]
        best = [0]
        for d in full:
            best.append(10000)
            for j in range(len(best) - 1, 0, -1):
                best[j] = min(best[j], best[j - 1] + d)
        tail = [(k, l, d) for k, l, d in parts if l < 11]
        options = []
        for flags in product([0, 1], repeat=len(tail)):
            selected = {k: (l, d) for (k, l, d), v in zip(tail, flags) if v}
            off = sum(d for l, d in selected.values())
            lengths = tuple(selected.get(j, (0, 0))[0] for j in (-1, 0, 1))
            options.append((lengths, off))
        result.append((i, i in live, tuple(best), tuple(options)))
    return tuple(result)


@lru_cache(maxsize=4096)
def choices(row, o, cap, payleft, payright):
    _, _, best, options = row
    answers = {}
    for (a, x, b), fee in options:
        visible = a * payleft + x + b * payright
        if fee > o or visible > cap:
            continue
        extras = min((cap - visible) // 11, bisect_right(best, o - fee) - 1)
        key = bool(a), bool(b)
        score = extras + bool(x) + bool(a)
        answers[key] = max(answers.get(key, -1), score)
    return tuple((l, r, num) for (l, r), num in answers.items())


def direct(instance, caps, order):
    data, o = instance
    suffix = {False: 0}
    for r in reversed(data):
        i = r[0]
        outgoing = {}
        for left, right, value in choices(
            r,
            o,
            caps[i],
            i > 0 and order[i] <= order[i - 1],
            i < 8 and order[i] <= order[i + 1],
        ):
            if right in suffix:
                outgoing[left] = max(outgoing.get(left, -1), suffix[right] + value)
        suffix = outgoing
    return suffix[False]


def coarse(data, o, H, p, a, u, limit, duplicate):
    t = (H + 20) // 11
    special = t + 1 + (t + 21) // 10
    suffix = {(False, 0, 0): 0}
    for r in reversed(data):
        i, active, _, _ = r
        allowed = [(0, 0, min(H, p + a + 5 * u), True)]
        if i in range(1, 8):
            allowed = [(0, 0, min(H, p + 1), False)]
            if active and limit:
                allowed.append((1, 0, H, False))
            if active and duplicate:
                allowed.append((0, 1, special, True))
        outgoing = {}
        for x, y, cap, held in allowed:
            for left, right, value in choices(
                r, o, cap, not held or i <= 1, not held or i >= 7
            ):
                for (future, spent, seen), score in suffix.items():
                    if future == right and spent + x <= limit and seen + y <= duplicate:
                        key = left, spent + x, seen + y
                        outgoing[key] = max(outgoing.get(key, -1), score + value)
        suffix = outgoing
    return max(
        value for (left, _, du), value in suffix.items() if du == duplicate and not left
    )


def replay():
    for module in [two_short, thin, three_short]:
        module.profiles = grid
        module.all_masks = masks
        module.prepared = lambda data, o: (data, o)
        module.pack = direct
        module.capacity = coarse
    for module, run in [
        (three_short, three_short.check),
        (two_short, two_short.search),
        (thin, thin.search),
    ]:
        result = StringIO()
        with redirect_stdout(result):
            run()
        lines = Path(module.__file__).with_suffix(".log").read_text().splitlines()
        actual = result.getvalue().splitlines()
        if module == two_short:
            lines = lines[1:-1]
        assert lines == actual, (lines, actual)
        print(
            "reverse packing and independent interval layout agree",
            module.__name__,
            flush=True,
        )


if __name__ == "__main__":
    replay()
