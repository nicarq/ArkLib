from itertools import product

from check import source


def options(labels, costs, budgets):
    rows = []
    for i in range(9):
        touching = [(a[i], c[i]) for a, c in zip(labels, costs) if i in a]
        full = sorted(n for s, n in touching if len(s) == 11)
        left = next(
            ((a[i], c[i]) for a, c in zip(labels, costs) if i in a and i - 1 in a), None
        )
        right = next(
            ((a[i], c[i]) for a, c in zip(labels, costs) if i in a and i + 1 in a), None
        )
        edge = next(
            (
                (a[i], c[i])
                for a, c in zip(labels, costs)
                if i in a and len(a) == 1 and len(a[i]) < 11
            ),
            None,
        )
        cells = []
        for l, r in product(range(1 + bool(left)), range(1 + bool(right))):
            used = ([left] if l else []) + ([right] if r else [])
            cuts = []
            for cut in [None] + ([edge] if edge else []):
                avail = budgets[i] - sum(n for s, n in used) - (cut[1] if cut else 0)
                if avail < 0:
                    continue
                best = max(k for k in range(len(full) + 1) if sum(full[:k]) <= avail)
                cuts.append((len(cut[0]) if cut else 0, best))
            if cuts:
                cells.append(
                    (l, r, len(left[0]) if l else 0, len(right[0]) if r else 0, cuts)
                )
        rows.append(cells)
    return rows


def geometries(rec):
    mask, block, band, o = rec.layout.pos
    assert mask == 511 and block >= 24 and band in [0, 3] and o < 11
    outer = list(range(64, 256) if band == 0 else range(192))
    edges = [outer[:10], list(reversed(outer[-10:]))]
    entries = []
    for label in source(block):
        vector = []
        for i, slots in label.items():
            tail = slots.intersection(outer)
            if len(tail) > o:
                break
            if tail:
                side = next(h for h in [0, 1] if tail == set(edges[h][: len(tail)]))
                vector.append((i, side, len(tail)))
        else:
            entries.append((label, vector))
    for majorant in product(range(o + 1), repeat=2):
        selected = [
            (a, c) for a, c in entries if all(n <= majorant[h] for i, h, n in c)
        ]
        while True:
            width = [[0, 0] for _ in range(9)]
            for _, c in selected:
                for i, h, n in c:
                    width[i][h] = max(width[i][h], n)
            if any(majorant[h] != max(w[h] for w in width) for h in [0, 1]):
                break
            budgets = [o - max(majorant[h] - w[h] for h in [0, 1]) for w in width]
            kept = [
                (a, c) for a, c in selected if all(n <= budgets[i] for i, h, n in c)
            ]
            if selected == kept:
                labels = [a for a, c in selected]
                costs = [
                    {i: len(s.intersection(outer)) for i, s in a.items()}
                    for a in labels
                ]
                yield majorant, options(labels, costs, budgets)
                break
            selected = kept
