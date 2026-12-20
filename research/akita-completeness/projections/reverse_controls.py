from contextlib import redirect_stdout
from io import StringIO
from itertools import product
from pathlib import Path

import edge
import groups
import larger
import projection
import singleton
import tails

calls = 0
geometries = 0


def reverse(rows, whole, first, stage):
    global calls
    calls += 1
    right = {0: 0}
    for i in reversed(range(9)):
        left = {}
        for l, r, w, z, options in rows[i]:
            if r not in right:
                continue
            initial = w * (i > 0 and stage[i - 1] >= stage[i])
            initial += z * (i < 8 and stage[i + 1] >= stage[i])
            for clip, count in options:
                h = min(first[i] - initial, whole[i] - w - z) - clip
                if h >= 0:
                    score = right[r] + l + bool(clip) + min(count, h // 11)
                    left[l] = max(left.get(l, -1), score)
        right = left
    return right[0]


def conventional(rows, first, stage):
    return reverse(rows, [256] * 9, first, stage)


original = tails.options


def checked_options(labels, costs, budgets):
    global geometries
    geometries += 1
    answer = original(labels, costs, budgets)
    for i, row in enumerate(answer):
        widths = {}
        prices = [0]
        for label, charge in zip(labels, costs):
            if i not in label:
                continue
            if len(label[i]) < 11:
                key = next(iter(set(label) - {i}), i) - i
                assert key not in widths
                widths[key] = len(label[i]), charge[i]
                continue
            new = prices + [9999]
            for h, p in enumerate(prices):
                new[h + 1] = min(new[h + 1], p + charge[i])
            prices = new
        target = {}
        for use in product(*([0, 1] if k in widths else [0] for k in (-1, 0, 1))):
            taken = [widths[k] if use[k + 1] else (0, 0) for k in (-1, 0, 1)]
            allowance = budgets[i] - sum(fee for width, fee in taken)
            possible = [n for n, val in enumerate(prices) if val <= allowance]
            if possible:
                target[tuple(w for w, _ in taken)] = max(possible)
        actual = {(a, c, b): n for l, r, a, b, opts in row for c, n in opts}
        assert actual == target
    return answer


if __name__ == "__main__":
    for module in [groups, projection, singleton, larger, edge]:
        module.pack = conventional
    larger.combined = edge.combined = reverse
    tails.options = checked_options
    for module, args in [(singleton, (2, 4)), (larger, (3, 5)), (edge, (2, 3))]:
        out = StringIO()
        with redirect_stdout(out):
            result = module.search(*args)
            assert not result
        assert out.getvalue() == Path(module.__file__).with_suffix(".log").read_text()
        print("reverse replay agrees", module.__name__, flush=True)
    print("reverse transfers", calls, "knapsack layouts", geometries)
