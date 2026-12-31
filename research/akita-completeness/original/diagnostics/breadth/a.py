from itertools import combinations, product

import numpy as np
from scipy.linalg import hadamard
from scipy.optimize import linear_sum_assignment, linprog

from law import _hi, _lo, _panel, _record, _signs


_S = _signs()
_H = hadamard(8)
_U = _S[::16, :4]
_F = np.eye(8, dtype=int)


def _inside(y):
    return ((y >= _lo) & (y <= _hi)).all(axis=-1)


def _index(s):
    return ((s + 1) // 2) @ (1 << np.arange(7, -1, -1))


def _points(a, candidates):
    chosen = np.zeros(len(_S), bool)
    for s in candidates:
        if _inside(a @ s):
            chosen[_index(s)] = True
    return chosen


def _anchors(a):
    points = []
    for s in np.vstack((_H, -_H)):
        for _ in range(8):
            options = np.vstack((s, s * (1 - 2 * _F)))
            score = abs(options @ a.T + 1)
            best = min(range(9), key=lambda i: (score[i].max(), score[i].sum()))
            if best == 0:
                break
            s = options[best]
        points.append(s)
    return _S[_points(a, points)]


def _neighborhoods(a, seeds):
    face, ball, cost, slice_, tied, orbit, circuit, stable, walk, cross, check = np.zeros((11, 256), bool)
    signed = np.vstack((a, -a))
    limit = np.repeat([_hi, -_lo], len(a))
    for s in seeds:
        gap = limit - signed @ s
        hit = -2 * signed * s
        flip = (_S != s).astype(int)
        free = np.zeros(8, bool)
        for i in np.argsort(abs(a).sum(0), kind='stable'):
            free[i] = True
            free[i] = (hit[:, free].clip(min=0).sum(1) <= gap).all()
        face |= ~flip[:, ~free].any(1)

        worst = np.sort(hit.clip(min=0))[:, ::-1].cumsum(1)
        radius = (worst <= gap[:, None]).all(0).sum()
        ball |= flip.sum(1) <= radius

        numerator = hit.clip(min=0) * 256
        denominator = np.maximum(gap[:, None], 1)
        weights = ((numerator + denominator - 1) // denominator).max(0)
        weights[(hit[gap == 0] > 0).any(0)] = 257
        cost |= flip @ weights <= 256

        pos = np.sort(hit[:, s > 0])[:, ::-1].cumsum(1)
        neg = np.sort(hit[:, s < 0])[:, ::-1].cumsum(1)
        slice_ |= ~flip.any(1)
        for k in range(min(pos.shape[1], neg.shape[1])):
            if (pos[:, k] + neg[:, k] <= gap).all():
                slice_ |= (_S.sum(1) == s.sum()) & (flip.sum(1) == 2 * k + 2)

        groups = list(_F)
        while len(groups) > 1:
            dots = np.array(groups) @ (a * s).T
            peak = abs(dots).sum(0)
            if peak.max() <= _hi:
                break
            def merge_score(pair):
                x, y = dots[list(pair)]
                w = peak - abs(x) - abs(y) + abs(x + y)
                return w.max(), w.sum()
            i, j = min(combinations(range(len(groups)), 2), key=merge_score)
            groups[i] = groups[i] + groups.pop(j)
        g = np.array(groups).T
        if abs(g.T @ (a * s).T).sum(0).max() <= _hi:
            singleton_floor = max(0, 2 * len(groups) - len(s))
            assert (np.sort(abs(a))[:, :singleton_floor].sum(1) <= _hi).all()
            tied |= ((flip @ g) % g.sum(0) == 0).all(1)

        unique = {}
        for i, col in enumerate(a.T):
            if col.any():
                direction = np.sign(col[col != 0][0])
                key = tuple(direction * col)
                unique.setdefault(key, np.zeros(8, int))[i] = direction
        basis = np.array(list(unique.values())).reshape(-1, 8)
        orbit |= (_S @ basis.T == basis @ s).all(1)

        unused = set(range(8))
        span = [np.zeros(8, int)]
        for width in range(1, 6):
            for block in combinations(sorted(unused), width):
                if unused.issuperset(block) and not (a[:, block] @ s[list(block)]).any():
                    mask = _F[list(block)].sum(0)
                    span += [t + mask for t in span]
                    unused.difference_update(block)
        circuit[_index(s * (1 - 2 * np.array(span)))] = True

        stable |= (~flip[:, (hit > gap[:, None]).any(0)].any(1)
                   & ((flip @ (hit > 0).T) <= 1).all(1))

        state = s.copy()
        for _ in range(9):
            walk[_index(state)] = True
            next_steps = state * (1 - 2 * _F[state == s])
            if not len(next_steps):
                break
            state = next_steps[abs(next_steps @ a.T + 1).max(1).argmin()]
            if not _inside(a @ state):
                break

        for t in seeds:
            left = (t - s)[:4] @ a[:, :4].T
            if _inside(a @ s + left) and _inside(a @ t - left):
                cross[_index(np.r_[t[:4], s[4:]])] = True

        peaks = np.zeros(len(signed), int)
        for block in (hit[:, ::2], hit[:, 1::2]):
            odd = (block > 0).sum(1) % 2
            peaks += block.clip(min=0).sum(1) - odd * abs(block).min(1)
        if (peaks <= gap).all():
            check |= (flip.reshape(-1, 4, 2).sum(1) % 2 == 0).all(1)
    return face, ball, cost, slice_, tied, orbit, circuit, stable, walk, cross, check


def _components(a):
    active = a[abs(a).sum(1) > _hi]
    remaining = set(range(8))
    certified = np.ones(256, bool)
    while remaining:
        part = {remaining.pop()}
        while True:
            rows = active[(active[:, sorted(part)] != 0).any(1)]
            joined = set(np.flatnonzero(rows.any(0))) - part
            if not joined:
                break
            part.update(joined)
            remaining.difference_update(joined)
        if len(part) > 4:
            return np.zeros(256, bool)
        cols = sorted(part)
        local = np.array(list(product((-1, 1), repeat=len(part))))
        ok = _inside(local @ rows[:, cols].T)
        certified &= ok[((_S[:, cols] + 1) // 2) @ (1 << np.arange(len(cols) - 1, -1, -1))]
    return certified


def _rectangles(a):
    axis = abs(a).sum(1).argmax()
    boxes = []
    for block in np.split(a, 2, axis=1):
        y = _U @ block.T
        labels = y[:, axis] // 5
        boxes.append([(i, y[i].min(0), y[i].max(0))
                      for k in np.unique(labels) for i in [np.flatnonzero(labels == k)]])
    grid = np.zeros((16, 16), bool)
    for (i, low, high), (j, lo, hi) in product(*boxes):
        if (low + lo >= _lo).all() and (high + hi <= _hi).all():
            grid[np.ix_(i, j)] = True
    return grid.ravel()


def _variation(a):
    order = [0]
    while len(order) < 8:
        j = order[-1]
        order.append(min(sorted(set(range(8)) - set(order)), key=lambda i: abs(a[:, j] - a[:, i]).sum()))
    delta = np.diff(a[:, order], append=0, axis=1)
    width = np.arange(1, 9) % 2
    for k in range(4):
        for j in range(8):
            wider = width + 2 * _F[j]
            if wider[j] <= j + 1 and (abs(delta) @ wider <= _hi).all():
                width = wider
    if (abs(delta) @ width > _hi).any():
        return np.zeros(256, bool)
    return (abs(_S[:, order].cumsum(1)) <= width).all(1)


def _prototypes(a):
    basis = [np.zeros(8, int)]
    for _ in range(3):
        loss = abs(a[:, None] - basis).sum(2).min(1)
        row = a[loss.argmax()]
        basis.extend([row, -row])
    distance = abs(a[:, None] - basis).sum(2)
    approx = np.array(basis)[distance.argmin(1)]
    return (abs(_S @ approx.T + 1) + distance.min(1) <= 14).all(1)


def _residues(a):
    bound = abs(a).sum(1)
    modulus = 10 * np.maximum(1, np.gcd.reduce(abs(a), axis=1))
    residue = (_S @ (a % modulus[:, None]).T) % modulus
    top = bound - (bound - residue) % modulus
    bottom = -bound + (bound + residue) % modulus
    return ((top <= _hi) & (bottom >= _lo)).all(1)


def _energy(a):
    rows = np.unique(a, axis=0)
    q = _S @ (rows.T @ rows)
    energy = (q * _S).sum(1) + 2 * (_S @ rows.sum(0)) + len(rows)
    base = (rows.sum(1) + 1) % 2
    first = 16 - base
    return energy < base.sum() + (first**2 - base).min()


def _extension(a):
    for prefix in _U:
        state = [*prefix]
        for j in range(4, 8):
            def cost(t):
                z = a[:, :j + 1] @ (state + [t]) + 1
                return abs(z).max(), z @ z
            state.append(min((-1, 1), key=cost))
        yield np.array(state)


def _rounding(a):
    for objective in np.vstack((_H, -_H)):
        lp = linprog(objective, A_ub=np.vstack((a, -a)), b_ub=np.repeat([_hi, -_lo], len(a)),
                     bounds=(-1, 1), method='highs')
        if not lp.success:
            raise RuntimeError(lp.message)
        for threshold in np.unique(np.r_[lp.x, 0.]):
            yield np.where(lp.x >= threshold, 1, -1)


def _assignment(a):
    left = _U @ a[:, :4].T
    right = _U @ a[:, 4:].T
    rows, cols = linear_sum_assignment(left @ right.T)
    return np.hstack((_U[rows], _U[cols]))


def _families(a):
    seeds = _anchors(a)
    yield from _neighborhoods(a, seeds)
    yield _components(a)
    yield _rectangles(a)
    yield _variation(a)
    yield _prototypes(a)
    yield _residues(a)
    yield _energy(a)
    yield (abs(_S @ _H) @ abs(_H @ a.T) <= 8 * _hi).all(1)
    yield _points(a, _extension(a))
    yield _points(a, _rounding(a))
    yield _points(a, (np.sign(x + y + z) for x, y, z in combinations(seeds, 3)))
    yield _points(a, _assignment(a))


_methods = [
    ("Free coordinate faces", "worst unilateral increments", "one face can fix at most five stock signs to clear 1/40"),
    ("Hamming balls", "ordered positive increments", "small radii lose exponential mass"),
    ("Weighted flip budget", "largest normalized hit per sign", "different sites pay for each sign"),
    ("Johnson shells", "paired positive and negative order statistics", "many slices or anchors needed"),
    ("Locked sign groups", "greedy mergers of signed columns", "each merger halves the family size"),
    ("Signed column orbits", "exact proportionalities of unit magnitude", "distinct columns yield singleton orbits"),
    ("Disjoint zero sums", "cancelling sets of up to five signed columns", "many independent cancellations needed"),
    ("Conflict graph packing", "one harmful flip per oriented site", "dense sites make large cliques"),
    ("Monotone antipodal walks", "greedy unused-coordinate steps", "at most dimension plus one per walk"),
    ("Reciprocal block swaps", "two anchors and both cross residuals", "at most quadratically many outputs"),
    ("Block parity codes", "parity loss at extremal vertices", "one penalty per odd block"),
    ("Component products", "interaction graph of active rows", "large connected components"),
    ("Half image rectangles", "extrema in projection bins", "two exponential half tables"),
    ("Abel prefix bands", "column variation and parity of prefix sums", "even narrow bands can exhaust variation budget"),
    ("Row dictionary", "three prototypes and l1 errors", "far rows consume the entire margin"),
    ("Modular inner sets", "row gcd and feasible lifts", "wide rows admit unsafe lifts"),
    ("Energy ellipsoid", "Gram matrix and parity floor", "one site can consume nearly all excess energy"),
    ("Walsh envelope", "absolute transformed coefficients", "lost phase cancellations"),
    ("Online completion", "greedy extension of half signs", "one completion per prefix"),
    ("LP threshold sweep", "fractional optima rounded at shared thresholds", "at most linear yield per direction"),
    ("Median closure step", "triples of anchors", "majorities need fresh range checks"),
    ("Half image assignment", "minimum total squared response pairing", "one-to-one pairing loses half the exponent"),
]


def _main():
    assert np.array_equal(_index(_S), np.arange(256))
    counts = [[] for _ in _methods]
    panel = _panel()
    assert panel and len(counts) == 22
    for key, a in panel.items():
        families = list(_families(a))
        truth = _inside(_S @ a.T)
        for i, (values, mask) in enumerate(zip(counts, families, strict=True), 1):
            assert mask.shape == truth.shape and mask.dtype == bool
            assert not (mask & ~truth).any(), (key, i, _S[mask & ~truth])
            values.append(f"{mask.sum()}/{truth.sum()}")
    for i, ((name, data, limit), values) in enumerate(zip(_methods, counts, strict=True), 1):
        _record(f"a{i:02d}", name, data, "bound", ",".join(values), limit)


if __name__ == "__main__":
    _main()
