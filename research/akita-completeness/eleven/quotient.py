from audit import Q, Space, addresses, incidence


def probe(g, s, v, n):
    terms = [(0, 1), (s, -1)]
    if v:
        terms.extend([(v, -1), (s+v, 1)])
    rows = []
    for k in range(1, 11):
        row = {}
        for offset, sign in terms:
            for step, weight in ((16*k, sign), (0, -sign)):
                i = n + (g + step + offset) % 176
                row[i] = (row.get(i, 0) + weight) % Q
        rows.append({i: val for i, val in row.items() if val})
    return rows


def shorten(a, n):
    j, t = addresses(a)
    def nuisance(x):
        return {x%n: 1, n+x%16: 1, n+16+x%22: 1}
    assert not Space(nuisance(x) for x in j).extra(nuisance(x) for x in t)
    space = Space(incidence(x, n, 176) for x in j)
    target = [incidence(x, n, 176) for x in t]
    steps = []
    candidates = [(g, s, v) for v in (0, n) for g in range(16) for s in range(22, 176, 22)]
    while space.extra(target) > 3:
        for g, s, v in candidates:
            rows = probe(g, s, v, n)
            delta = space.extra(rows)
            if 0 < delta <= 3:
                space.extend(rows)
                steps.append(f"{g},{s},{v},{delta}")
                break
        else:
            raise ValueError((a, n, space.extra(target)))
    return steps


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    assert 88**2 * 14**2 <= 80 * 18973
    assert 18973**40 < Q**20
    for d in range(1, 11):
        for a in range(4):
            print(d, a, " ".join(shorten(a, 6*d)) or "-")
