from collections import Counter, defaultdict

assert __debug__
q = 2**32 - 99


def rank(rows):
    pivots = {}
    for a in rows:
        a = list(a)
        for j, v in enumerate(a):
            if not v:
                continue
            if j not in pivots:
                pivots[j] = [z * pow(v, -1, q) % q for z in a]
                break
            a[:] = [(x - v * y) % q for x, y in zip(a, pivots[j], strict=True)]
    return len(pivots)


def examples(r):
    c = sorted({j // 3 for j in range(64 * r, 64 * r + 64)})
    f = [i for i in c if all((3 * i + j) // 64 == r for j in range(3))]
    b = f[:4] + f[-4:]
    T = defaultdict(Counter)
    Y = defaultdict(Counter)
    for t in range(110):
        for col in c:
            start = 256 * t + col - 16768
            if not 0 <= start < 11264:
                continue
            for i in range(8):
                k = (8 * start + i) // 11
                (T if col in b else Y)[k // 8][k % 8] += 1
    other = set(Y) - set(T)

    assert len(T) == 112 and len([g for g in other if len(Y[g]) == 8]) == 12
    for weighted in [False, True]:
        spent = defect = 0
        for k in range(8):

            def row(g, T=T, weighted=weighted):
                return [
                    int(j in T[g]) * (1 + weighted * ((g + 2 * j) ** 3 % 7))
                    for j in range(8)
                ]

            blind = [row(g) for g in T if k not in T[g] and k not in Y[g]]
            whole = [g for g in T if T[g][k] == 11]
            span = blind + [row(g) for g in whole]
            total = rank(span)
            held = [g for g in T if k in T[g] and rank(span + [row(g)]) > total]
            spent += sum(T[g][k] - 1 for g in held)
            defect += total - rank(blind)
            for _ in range(2):
                pivots = blind[:]
                for g in whole[:]:
                    if rank(pivots + [row(g)]) > rank(pivots):
                        pivots.append(row(g))
                        whole.remove(g)
                assert rank(pivots) == total
        assert (spent, defect) == ((0, 13) if weighted else (288, 8))
        c = 64 * (spent + 20 * defect)
        p = 44 * (4096 - 1968) - 21504 - c
        print(weighted, spent, defect, c, (311 * p - 13 * min(p, 46080)) // 4400)
        assert 311 * p - 13 * min(p, 46080) >= 2728 * 4400

        k = 44 * (4096 - 1536) - 21504 - c
        assert 311 * k - 13 * min(k, 46080) >= (4776 if weighted else 2756) * 4400


examples(0)
