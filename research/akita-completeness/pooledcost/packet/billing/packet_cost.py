import json
import subprocess
from pathlib import Path

from certify_low import D, S, W, apply, levels, load, policies, prepare
from phasegrid import up
from sectors_ext import make


def tag(menu):
    with open("tagged.out") as f, open("low.out", "w") as g:
        for ab, w in menu.items():
            l = len(levels(*ab))
            for _ in w:
                a, b, *row = map(int, next(f).split())
                assert (a, b) == ab and len(row) == 25 * l
                print(a, b, *(max(row[j::l]) for j in range(l)), file=g)
        assert not f.read()
    with open("tagged.out") as f, open("packets.out", "w") as g:
        subprocess.run(["./hull"], stdin=f, stdout=g, check=True)


def improve(menu, old, entries):
    out = [[n, j, dict(row), dict(row)] for n, j, row in entries]
    with open("packets.out") as f:
        for ab, pol in menu.items():
            for (t, m, z, b0), (t0, m0, orig) in zip(pol, old[ab], strict=True):
                assert t == t0
                a, b, *w = map(int, next(f).split())
                assert (a, b) == ab and len(w) == 8385
                for n, j, prior, final in out:
                    if any(p not in prior for p, c in m0):
                        continue
                    if n + b * j == 0:
                        continue
                    k = (259 - n) * n // 2 + j
                    u = b0 + w[k]
                    assert u <= orig[n + b * j]
                    v = up(u * S + D * sum(c * prior[p] for p, c in m0), W * D)
                    assert v >= 0
                    final[t] = min(final.get(t, S * (64 - t)), v)
        assert not f.read()
    return [[n, j, sorted(z.items())] for n, j, q, z in out]


if __name__ == "__main__":
    menu = policies()
    prepare(menu)
    tag(menu)
    orig = load(menu)
    prior, rows = make(1)
    answer = improve(menu, orig, rows)
    old = apply(orig, rows, False)
    Path("low-fine.json").write_text(json.dumps(apply(orig, prior, True)))
    cnt = 0
    for (n, j, q), (m, k, z) in zip(answer, old, strict=True):
        assert (n, j) == (m, k)
        for (t, v), (u, w) in zip(q, z, strict=True):
            assert t == u and v <= w
            cnt += v < w
            if n == 64 and j in (8, 16, 24, 32, 40) and t in (36, 41, 45, 49, 53):
                print(n, j, t, v, w)
    print("improved", cnt)
    Path("low-sectors.json").write_text(json.dumps(answer))
