# Low-digit offset for an integer response at depth 2: z+u = d0 + b*top.
# Claim per coefficient: E[d0^2] = (b^2+2)/12 exactly, E[top^2] <= z^2/b^2 + 1/4 + K/12.
import random, statistics
random.seed(2)
def split(x, b):
    d = ((x + b // 2) % b) - b // 2
    return d, (x - d) // b
def run(b, N, kind, K, trials=60):
    side = round(N ** (1 / K))
    assert side ** K == N
    lows, tops, raws, bounds = [], [], [], []
    for _ in range(trials):
        if kind == "half":      z = [(b // 2) * round(random.gauss(0, 12)) for _ in range(N)]
        elif kind == "halfodd": z = [(b // 2) * (2 * round(random.gauss(0, 6)) + 1) for _ in range(N)]
        elif kind == "generic": z = [round(random.gauss(0, 6 * b)) for _ in range(N)]
        elif kind == "zero":    z = [0] * N
        raw = [split(x, b) for x in z]
        raws.append(sum(d * d + t * t for d, t in raw) / N)
        tabs = [[random.randrange(-b // 2, b // 2) for _ in range(side)] for _ in range(K)]
        lo = hi = 0
        for i, x in enumerate(z):
            u, j = 0, i
            for k in range(K):
                u += tabs[k][j % side]; j //= side
            d, t = split(x + u, b)
            lo += d * d; hi += t * t
        lows.append(lo / N); tops.append(hi / N)
        bounds.append(sum(x * x for x in z) / N / b / b + 0.25 + K / 12)
    print(f"b={b} N={N} K={K} {kind:8s} raw={statistics.mean(raws):8.2f} | low mean={statistics.mean(lows):7.2f} sd={statistics.pstdev(lows):5.2f} (exact {(b*b+2)/12:.2f})"
          f" | top mean={statistics.mean(tops):7.3f} bound={statistics.mean(bounds):7.3f} ok={all(t <= bd + 0.05 for t, bd in zip(tops, bounds))}")
for b in (32, 64):
    for kind in ("generic", "half", "halfodd", "zero"):
        run(b, 16384, kind, 2)
run(64, 32768, "halfodd", 3)
