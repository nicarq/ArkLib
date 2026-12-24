import random, statistics, sys
random.seed(1)
def digits(x, b, depth):
    out = []
    for _ in range(depth):
        d = ((x + b // 2) % b) - b // 2
        out.append(d); x = (x - d) // b
    assert x == 0, "not representable"
    return out
def energy(v, b, depth):
    return sum(sum(d * d for d in digits(x, b, depth)) for x in v)
def run(b, depth, N, kind, trials=40):
    Bp = b ** (depth - 1)
    side = int(N ** 0.5)
    res = {k: [] for k in ("none", "scalar", "tensor2", "indep")}
    for _ in range(trials):
        if kind == "half":      # z in (b/2)Z, parity random
            z = [(b // 2) * round(random.gauss(0, 6)) for _ in range(N)]
        elif kind == "halfodd": # z = b/2 mod b always
            z = [(b // 2) * (2 * round(random.gauss(0, 3)) + 1) for _ in range(N)]
        elif kind == "generic":
            z = [round(random.gauss(0, 3 * b)) for _ in range(N)]
        elif kind == "zero":
            z = [0] * N
        res["none"].append(energy(z, b, depth) / N)
        a = random.randrange(-Bp // 2, Bp // 2)
        res["scalar"].append(energy([x + a for x in z], b, depth) / N)
        t1 = [random.randrange(-Bp // 2, Bp // 2) for _ in range(side)]
        t2 = [random.randrange(-Bp // 2, Bp // 2) for _ in range(side)]
        res["tensor2"].append(energy([x + t1[i // side] + t2[i % side] for i, x in enumerate(z)], b, depth) / N)
        res["indep"].append(energy([x + random.randrange(-Bp // 2, Bp // 2) for x in z], b, depth) / N)
    zz = statistics.mean(x * x for x in z)
    low = (depth - 1) * (b * b + 2) / 12
    print(f"b={b} depth={depth} N={N} input={kind}  uniform low-digit mean={low:.1f}  E z^2/Bp^2={zz/Bp/Bp:.2f}")
    for k, v in res.items():
        print(f"   {k:8s} mean={statistics.mean(v):9.2f}  sd={statistics.pstdev(v):8.3f}  max={max(v):9.2f}")
for kind in ("generic", "half", "halfodd", "zero"):
    run(64, 3, 4096, kind)
run(32, 3, 16384, "halfodd", trials=20)
