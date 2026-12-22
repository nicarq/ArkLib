from rank import *


def duplicate():
    vals = [[max(pi(b, x - 4816), 0) for x in range(14337)] for b in range(4)]
    for t in vals:
        assert min(a - 2 * b + c for a, b, c in zip(t, t[1:], t[2:])) >= 0
    g = [1]
    for j in range(32):
        g = grid(g, 1)
    for i in range(96):
        d = 95 - i
        if d <= 50:
            h = grid(g, 2 * (d + 1))
            assert sum(h) == 16 ** (128 - d) and len(h) == 14337
            costs = [
                ceil(
                    SEL
                    * F(2**32, Q) ** (128 - d)
                    * 8
                    * F(sum(n * z for n, z in zip(h, t)), sum(h) * den)
                )
                for t in vals
            ]
            raw = sum(n * max(costs[j] for j in group) for group, n in LAYOUT.items())
            cap = 1 + 5 * (slack + H * raw)
            print("variable", 128 - d, costs, raw, ceil(cap * 10**9), flush=True)
        if i < 95:
            g = grid(g, 2)


if __name__ == "__main__":
    duplicate()
