from functools import cache

from ntilt import COUNT, bits, price


@cache
def graded(idx, s, n, i, row, b):
    ks = (
        (1, 2, 3, 4, 6, 8, 10, 12, 16, 20, 24)
        if row
        else (1, 4, 8, 12, 16, 20, 24, 32, 48, 64)
    )
    return min(price(idx, s, n, i, row, b, k) for k in ks)


def table(idx, s, n, b):
    vals = [
        sum(graded(idx, s, n, i, row, b) for row in (0, 23, 29))
        for i in range(6 if n else 1)
    ]
    return bits(max(vals)), bits(sum(x * y for x, y in zip(vals, COUNT))) if n else None


if __name__ == "__main__":
    for idx, s, n in [(1, 100, 12000), (1, 100, 0), (1, 100, 10000), (1, 150, 12000)]:
        for b in (15, 30, 50, 100):
            print(idx, s, n, b, *table(idx, s, n, b), flush=True)
