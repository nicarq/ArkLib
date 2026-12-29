assert __debug__
a, m = 6651, 300
assert 8 * 69 - 2 * a // 256 >= m


def surplus(t, meet):
    rank = (
        115 * t
        - m
        - (a if t >= 128 else ((a - 2176) * t // 128 + 2176 if meet else a * t // 128))
    )
    return 2 * rank - 32 * (2 * t - 1 - 64 * meet) - 1088 - 64


left = min(
    (surplus(t, j), t, j) for t in range(40, 2049) for j in range(1 + (64 <= t < 128))
)
interior = 2 * (113 * 1024 - a - m) - 32 * 1024 - 1088 - 64
print(left, interior)
assert left[0] >= 720 and interior >= 720


def raw(r):
    return (
        4 * (220 if r == 1 else 208 * r - (10746 * r // 128 if r < 64 else 8698))
        - 128 * r
    )


print(min((raw(r), r) for r in range(1, 257)))
assert min(raw(r) for r in range(1, 257)) - 14 >= 722
