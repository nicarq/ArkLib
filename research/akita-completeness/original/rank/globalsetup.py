assert __debug__
from wide import U

Z = [
    304,
    305,
    306,
    307,
    308,
    240,
    310,
    311,
    313,
    314,
    243,
    246,
    316,
    317,
    272,
    273,
    274,
    249,
    275,
    276,
    277,
    278,
    279,
    280,
    281,
    282,
    283,
    284,
    285,
    250,
    253,
    80,
    81,
    82,
    83,
    84,
    85,
    86,
    87,
    88,
    89,
    90,
    91,
    92,
    93,
]
W = {1, 5, 15, 17, 19, 23}


def assigned(i):
    j = Z[i]
    if i >= 36:
        return [j % 3, j % 3 + 3]
    b = Z[i] % 3
    return [b + 3 * int(any(j % 3 == b for j in Z[i // 6 * 6 : i]))]


C = {(b * 512 + j) // 3 // 16 for i, j in enumerate(Z) for b in assigned(i)}
Q = (
    U
    - {32 * a + j for a in range(2, 8) for j in W}
    - {64 * a + c for a in range(1, 4) for c in C}
)
if __name__ == "__main__":
    print(sorted(C), sorted(Q), len(Q))
    for i, j in enumerate(Z):
        if i == 36:
            break
        assert len(assigned(i)) == 1
        if i % 6 == 5:
            assert sorted(s for k in range(i - 5, i + 1) for s in assigned(k)) == list(
                range(6)
            )
    for a in range(1, 4):
        print(a, sorted(j % 64 for j in Q if j // 64 == a))
