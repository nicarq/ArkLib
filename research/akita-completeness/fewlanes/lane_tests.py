from itertools import combinations


def binary_rows(support):
    return [sum(1 << ((i - j) % 64) for j in support) for i in range(64)]


def independent(rows):
    pivots = {}
    for v in rows:
        while v:
            i = v.bit_length()
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
        if not v:
            return False
    return True


def free(support):
    rows = binary_rows(support)
    for subset in combinations(range(16), 4):
        chosen = [2 * k + i for k in subset for i in (0, 1, 32, 33)]
        check = [(1 << 64) - 1] + [1 << i for i in chosen] + [rows[i] for i in chosen]
        if not independent(check):
            return False
    return True


def examples():
    from os import environ
    from pathlib import Path
    from sys import path

    src = Path(environ.get("SRC", Path(__file__).resolve().parents[1])).resolve()
    path.insert(0, str(src / "fiveactive"))
    from witnesses import rank_test

    places = (14, 27, 50, 53)
    assert free(places) and not free((0,)) and not free((14,))
    template = [0] * 2048
    template[0] = 1
    for j in places:
        template[16 + 32 * j] = 1
    for d in range(16):
        if d:
            template[d + 32 * (d - 1)] = 1
        assert template[0::32] == [1] + [0] * 63
        assert template[16::32] == [int(j in places) for j in range(64)]
        assert rank_test([template]) == d
        assert sum(template) == 5 + d and set(template) == {0, 1}
        print("lane rank", d, "active coefficients", sum(template), "both-free")


if __name__ == "__main__":
    examples()
