from fractions import Fraction

CUTS = {3 * i % 11 for i in range(9)}
ENDPOINTS = {0, 2}


def grids():
    assert CUTS == {0, 1, 2, 3, 4, 6, 7, 9, 10}
    phases = set()
    for block in range(23, 29):
        for band in range(4):
            base = 256 * (8 * block - 124) - 16768 + 64 * band
            reverse = band == 0
            phase = (base + 53 if reverse else -base - 8 * 256) % 11
            phases.add(phase)
            for x in range(64):
                known = [
                    j
                    for j in range(9)
                    if (base + 256 * j + (63 - x if reverse else x)) % 11
                    == (10 if reverse else 0)
                ]
                residue = (x - phase) % 11
                assert len(known) == int(residue in CUTS)
                if known:
                    assert (known[0] in (0, 8)) == (residue in ENDPOINTS)
                    assert (known[0] == (0 if reverse else 8)) == (residue == 0)
    assert phases == set(range(10))
    assert all(column % 11 in CUTS for column in range(9, 16))
    assert (16 % 11) not in CUTS
    assert (8 % 11) not in CUTS
    assert (63 - 8) % 11 == 0
    starts = [x for x in range(54) if (x + 2 - 8) % 11 < 6]
    assert len(starts) == 29


def best(phase, b, local):
    remember = 10 if b <= 4 else 2
    mask = (1 << remember) - 1
    states = {(0, 0, 0): 0}
    for x in range(64):
        residue = (x - phase) % 11
        cut = residue in CUTS
        possible = cut and (x <= 53 or residue == 0)
        endpoint = local and residue in ENDPOINTS
        previous = 1 if (residue - 1) % 11 in CUTS else 2
        following = {}
        for (prior, expense, marks), gains in states.items():
            required = bool(prior & previous) or (b <= 4 and prior.bit_count() > b)
            next_bits = (prior << 1) & mask
            if expense + required <= b + 1:
                key = (next_bits, expense + required, marks)
                following[key] = max(following.get(key, 0), gains)
            if possible and marks + endpoint <= 5:
                key = (next_bits | 1, expense, marks + endpoint)
                following[key] = max(following.get(key, 0), gains + 1)
        states = following
    return [
        max(g for (_, cost, _), g in states.items() if cost <= b + r - 1)
        for r in (1, 2)
    ]


def verify_prices():
    q = 2**32 - 99
    for sign in (1, -1):
        planes = list(range(88))[::sign]
        for d, a, threshold in [(1, 5, 194), (2, 2, 73)]:
            read = {i // 11 for i in planes[: 8 * d]}
            fresh = [i for i in planes[8 * d : 8 * d + 8] if i // 11 not in read]
            assert len(fresh) == a
            assert len({i // 11 for i in fresh}) == 1
            groups = read | {fresh[0] // 11}
            assert len({j % 4 for j in groups}) == len(groups)
            assert 8 ** (256 * a) * Fraction(8**3, q) ** threshold < Fraction(1, 2**137)
            assert Fraction(8 ** (11 - a), q) ** (257 - threshold) < Fraction(1, 2**137)
    outside = 24 * 4 * 512**2 * 4 * 2 * 512 * 11 * 8
    assert Fraction(251 * outside, 250 * 2**137) < Fraction(1, 2**92)
    tests = 36 * 512 * 4 * 128 * 2 * 64 * 512 * 11 * 8
    assert Fraction(251 * tests, 250 * 2**137) < Fraction(1, 2**90)


def main():
    grids()
    verify_prices()
    compared = 0
    tight = []
    for b in range(1, 9):
        for local in (False, True):
            if local and b == 1:
                continue
            scores = [best(phase, b, local and b >= 5) for phase in range(11)]
            for r in (1, 2):
                if b < r + local:
                    continue
                limit = max(score[r - 1] for score in scores)
                J = b + r - 1
                proved = b * J + 1 if b <= 4 else 4 * J + 5 if local else 15 + 3 * J
                needed = 7 * b - 4 * local - r + 1
                assert limit <= proved < needed
                if limit + 1 == needed:
                    tight.append((b, r, local, limit))
                compared += 1
                print(b, r, int(local), limit, proved, needed)
    assert compared == 28
    assert tight == [(5, 2, False, 33)]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    main()
