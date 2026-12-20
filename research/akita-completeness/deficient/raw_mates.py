def mate(j):
    return j ^ 64


if __name__ == "__main__":
    from sys import stdin

    q = 2**32 - 99
    for sign in (983270775, -983270775):
        assert sign**2 % q == q - 1
        columns = []
        for j in range(128):
            v = tuple(map(int, next(stdin).split()))
            assert len(v) == 64
            columns.append(v)
        for j in range(64):
            expected = tuple(sign * x % q for x in columns[j])
            actual = [k for k in range(64, 128) if columns[k] == expected]
            assert actual == [mate(j)]
            assert mate(actual[0]) == j
        for j in range(128):
            for k in range(16):
                first = columns[j][k]
                assert first == ((1 if j < 64 else sign) * (j % 64 == 4 * k)) % q
                for d in (1, 2, 3):
                    p = columns[j][k + 16 * d]
                    r = columns[j][k + 16 * (4 - d)]
                    recovered = (p + sign * r) % q
                    expected = 2 * (1 if j < 64 else sign) * (j % 64 == 4 * k + d)
                    assert recovered == expected % q
        print(
            "sign",
            sign,
            "128 pack columns, raw mates and inverse three-coordinate map verified",
        )
    assert next(stdin, None) is None
    for j in range(1024):
        for d in range(8):
            assert mate(j + 256 * d) == mate(j) + 256 * d
    print("1024 octet mates agree on all eight planes")
