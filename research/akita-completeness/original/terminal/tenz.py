from tentiles import F, Q, face, log2, main, strong, weak

assert __debug__
d = F(1, 2**24)
l = F(1, 2**12)
for r in range(6):
    for b in range(64):
        i = (r - 8 * b) % 3
        assert i + 5 < 8 and (512 * r + 8 * b + i) % 3 == 0
    for j in [0, 7]:
        B = [b for b in range(63) if (512 * r + 8 * b + j) % 3 == 0]
        assert len(B) == 21
        alt = {b: next(k for k in [b ^ 2, b ^ 4, b ^ 6] if (k - b) % 3 == 2) for b in B}
        seed = {8 * b + j: b for b in B}
        for v in range(7) if j == 7 else [0]:
            for b in B:
                for w in [8 * b + j, 8 * b + v, 8 * alt[b] + j, 8 * alt[b] + v]:
                    for z in seed:
                        if z <= w <= z + 2:
                            assert z == w == 8 * b + j

lowfactor = 9 * 21 * l**20
base = (12 * d**3 + 9 * d**4) ** 4 + 3 * (4 * d**3 + d**4) ** 4 + (d**2 + d**3) ** 8
base += 3 * (d**5 + d**6) ** 3 + 3 * d**16 + lowfactor
bad = F("2.02") * (base + 6 * d**31)
ordinary = F("2.02") * d**63
fallback = F("2.02") * d**31
joint = max(bad, strong)
single = max(weak, ordinary)
M0 = F(Q, Q - 2) ** 3
A = main + M0 * (F(6 * 8, Q * (Q - 2)) + F(15, Q**2))
assert A + F(8, Q - 2) * F(1, 2**64) + F(1, 2**192) < F(1, 2**188)
assert F(7, Q) + max(face, fallback) < F(1, 2**110)
discard = 4 * (joint * 2**64 + single * 2**192)
assert discard < F(1, 2**155)
print(
    [
        round(log2(x.denominator) - log2(x.numerator), 4)
        for x in (base, bad, ordinary, fallback, discard)
    ]
)
