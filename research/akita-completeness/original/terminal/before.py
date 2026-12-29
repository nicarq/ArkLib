from center import B, F, G, char, charge, groups

assert __debug__
assert min(sum(g[-1] < 10 and len(g) == 8 for g in groups(c)) for c in range(11)) >= 11
w = (
    list(map(F, [".584", ".116", ".0077", ".000172", ".0000013"]))
    + [F(".000000003")] * 123
)
for k, t in enumerate(w, 1):
    assert char(k) ** 341 <= t
v = F((64 + 10 + 9) * 44 * 31, 4)


def fee(*a):
    return charge(*a, powers=w, raw=v)


costs = [fee(1, 1, 1), fee(1, 1, 0) + fee(0, 0, 1), fee(1, 0, 0) + fee(0, 1, 1)]
print(*map(float, costs))
assert max(costs) < 103
scale = F(62 * 103, 64**2 * 16)
op = scale * 22 * 16 * 128 * B
tr = scale * 252 * 16 * 224 * B
print(float(op), float(tr))
for a in [1, 2, 3, 4, 6, 8]:
    t = a * G
    den = 1 - 2 * t * op
    print(a, float(t * tr / den), float(t * tr * 22 / 21 / den), float(t / den))
assert op < F(".007723") and tr < F(".154805")
for a, b, c, e in [
    (1, ".187", "1.204", ".196"),
    (2, ".380", "2.452", ".398"),
    (3, ".581", "3.749", ".608"),
    (4, ".790", "5.097", ".827"),
    (6, "1.233", "7.959", "1.291"),
    (8, "1.713", "11.066", "1.795"),
]:
    t = a * G
    den = 1 - 2 * t * op
    assert den > 0 and t * tr / den <= F(b) and t / den <= F(c)
    assert t * tr * 22 / 21 / den <= F(e)
