from rank import *

C, tariff, bands = json.loads(Path(os.environ["TARIFF"]).read_text())
copies = (5, 4, 5, 5)
digits = [[-8] * 7 + [-7], [-8, -8] + [0] * 6] + [[1] + [0] * 7] * 8
words = [sum(d * 16**k for k, d in enumerate(ds)) for ds in digits]
assert all(-Q // 2 <= x <= Q // 2 for x in words)
x = F()
v = bill = 0
for j, b in enumerate(bands):
    a = copies[b]
    data = [0] * a
    if j < 80:
        assert b == 0 and (3312 + 80 * 29 + j) % 512 == j
        data[0] = 224 * digits[j // 8][j % 8] ** 2
        x += H * F(pi(b, data[0] - 4816), den)
    v += min(sum(tariff[b][z] for z in data), a * tariff[b][sum(data) // a])
    bill += C[min(2850, (sum(data) + 60000 + 49) // 50)]
assert F(4, 5) < x < F(99, 100)
assert bill >= S and F(3, 5) * v <= S - GAP / 100
u = S - F(15037, 25000) * v
assert u > 0
w = F(1, 10000)
m = 1 + 4 * w
assert m < F(101, 100)
print("arbitrary array only, block 29 scalar values", words)
print("x", x, float(x), "V", v, "billed", bill, "U", u)
print("mixture average multiplier", m, "weighted multiplier", 5 * w * u / (w * u))
