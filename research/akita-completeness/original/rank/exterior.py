from fractions import Fraction as F

assert __debug__
Z = 6
prefix = 1808
tail = prefix - 3 * 512
start = 10 * 512 - 3312
assert tail == 272 and start == prefix
assert 11 * 512 - 3312 == 2320
assert list(range(start + tail, 2320)) == list(range(2080, 2320))
assert 9 * 512 - 3312 == 1296 and 10 * 512 - 3312 == 1808
assert 2400 - 2320 == 80


def pay(d, loss, dual):
    assert 4 * (d - loss) - 32 * dual >= 256


pay(18 * 64, 0, 128)
pay(97 * 64, 0, 128 * 6)
pay(49 * 64, 0, 4 * 64 + 128)
pay(49 * 128, 0, 4 * 128 + 128)
pay(18 * 64, 0, 128)
pay(45 * 64, 6 * 128, 4 * 64)
pay(45 * 128, 6 * 128, 4 * 128)
pay(91 * 64, 10 * 128 + 3 * 5 * 128, 5 * 64)
pay(66 * 128, 10 * 128 + 3 * 5 * 128, 5 * 128)
pay(18 * 64, 0, 128)
assert start + 80 < 2080
assert 64 < 2400 - (start + 512)
assert 3 * 512 + 80 < 1792 <= prefix
assert 84 + 77 <= 168
budget = 4096 - prefix - 110 * 16 - 90 - 16 - 16 - 4 - 5 * Z
print("intermediate budget", budget)
for slots in [97, 49 * 4, 18, 45 * 4 + 80, 91 * 5 * F(1, 2), 66 * 5]:
    assert slots < budget
    print("projection", slots, "budget margin", budget - slots)
assert (
    2 * (2 + 5 + 3 + 4 * 3 + 1 + 3 * 6 * 3 + 1 + 7 * 3 * 3 + 7 * 3 + 2 * 3 + 8 * 3 * 3)
    + 4096 * 2 * (28 + 32)
    < 2**20
)
