from dualcert import F, Q, explow, rate

assert __debug__
assert 41 * Q < explow(F(4))
for mode in (False, True, 2):
    old_t, old_R = F(0), F(-4)
    fees = []
    for step in range(40, 121, 10):
        t, R = rate(step, mode)
        assert t > old_t
        fees.append(t * (603 + (R - old_R) / (t - old_t)))
        old_t, old_R = t, R
    print(mode, float(max(fees)), flush=True)
    assert max(fees) < (158, 159, 147)[mode]
