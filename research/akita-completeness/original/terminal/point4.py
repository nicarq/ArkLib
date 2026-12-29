from aggregate import F, Q, expower, run

assert __debug__
for sts, r in [((40,), "64.25"), ((40, 60), "86.53"), ((40, 60, 80), "96.99")]:
    assert run(sts, "worst") * 4096 * expower(F(r)) < Q**2
