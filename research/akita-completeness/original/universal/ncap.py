from nquart import LN, D, caps, groups, log, whole

for n in (26000, 27000, 28000, 33000):
    z = sum(groups[k] * whole(n, k) for k in groups) + D(512) / 2**168
    print(n, int(-100 * log(z) / LN) - 1, flush=True)
    caps.cache_clear()
