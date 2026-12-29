from dirclip import MAX_RADIUS, RAD, F, envelope, radical, terms, up
from theta4 import bounds, levels, millions

for x, (k, v, _), f in zip(levels, bounds, millions, strict=True):
    a, b = terms(k, v, f * 10**6)
    H2 = a[0] * RAD**2 + a[1]
    H4 = (b[0][1] * RAD + b[0][2]) ** 4
    eta = up(radical(H4 / H2), 100)
    out = []
    for limit in (F(".96"), MAX_RADIUS):
        out.extend(envelope(k, v, f * 10**6, limit, eta))
    print(x, float(eta), *map(float, out), flush=True)
