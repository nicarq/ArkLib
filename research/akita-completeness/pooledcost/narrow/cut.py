from rank import *

L = F(200, 199) * S / GAP


def offer(base, allowance, selector):
    k = min(5, 1 + (base + allowance - P) / C)
    room = (F(4, 1000) - base - allowance) / L
    print(
        "budget ppb",
        int(base * 10**9),
        int(allowance * 10**9),
        "multiplier ppb",
        ceil(10**9 * k),
        "largest uniform cutoff ppb",
        int(10**9 * room / k),
    )
    for t in [0, 10000, 20000, 30000, 35000, 38000]:
        raw = (room - F(t, 10**9) * k) / (5 * selector)
        if raw >= 0:
            print("cut ppb, tail mean ppb", t, int(raw * 10**9))


if __name__ == "__main__":
    print("p c lambda", float(P), float(C), float(L))
    for base in [3899691, 3899826]:
        for s in [F(1003291, 10**6), SEL]:
            print("selection", s)
            offer(F(base, 10**9), 0, s)
