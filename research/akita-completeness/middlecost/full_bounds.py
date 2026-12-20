from book import F, charge

for a in (0, 2):
    for proj in (False, True):
        print("13 joint blocks, low count, projected", a, proj, flush=True)
        for d in (0, 300, 600, 700, 800, 900, 1000, 1100, 1200):
            line = []
            for t in (4, 6, 8, 9, 10):
                z = charge(13, 1, d, F(t, 10), a, proj, F(1, 2**100))
                line.append(z[0] if z else "-")
            print("guard, fees at .4 .6 .8 .9 1", d, *line, flush=True)
