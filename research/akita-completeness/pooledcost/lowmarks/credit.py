from marks import floor_gain


def solve(comp, sp):
    out = {(0, 0, 0): 0}
    for lane in range(12):
        nxt = out.copy()
        for (d, p, m), score in out.items():

            def add(x, y, z, v, nxt=nxt, score=score):
                key = x, y, z
                if x >= 40 or y >= 10 or z >= 8:
                    return
                nxt[key] = max(nxt.get(key, 0), score + v)

            weight = 2 if lane < 8 else 1
            add(d, p + 1, m, weight * sp)
            add(d, p, m + 1, weight * sp)
            for i, val in enumerate(comp[1:], 1):
                count = i if lane < 8 else (i + 1) // 2
                for j in range(count + 1 if lane >= 4 else 1):
                    add(d + count - j, p, m + j, weight * val)
        out = nxt
    return out


def verify_gain(comp, sp):
    out = solve(comp, sp)
    assert max(sp, *comp) <= min(floor_gain(40), floor_gain(0, 10), floor_gain(0, 0, 8))
    print("checking", len(out), flush=True)
    bad = []
    for (d, p, m), x in out.items():
        z = floor_gain(d, p, m)
        if 20 * z < x:
            bad.append((x - 20 * z, d, p, m, z, x))
    print("bad", len(bad), sorted(bad, reverse=True)[:10], flush=True)
    return bad


if __name__ == "__main__":
    a = [0, 3609, 4973, 5872, 6500, 6500, 6500, 6500, 6500]
    assert not verify_gain(a, 6500)
