from collections import Counter

from groups import coarse, start


def ranges():
    for n, e in ((8, 1), (8, 2), (9, 2)):
        h = n - e
        for a in range(2, h - 2):
            for m in range(a + 1, h):
                if n == 8 or a == 2 or m > a + 1:
                    yield n, e, a, m


def search():
    totals = Counter()
    for n, e, a, m in ranges():
        counts = Counter()
        for case, bases in coarse(n, e, a, m):
            counts["profiles"] += 1
            if not start(case, bases):
                continue
            counts["maximum"] += 1
            for r in range(2, a):
                counts["trials"] += 1
                if start(case, case.bases(r)):
                    raise AssertionError((n, e, a, m, case.pos, r))
        totals.update(counts)
        print(n, e, a, m, dict(counts))
    assert totals == Counter(profiles=11487, maximum=631, trials=337)
    print("smaller rank extensions", 0, "among", totals["trials"], "trials")


if __name__ == "__main__":
    assert 6 * 4 * 512 * 4 * 9 * 128 * 3 * 128 < 2**36
    assert 6 * 4 * 512 * 5**9 * 9 * 4 * 128 * 128 < 2**54
    search()
