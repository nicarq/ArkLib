from itertools import combinations

from layout import component_rows, grouped, interpolate, rank, t_support, validate


def possible(columns, rows):
    active, bands = component_rows(columns, rows)
    flat = [sum(b,()) for b in bands]
    blocked = active | set.union(*(t_support(j) for j in active))

    def clean(i):
        return all(p//8 not in blocked for p in range(11*i,11*i+11))

    targets = {a:[i for i in range(466) if 512*a+224 <= 11*i and 11*i+10 < 512*a+288 and clean(i)]
               for a in range(1,10)}
    eligible = [a for a in targets if len(targets[a]) == 5]
    assert eligible == [1,2,3,4,6,7,8,9]
    for group in combinations(eligible,5):
        helpers = [j for j in range(465) if 11*j//512 in group and 288 <= 11*j%512 <= 501 and clean(j)]
        for c in range(8):
            given = [flat[j//8] for j in helpers if j%8 == c]
            required = [flat[i//8] for a in group for i in targets[a] if i%8 == c]
            if rank(given) != rank(given+required):
                break
        else:
            yield group


def report():
    for n, size, expected in [(7,8,56), (8,9,56), (9,10,29), (11,11,4), (13,12,0)]:
        columns, rows = grouped(n)
        _, bands = component_rows(columns, rows)
        assert rank([sum(b,()) for b in bands[:58]]) == size
        assert len(set(row for b in bands[58:] for row in b)) == 1
        seeds = list(possible(columns, rows))
        assert len(seeds) == expected
        winners = []
        for group in seeds:
            plan = interpolate(columns, rows, 38, first=group)
            if len(plan) == 10:
                validate(columns, rows, 38, plan, first=group)
                winners.append(group)
        print("span",size,"of 56 groups",len(seeds),"start",len(winners),"finish",winners[:1])
        if seeds:
            assert winners


if __name__ == "__main__":
    report()
