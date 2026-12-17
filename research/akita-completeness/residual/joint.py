from hashlib import shake_256
from pathlib import Path
import sys

BASE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(BASE/"strips"))
from layout import Q, addresses, component_rows, expansion, grouped, rank, t_support, words
from groups import possible

FIRST = (1,2,3,4,6,7,8,9)


def full(columns):
    def cell(i, j):
        value = int.from_bytes(shake_256(f"{i}/{j}".encode()).digest(4),"little")
        n = 3 if j%5 == 4 else 11
        sign = 1 if value%2 else -1
        return sign * (61+value//2%3 if j==38 else 1+value//2%n)
    return [[cell(i,j) for j in columns] for i in range(1024)]


def example(case):
    if case == "twelve":
        return grouped(13)
    assert case in ("seven", "nine", "ten", "eleven")
    columns = [38, *[61,86,128,171][:{"seven":0, "nine":2, "ten":3,"eleven":4}[case]], *range(228,234)]
    return columns, full(columns)


def opening_rows(columns, rows):
    pages = sorted({k//5 for k in columns})
    return [tuple(sum(x*128**(k%5) for k,x in zip(columns,row,strict=True) if k//5 == p)%Q
                  for p in pages) for row in rows]


def eligible(columns, rows, k, outside=False):
    active, bands = component_rows(columns, rows)
    assert k in active and 6*k+5 < 256
    assert outside or all(p%256 not in range(6*k,6*k+6) for j in active for p in range(6*j,6*j+6)
               if 256 <= p < 1280)
    return active | set.union(*(t_support(j) for j in active)), bands


def basis_indices(indices, vectors):
    pivots = {}
    keep = []
    for i in indices:
        v = list(vectors[i])
        for j in sorted(pivots):
            if v[j]:
                a = v[j]
                v = [(x-a*y)%Q for x,y in zip(v,pivots[j],strict=True)]
        if any(v):
            j = next(h for h,x in enumerate(v) if x)
            scale = pow(v[j], -1, Q)
            pivots[j] = [scale*x%Q for x in v]
            keep.append(i)
    return keep


def search(columns, rows, k=38, outside_only=False):
    blocked, bands = eligible(columns,rows,k,outside_only)
    opening = opening_rows(columns,rows)
    vectors = [sum(bands[i//8],())+e for i,e in enumerate(opening)]
    selected = {}
    ranks = []
    for c in range(8):
        late = [j for j in range(472+c,1024,8) if addresses(j).isdisjoint(blocked)]
        extra = [j for j in range(c,5120//11,8)
                 if 11*j//512 in FIRST and 288 <= 11*j%512 <= 501 and addresses(j).isdisjoint(blocked)]
        basis = basis_indices(late, vectors)
        total = basis if outside_only else basis_indices(basis+extra, vectors)
        ranks.append((len(basis),len(total)))
        selected[c] = {j:vectors[j] for j in total}
    plan = {}
    for a in [*FIRST,5,0]:
        start = 512*a+224
        need = 1 if outside_only or a not in FIRST else 5
        items = {}
        for i in range((start+10)//11,(start+64)//11):
            if 11*i < 256 or not addresses(i).isdisjoint(blocked):
                continue
            weights = expansion(vectors[i],selected[i%8])
            if weights is not None:
                items[i] = weights
            if len(items)==need:
                plan[a] = items
                break
    return plan, ranks


def validate(columns, rows, k, plan, outside_only=False):
    active, _ = component_rows(columns, rows)
    assert k in active and 6*k+5 < 256 and set(plan)==set(range(10))
    avoid = set(active)
    for j in active:
        for p in range(6*j,6*j+6):
            if 256 <= p < 1280 and not outside_only:
                assert not 6*k <= p%256 < 6*k+6
            if p < 1280:
                avoid.add(p%256)
    for a, items in plan.items():
        assert len(items) >= (1 if outside_only or a not in FIRST else 5)
        for i, weights in items.items():
            assert 11*i//512==a and 224 <= 11*i%512 <= 277 and 11*i>=256
            for j in [i,*weights]:
                assert 0<=j<1024 and i%8==j%8
                for p in range(11*j,11*j+11):
                    assert p//8 not in avoid
                    if i!=j and p<5120:
                        assert not outside_only and p//512 in FIRST and p%512>=288
            for b in range(8):
                for n,x in enumerate(rows[128*b+i//8]):
                    assert (x-sum(w*rows[128*b+j//8][n] for j,w in weights.items()))%Q==0
            delta = [x-sum(w*rows[j][n] for j,w in weights.items()) for n,x in enumerate(rows[i])]
            digits = dict(zip(columns,delta,strict=True))
            for page in {k//5 for k in columns}:
                x = 0
                for p in reversed(range(5)):
                    x = 128*x+digits.get(5*page+p,0)
                assert x%Q==0


def report():
    from copy import deepcopy
    for name in ["twelve","seven","nine","ten","eleven"]:
        columns, rows = example(name)
        words(columns,rows)
        outside = name=="seven"
        plan,ranks = search(columns,rows,outside_only=outside)
        print(name, "row rank",rank(rows),"helper ranks",ranks,"outputs",len(plan))
        if name=="eleven":
            assert len(plan)<10
            continue
        validate(columns,rows,38,plan,outside)
        if name=="twelve":
            assert not list(possible(columns,rows))
            tail = [rows[i] for i in range(472,1024,8)]
            diffs = [tuple((x-y)%Q for x,y in zip(v,tail[0],strict=True)) for v in tail]
            assert rank(diffs)==rank(diffs+rows)==8
            print("first residue tail differences span all root rows")
        else:
            assert all(r[1]==len(columns)*8+len({k//5 for k in columns}) for r in ranks)
            assert all(rank([rows[128*b+s] for b in range(8)])==min(8,len(columns)) for s in range(128))
        print("targets",sum(map(len,plan.values())),"late helpers used",
              sum(j>=472 for row in plan.values() for w in row.values() for j in w))
        for fault in range(3):
            bad=deepcopy(plan)
            i=min(bad[1])
            w=bad[1][i]
            if fault==0:
                j=next(iter(w))
                w[j]+=1
            elif fault==1:
                j=next(iter(w))
                w[j+1]=w.pop(j)
            else:
                del bad[1][i]
            try:
                validate(columns,rows,38,bad,outside)
            except AssertionError:
                continue
            raise AssertionError(fault)
    print("wrong weights, wrong offsets and missing chunks rejected")


if __name__=="__main__":
    report()
