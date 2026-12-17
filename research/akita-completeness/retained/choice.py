from charges import BASE,IMAGE,LOW,kind
from results import segments

def tile(b):
    return ((3312+80*b)//16)%32

def raw_columns(v,counts):
    cells = v.copy()
    for r,g in segments():
        if counts[r]>=2:
            for i in g:
                cells[3*i] = LOW
    cells[5712:5904] = [224]*192
    return [sum(cells[j::512])-BASE[kind(j)] for j in range(512)]

def direct(start,deltas,selected):
    p = start.copy()
    for b in selected:
        for i,x in enumerate(deltas[b]):
            p[(3312+80*b+i)%512] += x
    return sum((5 if j<240 else 2)*max(0,x)**2 for j,x in enumerate(p))

def cheapest(start,deltas):
    by_tile = {tile(b):b for b in deltas}
    assert len(by_tile)==len(deltas)
    cost = []
    for t in range(32):
        row = []
        for mask in range(32):
            values = start[16*t:16*t+16]
            for k in range(5):
                b = by_tile.get((t-k)%32)
                if b is not None and mask & (1<<k):
                    values = [x+y for x,y in zip(values,deltas[b][16*k:16*k+16])]
            row.append((5 if t<15 else 2)*sum(max(0,x)**2 for x in values))
        cost.append(row)
    cycles = []
    for seed in range(16):
        states = {seed:(0,0)}
        for t in range(32):
            next_states = {}
            for state,(price,blocks) in states.items():
                for bit in range(2 if t in by_tile else 1):
                    mask = 2*state+bit
                    now = mask%16
                    pair = (price+cost[t][mask],blocks | ((1<<by_tile[t]) if bit else 0))
                    if now not in next_states or pair<next_states[now]:
                        next_states[now] = pair
            states = next_states
        if seed in states:
            cycles.append(states[seed])
    best,mask = min(cycles)
    chosen = {b for b in deltas if mask & (1<<b)}
    assert direct(start,deltas,chosen)==best
    return best,chosen

def optimal(v,counts,eligible):
    start = raw_columns(v,counts)
    blocks = {u//10 for u in eligible}
    deltas = {b:[IMAGE-v[3312+80*b+i] if 10*b+i//8 in eligible else 0
                 for i in range(80)] for b in blocks}
    base = direct(start,deltas,{12,13,*range(16,23)})
    fixed = direct(start,deltas,blocks)
    best,chosen = cheapest(start,deltas)
    assert best<=min(base,fixed,direct(start,deltas,set()))
    return base,fixed,best,",".join(map(str,sorted(chosen))) or "-"
