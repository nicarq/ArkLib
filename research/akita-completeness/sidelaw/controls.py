from collections import deque
from hashlib import shake_256
from pathlib import Path
from subprocess import check_output

import placement

Q = 2**32-99


def graph_equations(word, rows, sites, period, parity):
    n = len(rows)
    arcs = [[] for _ in range(period+3)]
    edges = []
    for i in reversed(sites):
        j = 2*i+parity
        a,b = i%period,period+i%3
        v = [0]*(3*n)
        for r in reversed(rows):
            c,t = divmod(256*r+j,6)
            assert word[c] != "*" and t%2 == parity
            v[3*rows.index(r)+t//2] = int(word[c])
        arcs[a].append((b,v,-1))
        arcs[b].append((a,v,1))
        edges.append((a,b,v))
    potential = {}
    for start in range(period+3):
        if start in potential:
            continue
        queue = deque([start])
        potential[start] = [0]*(3*n)
        while queue:
            a = queue.popleft()
            for b,v,sign in arcs[a]:
                if b not in potential:
                    queue.append(b)
                    potential[b] = [x+sign*y for x,y in zip(potential[a],v,strict=True)]
    forms = []
    for a,b,v in edges:
        row = [(z-x+y)%Q for x,y,z in zip(potential[a],potential[b],v,strict=True)]
        if any(row):
            forms.append([row[3*r+t] for t in range(3) for r in range(n)])
    return forms


def dimension(vectors):
    basis = {}
    for row in vectors:
        v = [x%Q for x in row]
        while any(v):
            col = max(k for k,x in enumerate(v) if x)
            if col in basis:
                v = [(x-v[col]*y)%Q for x,y in zip(v,basis[col],strict=True)]
            else:
                s = pow(v[col],Q-2,Q)
                basis[col] = [s*x%Q for x in v]
                break
    return len(basis)


def native_regions():
    for a in range(4):
        for i in range(128):
            valid = all(j >= 16 and not 14 <= j-64*a < 53 for j in (2*i,2*i+1))
            assert (i in placement.region(a)) == (valid and i in placement.STRIP)
    for a in range(4):
        free = [j for j in range(16,256) if j-64*a not in range(14,53)]
        assert len({j%22 for j in free}) == 22
    impulses = []
    word = Path("partial.txt").read_text().strip()
    for r in range(60):
        row = []
        for j in range(220,256,2):
            c,t = divmod(256*r+j,6)
            row.append(int(word[c]) if t == 0 else 0)
        impulses.append(row)
    assert dimension(list(zip(*impulses,strict=True))) == 18
    print("Covered every opening residue in each repair region and recovered all 18 impulses.")


def checks():
    lines = []
    expected = []
    for d in range(1,11):
        for active in range(1,4):
            lines.append(f"{active} 1 {d}")
            lines.extend(["1 0 0","0 1 0","0 0 1"][:active])
            size = (d+2)*(d+1)//2
            expected.append(f"{size-[0,d+1,1,0][active]} {size}")
    for exe in ("./rank","./transpose"):
        actual = check_output([exe],input="\n".join(lines)+"\n",text=True)
        assert actual.splitlines() == expected
    print("Both solvers passed 30 degree checks, including 20 deficient systems.")


def run():
    symbols = {x:Path(x+".txt").read_text().strip() for x in ("partial","complete")}
    word = format(int.from_bytes(shake_256(b"akita").digest(320),"big"),"02560b")
    assert symbols["complete"] == word and len(symbols["partial"]) == len(word)
    assert all(a=="*" or a==b for a,b in zip(symbols["partial"],word,strict=True))
    checks()
    native_regions()
    for title,rows,sites,period,d in placement.jobs():
        selected = symbols["complete" if title=="complete" else "partial"]
        even = graph_equations(selected,rows,sites,period,0)
        odd = graph_equations(selected,rows,sites,period,1)
        assert even == odd
        standard = placement.equations(list(map(int,word)),rows,sites,period)
        common = dimension(even)
        assert common == dimension(standard) == dimension(even+standard)
        permuted = [row[::-1] for row in even[::-1]]
        rank, width = placement.large_rank(permuted,len(rows),d)
        alt, size = placement.large_rank(even,len(rows),d,"./transpose")
        assert rank == width == alt == size
        print(title,"cycle space image",common,"rank after reversal and transpose",rank,alt,flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    run()
