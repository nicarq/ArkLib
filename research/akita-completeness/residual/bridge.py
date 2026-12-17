from joint import Q, FIRST, addresses, eligible, example, expansion, opening_rows, basis_indices, words

def add(d,a,e):
    for j,y in e.items():
        d[j]=(d.get(j,0)+a*y)%Q
        if not d[j]:
            del d[j]
    return d


def solve(columns,rows):
    blocked,bands=eligible(columns,rows,38)
    flat = [sum(b,()) for b in bands]
    pages=opening_rows(columns,rows)
    targets=[i for i in range(466) if 11*i//512 in FIRST and 224<=11*i%512<=277 and addresses(i).isdisjoint(blocked)]
    loans=[]
    corr={}
    ranks=[]
    for c in range(8):
        avail=[j for j in range(c,1024,8) if (11*j>=5120 or (j<465 and 288<=11*j%512<=501)) and addresses(j).isdisjoint(blocked)]
        pivots=basis_indices(avail,{j:flat[j//8] for j in avail})
        ranks.append((len(avail),len(pivots)))
        other=[j for j in avail if j not in pivots]
        loans+=other
        basis={j:flat[j//8] for j in pivots}
        for j in other+[i for i in targets if i%8==c]:
            weights=expansion(flat[j//8],basis)
            corr[j]=add({j:1},-1,weights)
    deficits={i:tuple(sum(pages[j][u]*w for j,w in v.items())%Q for u in range(len(pages[0])))
              for i,v in corr.items()}
    pivots=basis_indices(loans,deficits)
    assert len(pivots)==len(pages[0])
    relation={}
    for i in targets+[j for j in loans if j not in pivots]:
        weights=expansion(deficits[i],{j: deficits[j] for j in pivots})
        v=corr[i].copy()
        for j,a in weights.items():
            add(v,-a,corr[j])
        relation[i]=v
    return ranks,{i:relation[i] for i in targets},{j:v for j,v in relation.items() if j not in targets}


def weight(v,row,h):
    j,d=divmod(512*row+h,11)
    return v.get(j,0)*8**d%Q


def choose(candidates):
    for h in range(288,352):
        matrix={i:(weight(v,0,h),weight(v,5,h)) for i,v in candidates.items()}
        ix=basis_indices(candidates,matrix)
        if len(ix)==2:
            return h,{i:candidates[i] for i in ix}
    raise AssertionError("no pivot")


def validate(columns,rows,primary,h,aux):
    assert len(primary)==40 and len(aux)==2 and 288<=h<352
    assert not primary.keys() & aux.keys()
    active={k for k,values in zip(columns,zip(*rows),strict=True) if any(values)}
    for r,col in enumerate((38,61)):
        assert col in active and 256*r<=6*col<=6*col+5<256*r+256
        own=set(range((6*col)%256,(6*col)%256+6))
        others={s%256 for k in active for s in range(6*k,6*k+6) if s<1280 and s//256!=r}
        assert own.isdisjoint(others)
    blocked=active|{s%256 for k in active for s in range(6*k,6*k+6) if s<1280}
    for row in FIRST:
        assert sum(11*i//512==row for i in primary)==5
    for i,v in (primary|aux).items():
        assert v.get(i)==1
        if i in primary:
            assert 11*i//512 in FIRST and 224<=11*i%512<=277
        blocks=[[] for _ in range(8)]
        for j,a in v.items():
            assert 0<=j<1024 and 0<a<Q
            blocks[j%8].append((j//8,a))
            for p in range(11*j,11*j+11):
                assert p//8 not in blocked and p>=256
                if i!=j or i in aux:
                    assert p>=5120 or (p%512>=288 and p//512==11*j//512)
        for block in blocks:
            if not block:
                continue
            for b in range(8):
                for n in range(len(columns)):
                    assert sum(w*rows[128*b+s][n] for s,w in block)%Q==0, "band"
        for page in {k//5 for k in columns}:
            coeffs=[(n,128**(k%5)) for n,k in enumerate(columns) if k//5==page]
            total=sum(w*sum(u*rows[j][n] for n,u in coeffs) for j,w in v.items())
            assert total%Q==0,"page"
    def coeff(v,a):
        return sum(w*pow(8,512*a+h-11*j,Q) for j,w in v.items() if 11*j<=512*a+h<11*j+11)%Q
    (x,y),(z,t)=[(coeff(v,0),coeff(v,5)) for v in aux.values()]
    det=(x*t-y*z)%Q
    assert det,"singular"
    return det


def certificate():
    columns,rows=example("eleven")
    words(columns,rows)
    ranks,primary,candidates=solve(columns,rows)
    h,aux=choose(candidates)
    det=validate(columns,rows,primary,h,aux)
    print("available and raw rank by residue",ranks)
    print("surplus",sum(a-b for a,b in ranks),"opening pages",len(opening_rows(columns,rows)[0]),
          "remaining relations",len(candidates))
    print(len(primary),"targets and",len(aux),"extra equations, piece",h,"determinant",det)
    return primary,h,aux


def report():
    columns,rows=example("eleven")
    primary,h,aux=certificate()
    for reason in ("singular","band"):
        if reason=="band":
            v=next(iter(aux.values()))
            j=next(j for j in v if v[j]!=1)
            v[j]+=1
        try:
            validate(columns,rows,primary,288 if reason=="singular" else h,aux)
        except AssertionError as e:
            assert str(e)==reason,(reason,e)
            print("rejected",reason)
            continue
        raise AssertionError(reason)


if __name__=="__main__":
    report()
