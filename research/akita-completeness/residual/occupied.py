from collections import Counter
from hashlib import sha256


def offsets(a):
    return (36+64*a,42+64*a)


def labels():
    indices = [j%512 if j < 640 else -1 for j in range(2560)]
    for a in range(4):
        j,_ = offsets(a)
        for p in range(5):
            k = (256*p+j)//6
            indices[k+1] = indices[k]
    for a in range(10):
        for j in offsets(a):
            indices[j+1408] = indices[j]
    return indices


def dense():
    idx = labels()
    for i in range(1024):
        selected = 64*(i//128)+i%64
        yield bytes(1+(v==selected) for v in idx)


def stencil(a):
    j,k = offsets(a)
    return {j:1,k:-1,j+704:-1,k+704:1,j+1408:-1,k+1408:1}


def validate(rows, a, terms):
    assert all(j>=32 and (j in range(36+64*a,44+64*a) or 640<=j<2560) for j in terms)
    assert any(w and j<640 for j,w in terms.items())
    for row in rows:
        assert sum(row[j]*w for j,w in terms.items())==0, "root"
    for b in range(8):
        totals = Counter()
        for j,w in terms.items():
            if j<1408:
                totals[(j%11,rows[128*b+j//11])] += w
        assert not any(totals.values()), "compression"
    for p in range(5):
        totals = Counter()
        for j,w in terms.items():
            if j < 256:
                k,d = divmod(256*p+j,6)
                column = bytes(row[k] for row in rows)
                if any(column):
                    totals[(d,column)] += w
        assert not any(totals.values()), "response"


def report():
    rows = list(dense())
    assert len(rows)==1024 and all(len(row)==2560 and set(row)<={1,2} for row in rows)
    assert 2*sum(128**d for d in range(5)) < (2**32-99)//2
    for a in range(10):
        validate(rows,a,stencil(a))
        j,k = offsets(a)
        assert any(row[j]!=row[k] for row in rows)
    idx=labels()
    assert -1 in idx[640:] and len(set(idx))<513
    print("active scalar entries",1024*2560,"columns",len(idx),"distinct rows",len(set(rows)))
    print("root rank",len(set(idx)),"tail rank",len(set(idx[640:])),
          "rank lost per component",len(set(idx))-len(set(idx[640:])))
    print("root bytes",sha256(b"".join(rows)).hexdigest())
    for name in ["root","compression","response"]:
        damaged = list(rows)
        terms = stencil(0)
        if name=="root":
            terms.pop(36+1408)
        else:
            target=3 if name=="compression" else 0
            block=bytearray(damaged[target])
            block[2500 if name=="compression" else 6]=3
            damaged[target]=bytes(block)
        try:
            validate(damaged,0,terms)
        except AssertionError as e:
            assert str(e)==name,(e,name)
            print("rejected", name, "mismatch")
            continue
        raise AssertionError(name)


if __name__=="__main__":
    report()
