from csv import DictReader
from fractions import Fraction as F
from itertools import product
from math import comb, prod
from pathlib import Path

N = 256
C = 240000
S = 10**6

def verify_constants():
    equality = set()
    for x,y,h in product(range(-8,8),repeat=3):
        z = x+16*y+256*h
        assert (z+8)%16-8==x and ((z-x)//16+8)%16-8==y
        gap = 3*z*z+83776-126976*h*h
        assert gap>=0 and 55*z*z+49152*y*y>=2621440*h*h
        if gap==0:
            equality.add(z)
    assert equality=={120,376}
    assert (3*29760000+448*83776)//126976==998
    added = F(512*1000,995)/F(27182818283,10**10)**26
    assert F(896324,10**12)+added<F(898953,10**12)<F(1,2**20)
    assert prod(range(1,52,2))*F(27182818286,10**10)**26 < 53**26
    assert N*(490*4096)**2+480000*4096**2 < 2**63
    assert 25*S**4 < 2**127
    assert 930*16**2<2**31
    assert 255*490 < 32*4096

def columns(name,r):
    s = memoryview(Path(name+".source").read_bytes()).cast("b")
    masks = memoryview(Path("masks").read_bytes()).cast("b")[-3840:]
    result = []
    for b in range(30):
        places = [i for i,v in enumerate(masks[128*b:128*b+128]) if v]
        assert len(places)==31 and sum(comb(k,i+1) for i,k in enumerate(places))<2**98
        start = (1024*b+r)*128
        pair = [list(s[k:k+128]) for k in (start,start+65536)]
        for k in places:
            vector = []
            for cell in pair:
                vector.extend(-v for v in cell[128-k:])
                vector.extend(cell[:128-k])
            result.append(vector)
    assert len(result)==930
    return result

def lower_det(cols,check_variance):
    rows = list(zip(*cols))
    assert len(rows)==N
    d = [C if i%4==0 else C//2 for i in range(N)]
    mat = []
    for i,row in enumerate(rows):
        mat.append([-S*sum(a*b for a,b in zip(row,other)) for other in rows[:i+1]])
        mat[i][i]+=S*d[i]
    if check_variance:
        w = [C//x for x in d]
        cov = [[(d[i] if i==j else 0)-v//S for j,v in enumerate(row)]
               for i,row in enumerate(mat)]
        trace = sum(w[i]*row[i] for i,row in enumerate(cov))
        gram = sum((1 if i==j else 2)*w[i]*w[j]*v*v
                   for i,row in enumerate(cov) for j,v in enumerate(row))
        diagonal = [sum(u*v*v for u,v in zip(w,col)) for col in cols]
        assert sum(diagonal)==trace<29760000
        variance = 2*(gram-sum(v*v for v in diagonal))
        cantelli = F(variance,variance+(29760000-trace)**2)
        assert 1>cantelli>F(1,1000)
        print("Field pair: trace",trace,"variance",variance,
              "Cantelli upper bound in ppm, rounded up",-(-cantelli*10**6//1))
    top = 1
    for i,row in enumerate(mat):
        pivot = row[i]
        assert pivot>0
        top*=pivot
        for j in range(i+1,N):
            v = mat[j]
            factor = -v[i]
            for k in range(i+1,j+1):
                v[k]+=factor*mat[k][i]//pivot
            v[j]-=N-i-1
    return F(top,S**N*prod(d))

def truncated_exp(x):
    value = F(1)
    for i in range(240,0,-1):
        value = 1+x*value/i
    return value

def concentrated_control():
    cell = [-8]*16+[0]*48+[-8]*16+[0]*48
    shifted = [[-v for v in cell[128-k:]]+cell[:128-k] for k in range(31)]
    a = [v+v for _ in range(30) for v in shifted]
    assert sum(sum(v)**2 for v in a)==930*512**2>160*C
    assert all(sum((-1)**(k//31)*v for k,v in enumerate(row))==0 for row in zip(*a))

if __name__=="__main__":
    verify_constants()
    concentrated_control()
    rows = list(DictReader(Path("results.tsv").open(),delimiter="\t"))
    assert len(rows)==13
    assert sum(int(row["light_pairs"]) for row in rows)==770
    for row in rows:
        cols = columns(row["case"],int(row["peak_pair"]))
        k = F(int(row["log_cost_millionths"]),S)
        assert lower_det(cols,row['case']=='field')*truncated_exp(k)>1
    print("Verified all 4096 digit triples, first-passing cost and a concentrated control.")
    print("Independent Schur bounds verified the highest log charge of each of 13 histories.")
