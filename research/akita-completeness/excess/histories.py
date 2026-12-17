from hashlib import sha256
from pathlib import Path
import json

from opening import HERE,Q,RESIDUAL,NOISE,ANY
from results import score,energy,CASES,segments,kind,BASE,LOW,IMAGE

def split_score(values,counts):
    totals = [0]*512
    low = {3*i for r,g in segments() if counts[r]>=2 for i in g}
    for i,a in enumerate(values):
        if i in low:
            a = LOW
        if 3312<=i<5712 and (i-3312)//80 in ANY.plan.blocks:
            a = IMAGE
        if 5712<=i<5904:
            a = 224
        totals[i%512] += a
    y = [max(0,x-BASE[kind(j)])**2 for j,x in enumerate(totals)]
    return sum(y[:240]),sum(y[240:])

def separate_scores(values,counts):
    low = {3*i for r,g in segments() if counts[r]>=2 for i in g}
    images = responses = combined = 0
    for j in range(512):
        slots = range(3312+(j-3312)%512,5712,512)
        x = sum(values[i]-IMAGE for i in slots if (i-3312)//80 not in ANY.plan.blocks)
        y = sum(LOW if i in low else values[i] for i in range(j,3072,512))
        y += values[3072+j] if j<240 else 0
        y += len(slots)*IMAGE + (224 if 80<=j<272 else 0) - BASE[kind(j)]
        weight = 5 if j<240 else 2
        images += weight*max(0,x-250)**2
        responses += weight*max(0,y+250)**2
        combined += weight*max(0,x+y)**2
    inside,outside = split_score(values,counts)
    assert combined==5*inside+2*outside
    return images,responses

def balanced(x):
    for _ in range(8):
        a = (x+8)%16-8
        yield a
        x = (x-a)//16
    assert x==0

def transformed(row,k,j):
    if not k:
        return row[j]
    x,y = j-16*k,j+16*k
    return (row[x%128] if x>=0 else -row[x%128])+(row[y%128] if y<128 else -row[y%128])

def nonsingular(matrix):
    n = len(matrix)
    for j in range(n):
        r = next(i for i in range(j,n) if matrix[i][j])
        matrix[j],matrix[r] = matrix[r],matrix[j]
        x = matrix[j]
        inv = pow(x[j],Q-2,Q)
        for i in range(j+1,n):
            row = matrix[i]
            if row[j]:
                f = row[j]*inv%Q
                for k in range(j+1,n):
                    row[k] = (row[k]-f*x[k])%Q

def verify_basis(block,mask,labels):
    assert len(mask)==128 and set(mask)<={"C","P","R"}
    selected = [i for i,c in enumerate(mask) if c=="P"]
    assert len(selected)==len(labels)==len(set(labels))
    assert all(4<=v<4096 for v in labels)
    mat = []
    for v in labels:
        h,k = divmod(v,4)
        a = block[h*128:(h+1)*128]
        mat.append([(transformed(a,k,i)-transformed(block,k,i))%Q for i in selected])
    nonsingular(mat)
    fixed = [i for i,c in enumerate(mask) if c=="C"]
    if fixed:
        assert all(min(block[i::128])==max(block[i::128]) for i in fixed)
        for k in range(1,4):
            for i in fixed:
                s = transformed(block,k,i)
                assert all(transformed(block[h*128:],k,i)==s for h in range(1,1024))

def readout(case):
    raw = Path(case+".source").read_bytes()
    data = memoryview(raw).cast("b")
    assert len(raw)==30*1024*128 and max(map(abs,data))<=16
    basis = Path(case+".basis").read_bytes()
    rows = basis.decode().splitlines()
    assert len(rows)==30
    charges = []
    status = ""
    deviations = []
    packed = memoryview(Path(case+".bin").read_bytes()).cast("b")
    from observed import unpack
    for b,line in enumerate(rows):
        mask,*labels = line.split()
        block = data[b*131072:(b+1)*131072]
        verify_basis(block,mask,list(map(int,labels)))
        status += mask
        constants = [list(balanced(x)) for x in block[:128]]
        for plane in range(8):
            offset = (3072+8*b+plane)*128
            real = unpack(packed[offset:offset+128])
            charge = deviation = 0
            for j,state in enumerate(mask):
                w = 1 if j%4==0 else 2
                if state=="P":
                    charge += w*43
                    deviation += w*(2*real[j]**2-43)
                elif state=="C":
                    assert real[j]==constants[j][plane]
                    charge += 2*w*constants[j][plane]**2
                else:
                    charge += 2*w*64
            charges.append((charge+1)//2)
            deviations.append(deviation)
    assert sum(x*x for x in deviations)<=4*NOISE
    return (charges,[status.count(c) for c in "PCR"],sum(x*x for x in deviations),
            sha256(raw).hexdigest(),sha256(basis).hexdigest())

if __name__=="__main__":
    import sys
    sys.path.insert(0,str(HERE.parent/"digits"))
    hashes = json.loads((HERE.parent/"reference/profiles.json").read_text())
    print("case\tprojected\tconstant\tcapped\told_excess2\tnew_excess2\tfour_times_noise\tinside\toutside\tsplit_score\timage_score\tresponse_score\tsource_sha256\tbasis_sha256")
    for case in CASES:
        digest,values = energy(case)
        assert digest==hashes[case]["sha256"]
        counts = list(map(int,Path(case+".counts").read_text().split()))
        old = score(values,counts,ANY)[1]
        charges,ranks,noise,raw,proof = readout(case)
        assert len(charges)==240
        values[3072:3312] = charges
        new = score(values,counts,ANY)[1]
        inside,outside = split_score(values,counts)
        split = 5*inside+2*outside
        assert inside+outside==new<=RESIDUAL
        assert split<=5*RESIDUAL
        assert 6*old<=3*split+5*noise//2
        images,responses = separate_scores(values,counts)
        assert images<=18000**2 and responses<=13000**2
        assert 234*split<=403*images+558*responses<=234*961000000
        print(case,*ranks,old,new,noise,inside,outside,split,images,responses,raw,proof,sep="\t",flush=True)
