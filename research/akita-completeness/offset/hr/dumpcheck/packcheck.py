import sys
D,K=128,4
def pack(logical):
    half = step = D // (2 * K)
    out = [0] * D
    for idx in range(D // K):
        c = logical[K * idx:K * idx + K]
        if idx < half:
            s = idx
            out[s] += c[0]
            for j in range(1, K):
                out[s + j * step] += c[j]
                out[s + D - j * step] -= c[j]
        else:
            s = idx - half + D // 2
            out[s] += c[0]
            for j in range(1, K):
                out[s + j * step] += c[j]
                out[s - j * step] += c[j]
    return out
def rd(p):
    raw=open(p,'rb').read(); return [x-256 if x>127 else x for x in raw]
for n in sys.argv[2:]:
    l=rd(f"{sys.argv[1]}/l{n}.i8"); c=rd(f"{sys.argv[1]}/c{n}.i8")
    cells=len(l)//128; ok=0; eq=0
    for i in range(cells):
        L=l[128*i:128*i+128]; C=c[128*i:128*i+128]
        ok += pack(L)==C; eq += L==C
    print(n, cells, "pack-match", ok, "identity-match", eq)
