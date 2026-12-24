import sys
raw = open(sys.argv[1],'rb').read()
v = [x-256 if x>127 else x for x in raw]
n = len(v)//128
out=[]
for c in range(n):
    cell=v[128*c:128*c+128]
    ms=sum(x*x for x in cell)/128
    out.append((c, ms, min(cell), max(cell)))
# print compressed runs of classes
def cls(ms,mn,mx):
    if mn==0 and mx==0: return 'Z'
    if mn>=-1 and mx<=1: return 'B'
    if ms<6: return 'T'
    return 'H'
prev=None; start=0
for c,ms,mn,mx in out:
    k=cls(ms,mn,mx)
    if k!=prev:
        if prev is not None: print(f"{start}-{c-1}: {prev}")
        prev=k; start=c
print(f"{start}-{n-1}: {prev}")
