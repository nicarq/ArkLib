import math
q = 4294967197
def eu2(b):
    vals = range(-b//2, b//2)
    return sum(v*v for v in vals)/b
stages = {"L4": (32768, 776026197, 64), "L5": (16384, 1457283367, 64), "T": (16384, 1135350370, 64)}
for k,(N,cap,b) in stages.items():
    typ2 = N*eu2(b); worst = math.sqrt(N)*(b//2)
    s = math.sqrt(cap)
    # enlarged cap: S' = (sqrt(S)+||u||_typ)^2 is worst-case; statistical: S + typ2 + |sum z|/... 
    print(k, "E u^2=%.2f"%eu2(b), "||u||typ=%.0f"%math.sqrt(typ2), "worst=%.0f"%worst,
          "sqrt(cap)=%.0f"%s, "ratio typ=%.3f worst=%.3f"%(math.sqrt(typ2)/s, worst/s),
          "||u||^2/cap=%.4f"%(typ2/cap), "mean-shift |sum z|/cap<=%.4f"%(math.sqrt(N*cap)/cap))
# envelopes
for name,(bstar,b,dep) in {"L3":(32,32,2),"L4/L5":(64,64,2)}.items():
    D = (bstar-1)*(b**dep-1)//(b-1)
    print(name, "Delta_f=",D, "+(b-1)=",D+b-1, "pct=%.2f"%(100*(b-1)/D))
# admission shrink
for name,(lo,hi,b) in {"L3":(-528,495,32),"L4/L5":(-2080,2015,64)}.items():
    w = hi-lo+1
    print(name, "new interval", lo+(b//2-1), hi-b//2, "shrink %d of %d = %.2f%%"%(b-1,w,100*(b-1)/w))
# Gram lift bound with limb y0=d0-u
for blk in [4096]:
    print("lift y0y0", blk*63*63, "y0d1", blk*63*32, "q/2", q//2)
# verifier extra work: A u MACs and XOF bytes
lv = {"L3":dict(nA=8,mA=512,d=128,B=12,N=65536,bz=32,E=10752//7,T=86016//7),
      "L4":dict(nA=7,mA=256,d=128,B=8,N=32768,bz=64,E=6144//6,T=43008//6),
      "L5":dict(nA=8,mA=128,d=128,B=7,N=16384,bz=64,E=5376//6,T=43008//6)}
for k,v in lv.items():
    au = v["nA"]*v["mA"]*v["d"]
    xof_z = v["N"]*int(math.log2(v["bz"]))/8
    xof_et = (v["E"]+v["T"])*4
    print(k, "A u MACs", au, "XOF z bytes %.0f"%xof_z, "E vals",v["E"],"T vals",v["T"], "XOF E/T bytes", xof_et,
          "cheap target MACs ~", v["E"]+v["T"])
print("q mod 64 =", q%64, "bias ~ 1/", q//64)
