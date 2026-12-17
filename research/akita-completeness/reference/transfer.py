from prices import *
import json

def certify():
    profiles=json.loads(Path("profiles.json").read_text())
    table=read_prices()
    print("case\tjoint\tmiss13_bits\tfirst_moment_bits\tsecond_moment_bits")
    for name in ("signed","dense"):
        group=profiles[name]["joint"]
        assert sum(n for n,c in group)==26*8
        miss=costs(group,table,13)[13]
        assert miss<=F(1,2**52)
        gaps=[F((2**13-1)*2**r,2**64)+miss for r in (1,2)]
        assert all(g<F(2**r,2**50) for r,g in enumerate(gaps,1))
        print(name,26,bits(miss),*(bits(g) for g in gaps),sep="\t")

if __name__=="__main__":
    certify()
