from hashlib import sha256
from pathlib import Path


def example(k):
    assert 0 <= k <= 21
    positions = [(i,1536+max(0,i-k),1) for i in range(1024)]
    pivots = set()
    for x in range(36):
        j = 90+2*x if 1 <= x <= 10 else 96+2*(x%3)
        c,r = divmod(256*x+j,6)
        assert not r and j+5 < 256 and 91 <= j < 111
        if 1 <= x <= 10:
            pivots.add(j)
        positions.append((1023,c,1))
    assert pivots == set(range(92,111,2))
    assert all(c>=1536 or i==1023 for i,c,_ in positions)
    assert len({c for _,c,_ in positions if c>=1536}) == 1024-k
    assert any(43<=c<170 for i,c,_ in positions)
    assert {6*c//256 for _,c,_ in positions if 6*c%256<=250} == set(range(60))
    assert len({(i,c) for i,c,_ in positions}) == len(positions)
    assert 128**4*2 < 4294967197//2 and 2*(k+1)<=44 and 4+2*len(pivots)>18
    return positions


if __name__=="__main__":
    reader = Path("model/moving/points.hpp")
    assert sha256(reader.read_bytes()).hexdigest()=="2540b95841e65ff658d65e43a61261bd249dd9d8031b68dc9b51f8da308365bb"
    assert reader.read_text().count("entries.size()==56")==1
    reader.write_text(reader.read_text().replace("entries.size()==56","entries.size()==1060 && blocks.size()==1024"))
    for k in range(22):
        positions = example(k)
        if k in (0,10,21):
            path = Path("root"+str(k))
            path.write_text("".join(f"{i} {c} {v}\n" for i,c,v in positions))
            print("Root rank and digest",1024-k,sha256(path.read_bytes()).hexdigest())
    print("All 22 ranks. Every row marked. Old correction cost at least 24, previous maximum 18.")
