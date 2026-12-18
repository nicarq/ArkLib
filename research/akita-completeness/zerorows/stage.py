from hashlib import sha256
from pathlib import Path
from geometry import copies, free_columns, tags

reader=Path("model/moving/points.hpp")
assert sha256(reader.read_bytes()).hexdigest()=="2540b95841e65ff658d65e43a61261bd249dd9d8031b68dc9b51f8da308365bb"
assert "digits(y,0,v,8,6,2048)" in Path("model/moving/history.hpp").read_text()
assert reader.read_text().count("entries.size()==56")==1
reader.write_text(reader.read_text().replace("entries.size()==56","blocks.size()==1024"))
for k in (0,8,21):
    free=free_columns()
    singleton=[i for i in range(1024) if i not in copies(k)]
    extra=dict(zip(singleton,enumerate(free)))
    with Path("root"+str(k)).open("w") as f:
        for i,c in enumerate(tags(k)):
            print(i,c,1,file=f)
            if i==singleton[0]:
                print(i,45,1,file=f)
            if k and i in extra:
                j,column=extra[i]
                print(i,column,1-2*(j%2),file=f)
    path=Path("root"+str(k))
    assert len(path.read_text().splitlines())==1025+int(k>0)*len(free)
    print("Rank, root digest",1024-k,sha256(path.read_bytes()).hexdigest())
