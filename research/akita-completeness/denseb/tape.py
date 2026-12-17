from hashlib import shake_256, sha256
from array import array
import sys
from pathlib import Path
q=4294967197
n=2560*2048
label=b'fp32-n30/uniform-setup/test/'
def tape(k):
    raw=array('I',shake_256(label+str(k).encode('ascii')).digest((n+128)*4))
    if sys.byteorder!='little':raw.byteswap()
    assert len(raw)==n+128
    if max(raw[:n])>=q:raw=array('I',(v for v in raw if v<q))
    assert len(raw)>=n
    return raw[:n].tobytes()
if __name__=='__main__':
    b=tape(int(sys.argv[1]))
    Path(sys.argv[2]).write_bytes(b)
    print('test',sys.argv[1],sha256(b).hexdigest())
