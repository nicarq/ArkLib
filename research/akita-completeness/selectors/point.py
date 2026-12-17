from hashlib import shake_256
from struct import pack, iter_unpack
from pathlib import Path
import sys
q=2**32-99

def stream(key):
    if key=='zero':
        return bytes(400*4)
    blob=shake_256(b'fp32-n30/ideal-opening/test/'+str(key).encode('ascii')).digest(2048)
    values=[v for v, in iter_unpack('<I',blob) if v<q][:400]
    return pack('<400I',*values)

if __name__=='__main__':
    Path(sys.argv[2]).write_bytes(stream(sys.argv[1]))
