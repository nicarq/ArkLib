from run import Path,trial,tail_table,samples
import sys
b=(Path(__file__).resolve().parent/'holdout.bin').read_bytes()
assert len(b)==128
keys=[int.from_bytes(b[i:i+32],'big') for i in range(0,128,32)]
assert len(set(keys+samples()))==12 and min(keys)>3
tails=tail_table(Path('tails'))
for i,k in enumerate(keys):
    trial(Path(sys.argv[1]),'hold'+str(i),k,tails)
