from run_cases import base,Path,sys,run
def keys():
    blob=(base/'fresh.bin').read_bytes()
    assert len(blob)==256
    k=[int.from_bytes(blob[i:i+32],'big') for i in range(0,256,32)]
    assert len(set(k))==8 and min(k)>0
    return k

if __name__=='__main__':
    folder=Path(sys.argv[1])
    folder.mkdir(exist_ok=True)
    for i in map(int,sys.argv[2:]):run(folder,i,keys()[i],['./rank'])
