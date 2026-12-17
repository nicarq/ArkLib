from run_cases import base,write_input,Path,digest,subprocess,sys
from witness import prove,array
import gzip
out=Path(sys.argv[1])
out.mkdir(exist_ok=True)
ref=Path('reference')
ref.mkdir(exist_ok=True)
for bucket in range(8):
    write_input(bucket,0)
    subprocess.run(['./project','certificate'],stdout=subprocess.DEVNULL,check=True)
    subprocess.run(['./dump','fixture',str(ref)],stdout=subprocess.DEVNULL,check=True)
    proof=Path('certificate')
    print('Case',bucket,'digest',digest(proof),flush=True)
    with (out/f'case{bucket}.gz').open('wb') as z:
        z.write(gzip.compress(proof.read_bytes(),compresslevel=6,mtime=0))
    prove(ref,proof.read_text(),array('I',Path('fixture').read_bytes()))
