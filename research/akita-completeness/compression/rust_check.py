"""Isolated extension of the earlier Rust coefficient checker to the two nonzero F layers."""
import hashlib
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from geometry import ROOT

HERE = Path(__file__).resolve().parent


def compile_at(work):
    src=(ROOT/'independent/sources/akita-types/src/field_reduction.rs').read_bytes()
    assert hashlib.sha256(src).hexdigest()=='cfeaebfbe4c82acc795e298a0a290f34a14c535a84ab04c4cf89a9bf5abb6ed6'
    a=src.index(b'pub fn pack_tensor_base_lift_i8_digits')
    b=src.index(b'/// Recover one ring-subfield inner product',a)
    (work/'tensor.rs').write_bytes(src[a:b])
    text=(ROOT/'independent/model.rs').read_text()
    def change(a,b):
        nonlocal text
        assert text.count(a)==1
        text=text.replace(a,b)
    change('if h < 3 {\n                        panic!', 'if h < 2 {\n                        panic!')
    change('if h < 3 {\n            assert!(outer.is_empty());',
           'if h < 2 {\n            assert!(outer.is_empty());')
    change('        if h > 0 {', (HERE/'inject.rs').read_text()+'        if h > 0 {')
    (work/'model.rs').write_text(text)
    subprocess.run(['rustc','--edition=2021','-C','opt-level=2','-C','overflow-checks=yes',
                    'model.rs'],cwd=work,check=True,env=dict(os.environ,TMPDIR=str(work)))


def verify(c,stream,src,known,y,f,payload):
    with TemporaryDirectory(dir=HERE) as d:
        work=Path(d)
        compile_at(work)
        args=' '.join(map(str,stream(c)))
        out=subprocess.run(['./model'],input=args,text=True,cwd=work,capture_output=True,check=True)
        assert (work/'source.bin').read_bytes()==bytes(x%256 for v in src for x in v)
        assert (work/'known.bin').read_bytes()==b''.join(x.to_bytes(2,'little',signed=True)
                                                        for v in known for x in v)
        assert list(map(int,(work/'chain.txt').read_text().split()))==[*y,*f,*payload]
        return out.stdout.splitlines()
