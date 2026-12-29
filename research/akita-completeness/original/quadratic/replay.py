import hashlib
import json
import os
import struct
import subprocess
import sys
from pathlib import Path

STUDY = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(STUDY / "independent"))
sys.dont_write_bytecode = True
import audit

replacement = r"""
        if h == 3 {
            assert_eq!((d,db,cols_b,n_b,slices),(128,128,672,2,1));
            assert_eq!(output,n_main+24576);
            assert!(data.range(131072..141824).next().is_none());
            let mut f=Table::new();
            let mut f2out=vec![0i64;128];
            for i in 0..256 {
                let u=(-outer.get(&i).copied().unwrap_or(0)).rem_euclid(P);
                assert_ne!(u,0);
                for b in 0..32 {
                    let v=-((u>>b)&1);
                    put(&mut f,256*b+i,v);
                }
            }
            for (&i,&v) in &f {
                for (j,a) in poly(&s,128,i/128) {
                    let k=i%128+j;
                    f2out[k%128]+=v*a*(if k<128 {1} else {-1});
                }
            }
            let mut tail=vec![0i8;24576];
            for (k,v) in f {tail[k]=v as i8;}
            for (i,z) in f2out.into_iter().enumerate() {
                let v=(-z).rem_euclid(P);
                for b in 0..32 {
                    tail[16384+128*b+i]=-(((v>>b)&1) as i8);
                }
            }
            let packed=pack_tensor_base_lift_i8_digits::<128>(tail.into_iter(),4,4).unwrap();
            let mut all=vec![0i8;8*256*128];
            for (&i,&v) in &data {all[i]=i8::try_from(v).unwrap();}
            all[n_main..output].copy_from_slice(&packed);
            std::fs::write("full.bin",all.iter().map(|x| *x as u8).collect::<Vec<_>>()).unwrap();
            let mut text=String::new();
            for i in 0..8 {
                for j in 0..=i {
                    for t in 0..128 {
                        let mut z=0i64;
                        for c in 0..256 {
                            for u in 0..128 {
                                let v=(u+t)%128;
                                let sign=if u+t<128 {1} else {-1};
                                z+=i64::from(all[(i*256+c)*128+v])*i64::from(all[(j*256+c)*128+u])*sign;
                            }
                        }
                        text.push_str(&format!("{} ",z));
                    }
                    text.push('\n');
                }
            }
            std::fs::write("corr.txt",text).unwrap();
        }
"""
rsrc = STUDY / "independent"
target = "        assert_eq!(chunk, 1);"
src = (rsrc / "model.rs").read_text()
assert src.count(target) == 1
Path("replay.rs").write_text(src.replace(target, replacement + target))
tensor = (rsrc / "sources/akita-types/src/field_reduction.rs").read_bytes()
assert (
    hashlib.sha256(tensor).hexdigest()
    == "cfeaebfbe4c82acc795e298a0a290f34a14c535a84ab04c4cf89a9bf5abb6ed6"
)
Path("tensor.rs").write_bytes(
    tensor[
        tensor.index(b"pub fn pack_tensor_base_lift_i8_digits") : tensor.index(
            b"/// Recover one ring-subfield inner product"
        )
    ]
)
raw = (STUDY / "reachability/coins.json").read_bytes()
assert (
    hashlib.sha256(raw).hexdigest()
    == "9e159684e18765063bdc703162d428c08fbd83941d8aac6b6a0127ea0b802637"
)
coins = json.loads(raw)
subprocess.run(
    [
        "rustc",
        "--edition=2021",
        "-C",
        "opt-level=2",
        "-C",
        "overflow-checks=yes",
        "replay.rs",
    ],
    env=dict(os.environ, TMPDIR=str(Path.cwd())),
    check=True,
)
p = subprocess.run(
    ["./replay"],
    text=True,
    capture_output=True,
    input=" ".join(map(str, audit.stream(coins))),
    check=True,
)
assert p.stdout.splitlines() == audit.read("independent/verified.json")["trace"]
full_bytes = Path("full.bin").read_bytes()
assert len(full_bytes) == 262144 and all(x == 0 for x in full_bytes[252416:])
sha = hashlib.sha256(full_bytes[:252416]).hexdigest()
assert sha == "6e79d049439eab7e21dd459e49b6f989e5db9f7acadc590b09564167e540a73f"
print("full SHA256", sha)
print("first 4 levels", p.stdout.splitlines()[:4])
sys.path.insert(0, str(STUDY / "original" / "quadratic"))
import history

first = struct.unpack("<227840h", Path("known.bin").read_bytes())
u = {int(k): v for k, v in coins["setup"].items()}
full = history.complete(first, u)
assert bytes(x % 256 for x in full) == full_bytes[:252416]
assert max(map(abs, full)) <= 32
cor = history.correlations(8, 256, full)
assert [
    list(map(int, row.split())) for row in Path("corr.txt").read_text().splitlines()
] == [cor[i, j] for i in range(8) for j in range(i + 1)]
print("all 4608 correlation entries and all packed words agree")
