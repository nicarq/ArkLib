"""Collect the per-column inputs of the directl3 certificate at one prefix.

Run in the directory that holds NAME.source and the tool outputs:
    python3 -B inputs.py OUTDIR NAME...
Writes OUTDIR/NAME.json with one record per column. Integer data only; the
certificate arithmetic lives in cert.py. Images come from NAME.images when
present, else from NAME.bin (columnlaw/fixed/fixed.py image_cells).
"""
import json
import sys
from pathlib import Path

ARCHIVE = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ARCHIVE/"score"), str(ARCHIVE/"harmonics")]
from cubic import bounds, fourth_joint  # noqa: E402
from joint import rawRoot, CELLS, ceildiv, fourth, root4, up_sqrt, low_fourth, raw_line  # noqa: E402
from cubic import digest, opening_inputs, read  # noqa: E402


def records(path):
    values = [tuple(map(int, line.split())) for line in Path(path).read_text().splitlines()]
    assert [v[0] for v in values] == list(range(512))
    return values


def image_cells(name):
    if Path(name+".images").exists():
        cells = [int(x) for x in Path(name+".images").read_text().splitlines()]
    else:
        raw = Path(name+".bin").read_bytes()
        assert len(raw) == 12*512*128
        v = memoryview(raw).cast("b")
        cells = [sum(v[128*c+i]**2 for i in range(128)) for c in range(3312, 5712)]
    assert len(cells) == 2400
    return cells


def collect(name):
    cells = image_cells(name)
    rows = list(bounds(name))
    second = records(name+".second")
    parity = records(name+".min")
    data = Path(name+".source").read_bytes()
    opener = opening_inputs(name, data, {"opening_basis": digest(name+".basis")})
    raw, trace, harm, par, triples = [read(name+x) for x in (".bounds", ".trace", ".harm", ".par", ".trip")]
    out = []
    for j, u, v, w in rows:
        i, l, h = (171*(j-d) % 512 for d in range(3))
        c, n = opener[j] if j < 240 else (0, 0)
        center = min(CELLS, ceildiv(3*raw[h][1]+37531648, 126976))
        vh = 0 if center == CELLS else ceildiv(9*raw[h][2], 126976**2)
        mh = rawRoot(trace[h], vh)
        vlm, qlm = fourth_joint(raw[i], par[i], harm[l], triples[i][1])
        m, vm = raw_line(raw[l][1], raw[l][2])
        middle = rawRoot(trace[l], vm)
        vv = up_sqrt(vh)+up_sqrt(vm)
        wj = fourth((vv+up_sqrt(raw[i][3]))**2, mh+middle+root4(low_fourth(par[i])), raw[i][4], n)-n*n
        joint_u = c+224*(80 <= j < 272)+center+9856+m
        out.append(dict(
            j=j, u=u, v=v, w=w,
            images=sum(cells[(j-3312) % 512::512]),
            parity=min(parity[i][1:]),
            second=list(second[l][1:]),
            opening_c=c, opening_n=n,
            high_center=center, high_var=vh, high_root=mh,
            lm_var=vlm, lm_fourth=qlm,
            joint_u=joint_u, joint_w=root4(wj), raw_mid=[m, vm, middle],
            harm=list(harm[l][1:]), low=list(raw[i][1:]), par=list(par[i][1:]),
        ))
    return out


if __name__ == "__main__":
    outdir = Path(sys.argv[1])
    for name in sys.argv[2:]:
        (outdir/(name+".json")).write_text(json.dumps(collect(name)))
        print("wrote", name, flush=True)
