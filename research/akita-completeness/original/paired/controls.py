import csv
import hashlib
from pathlib import Path

from audit import data, info


def digest(lines):
    return hashlib.sha256("\n".join(lines).encode()).hexdigest()


def token(x):
    return "-".join(str(i) for i in x.values())


def mask(d, k):
    return d / f"L{k[0]}_n{k[1]}_mask"


def record(d, k):
    z = d / f"L{k[0]}_n{k[1]}_z.i32"
    assert z.exists() == mask(d, k).exists()
    if not z.exists():
        return ["NA", "NA", "NA"]
    v = data(z, z)
    return v[0], v[2], v[7]


def emit():
    with open("controls.csv", "w") as c, open("attempts.csv", "w") as t:
        wc, wt = csv.writer(c), csv.writer(t)
        wc.writerow(
            [
                "trial",
                "setup_sha256",
                "slots",
                "fields",
                "tries",
                "kept",
                "slot_hash",
                "field_hash",
                "rawfield_hash",
                "rawpreview_hash",
            ]
        )
        wt.writerow(
            [
                "trial",
                "level",
                "nonce",
                "kept",
                "preview_sha256",
                "rawpreview_sha256",
                "z_length",
                "z_l2_sq",
                "z_inf",
            ]
        )
        for folder in sorted(Path("runs").iterdir()):
            if not (folder / "stdout").read_text().strip() or folder.name == "stock":
                continue
            d, s, f, h, v, r, p = info(folder.name)
            setup = (folder / "setup.u32").read_bytes()
            assert len(setup) == 5242880 * 4
            wc.writerow(
                [
                    folder.name,
                    hashlib.sha256(setup).hexdigest(),
                    len(s),
                    len(f),
                    len(v),
                    token(h),
                    digest(s),
                    digest(f),
                    digest(r) if r else "-",
                    digest(list(p.values())) if p else "-",
                ]
            )
            for key in v:
                l, n = key
                wt.writerow(
                    [
                        folder.name,
                        l,
                        n,
                        n == h[l],
                        digest([v[key]]),
                        digest([p[key]]) if p else "-",
                        *record(d, key),
                    ]
                )
            if folder.name.count("-") == 2 and "-native" not in folder.name:
                tag = folder.name.rsplit("-", 1)[0]
                e, ss, ff, _hh, vv, rr, pp = info(tag)
                assert ss == s and f == ff and r == rr
                for k in v.keys() & vv.keys():
                    assert v[k] == vv[k]
                    assert p.get(k) == pp.get(k)
                    assert mask(d, k).exists() == mask(e, k).exists()
                    if mask(d, k).exists():
                        assert mask(d, k).read_bytes() == mask(e, k).read_bytes()


if __name__ == "__main__":
    emit()
