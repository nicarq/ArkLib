import csv
import subprocess
from hashlib import sha256
from pathlib import Path


def info(tag):
    d = Path("runs") / tag
    txt = (d / "stderr").read_text().splitlines()
    slots = [line for line in txt if line.startswith("slot ")]
    fields = [line for line in txt if line.startswith("field ")]
    fg = {int(s.split()[1]): int(s.split()[2]) for s in txt if s.startswith("kept ")}
    assert list(fg) == list(range(7))
    tries = [tuple(map(int, s.split()[1:])) for s in txt if s.startswith("try ")]
    assert tries == [(k, j) for k, n in fg.items() for j in range(n + 1)]
    previews = [s for s in txt if s.startswith("preview ")]
    assert len(previews) == len(tries)
    assert all(int(s.split()[1]) == j for s, (_, j) in zip(previews, tries))
    assert len(slots) == len(fields) + 7
    assert len({tuple(s.split()[1:3]) for s in slots}) == len(slots)
    rawf = [s for s in txt if s.startswith("rawfield ")]
    rawp = [s for s in txt if s.startswith("rawpreview ")]
    ctl = [tuple(map(int, s.split()[1:])) for s in txt if s.startswith("control ")]
    if tag.startswith("iid") or rawf:
        assert (
            len(rawf) == len(fields) == 498
            and len(slots) == 505
            and len(rawp) == len(tries)
        )
        assert ctl == tries if "-native" not in tag else not ctl
        assert all(
            len(line.split("[", 1)[1].removesuffix("]").split(","))
            == int(line.split()[1])
            for line in rawp
        )
    return (
        d,
        slots,
        fields,
        fg,
        dict(zip(tries, previews)),
        rawf,
        dict(zip(tries, rawp)),
    )


def data(x, y):
    return list(
        map(int, subprocess.check_output(["./delta", x, y]).decode().strip().split())
    )


def compare(first, second, detail):
    d, a, b, f, v, r, t = info(first)
    e, c, g, h, w, u, y = info(second)
    index = second[len(first) + 1 :]
    fixed = "native" not in first
    base = (d / "setup.u32").read_bytes()
    new = bytearray((e / "setup.u32").read_bytes())
    assert len(base) == len(new) == 4 * 5242880
    oldword = newword = "-"
    if index != "repeat":
        ix = int(index) * 4
        oldword = int.from_bytes(base[ix : ix + 4], "little")
        newword = int.from_bytes(new[ix : ix + 4], "little")
        assert (
            oldword != newword or first.startswith("iid")
        ) and 0 <= newword < 4294967197
        new[ix : ix + 4] = base[ix : ix + 4]
    assert new == base
    if fixed:
        assert a == c and b == g and r == u
        assert all(t[q] == y[q] for q in t.keys() & y.keys())
        assert all(v[q] == w[q] for q in v.keys() & w.keys())
    fname = lambda l, n, t: f"L{l}_n{n}_{t}"
    sdiff = sum(x != y for x, y in zip(a, c))
    fdiff = sum(x != y for x, y in zip(b, g))
    mdiff = sum(
        (d / fname(l, f[l], "mask")).read_bytes()
        != (e / fname(l, h[l], "mask")).read_bytes()
        for l in f
    )
    if fixed:
        for l, n in v.keys() & w.keys():
            p = fname(l, n, "mask")
            if (d / p).exists() and (e / p).exists():
                assert (d / p).read_bytes() == (e / p).read_bytes()

    def log(section, l, row):
        detail.writerow([second, section, l, f[l], h[l]] + row)
        if index == "repeat" or first.startswith("zero") or (fixed and l == 0):
            assert row[1] == 0

    for l in range(7):
        if l >= 2:
            name = fname(l, 0, "input.i8")
            log("input", l, data(d / name, e / name))
        log("z", l, data(d / fname(l, f[l], "z.i32"), e / fname(l, h[l], "z.i32")))
    return [
        first,
        second,
        index,
        oldword,
        newword,
        len(a),
        sdiff,
        len(b),
        fdiff,
        len(v.keys() & w.keys()),
        mdiff,
        ",".join(map(str, f.values())),
        ",".join(map(str, h.values())),
        sha256(("\n".join(c + g)).encode()).hexdigest(),
    ]


if __name__ == "__main__":
    with open("pairs.csv", "w") as pairs, open("deltas.csv", "w") as diff:
        detail = csv.writer(diff)
        detail.writerow(
            [
                "pair",
                "object",
                "level",
                "old_index",
                "new_index",
                "length",
                "changed",
                "old_energy",
                "new_energy",
                "delta",
                "l2diff_sq",
                "change_inf",
                "old_inf",
                "new_inf",
            ]
        )
        report = csv.writer(pairs)
        report.writerow(
            [
                "base",
                "pair",
                "offset",
                "oldword",
                "newword",
                "slots",
                "different_slots",
                "fields",
                "different_fields",
                "common_previews",
                "different_kept_masks",
                "old_indices",
                "new_indices",
                "slot_field_sha256",
            ]
        )
        for p in sorted(Path("runs").iterdir()):
            if p.name.count("-") != 2 or not (p / "stdout").read_text().strip():
                continue
            report.writerow(compare(p.name.rsplit("-", 1)[0], p.name, detail))
