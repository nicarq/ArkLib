from hashlib import sha256
from pathlib import Path
import sys
from layout import GROUP, grouped, pattern, words, validate, interpolate, sign_rows
from examples import shell_index


def stage(case):
    cols, data = grouped() if case == "group" else pattern(case)
    if case == "opposite":
        for s in range(58):
            data[256+s][3] = 2+s*s%31
        sign_rows(cols, data, 38, 59)
        assert not interpolate(cols, data, 38)
    else:
        assert case in {"live", "cross", "group"}
        first = GROUP if case == "group" else ()
        plan = interpolate(cols, data, 38, across=case == "cross", first=first)
        validate(cols, data, 38, plan, first=first)
        Path("first").write_text(" ".join(map(str,first)))
        lines = [f"{a} {i} {len(terms)} " + " ".join(f"{j} {w}" for j,w in terms.items())
                 for a,row in plan.items() for i,terms in row.items()]
        Path("plan").write_text("\n".join(lines)+"\n")
    words(cols, data)
    entries = [f"{i} {k} {v}\n" for i, row in enumerate(data)
               for k, v in zip(cols, row, strict=True) if v]
    Path("root").write_text("".join(entries))
    code = Path("model/moving/points.hpp")
    assert sha256(code.read_bytes()).hexdigest() == "2540b95841e65ff658d65e43a61261bd249dd9d8031b68dc9b51f8da308365bb"
    src = code.read_text()
    for old, new in (("abs(a.s)==1", "(a.s!=0&&-64<=a.s&&a.s<=63)"),
                     ("entries.size()==56", f"entries.size()=={len(entries)}")):
        assert src.count(old) == 1
        src = src.replace(old, new)
    code.write_text(src)
    buf = bytearray(Path("masks").read_bytes())
    mask = memoryview(buf).cast("b")
    for i, row in enumerate(data):
        mask[64*i] = (1 if row[0] > 0 else -1)*abs(mask[64*i])
        shell_index(mask[64*i:64*i+64])
    Path("masks").write_bytes(buf)
    print(case, len(entries), "nonzero entries")
    for name in ("root", "masks"):
        print(name, sha256(Path(name).read_bytes()).hexdigest())


if __name__ == "__main__":
    stage(sys.argv[1])
