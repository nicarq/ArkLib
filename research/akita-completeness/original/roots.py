import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tables import build, direct_check


def render():
    (cos, sin), eps = build(128)
    direct_check(128, (cos, sin), eps)
    if eps != 1 or any(cos[(64 - i) % 256] != s for i, s in enumerate(sin)):
        raise ValueError("unexpected Akita trigonometric table")
    rows = [", ".join(map(str, cos[i : i + 4])) for i in range(0, 256, 4)]
    return (
        "namespace AkitaOriginal.Stock\n\n"
        "def cosTable : Array Int := #[\n  "
        + ",\n  ".join(rows)
        + "]\n\nend AkitaOriginal.Stock\n"
    )


if __name__ == "__main__":
    from argparse import ArgumentParser

    parser = ArgumentParser()
    parser.add_argument("--emit", type=Path)
    output = parser.parse_args().emit
    if output is not None:
        output.write_text(render())
    elif Path(__file__).with_name("Roots.lean").read_text() != render():
        raise ValueError("generated file differs from Roots.lean")
    else:
        print("Verified Roots.lean")
