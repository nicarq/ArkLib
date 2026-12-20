from os import environ
from pathlib import Path
from sys import path

from incidence_two import errors, report

HERE = Path(__file__).resolve().parent
SRC = Path(environ.get("SRC", HERE.parent)).resolve()
FEW = Path(environ.get("FEW", SRC / "fewlanes")).resolve()
path.insert(0, str(SRC / "fiveactive"))
path.insert(0, str(FEW))

from price_openings import charge, point_loss, prices, rates

if not __debug__:
    raise RuntimeError("Use assertions.")


def table():
    report()
    assert 0 < point_loss() < 1
    print("common point and Fourier loss below one ppb")
    for kind in ("pairs", "triple"):
        for even in (False, True):
            print(
                kind,
                "even",
                even,
                "base",
                *prices(kind, even),
                "rates",
                *rates(kind, even),
                flush=True,
            )
            for case in ("universal", "quadratic", 4, 6, 8):
                direct, response = charge(kind, even, errors(case))
                assert response + 3704842 < 4000000
                print(
                    kind,
                    "even",
                    even,
                    "case",
                    case,
                    "direct",
                    direct,
                    "response",
                    response,
                    "plus reserve",
                    response + 3704842,
                    flush=True,
                )


if __name__ == "__main__":
    table()
