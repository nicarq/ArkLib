from common_report import compare
from estimates import FULL, Request, integrate
from marginal_profiles import NARROW
from observations import SPECIAL

if __name__ == "__main__":
    assert not SPECIAL
    compare(
        "two9",
        [integrate(Request(FULL, (), 7009, -7, -1), 48, limits=NARROW, verbose=True)],
    )
