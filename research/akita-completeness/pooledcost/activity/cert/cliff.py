from common_report import TIGHT, compare
from concentrated import bound
from estimates import FULL, OMIT_BOTH, Request, integrate, interior
from last_column import last
from observations import SPECIAL

if __name__ == "__main__":
    if SPECIAL:
        for end in (None, 65, 109):
            last(interior(108, 43, end), 24)
    else:
        for absent in (False, True):
            cfg = Request(FULL[1:] if absent else FULL, OMIT_BOTH, 63, -10, 36)
            compare(
                "endpoint10" + str(absent),
                [integrate(cfg, 18, limits=TIGHT, verbose=True)],
            )
        compare(
            "concentrated43",
            [
                integrate(
                    Request(FULL, (), 63, 101, 6),
                    24,
                    limits=TIGHT,
                    method=bound,
                    verbose=True,
                )
            ],
        )
