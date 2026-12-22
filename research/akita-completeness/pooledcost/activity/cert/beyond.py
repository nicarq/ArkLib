from common_report import BALANCED, TIGHT, compare
from estimates import FULL, OMIT_BOTH, Request, integrate, interior

if __name__ == "__main__":
    for D in (43,):
        for absent in (False, True):
            cfg = Request(FULL[1:] if absent else FULL, OMIT_BOTH, 63, 40, 36)
            compare(
                "endpoint" + str(absent),
                [integrate(cfg, 16, limits=TIGHT, verbose=True)],
            )
        for end in (None, 65, 109):
            v = [
                integrate(interior(r, D, end), 12, limits=BALANCED)
                for r in range(66, 109)
            ]
            compare("interior43/" + str(end), v)
