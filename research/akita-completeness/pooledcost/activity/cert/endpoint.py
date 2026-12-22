from common_report import TIGHT, compare
from estimates import FULL, OMIT_BOTH, Request, integrate

for absent in (False, True):
    cfg = Request(FULL[1:] if absent else FULL, OMIT_BOTH, 63, 102, 36)
    compare("endpoint43/" + str(absent), [integrate(cfg, 20, limits=TIGHT)])
