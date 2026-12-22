from common_report import TIGHT, compare
from estimates import integrate, interior, ordinary

if __name__ == "__main__":
    for d in (40, 41, 42, 43, 39):
        compare("wide" + str(d), [integrate(ordinary(d), 24, limits=TIGHT)])
    for d in (43,):
        compare("early" + str(d), [integrate(ordinary(d, True), 24, limits=TIGHT)])
    for end in (None, 65, 109):
        v = [integrate(interior(r, 40, end), 20, limits=TIGHT) for r in range(66, 109)]
        compare("interior40/" + str(end), v)
