from local_cost import from_capture, quote
from math import ceil
from dataclasses import replace


def guarded(row):
    return replace(row, u=694488, r=4425000)


def universal(row):
    return replace(row, u=860160, r=6180000)


if __name__ == "__main__":
    for n in (6, 17, 56):
        for d in range(4):
            a = from_capture(n, d)
            print(
                n,
                d,
                "Y mean,max, U max R max",
                sum(r.y for r in a) // 512,
                max(r.y for r in a),
                max(r.u for r in a),
                max(r.r for r in a),
                flush=True,
            )
            for name, routine in (
                ("column", lambda x: x),
                ("T1", guarded),
                ("unrestricted", universal),
            ):
                rows = tuple(map(routine, a))
                charge = ceil(quote(rows, 1200)[0])
                assert charge <= 1201
                print(n, d, name, [(1200, charge)], flush=True)
