from collections import Counter, defaultdict
from geometry import D, TARGETS, EARLY, copies, tags, free_columns


def scope():
    out=defaultdict(list)
    needed={256*r+j for r in range(60)
            for j in (D if r in EARLY else D|TARGETS)}
    for c in range(2560):
        slots=set(range(6*c,6*c+6))
        if c==2432:
            out["last"].append(c)
        elif slots.isdisjoint(needed):
            out["untested"].append(c)
        elif 6*c in needed:
            out["mask" if 6*c//256 in EARLY else "zero"].append(c)
        else:
            out["upper"].append(c)
    return out


def audit():
    unobserved=set(range(1024))-set(range(11,1013))
    assert len(unobserved)==22
    categories=scope()
    counts={key:len(value) for key,value in categories.items()}
    assert sum(counts.values())==2560 and counts["mask"]==384 and counts["last"]==1
    assert counts["untested"]==1207 and counts["upper"]+counts["zero"]==968
    assert set(free_columns())<=set(categories["untested"])
    assert 45 in categories["upper"]
    for k in range(22):
        shared=copies(k)
        assert shared<=unobserved and len(shared)==k+1
        locations=tags(k)
        columns=Counter(locations)
        for key in ("mask","last"):
            assert all(columns[c]==1 for c in categories[key])
        assert all(columns[c]==0 for c in categories["zero"])
        assert all(columns[c]<=1 for c in categories["upper"])
        assert len(columns)-len({locations[i] for i in unobserved})==1002
    print("Column restrictions",sorted(counts.items()))
    print("All 22 constructions meet the broader test, rank gain over the exterior 1002.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    audit()
