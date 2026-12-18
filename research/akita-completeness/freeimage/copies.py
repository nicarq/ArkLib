from collections import Counter
from pathlib import Path
import sys

from positions import ANCHORS, AUX, BAD, ROOT, SITES, assignments, placement, raw, sample

sys.path.insert(0, str(ROOT))
from coupled import fixture


def selected():
    return (sample(180)-{280, 536, 792}) | {286, 542, 798}


def visibility():
    slots = {raw(r, j) for r in range(65, 110) for j in range(16, 256)
             if not 128 <= j < 195}
    multipliers = {i for i in range(1024) if 2 <= i%128 < 24 or i%128 in AUX}
    assert len(slots-{-1}) == 772
    return (slots-{-1}) | multipliers


def duplicates():
    available = set(range(1024))-visibility()-selected()
    assert len(available) == 197
    pairs = {}
    for i in sorted(ANCHORS):
        j = min(x for x in available if x%128 >= 59)
        available.remove(j)
        pairs[i] = j
    pairs.update(zip(sorted(selected()-ANCHORS), sorted(available)))
    return pairs


def local_checks():
    tags = selected()
    assert len(tags) == 180 and tags < sample(256)
    assert min(placement(tags, 12)) >= 0
    assert not tags.intersection({280, 536, 792})
    cells = set(range(32, 128)) | set(range(195, 256))
    observed = {raw(x, j) for x in set(SITES)-BAD for j in cells}
    assert observed <= visibility()
    sources = {128*b+j//11 for b in range(8) for j in cells}
    assert sources <= visibility()
    counts = []
    for x in sorted(set(SITES)-BAD):
        group = Counter(raw(x, j) for j in cells)
        assert any(group[i] == 11 for i in tags-sources if i%128 >= 24 and i%128 not in AUX)
        counts.append(sum(group[i] for i in tags))
    assert min(counts) == 22
    for x in (77, 88, 99):
        assert not any(sum(raw(x, j) == i for j in cells) == 11
                       for i in sample(180) if i%128 >= 24 and i%128 not in AUX)
    print("visible indices, local low slots, minimum candidates", len(visibility()), len(cells), min(counts))
    pairs = duplicates()
    assert set(pairs) == tags and len(set(pairs.values())) == 180
    assert not (set(pairs.values()) & (visibility() | tags))
    for i in ANCHORS:
        assert i%128 >= 59 and pairs[i]%128 >= 59
    for i, j in pairs.items():
        assert i != j
        assert all((16768+11*j+u)%256 in set(range(16)) | set(range(128, 195))
                   for u in range(11))
    print("copies, invisible positions, spare positions", len(pairs), 197, 197-len(pairs))
    print("old low certificate fails on 77, 88 and 99 with the reduced address set")


def rows(name):
    assert name == "copies"
    _, columns = assignments(180)
    tags = dict(zip(sorted(selected()), columns, strict=True))
    tags.update({j: tags[i] for i, j in duplicates().items()})
    for i in range(1024):
        row = [1]*2560
        if i in tags:
            row[tags[i]] += 1
        yield row


def verify(name):
    local_checks()
    labels = [next((c for c, a in enumerate(v) if a == 2), None) for v in rows(name)]
    assert all(labels[i] == labels[j] for i, j in duplicates().items())
    assert len(set(labels)) == 181
    assert min(Counter(labels).values()) == 2 and labels.count(None) == 664
    assert len({labels[i] for i in visibility()-selected()}) == 1
    assert len({labels[i] for i in visibility() | selected()}) == 181
    assert len({labels[i] for i in set(range(1024))-selected()}) == 181
    Path("selected").write_text("".join(f"{i} {labels[i]}\n" for i in sorted(selected())))
    print("rank, visible increment, global increment, globally unique images", 181, 180, 0, 0)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    fixture.rows = rows
    fixture.verify = verify
    fixture.stage("copies")
