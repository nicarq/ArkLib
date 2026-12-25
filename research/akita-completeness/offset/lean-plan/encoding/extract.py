"""Prints named declarations of Model.lean verbatim, each with its doc comment."""
import re
import sys


def blocks(lines):
    start = None
    for i, line in enumerate(lines + [""]):
        if line.strip() == "":
            if start is not None:
                yield start, i
            start = None
        elif start is None:
            start = i


def main():
    path, names = sys.argv[1], sys.argv[2:]
    lines = open(path).read().split("\n")
    found = {}
    for a, b in blocks(lines):
        for line in lines[a:b]:
            m = re.match(r"(?:noncomputable )?(?:def|abbrev|structure|theorem|instance) (\S+)", line)
            if m:
                found.setdefault(m.group(1), "\n".join(lines[a:b]))
                break
    for name in names:
        print(found[name])
        print()


if __name__ == "__main__":
    main()
