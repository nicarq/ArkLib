"""Prints named declarations of a Lean file verbatim, each with its doc comment.

Usage: python3 -I extract.py FILE NAME... A block is a run of lines between blank lines; it is
named by its first declaration line. `instance:Good` names the `DecidablePred` instance of
`Good`. A missing name is an error."""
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
            m = re.match(r"(?:noncomputable )?(?:def|abbrev|structure|theorem) (\S+)", line)
            if m:
                found.setdefault(m.group(1), "\n".join(lines[a:b]))
                break
            m = re.match(r"instance : DecidablePred \((\w+)", line)
            if m:
                found.setdefault("instance:" + m.group(1), "\n".join(lines[a:b]))
                break
    for name in names:
        if name not in found:
            sys.exit(f"{path}: no declaration {name}")
        print(found[name])
        print()


if __name__ == "__main__":
    main()
