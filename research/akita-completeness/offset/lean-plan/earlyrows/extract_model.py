"""Copies the Model.lean declarations that the early rows read, with identical text.

Usage: python3 -I extract_model.py <Model.lean>   (prints Lean source)
"""
import re
import sys

TOP = ["uniformPr", "uPr"]
C1 = ["packCoef", "pack", "negMul", "embed", "colexSets", "colexSet", "signedMask", "mask31",
      "L0Unrank", "mask0", "S0", "S1", "S2", "foldZ", "InRange", "At", "fAt", "nAt",
      "z0", "ok0", "z1", "ok1", "cells2", "y2", "ok2", "Row0", "Row1", "Row2"]


def blocks(text):
    out = {}
    for blk in re.split(r"\n\s*\n", text):
        m = re.search(r"^(?:def|abbrev|structure|instance|theorem) (\S+)", blk, re.M)
        if m:
            out.setdefault(m.group(1), blk.strip("\n"))
    return out


def main():
    text = open(sys.argv[1]).read()
    head, c1 = text.split("\nnamespace C1\n", 1)
    b_top, b_c1 = blocks(head), blocks(c1)
    print("namespace AkitaOffset\n")
    for n in TOP:
        print(b_top[n] + "\n")
    print("namespace C1\n")
    for n in C1:
        print(b_c1[n] + "\n")
    print("end C1\n\nend AkitaOffset")


main()
