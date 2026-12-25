#!/usr/bin/env python3
"""Copies from ../Pi3Rows.lean, with identical text, the definitions that the statements of its
final theorems mention, and writes the structure `Pi3.Pi3Kernel` whose fields are those statements.

A definition is copied from its doc comment (if any) to the next blank line or declaration. A field is the text
of the theorem between its name and `:= by`; for `coeff_sound` the binders become `∀`/`→` and the
hypothesis `chkK k = true` is dropped (the assembly supplies it with `chk_all`)."""
import re
import sys
from pathlib import Path

src = (Path(__file__).resolve().parent.parent / "Pi3Rows.lean").read_text().split("\n")

DEFS = ["W", "L", "NL", "W2", "RS", "ksum", "kS", "kA", "kB", "kT", "fac", "cntU", "cylA", "cylFixed",
        "status", "unitX1", "unitX2", "ufacY", "cylY", "cylGF", "rowGF", "rowDig", "upN", "loN", "rowP",
        "uP", "xP", "consts", "cst", "psiN", "binN", "Q", "r6", "r5", "chooseK", "lateW", "term"]


def find(prefixes, name):
    for i, ln in enumerate(src):
        for p in prefixes:
            if ln.startswith(p + name + " ") or ln == p + name:
                return i
    sys.exit("missing " + name)


def block(name):
    i = find(["def ", "noncomputable def "], name)
    j = i + 1
    while src[j].strip() and not src[j].startswith(("def ", "theorem ", "noncomputable def ", "/--")):
        j += 1
    k = i
    if src[i - 1].rstrip().endswith("-/"):
        k = i - 1
        while not src[k].startswith("/--"):
            k -= 1
    return "\n".join(src[k:j])


def statement(name):
    i = find(["theorem "], name)
    j = i
    while ":= by" not in src[j]:
        j += 1
    text = "\n".join(src[i:j + 1])
    text = text[len("theorem " + name):]
    return text[:text.index(":= by")].rstrip()


out = ["namespace Pi3", "", "section Kernels", "",
       "variable {R : Type*} [Semiring R] (cnt : ℕ → ℕ) (tot : ℕ) (x : R)", ""]
for d in DEFS:
    if d == "cntU":
        out += ["end Kernels", ""]
    out += [block(d), ""]

cs = statement("coeff_sound")
head = " (k : ℕ) (hk : k < 128) (hc : chkK k = true) (s : ℕ) :"
assert cs.startswith(head), cs[:80]
cs = cs[len(head):]
tl = statement("total_le")
rg = statement("rowGF_le_rowP")
rg_head = " (k i : ℕ) (hi : i < L) :"
assert rg.startswith(rg_head)
out += ["/-- The final facts of `Pi3Rows.lean` that the L3 row uses, with the text of that file: the",
        "fields are `fun k hk s => coeff_sound k hk (chk_all k hk) s`, `total_le`, `rowGF_le_rowP`,",
        "`r6_spec`, `r5_spec` and `h1_spec`. -/",
        "structure Pi3Kernel : Prop where",
        "  coeff_sound : ∀ (k : ℕ), k < 128 → ∀ (s : ℕ)," + cs,
        "  total_le" + tl,
        "  rowGF_le_rowP : ∀ (k i : ℕ), i < L →" + rg[len(rg_head):],
        "  r6_spec" + statement("r6_spec"),
        "  r5_spec" + statement("r5_spec"),
        "  h1_spec" + statement("h1_spec"),
        "", "end Pi3", ""]
print("\n".join(out))
