"""Writes STATEMENT.md from the sources that build.py compiled (build/*.lean) and from the output
Lean printed for Theorem81 (build/Theorem81.out). Every Lean block in STATEMENT.md is copied by
this script; none is typed by hand. Usage: python3 -I statement.py
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
BUILD = os.environ.get("AX_BUILD", os.path.join(HERE, "build"))
HEAD = re.compile(r"^(?:noncomputable )?(?:theorem|def|structure|abbrev) (\S+)")


def lines_of(module):
    with open(os.path.join(BUILD, module + ".lean"), encoding="utf-8") as f:
        return f.read().split("\n")


def block(module, name):
    """The declaration `name` of a compiled module: its doc comment and its lines up to the first
    blank line."""
    lines = lines_of(module)
    hits = [i for i, l in enumerate(lines) if (m := HEAD.match(l)) and m.group(1) == name]
    if len(hits) != 1:
        sys.exit("%s: %d declarations named %s" % (module, len(hits), name))
    start = end = hits[0]
    if lines[start - 1].rstrip().endswith("-/"):
        start -= 1
        while not lines[start].startswith("/-"):
            start -= 1
    while end < len(lines) and lines[end].strip():
        end += 1
    return "\n".join(lines[start:end])


def lean(*items):
    return "```lean\n" + "\n\n".join(block(m, n) for m, n in items) + "\n```"


def axioms(*names):
    with open(os.path.join(BUILD, "Theorem81.out"), encoding="utf-8") as f:
        out = f.read()
    found = []
    for n in names:
        m = re.search(r"^'%s' depends on axioms: \[[^\]]*\]" % re.escape(n), out, re.M)
        if not m:
            sys.exit("no axioms line for " + n)
        found.append(m.group(0))
    return "```\n" + "\n".join(found) + "\n```"


M, R, T = "ModelExact", "AxResponseDerivation", "Theorem81"
TEXT = """# The abort bound of the edited Akita protocol: what Lean accepted

This file is written by `assembly/statement.py` after `assembly/check.sh` exits with code 0. Every
Lean block is copied by the script from the sources that were compiled (`assembly/build/*.lean`),
and the axiom lines are copied from Lean's output. The declarations are in the namespaces
`AkitaOffset` and `AkitaOffset.C1`. Lean 4.36.0, Mathlib as pinned by ArkLib.

## The theorem

{theorem}

Lean printed:

{axioms}

In words: for every wire layout `W` and every request `x`, draw every oracle answer uniformly and
independently. The prover P_256 of the model, run on `x` with all offsets derived through the side
digest, returns no proof with probability at most `B^256 + epsPow + epsSamp + epsColl`. The second
theorem gives the same with the smaller per-chain constant `Bexact`. `epsExact_le_rpow` bounds that
right-hand side by `2^(-162.05)`.

The theorem has no hypothesis other than `W : WireR`. The fields of `WireR` are listed below. Lean
also accepted `WireR.nonempty`, so a layout exists.

## What `AbortBound` says

{abort}

`uniformPr` is the uniform probability on a finite type, and `uPr` is the same with the classical
decidability instance:

{upr}

## The constants

{consts}

## The model the theorem is about

`DerivedChainModel` and its parent `FoldChainModel` only name the parts of a model:

{models}

`C1DerivedR W` is the model the theorem is stated for. Its ideal part is `C1Ideal`:

{derived}

`C1Spec`, `splitE`, `WireR.runOn` and `WireR.streams` are defined in `ModelExact.lean` and
`ResponseDerivation.lean`. They are several thousand lines and are not copied here. A reader who
does not read them takes on trust that they describe the edited protocol.

## The wire layout `WireR`, every field

`WireR` extends `WireR0`, which extends `Wire0`. The theorem holds for every value of these fields.

{wire}

`len_le` is the absorb-count hypothesis: the live channel of one root phase makes at most 75,245
non-empty absorbs. The number is read from the code and is not derived in Lean.

## The filter

The request has no filter field. Every request uses `outerFilter`:

{filter}

## What the theorem does not cover

- **The hash functions are idealised.** The oracles are independent, uniformly random functions:
  the probability space is a uniform product with one coordinate per answer. The reduction from
  one Keccak permutation to independent random oracles is not in Lean.
- **Message contents are abstract.** `Msg`, `nonce`, `perm`, `head`, `y0`, `body`, `wperm`, `pub`
  and `ctr` are quantified over. Lean does not check that any particular value of them is the byte
  layout of the code. `len_le` is a hypothesis carried by `W`.
- **Model against code.** That `C1Spec` and `C1DerivedR` describe the edited protocol at Akita
  999b59f0 rests on reading the code and on run-based audits (the layout facts L1 to L17 and K1
  to K5 of `completeness-final.md`), not on Lean. No code implements the full edit.
- **The filter is not the code's filter.** `outerFilter` accepts a mask exactly when
  `ρ(c) ≤ 13`. The code at Akita 999b59f0 uses an integer operator-norm test, which is a
  different acceptance set. The theorem is about a protocol whose filter is the exact one.
- **The request is non-adaptive.** `x` is fixed before the answers are drawn. A request chosen
  after oracle queries is not covered.
- **Acceptance is not covered.** The theorem bounds the probability that the prover aborts. That
  the verifier accepts the proof the prover returns is a separate paper proof
  (`completeness-final.md` Theorem 3.10) and is not in Lean.
- **One configuration.** The model is configuration C1 with `M_0 = 0` under policy P_256.
- **The Fiat-Shamir oracle is idealised by construction.** Challenge, proof-of-work and
  field-pool answers are independent uniform coordinates indexed by phase, stage, attempt, site
  and counter, not an oracle keyed by the absorbed prefix. That distinct transcripts give
  independent answers is built into the types and is not proved. `H_side` and `H_off` are
  genuine function tables.
- **Stand-ins inside the model.** The zero-tensor event is "one of the 94 challenge elements is
  zero", not the real factor formula (same probability bound). The setup scalars are a
  placeholder that no statement reads. `riceBits` assumes the usual zigzag map. `build1` and
  `build2` are arbitrary request maps, so Lean says nothing about how the first two stages are
  built. `WireR.nonempty` is shown by a toy value, not by the protocol's layout.
"""


def main():
    text = TEXT.format(
        theorem=lean((T, "theorem81_final"), (T, "theorem81_final_exact"), (T, "epsExact_le_rpow")),
        axioms=axioms("AkitaOffset.C1.theorem81_final", "AkitaOffset.C1.theorem81_final_exact",
                      "AkitaOffset.epsExact_le_rpow"),
        abort=lean((M, "AbortBound")),
        upr=lean((M, "uniformPr"), (M, "uPr")),
        consts=lean((M, "B"), (M, "Bexact"), (M, "epsPow"), (M, "epsSamp"), (M, "epsColl")),
        models=lean((M, "FoldChainModel"), (M, "DerivedChainModel")),
        derived=lean((R, "C1DerivedR"), (M, "C1Ideal")),
        wire=lean((R, "Wire0"), (R, "WireR0"), (R, "WireR")),
        filter=lean((M, "evalOdd"), (M, "Outer"), (M, "Filter"), (M, "outerFilter"),
                    (M, "Request.filter")))
    with open(os.path.join(HERE, "STATEMENT.md"), "w", encoding="utf-8") as f:
        f.write(text)


main()
