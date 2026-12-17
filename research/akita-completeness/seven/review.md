# Reproduction and evidence

Run from the private research folder

    bash seven/replay.sh

[Full replay](replay.log) includes the earlier Rust packing replay, 168 inherited tests and their Lean checks, regeneration of three new certificates, [14 new tests](test_rows.py) and [eight Lean lemmas](Response.lean). The new Lean 4.36.0 checks report only subsets of propext, Classical.choice and Quot.sound. They verify lifting from a supplied inverse modulo two, cancellation, the CRT norm implication, a finite pivot count, elimination of one coefficient, an onto correction identity, the availability weights and the budget sum. They do not formalize all of Akita, the schedule correspondence, the rank theorem, probability integrations or end-to-end completeness.

The independent checks enumerate small Hankel matrices, distinguish recovery of signs modulo 16 from recovery of support modulo two, exercise a shared linear compensation map, check every one-axis degeneracy, and recompute the 152 uniform band exponents at 64-digit precision using the earlier response moments. An occupancy calculation independent of inclusion–exclusion checks the assignment count. [The search for weights](choose.py) uses floating point only for exploration. The reported upper bounds come from [rational outward arithmetic](six.py). [The independent reference](reference.py) is a comparison distribution.

## Sources and challenges to the argument

* [IACR Graphify search](graph.json) led to [Akita, ePrint 2026/1983](https://eprint.iacr.org/2026/1983). The [snapshot evidence on page 38](http://192.168.1.112:8765/v1/papers/2026/1983/pdf?snapshot=f166a33b45060d8e559ddfd8740d26ccf5b6b12dbff6cecbe00c4bc0b897b23b#page=38) concerns the shared opening context. The frozen PDF was retrieved and its SHA-256 agreed with the [local copy](../refs/akita.pdf). Pages 23, 32, 35–36, 41–44 and Appendix L provide the embedding, shared setup, slice and response layout. The new bound is a derivation for the stated model.
* [A second Graphify search](hankel-graph.json) did not establish the finite-field rank count. We checked [Dwivedi and Grinberg](https://arxiv.org/pdf/2109.05415#page=1) and included a self-contained weaker count in [the setup note](setup.md).
* Three private questions explicitly invited Claude Opus to use its IACR skill with Graphify. The [first answer](pivots-reply.txt) discussed restricting to untouched addresses. The [second](overlap-reply.txt) highlighted signs and the distinction between rings and fields. Its suggestion to work entirely modulo two would discard signs. The proof uses modulo two for the initial inverse, modulo 16 for recovering signs, and two CRT fields for the rank. The [third](hankel-reply.txt) highlighted the simultaneous tuple count and the affine contribution of other slices. All parity, tap and interval choices are fixed by the public layout and the fixed input before any random draws. These consultations are not proof certificates.

Everything here is local research. No implementation or proof format changed.
