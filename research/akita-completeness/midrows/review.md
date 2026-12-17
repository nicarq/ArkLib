# Verification record and limitations

For a full replay run from the private research directory

    bash midrows/replay.sh

The stored run consists of [the preceding chain](prior.log) and [the new checks](local.log). The latter can also run separately with the flag --local. They reproduce [the layout](layout.json), [isolation counts](isolation.json) and [energy bounds](bounds.json) by exact comparison. No change to either implementation or to any challenge draw is involved.

The [13 new tests](test_nine.py) bring the cumulative count to 207. They check the tail, which S1 rows are affected, small-support cyclic counts by exhaustive enumeration, a finite mask example with a deliberately bad fiber, packed tap recovery, shifts and projection signs, carry bins and single-coordinate degeneracies. They also recompute every uncharged band exponent for the three main estimates at 64 decimal digits, 798 values in total. That calculation shares earlier moment inputs. It is a check against arithmetic and transcription error, not independent validation of the model. The first carry count used a common offset giving 60 records. The final bound uses 73 to allow a different offset at every companion value. All three thresholds and stated bit counts survived that correction.

The five new [Lean lemmas](Three.lean) cover a scalar cubic inequality, the resulting finite three-factor moment inequality, one recovery equation for a projected pair, the injective kernel labeling and a deterministic budget implication. Lean 4.36.0 reported only subsets of propext, Classical.choice and Quot.sound. The argument for the shared tape, the rank estimates, the source correspondence, the probability integrations and the final completeness goal are not formalized end to end. The overall result is a written derivation with checked subclaims for the given family.

## Source and consultation record

The [IACR Graphify output](graph.json) identifies [Akita, ePrint 2026/1983](https://eprint.iacr.org/2026/1983) and the [shared batch semantics on page 38 of the snapshot](http://192.168.1.112:8765/v1/papers/2026/1983/pdf?snapshot=f166a33b45060d8e559ddfd8740d26ccf5b6b12dbff6cecbe00c4bc0b897b23b#page=38). The downloaded snapshot matched the [saved PDF](../refs/akita.pdf) with SHA-256 f35c9a3ae56b515789ab8ce90267d34f60785454ef0c75bfcf1470712278d5b5. The specific source of the repeated B matrix and tap order is [pages 35–36](../refs/akita.pdf#page=35). The extension-field partials and packing use pages 23 and 41–44. See the [public text](https://opencryptology.org/2026/1983/text) and [pinned source list](../refs.md). These sources specify the protocol. The new bounds are the calculations in this directory.

Two [private](rank.txt) [prompts](projection.txt) invited Claude to use its own IACR skill with Graphify. Its [first response](rank-reply.txt) explicitly said it did not run that search. The proposed argument assumed fresh matrix entries after earlier observations. I did not use that assumption. The [follow-up](projection-reply.txt) was declined by the service. The paired-tap calculation uses the full tuple of small dual coefficients in the big projection and proves the required short recovery order separately. Neither consultation constitutes independent verification.

## Next check

For row 4, map the D1 observation on the odd slots used for the B1 test and compute the dimension lost when those directions must also keep D1 fixed. A surjectivity claim about B1 alone cannot establish this. The cost of the existing partial estimates also needs improvement. At the reference high plane the eight-row calculation has less of a deficit than the nine-row one.
