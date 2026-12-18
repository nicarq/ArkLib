# Removing the last four image values from a prefix test

The direct fp32 profile stays at [73,231 bytes](../refs/schedule-catalog.tsv#L94). All changes are local to the analysis. Setup addresses, challenge laws, retries and proof contents are unchanged.

## Result

**For every fixed admitted root and ordinary query**, the [updated prefix estimate](cost.md#event-and-estimates) lowers the additive allowance from 0.9546% to 0.9446% at the same 490 billion test with fallback. The remaining event is unchanged. For the 1% diagnostic on L3 exhaustion, the [new sufficient condition](cost.md#charge-exceptional-prefixes-directly) permits a sixth norm of 27 billion for the combined excess plus the same retained cutoff budget. The previous condition asked for a sum of eighth norms at most 9 billion. Neither bound on the distribution is established for all witnesses.

**For three restricted classes**, the main prefix test no longer needs any actual T2 values. The [periodic family, repeated bands and two-type input](argument.md#claim-and-scope) cover five reconstructed examples, including both where the previous condition on row 108 always fails. The two-type calculation requires a zero root partial opening. For periodic roots the earlier response tests need nonzero anchors. With $I$ denoting arrival at the L2 search, $J$ arrival at L3 and $H$ exhaustion of the L3 attempts, the result in the ideal shared setup is
$$
  \Pr[J\land H]\le\Pr[I\land D>5261402320]+0.007847.
$$
Here $D$ is the [column surcharge](../score/exceptions.md#pay-for-the-excess) computed from the earlier source. At the 1% diagnostic the unknown mass may be at most 2,153 per million. An alternative sufficient condition is $\|1_I D\|_6\le32.8$ billion. This alternative needs no fallback or retained cutoff estimate. Both statements average over reached histories. The additive allowance alone is not a failure rate.

## What changed in the proof

The earlier method conditioned on almost all T1 values and then needed a fresh row 108. In the two difficult examples, that row equals row 97 or 75. The [new proof](argument.md) keeps all the T1 values and uses randomness in the two later B1 reductions. The bit encoding of the compression products is cheap to count even after charging all the ordinary observations. An ordered test on two pairs of outputs leaves enough setup columns available to preserve those earlier observations. The comparisons are local to each pair.

| Fixed input | Root check | $D$ in price units |
|---|---|---:|
| Constant | Period one | 150,286,694 |
| Alternating | Period two | 475,578,680 |
| Field | Period eight, nonzero four-row minor in each factor | 1,803,702,590 |
| Two row types | $E_0=0$ and row 108 repeats row 97 | 0 |
| Repeated bands | Row 108 repeats row 75 | 0 |

The [physical checks](physical.log) and [band checks](bands.log) reconstruct five witnesses. [rates.py](rates.py) reads the earlier [three surcharge records](../score/flexible.log) and [two sets of column limits](../score/examples.log). All five examples use the same reference tape. Their small surcharges give no frequency estimate.

## Verification

Run `bash unseen/replay.sh` from the research archive. For fresh inputs to the earlier cost records, also run `bash score/replay.sh` and `bash score/flexible.sh`.

* [Binary.lean](Binary.lean) checks 24 supporting results, including the recurrence, one-factor shift, subspace budget, scalar majorant, averaging and fallback implications. See the [axiom list](axioms.log). The conditioning argument, its identification with the physical schedule and the end-to-end claim are outside those Lean declarations.
* [paths.py](paths.py) and [bands.py](bands.py) check repair paths, row layouts and exact rank charges. Negative controls include reversing a needed ordering, pairing adjacent rows, dropping one rank dimension at the stated precision and omitting the one-factor saving.
* [physical.cpp](physical.cpp) checks CRT minors, digit positions, bit recovery, periodic rows and 17,400 signed column identities. [rates.py](rates.py) computes the [probability allowances](rates.log) by integer and rational arithmetic. These deterministic tests are separate from the mathematical distribution argument.

## IACR Graphify

Eight searches produced [seven saved references from six papers](graph.json). The paper hashes were matched to the local snapshot. The following ideas informed the proof. The bounds here are specific to Akita.

* [Stochastic Secret Sharing with 1-Bit Shares, Claim 5.2](https://eprint.iacr.org/2024/1053), [indexed page 28](http://192.168.1.112:8765/v1/papers/2024/1053/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=28). Restricting a linear map after certain coordinates have been revealed suggested testing the remaining rank directly.
* [Grand Danois](https://eprint.iacr.org/2026/1196), [indexed page 5](http://192.168.1.112:8765/v1/papers/2026/1196/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=5). The rotation representation suggested separating whole product observations from ordinary coefficients. Its [page 15 heuristic](http://192.168.1.112:8765/v1/papers/2026/1196/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=15) is outside the argument.
* [Leftover Hash Lemma(s) Over Cyclotomic Rings](https://eprint.iacr.org/2025/1080), [indexed page 26](http://192.168.1.112:8765/v1/papers/2025/1080/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=26). Separating the full-image event from the conditional calculation suggested charging the rank failure before using the conditional law.
* [A Constant-Rate Compiler for Continual Memory Leakage](https://eprint.iacr.org/2026/2715), [indexed page 50](http://192.168.1.112:8765/v1/papers/2026/2715/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=50). The limits of its leakage model motivated checking exactly when the multipliers become fixed. No leakage theorem is assumed.

## Weighted assessment

I estimate **78/100** against the [previous 77/100](../score/README.md#weighted-assessment). The rejection calculation moves from 7 to 8 out of 15 because the aggregate sixth-moment target is weaker and five examples no longer require the four retained images. I leave the target at 8/10, one fold at 14/15, shared setup at 29/30, recursive distribution at 17/25 and end-to-end verification at 2/5. This judgment is about remaining work. The actual law of the surcharge and retained cells and the extension through L4 still dominate the uncertainty.

Next, bound the sixth norm of the positive combined excess directly under honest L0 and L1 draws. On the new classes this reduces to the surcharge in the source. For arbitrary inputs the retained-image cutoff and excess remain part of the same task.
