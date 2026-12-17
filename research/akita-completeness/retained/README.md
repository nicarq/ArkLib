# Which L2 images can we remove from the L3 energy test?

The latest [argument](argument.md) covers **90 of the 300 T2 images for every fixed honest root**. It can cover up to **240** by checking which setup entries each group of ten outputs shares with earlier folds. A failed check leaves the corresponding energies in the test. The protocol, challenges, caps and [73,231-byte proof](../refs/schedule-catalog.tsv#L94) stay unchanged.

The [previous test](../carry/next.md#extension-using-a-local-rank-test-on-the-root) needed the unused tail of the setup to absorb every shift of its first 640 entries for the relevant root rows. We can now handle some observations that reveal the reused entries exactly. For instance, a [rank-89 root](argument.md#examples) with the entire tail zero qualifies for all 240. Six blocks containing nonlinear suffix data are still outside this calculation. Coverage is local to one block at a time. A covered image may be identically zero.

## Probability statement

Fix any admitted root and ordinary query independently of the ideal setup and coins on the direct, one-group 30-variable fp32 dense schedule. Let $J$ mean that the prover reaches L3 and $H$ that all 4,096 coefficient proposals fail there. For each history compute two [weighted column scores](argument.md#two-tests-for-the-same-history) using the L2 input in place of the realized partial openings. Under the stated ideal oracle and setup assumptions,

$$
\Pr[J\land H]\le
\Pr[J\land V_{\rm mixed}>1{,}080{,}000{,}000
       \land V_{\rm full}>150{,}000{,}000]+8.96324\cdot10^{-7}.
$$

The last term alone is below $2^{-20}$. The probability on the right is still unknown. In particular, the size of that term gives no upper bound on total honest failure by itself. The two scores trade a larger allowed deviation against covering more images. Either can suffice on a particular history.

**A consequence for every admitted root.** In either plan we may [choose whole blocks after seeing the energies](argument.md#choosing-blocks-after-the-history). This lets us keep the previous 90-image score whenever it wins. Its sufficient threshold rises from 980 million to 1.08 billion under the same $2^{-20}$ allowance. No assumption on the support or rank of the root is needed for that improvement.

The table counts images available for replacement. The score may use fewer.

| Fixed root or family | Mixed plan, out of 300 | Full plan, out of 300 |
|---|---:|---:|
| Any admitted root, guaranteed minimum | 90 | 90 |
| Arbitrary coefficients at six positions of each of six specified blocks | 176 | 234 |
| 56 scattered entries in the archived example | 172 | 220 |
| New family with 338 allowed prefix columns on 89 rows | 180 | 240 |
| Root satisfying the original tail condition | 180 | 240 |

All eleven saved histories pass both tests. The largest [previous score](../excess/results.tsv) was 268,006,418. For the mixed plan, [always replacing eligible energies](results.tsv) gives a maximum of 157,374,812. [Choosing blocks](choices.tsv) lowers it to 149,964,305. The full plan has maximum 86,363,311 either way. The examples helped choose the tests and supply no estimate of their probability.

## Verification and remaining work

Run `bash retained/replay.sh` from the research directory with the local Lean 4.36 package cache. The [replay](replay.log) checks the [18 Lean axiom lists](axioms.log), [exact bounds](bounds.tsv), [physical layout](layout.txt), eleven witness hashes, the saved partial-opening certificates and both scores. The [argument](argument.md) separates the Lean lemmas from the probability reasoning and numerical checks outside Lean. The four [IACR Graphify leads](graph.json) include the likelihood comparison used for the setup.

The next target is the probability that the uncovered images, response digits and input-dependent partial-opening charges make both scores large. For the mixed plan the [two earlier bounds](../excess/separation.md) can be relaxed to weighted norms of 19,000 for uncovered images and 13,800 for response and opening charges. We also need the distribution passed to L4 after the first accepted L3 nonce. The averaged completeness claim and the stronger claim for each reachable transcript remain open.
