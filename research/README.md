# Local Akita completeness research

The [research log](akita-completeness/README.md) records attempts to justify honest witness bounds at the original proof size. The full completeness claim is open. This private working archive includes source snapshots, research correspondence with a model, machine-local paths, experimental data, failure cases, proofs and reproduction logs. Keep it local. Any future public contribution needs separate preparation and attribution.

Start with [the column study and L4 review](akita-completeness/columnlaw/review.md). It includes the Lean audit, the reproducible 70-entry table and the open cases.

See [direct L3 exhaustion](akita-completeness/directl3/README.md). The new calculation bounds the actual rejection probability using one analysis column. Six reconstructed histories clear 0.4%. For arbitrary roots [the remaining expectation](akita-completeness/directl3/marginal.md#charging-only-the-remaining-histories) concerns the distribution of earlier folds. The [alternative price bound](akita-completeness/directl3/images.md) removes 126 image values under the shared setup.

See [simultaneous failure in twelve blocks](akita-completeness/blockcover/README.md). A fixed-root rank test and a separate rank-three family have simultaneous projection guarantees. Several partial projections can also be combined. The [remaining estimate](akita-completeness/blockcover/pairs.md) caps a whole column pair and reduces an initial sufficient test to 70 classes. Its frequency for arbitrary roots remains open.

See [low-row dependence with inactive blocks](akita-completeness/lowrankcost/README.md). The one-block bound tolerates 48 bits of missing local information. On eligible histories the existing allowance covers parity even with complete dependence between columns. The remaining [nonconstant products](akita-completeness/lowrankcost/residual.md), leading square, eligibility and L4 tail still need general bounds.

See [fourth-order low-row dependence](akita-completeness/fourrows/README.md). In the [shared-mask calculation](akita-completeness/pairmass/README.md), the low-row contribution is at most one part per million plus a weighted residual. Three of twelve blocks suffice per term. The remaining low cost fits the proposed allowance for several classes under explicit hypotheses. Its general bound, the first-harmonic square and the history conditions are open.

See [joint failure of all six L3 tests](akita-completeness/exteriorlaw/README.md). The [matched models](akita-completeness/exteriorlaw/obstruction.md) show why even exact single-column distributions can leave this event unresolved. The [pair calculation](akita-completeness/exteriorlaw/pairs.md) gives two sufficient estimates to pursue for arbitrary inputs. The [family bound](akita-completeness/exteriorlaw/families.md) covers specific inputs at every rank. The probability of failing all tests is distinct from the probability of exhausting the search.

See [reached L3 and L4 probabilities](akita-completeness/historymass/README.md). For every fixed honest request in the ideal model, eight L4 image energies sum to less than 1,029,572 except on reached mass below $2^{-64}$. [Six tests](akita-completeness/historymass/columns.md) give L3 pass floors of 2% through 60%. The unrestricted probability of missing all tests and the [remaining L4 energy tail](akita-completeness/historymass/README.md#what-remains) are open. The proof stays at 73,231 bytes.

See [L3 selection and L4 retries](akita-completeness/admissionlaw/README.md). For any fixed legal L4 input of energy at most 25,033,103 the conditional exhaustion bound is **0.0646%** in the ideal model. Some L3 input classes admit much stronger bounds on both searches at once. The [weighted assessment](akita-completeness/admissionlaw/progress.md) lists the outstanding obligations for arbitrary roots. The proof remains at 73,231 bytes.

See [L3 for nonperiodic columns](akita-completeness/sidelaw/README.md). Two explicit placements give joint bounds of **0.6058%** and **0.6514%** for reaching L3 and exhausting 4,096 proposals. The [input count](akita-completeness/sidelaw/counting.md) also covers most assignments on specified sets of coefficients of repeated templates. A fixed honest input can still be exceptional. The proof stays at 73,231 bytes. The unrestricted case and the accepted witness distribution through L4 are open.

See [L3 for repeated rows](akita-completeness/eleven/README.md). An active sixteen-row template with any column period from 1 through 10 gives a joint bound of **0.9577%** on reaching L3 and exhausting all 4,096 proposals in the ideal shared setup. This includes a rank-one family with sixteen dependent row types. The proof stays at 73,231 bytes. The [two-product estimate](akita-completeness/eleven/compression.md) has weaker requirements than the [final comparisons](akita-completeness/eleven/correction.md). General inputs and the transfer through selection into L4 are open.

See [the local L3 argument](akita-completeness/localspan/README.md). The [examples](akita-completeness/localspan/examples.md) include a rank-one input whose images are all determined by a single polynomial. For these examples the probability of reaching L3 and exhausting all 4,096 proposals is at most **0.8998%** on the ideal shared setup. The proof remains at 73,231 bytes. The result depends on the placement of the rows. Arbitrary inputs, the distribution after selection and L4 are still open.

See [L3 without a separate compression test](akita-completeness/quotientmix/README.md). The proof uses quotient digits already present in the 73,231-byte schedule. For the stated root activity, tail span and rank conditions it gives a joint L3 exhaustion bound of **3.6522%**. Marking all 57 relevant early rows improves the bound to **0.9116%**, even on a family where the earlier test fails on every draw. The full proof is a written argument with supporting Lean theorems and numerical checks. Unrestricted inputs and L4 remain open.

See [L3 without independent early pairs](akita-completeness/pairedlaw/README.md). This calculation removes all 35 early pair tests. Its examples have identical nonzero pairs in every layout. The joint bound on reaching L3 and exhausting 4,096 proposals is at most **0.9116%** on the fully marked examples and **0.9691%** with two rows omitted. The earlier block 15 allocation has been corrected and its numerical ceilings checked. The proof remains 73,231 bytes. Unrestricted inputs and L4 remain open.

See [L3 with two late compression products](akita-completeness/lateonly/README.md). The estimates cover a family where both old 16-row rank tests always fail. For each fixed ordinary query the probability of reaching L3 and exhausting all 4,096 proposals is at most **0.7329%** on that family. Two counting methods agree on the 103,219,200 panel orders per rank.

See [L3 with repeated early responses](akita-completeness/earlyspan/README.md). At rank 1,003 an example in which every root image depends on the others has a **0.6149%** bound on reaching L3 and exhausting all 4,096 coefficient proposals. The new tests cover dense examples with 24 through 60 independent early rows in steps of three. All 440 generated inputs have a bound of **0.6845%** or better. The proof remains 73,231 bytes. Unrestricted witnesses and L4 remain open.

See [L3 with repeated rows in arbitrary positions](akita-completeness/freerows/README.md). The joint bound on reaching L3 and exhausting all 4,096 coefficient proposals is **0.9881%** for up to 21 copies with independent representatives under the stated input conditions. A separate **0.9410%** bound covers a case with 639 rows in linear relations. Four examples and 20 supporting Lean lemmas accompany the argument. The proof remains 73,231 bytes. Unrestricted witnesses and L4 remain open.

See [L3 with zero early products](akita-completeness/zerorows/README.md). The previously uncovered identity example now has a **0.8966%** upper bound on reaching L3 and exhausting its 4,096 coefficient proposals. A family of ranks 1,003 through 1,024 has a **0.9410%** bound. The argument uses low digits from the previous response. It includes 19 supporting Lean declarations and three physical reconstructions. The 73,231-byte schedule stays fixed. Arbitrary roots and L4 remain open.

See [early response rank at L0](akita-completeness/maskrank/README.md). A new test gives a bound of **0.6058%** on reaching L3 and exhausting all coefficient attempts for a fixed example with 1,024 distinct entries in every column. A separate **0.6149%** bound holds for all but a $2^{-486}$ fraction of completions of 268,058 specified coordinates with the rest fixed arbitrarily. These results include 25 supporting Lean theorems and a full-rank example that misses the early test for every mask. The all-input claim and L4 remain open at 73,231 bytes.

See [dependent setup images at L3](akita-completeness/partialrank/README.md). The joint bound on reaching L3 and exhausting the coefficient attempts is **0.6058%** under the scalar repair and mask tests. The weaker CRT repair gives **0.6149%**. Both allow a combined rank deficit of 42 in arbitrary positions. The [two examples](akita-completeness/partialrank/README.md#two-related-examples) have 1,024 distinct rows and no individually free image. Fourteen supporting Lean declarations and an arithmetic replay accompany the written argument. The 73,231-byte proof is unchanged. The extension to arbitrary witnesses and L4 remains open.

See also [nonperiodic roots at L3](akita-completeness/freeimage/README.md). The probability of reaching L3 and exhausting all 4,096 coefficient attempts is at most **0.6748%** for the specified family. It includes examples of every rank from 181 to 1,024 under two structural conditions. [One rank-181 root](akita-completeness/freeimage/copies.md) has an identical copy of every setup image. The argument uses the ideal shared setup, preserves the 73,231-byte proof and leaves arbitrary roots and L4 open.

The [earlier L3 exhaustion calculation](akita-completeness/shiftprice/README.md) gives a [joint bound](akita-completeness/shiftprice/joint.md) of at most 0.9235% across the specified periodic family and at most 0.6925% on the unequal-column cases. The two concrete examples give 0.6720%.

See the [previous L3 probability bounds](akita-completeness/pairenergy/README.md). At 73,231 bytes the [calculation](akita-completeness/pairenergy/prices.md) bounds the joint exhaustion event by 3.8279% on the earlier narrow classes, 4.1659% for periodic inputs with unequal columns and 5.8427% across the stated periodic family. That calculation left the 1% diagnostic open.

See the [previous calculation for the middle digit](akita-completeness/rotloss/README.md). The [L3 bound](akita-completeness/rotloss/prices.md) leaves one trace event on the covered periodic, repeated-band and two-type inputs. Its fixed allowance is 0.9499% at the original trace ceiling. The trace probability, all-root extension and L4 remain open at 73,231 bytes.

See the earlier [two rotation tests](akita-completeness/shortspan/README.md). The [L3 calculation](akita-completeness/shortspan/cost.md) gives 0.8815% plus the probability of reaching L2 with either test failing on the 300-image classes. All seven example prefixes pass both tests. The probability under honest draws and the extension to all inputs and L4 remain open at 73,231 bytes.

See the earlier [joint low and middle digit estimates](akita-completeness/characters/README.md). The [mixed moment argument](akita-completeness/characters/law.md) costs less than 0.42 parts per million across 512 columns on the covered inputs. The [per-column calculation](akita-completeness/characters/cost.md) keeps the general L3 allowance. All seven examples pass the remaining tests, whose distribution and L4 extension are open.

See the earlier [L3 energy and parity results](akita-completeness/slices/README.md). The [general estimate](akita-completeness/slices/cost.md) covers the full retained energy range and gives 0.5112% plus an unknown prefix event at 400 billion. The [parity argument](akita-completeness/slices/collisions.md) bounds one term over the shared setup on three classes. The combined excess distribution and L4 remain open.

See the earlier [binary product result](akita-completeness/unseen/README.md). The [new argument](akita-completeness/unseen/argument.md) covers all 300 images on three restricted classes, including two examples that failed the previous rank test. For arbitrary fixed inputs the [revised estimate](akita-completeness/unseen/cost.md) gives an earlier prefix event plus 0.9446%. The probability of that event remains unknown.

See the earlier [preselection result](akita-completeness/score/README.md). The [general estimate](akita-completeness/score/argument.md) leaves one event before the L2 nonce search plus 0.9546%. Its probability is unknown. The [extension for exceptional columns](akita-completeness/score/exceptions.md) gives two sufficient local moment targets. Six reference prefixes have conditional bounds at most 0.7574% with the same 73,231-byte proof.

See the [response and final-block results](akita-completeness/response/README.md). The [general L3 calculation](akita-completeness/response/prices.md) lowers the additive allowance from 61 to 31 per million. The [four response blocks](akita-completeness/response/response.md) and [six later images](akita-completeness/response/boundary.md) bring the comparison to 296 images under explicit root conditions. The remaining score probability is open at 73,231 bytes.

See [the two-weight result](akita-completeness/puncture/README.md). The [root tests](akita-completeness/puncture/argument.md) allow arbitrary fixed ordinary openings independent of the random tape and proposals. The [rejection calculation](akita-completeness/puncture/loss.md) bounds block 15 by 43 per million under these tests. The universal guarantee remains 126 images and the proof stays at 73,231 bytes.

See the [result for rank-deficient roots](akita-completeness/quotient/README.md). The [count of remaining compression combinations](akita-completeness/quotient/argument.md) permits one fixed direction at every late position. The [three-weight case](akita-completeness/quotient/triples.md) uses an additional 225 shifts. The [local tests](akita-completeness/quotient/local.md) cover more rank-three roots. These are sufficient conditions for 136 images at 73,231 bytes. The universal guarantee remains 126.

See the [dependent compression results](akita-completeness/coupled/README.md). The [joint test](akita-completeness/coupled/pairs.md) accounts for carries, shared setup entries and duplicate pairs that change with position. The [second test](akita-completeness/coupled/shared.md) covers one random image used repeatedly with spanning coefficients. These extend the 136-image estimate to more roots at 73,231 bytes. The universal count remains 126.

See the [earlier block 15 results](akita-completeness/residual/README.md). [Late setup positions](akita-completeness/residual/late.md) let the probability argument preserve the opening and reveal fewer root images. A separate [rank test](akita-completeness/residual/aligned.md) uses the alignment of two response rows. The tests cover additional roots at the same proof size. The universal count remains 126.

See the [opposite-sign and identical-row results](akita-completeness/strips/README.md). The [sign estimate](akita-completeness/strips/sign.md) limits how many coordinates remain after eliminating fixed openings. [Interpolation across outputs](akita-completeness/strips/within.md) covers further cases, including inputs with five nonzero early images.

See the [dependent-image result and weighted assessment](akita-completeness/defect/README.md). One independent later image can suffice when it occurs with suitable coefficients. The [carry argument](akita-completeness/defect/elimination.md) includes signed ratios and doubling, and the [output estimates](akita-completeness/defect/head.md) cover the first strip under an explicit support condition.

See the [six-position result and weighted assessment](akita-completeness/planes/README.md). The [digit estimates](akita-completeness/planes/counting.md) permit two low digits to determine the response. [Matching addresses](akita-completeness/planes/paired.md) and [independent later images](akita-completeness/planes/later.md) also cover examples at full local rank. The three new classes retain the original proof size and require explicit root conditions.

See the [unequal-row result and weighted assessment](akita-completeness/coincident/README.md). The [dense-column estimate](akita-completeness/coincident/activation.md) controls one response digit event for arbitrary nonzero polynomials. Using that estimate for ten block 15 outputs still requires an address condition.

See the [block 15 result and weighted assessment](akita-completeness/fifteen/README.md). The [rank argument](akita-completeness/fifteen/argument.md) and [sparse cases](akita-completeness/fifteen/sparse.md) cover ten additional images under explicit conditions. The claim for every fixed honest input remains at 126 images.

See the [L3 column bound and weighted assessment](akita-completeness/overlap/README.md) and the [reduction to separate image losses](akita-completeness/overlap/marginals.md). The four-slot score applies to every fixed honest root in the pinned ideal experiment. The special rank-one and spanning-tail cases have a separate six-block bound.

See also the [126-image result and weighted assessment](akita-completeness/foldlaw/README.md) and the [response proof](akita-completeness/foldlaw/argument.md).

For the previous step, see the [weighted progress assessment](akita-completeness/frequency/progress.md) and [the image bounds for every fixed root](akita-completeness/frequency/README.md). The [rank argument](akita-completeness/frequency/argument.md) gives three more images in each of six blocks.

See also [averaging all 300 images](akita-completeness/families/README.md), [the group moment bound](akita-completeness/families/argument.md), [the conditional setup variance](akita-completeness/variance/README.md), [the two-direction argument](akita-completeness/variance/projection.md), [the middle-digit bounds](akita-completeness/harmonics/README.md), the [two-column criterion](akita-completeness/harmonics/pairs.md), the [reduction to products of six column costs](akita-completeness/harmonics/averaging.md), [fourth moments for L3 coefficient exhaustion](akita-completeness/powers/README.md), the [L3 bound before the L2 nonce search](akita-completeness/residue/README.md), the [high response digit bounds](akita-completeness/upper/README.md), the [uniform windows and partial-opening charges](akita-completeness/shifts/README.md), the [setup rank test and L3 bound](akita-completeness/retained/README.md), the [weighted progress assessment](akita-completeness/excess/progress.md), [separate image and response budgets](akita-completeness/excess/separation.md), the [shared-point partial openings](akita-completeness/excess/README.md), the [joint column rejection bound](akita-completeness/columns/README.md), the [joint low and middle estimates](akita-completeness/digits/README.md), the [mixed response digits](akita-completeness/mixed/README.md) and the [L3 probability bound across histories](akita-completeness/exterior/README.md). The remaining probability of exceeding the residual cutoff is open. See the [reference rejection bound and radix correction](akita-completeness/reference/README.md). Use the [recomputed cases](akita-completeness/reference/recheck.tsv) for the seven earlier observations. Other historical records that used base 128 for the response need rechecking. Continue with the [six-block theorem](akita-completeness/pivots/README.md) and [comparison through nonce selection](akita-completeness/pivots/selection.md). See the [reach-weighted calculation](akita-completeness/reach/README.md) and [earlier progress assessment](akita-completeness/reach/progress.md). Earlier steps include the [integrated selection and energy proof](akita-completeness/integrated/README.md), [aligned case](akita-completeness/aligned/argument.md), [Lean survey](akita-completeness/aligned/fragments/README.md) and [consecutive-block result](akita-completeness/consecutive/argument.md). These experiments live outside the ArkLib library and test targets. Their Lean files have a separate checker. To verify the archived bytes and check the latest local proofs from the checkout root, use a populated Lake package cache.

~~~sh
export MATHLIB_PACKAGES="$(git rev-parse --show-toplevel)/.lake/packages"
cd research/akita-completeness
shasum -a 256 --check --quiet manifest.sha256
bash historymass/replay.sh
bash pivots/replay.sh --fetch
bash reference/replay.sh
bash reference/recheck.sh
bash digits/replay.sh
bash columns/replay.sh
bash excess/replay.sh
bash retained/replay.sh
bash shifts/replay.sh
bash upper/replay.sh
bash residue/replay.sh
bash powers/replay.sh
bash harmonics/replay.sh
bash harmonics/pairs.sh
bash variance/replay.sh
bash variance/projection.sh
bash variance/perturb.sh
bash families/check-lean.sh
python3 -B families/controls.py
bash families/replay.sh
bash frequency/check-lean.sh
python3 -B frequency/verify.py | diff -u frequency/checks.log -
bash foldlaw/replay.sh
bash overlap/replay.sh
bash fifteen/replay.sh
bash coincident/replay.sh
bash planes/replay.sh
bash defect/replay.sh
bash strips/replay.sh
bash residual/replay.sh
bash coupled/replay.sh
bash quotient/replay.sh
bash puncture/replay.sh
bash response/replay.sh
bash score/replay.sh
bash score/flexible.sh
bash unseen/replay.sh
bash slices/replay.sh
bash slices/replay-cases.sh
bash characters/replay.sh
bash characters/replay-cases.sh
bash shortspan/replay.sh
bash shortspan/replay-cases.sh
bash rotloss/replay.sh
bash rotloss/replay-cases.sh
~~~

The pivots replay downloads eight hash-checked Lean modules into a temporary directory. For an offline run, set AKITA_SOURCE_CACHE as described in the [reproduction guide](akita-completeness/reach/README.md#source-review-and-replay) and omit --fetch. The reference replay checks the L3 results and eleven physical inputs. The digits replay checks the joint estimates and cyclic ranks. The columns replay checks the signed tails and the squared excess of each history. The excess replay checks the shared-point bound, exact digit moments, and which partial-opening coordinates can vary. The retained replay checks the local rank criteria, the change of setup law and both block choices against the same eleven inputs. The shifts replay adds a rank-one input and an exact setup reuse case, checks the predicted active rows and verifies the opening charges. The recheck regenerates all seven earlier cases with the schedule’s base-8 root response.

Older experiments have their own tool and path assumptions. The archive preserves the original evidence, including negative results. The manifest covers each file below this directory's research subfolder except the manifest itself.
