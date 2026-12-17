# Shared setup on two histories and a limit of full disclosure

This note applies the [fixed-output identity](argument.md) to the 30-variable fp32 dense schedule in the [ideal experiment](../reachability/prefix.md). All polynomials here have 128 scalar coordinates except where specified. An earlier history is fixed **before** exposing the outer image at L2. A complete exceptional prefix also fixes the later matrix outputs. These give different probability questions.

## Exact shifts on the saved histories

The [original](../reachability/coins.json) and [dependent](../extension/occupied.json) histories admit direct certificates. Pre-read just the positions needed through A2 on the indicated paths. The read set is determined by the preceding revealed values, not by whether a setup coefficient happens to be zero. The zero selectors in the [prefix proof](../reachability/prefix.md) give zero earlier partials and D images, with zero earlier compression inputs. There are 244 distinct chunks read in A0, B0, A1, B1 and A2. Revealing the first 64 for F and H brings this to 307 because chunk 17 was already read. The ordinary read set through A2 together with the two B2 reads on all nonzero inputs agrees exactly with the [Rust replay](../independent/model.rs), at 255 and 929 chunks respectively, before adding the extra F/H prefix. See [geometry](geometry.py) and [reconstruction](reconstruct.py).

Let $v$ be the inverse packing of the 2,400 pre-compression input polynomials in S3 at $[3312,5712)$. For B output $i$, look for indices $k=2400i+j$ outside the earlier reads and outside the entire first 480 chunks, with $v_j\ne0$. Require either $k\ge4096$ or that column $k\bmod512$ is zero in all 12 pre-compression S3 rows and outside $[80,272)$. A nonzero $v_j$ is a short unit by the [two-field argument](../extension/notes.md). Adding $\delta_i/v_j$ to chunk $k$ shifts the B image by exactly $\delta_i$ while preserving all earlier observations and every fixed-$y$ A3 product. The suffix may be arbitrary on its columns.

| History | Choices for the two B outputs | Chosen chunks | Missing A3 outputs as (input row, matrix row) |
|---|---|---|---|
| Original | 2 and 4 | 1984 and 3032 | (0,0), (11,0) |
| Dependent | 48 and 200 | 1952 and 3616 | (0,0) |

The last column counts conservative losses based just on pre-suffix unit pivots. A suffix can supply extra rank. For each fixed input row, the pivots for different matrix rows use disjoint setup entries. Different input rows can be dependent because we need only their separate tails. The replacement identity lets us test these ranks **without** adding B2 to the fixed equations. Neither case needs fresh T2 digits. [Counts](trace.json), [rank and energy checks](bounds.json).

## Allowing both F stages to vary

Suppose the D2 image is zero, the H chain is zero, and the L3 partials are zero. The two F digit segments occupy 96 polynomials in total. For every possible Y the binary input has packed coefficients of magnitude at most two. At a position without a main contribution the L3 response therefore has magnitude at most 62 for a weight-31 challenge. The balanced base-32 digits have magnitudes at most 16 and two. With total trace weight 224 the energy per such position is at most $224(16^2+2^2)=58,240$. A position with any main contribution costs at most $2\cdot224\cdot16^2=114,688$ for an encodable response, including any overlap with the suffix.

For each fixed replacement image, use the [one-row tail](../extension/notes.md). If $h$ is the sum of lost scalar dimensions on nonzero input rows, then except on mass below $12\cdot2^{-219}<2^{-215}$ in uniform setup,
$$
 T\le13,440,000+3072h.
$$
This bound is uniform in the replacement value. Average over that value and the earlier observations, with no union over possible values of Y. The later compression and alignment cost at most 49,152. With the shift certificate, $h\le256$ and at most $k$ nonzero ring entries in the first 5,712 positions, the total is bounded by
$$
 13,440,000+3072\cdot256+96\cdot58,240+k\cdot114,688+49,152 .
$$
This is 24,110,080 for 37 and 24,224,768 for 38. The cutoff is 24,200,000. This extends the count in a class with additional hypotheses. The [26-entry result](../extension/notes.md) has no such rank or partial-opening requirements.

The original history has 12 active entries and $h\le256$, giving 21,242,880. The dependent history uses a different response estimate. Six impulse positions cost at most $6\cdot114,688$. The 344 other entries are all-ones polynomials in the last six rows. With the prescribed alternating signs on the first 31 coefficients, each negacyclic product has every coefficient equal to plus or minus one. Indeed a prefix of an alternating sequence sums to zero or one, and the wrapped suffix has the opposite sign. At most six products overlap. Away from impulses and F, the high digit is zero. Cauchy–Schwarz and the maximum trace weight two charge at most $2\cdot6\cdot344\cdot128$ there. At overlaps with F outside the impulses the coefficient magnitude is at most 68, so the same 58,240 cost suffices. The main charge is 1,216,512 and $h\le128$, giving 20,689,920. This calculation retains the stated L3 challenge condition for the dependent example.

On these classes, transfer from uniform to the stated ideal setup distribution and apply the [fixed-input L4 estimate](../extension/notes.md). The joint probability of reaching a covered history and exhausting L4 is below $2^{-170}$ per class. This is an average over the remaining setup and coins. It gives no such bound after conditioning on a prescribed exceptional value of T3.

## A large family with low admission and very small probability

Start from the original saved setup, set the previously unused chunk 2 to the constant polynomial 4, and use the two pivots to obtain the following scalar values of the B image, with independent choices of integers $0\le a_i<8$ for all $0\le i<256$.
$$
 Y_i=-\left(2^{21}a_i+2\,\mathbf{1}_{i=0}\right)\pmod q.
$$
The target determines the two pivot chunks uniquely. There are $8^{256}=2^{768}$ choices of the resulting ideal setup. The choices describe complete fixed tapes. They require no setup change during a run.

In the [negative binary order](../independent/sources/akita-params/src/compression.rs#L440), the fixed bit contributes at chunk 2. Variable planes 21 through 23 use chunks 42 through 47, where this setup is zero. The first F image is the constant $-4$. Its bit 2 uses degree-64 column 4, which sees the first half of setup chunk 2. The second F payload is also $-4$. In row 11 the fixed contributions are at columns 82 and 210, with variations only at columns 122 through 127. The relevant A3 columns there are zero, and the original main terms are absent there. The added setup entry at column 2 is likewise multiplied by zero. Column zero remains empty for the opening selectors. The varying responses fit because the affected coefficients have magnitude at most 62. The corresponding digit columns $2j,2j+1$ for $122\le j<128$ are exactly 244 through 255. They lie outside the [L4 projection](../independent/README.md). All projected moments are identical across this family.

For the representative named **both_F_outputs** the projected energy is 30,141,408, the mean gap is at least 147,523,598, and the variance is at most 406,105,184,120,801. Cantelli gives an upper bound of **1.8319%** on admission per fresh L4 attempt, compared with the planner's 2.5% conditional target. Exhaustion here exceeds $0.98168^{4096}>2^{-110}$. This uses the accepted mass bound alone, without the refined covariance calculation.

How much can this particular family contribute to average failure? Fix all other setup entries and independent earlier coins as needed. For the specified original path the two pivots are unread earlier. Even ignoring every other constraint, there are at most $2^{768}$ accepted assignments of their 256 scalar values **for membership in this family**. Uniform probability is at most $2^{768}q^{-256}<2^{-7423}$. Under the independent ideal scalar law each point has probability at most $1/q+q/2^{64}$, so the joint mass of the family, even if every such attempt failed, is bounded by
$$
 2^{768}(1/q+q/2^{64})^{256}<2^{-7167}.
$$
[Exact arithmetic](conditions.py) verifies both inequalities. This estimate concerns the exhibited family only. It does not bound the mass of all prefixes with low admission. No concrete XOF seed or serialized execution has been obtained.

The separate **dense_both_F** replay has 256 nonzero Y scalars, 128 nonzero first-image scalars, 32 nonzero second-image scalars and 7,341 nonzero physical suffix coefficients. Using the accepted mass alone gives 4.2940%, which cannot certify a miss of the benchmark. Under the earlier [one-sided covariance calculation](../proof.md), replacing the cross-term eigenvalue bound by $31.02821/128$ and keeping the diagonal bias estimate gives 1.9009%. This last conclusion depends on the covariance argument.

## Why the remaining rank hypothesis is substantial

For the allowed full-field root shape, place one scalar $128^{b\bmod5}$ at coefficient zero of position $\lfloor b/5\rfloor$ in each block $0\le b<640$, with all other entries zero. Five balanced base-128 digits yield exactly the unit vector at index $b$ within that block's 2,560 source entries. A0 has one output row at degree 2,048. Raw T0 for block $b$ is precisely column $b$ of A0. Each such column covers 16 chunks of degree 128 on the shared tape. The first 300 reveal all of B2. The first 640 reveal all 10,240 chunks of A2. Consequently disclosing every raw T0 answer can leave **zero** fresh A2 rank once S2 is fixed. [Shape and digit checks](conditions.py).

This is an obstruction to this order of conditioning. It is neither an L4 failure example nor evidence that all those T0 answers must be disclosed to analyze the later witness. A proof for arbitrary honest roots needs to retain randomness in those earlier answers, for example by exposing only the linear combinations required for each later calculation, or by proving a digit tail directly over the earlier answers. The probability of the remaining histories, other levels and the terminal payload are open.

## Sources and verification

The [IACR search record](graph.json) identifies the [saved paper](../refs/akita.pdf#page=32) for setup reuse, pages 35 to 37 for map layout and page 173 for the witness digits. See [Akita, Theorem 10.9](https://eprint.iacr.org/2026/1983#page=73) for the averaged statement and the [pinned implementation](https://github.com/LayerZero-Labs/akita/tree/b5cd0fb1736bcbfc7ce39d4f96d4a19095471f96) for the concrete schedule. The two [rank](rank-question.txt) and [window](windows-question.txt) questions and Claude's [first](rank-answer.txt) and [second](windows-answer.txt) replies are saved as critiques. They motivated checking the component restrictions and when to charge the exceptional digit mass. The suggestion that rank must be constant in the outer value is ruled out by the [finite Lean identity](Decouple.lean) and a [varying-rank test](test_compression.py). For fixed Y the A3 outputs are matrix-vector products linear in the setup. Translations need only preserve this fixed map.

The [replay](replay.sh) checks the [Python calculations](reconstruct.py) against a [local Rust harness](rust_check.py) with the [compression calculations](inject.rs) and a pinned upstream packing routine. It checks the 5,904 source polynomials, both F outputs, the known 1,780 next polynomials and the projected Gram data on the original variants. Only representatives are replayed, with the extension to the whole family proved above. The analytical bounds and full protocol correspondence remain outside the Lean proof. [Results](replay.log).
