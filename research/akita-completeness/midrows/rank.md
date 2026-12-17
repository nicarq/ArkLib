# Keeping only four reduced products

[Statement and order of comparison](argument.md) · [address certificate](layout.json)

## The tail interval

Use $R_d=\mathbb F_q[X]/(X^d+1)$ for $q=2^{32}-99$. A big setup slot holds 2,048 scalars. It consists of eight native B1 taps in $R_{256}$ or sixteen A3 taps in $R_{128}$. The [earlier placement](../placement/argument.md#honest-inputs) gives fixed sets $I=\{43r\}$ and $P=\{2r\}$ for $4\le r\le59$. The only S1 input in row $r$ of this range is a unit at column $2r$. Every later nonzero S1 row starts at column 120 or beyond. The possible later indices are the 27 [eligible rows](../placement/layout.py) and row 109.

A row $i$ of S3 among 0 through 5 uses response positions $\lfloor(512i+c)/3\rfloor$ for $0\le c<512$. Thus rows 0, 3 and 5 use the disjoint intervals $[0,170],[512,682],[853,1023]$. Only the middle one meets the [S2 tail](../placement/rank.md#what-can-change-with-these-variables). The [tail constructor](../independent/sources/akita-params/src/witness/tail.rs#L442) places the first F span before the first H span and the compression quotients. It starts at 432 and occupies $32\cdot1024/128=256$ positions. Its bits encode only the four **reduced** $R_{256}$ products $B_s$ of level one, $0\le s<4$. Retaining these four fixes every required tail digit. This calculation does not retain any level-one formal quotient.

## Randomizing the slice outputs

Work first on the uniform tape with earlier one-draw coins fixed. Under [equations (43)–(46)](../refs/akita.pdf#page=35), slices start at $s_0=0, s_1=27, s_2=55, s_3=82$. A coefficient at big slot $h$ in slice $s$ consists of eight planes of one 256-scalar native group in T1 row $s_s+\lfloor h/8\rfloor$, or zeros beyond that slice. The native group index is $h\bmod8$. Write $O=\{33,35,\ldots,119\}$. Conditioning on all setup outside $O$ fixes S1 and every T1 product. Indeed the first F0 uses the first 32 big slots, B0 uses addresses from 264 upward, $I$ and $P$ avoid $O$, and S1 never reads $O$ in a T1 product. The map from $O$ to the four $B_s$ is now affine.

Call the placement active here if there is at least one assigned T0 segment in S1 rows 86 through 96. Of the 306 eligible root blocks, 102 have this property. In the inactive case $B_3$ has no support on $O$. In either case consider a projected slice coefficient vector over either CRT field of $R_{256}$. Each native eight-tap digit tuple projects injectively. For a difference vanishing in a factor, physical coefficient pairs satisfy $a^2+b^2=0\bmod q$ and have magnitude at most 15. Hence all differences vanish, and the original native group is determined by recomposition.

Use the following tests in both CRT fields.

1. On each of $O\cap[40,63]$ and $O\cap[64,119]$, require that the first two slice vectors are linearly independent modulo the fourth. The third vanishes there. Each candidate first or second vector has at least twelve independent native groups, from the disjoint early T1 rows 5–14 and 32–41 across the two tests. The other early vector and the fourth can be fixed without revealing any of these groups. This follows by varying the corresponding $P$ slots in the unconditional marginal. For rows 5–14 the $P$ slots can also enter F0. The fourth vector on these tests comes only from rows 87–96, determined by T0 and the high A1 taps, independent of F0. Row 109 does not occur on these tests. T0 is fixed under all these variations. A dependence would put the tested vector in a subspace of dimension at most two. At most two pivot coordinates determine the vector, hence determine at least one unused native group. Failure costs at most $q^{-256}$ per test.
2. On slots 33, 35, 37 and 39 the third vector uses T1 row 59. Require that it be nonzero and, when the fourth vector is nonzero on $O$, independent of it on $O$. Conditional on the fourth, the native groups from row 59 are independent uniform before digit encoding. The same pivot argument with dimension at most one costs at most $q^{-256}$ per field. Restriction to these four slots suffices.
3. In the active case require the fourth vector to be nonzero on $O$. Fix one eligible assigned segment in rows 86–96 before sampling. Its eleven big slots meet $I$ in at most one. The segment is an injection of a uniform raw T0 polynomial into base-eight digits. Except on mass at most $8^{2048}/q^{2048}$, a nonzero slot remains outside $I$. A nonzero such polynomial is a unit by the same shortness test in $R_{2048}$. For that row, all S1 inputs come from T0. Varying the high setup at the chosen slot leaves T0 unchanged and makes this T1 polynomial uniform. A zero projected group costs at most $q^{-256}$. This is a marginal test before conditioning on T1.

These tests imply surjectivity onto all four reduced products in the active case and the first three otherwise. To see it, restrict a dual identity first to either reserve in step 1 to eliminate multipliers zero and one, then to $O$ for the other multipliers. This uses ordinary ring multiplication over both CRT fields. Rank is tested before weighting. On passing fibers replace the variable $B_s$ by independent uniform ring elements for any observable that depends only on them and the variables outside $O$. Remove the pass indicator after this replacement by domination. Inactive $B_3$ stays unchanged. Its direct coefficients on $40,42,\ldots,104$ also vanish since they touch only rows 87 through 95, so varying the source slots below does not change it.

## Source variation for measuring rank failures

After this replacement vary S2 block 20 as in the [two-row proof](../zrows/argument.md#where-the-probability-of-rank-failure-is-evaluated). Its T1 rows 36 through 44 read $P$ slots 72 through 88. This fixes S1, the later T1 products, the third and fourth slice coefficient vectors, the retained reduced products, and all response translations on the three intervals. The earlier injection costs at most 1.001. In the independent digit reference every full triple has a low logical digit uniform on a coset of size $2^{464}$. One can fix 48 additional kernel bits per triple independently of its low digit so the two together determine the entire triple. Indeed a section of the affine map modulo 16 labels each preimage by the difference from the section value. This is a bijection to the image times the kernel. It need not be a linear section.

Use ordinary coefficient dot products for setup duals. The adjoint of multiplication by $f$ is multiplication by $f(X^{-1})$. Consequently a nonzero small CRT coefficient of the image dual determines the projected packed digit at a tap when the other terms are fixed. Substitution by $X^{-1}$ permutes the two factors. Projection of a packed low digit remains injective by the [short difference calculation](../zrows/argument.md#rank-of-the-sixteen-images).

## Output pairs 0–1 and 2–3

First keep the actual $B_s$. Use an affine leaf allowing the big slots 4 through 119 outside $P$ to vary. Fix the other slots and observe the first formal F0 product, at most 256 scalars. This fixes S1, hence T1 since the early S1 columns in this range belong to $P$. Observe the four reduced $B_s$ as linear functions plus constants. This fixes the three new inputs. No further observations are needed.

For one output pair, a failure of surjectivity onto the six image products yields a nonzero output dual in the observation span. Restrict the identity to the reserve of step 1 outside this pair, eliminating the first two slice multipliers. Choose an output $a$ in the pair with nonzero coefficients. Restrict to its own slots, where the other output disappears. Project every small tap to a factor in which the tuple of three dual coefficients remains nonzero. Only three 64-scalar coefficients are needed. Allow all 256 scalar coefficients for each remaining observation multiplier. F0 appears only on row 0. The third slice can appear only in rows 0 and 1. Allow the fourth everywhere.

The resulting necessary test involves only fixed F0 coefficients, third and fourth slice coefficients, and the new inputs. Thus it depends on $O$ only through the reduced $B_s$ and its **probability** may be evaluated using the replacement above. This avoids treating actual low A3 taps as independent of the $B_s$. For each assigned tuple and multiplier choice, pick one nonzero source coefficient. Use every complete triple inside its allowed big slots. Once all other sources are fixed each low digit is prescribed.

| Output | Usable slots | Minimum triples | Dual cost in bits | Remaining bits |
|---|---:|---:|---:|---:|
| 0 | 16 | 74 | 30,720 | 3,616 |
| 1 | 16 | 74 | 22,528 | 11,808 |
| 2 | 16 | 74 | 14,336 | 20,000 |
| 3 | 12 | 56 | 14,336 | 11,648 |

The last column is $464$ times the triple count less the cost. On good leaves integrate these six images under their uniform law. Drop the leaf test before applying the B1 replacement to the common partial moment.

## Output pairs 4–5 and 6–7

Here all A3 taps lie outside $O$, so perform the B1 replacement first. Hold the setup outside slots 128 through 255 fixed, and retain $I$. This fixes S1. The [enumeration](locations.py) finds 19 possible later T1 rows meeting the three response intervals. In the active case observe just these ring products. Otherwise keep every possible active T1 row of the fourth slice and the needed earlier rows, 17 in total. Now observe the remaining direct $B_3$ product in the inactive case. It is affine because all its digits have been fixed. These short leaves fix all three inputs.

Choose a nonzero output row $a$ in a failing dual. Restrict to its 32 big slots outside $I$, leaving at least 31. Guess the entire tuple of three small duals, costing at most $384\cdot32$ bits. In the inactive case also guess the remaining $B_3$ dual, costing $256\cdot32$ bits. The remaining T1 observation span is an $R_{2048}$ module on whole big slots under the adjoint formula. Project it to **one** big CRT factor. Its dimension over that field is at most 19 or 17 respectively. Thus at most this many pivot big slots determine its projection. They depend only on S1. Retain the entire tuple of small duals so no information about a pivot is lost.

For $i^2=-1$, projection to $X^{1024}=i$ pairs small taps $k$ and $k+8$ in each big slot by $u_k+i u_{k+8}$. In every nonpivot slot fix all but four complete triples in the chosen source. Their local low positions and the required order are

| First low position | Ordered low taps |
|---:|---|
| 0 | 0, 9, 3, 12 |
| 1 | 1, 10, 4, 13 |
| 2 | 8, 2, 11, 5 |

At each step the paired tap is known. Recover the small dual value using the nonzero pairing coefficient, then the low digit by shortness, then the whole triple using its fixed kernel label. All four triples therefore contribute 464 bits each. This order matters because the partner of one low position can be a high digit of another triple.

There are at least 12 nonpivots in the active case and 14 otherwise. The margins are $12\cdot4\cdot464-12288=9984$ and $14\cdot4\cdot464-20480=5504$ bits. The variation for counting again fixes the T1 observation coefficients and fourth-slice digits. Thus the requisite six products for each upper pair are jointly uniform on good leaves of the auxiliary experiment. No assertion is made for the full transcript.

Across both types of test, $32\cdot1.001\cdot2^{-3616}+16q^{-256}+8^{2048}/q^{2048}<2^{-3500}$ suffices for the new exceptions. The earlier rank allowance for just rows 0 and 5 also fits within this bound with ample slack. No union over all root placements is taken.
