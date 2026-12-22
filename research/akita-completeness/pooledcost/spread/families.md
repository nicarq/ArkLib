# Admissible tables and source laws

Use the same $q=2^{32}-99$, raw L0 and L1 proposals and 73,231-byte layout as in [the probability proof](proof.md). Write M for the root digit matrix, E for the first 60 S1 rows, and $T_0=MU$. The 1,024 rows of M each encode 512 polynomials of length 2,048, five radix-128 planes each. On an L0 pass the six short radix-eight slots of the response at digit column c occur at flattened positions $6c,\ldots,6c+5$ of E. They determine that response by recombination. Use both degree-1,024 factors of the large ring as in `retained/argument.md`. Each short slot is determined by either projection since coincident short coefficients at a paired coordinate give a difference with sum of squares divisible by q and strictly smaller than q. Every nonzero short polynomial and each mask multiplier is therefore a unit.

## Required projections

The probability proof needs the following local conclusions.

* For every required pair of E rows r and $r+4$, the two T1 products are uniform together with any needed ten late products from blocks 24–28 on their own raw fiber given $T_0$ and L0 coins. The ten late rows are all in 68–108 and distinct modulo eleven. The low comparisons of `fiveactive/moments.md` additionally use eight late rows distinct modulo eleven, and a separate four-row comparison. Their existence follows from `fiveactive/audit.py`. The short lists are covered by the same source arguments.
* Use the earlier cell upper means, low character comparisons for individual L1 cells and ordinary opening moment comparisons outside 96–111 described below. Use the T2 comparison for 29 groups of ten and ten singletons, allowing at most the first four singletons to be compared by separate halves. A whole comparison can always be weakened to separate halves.
* Require live sources when restricting image energies to a central interval. The activation proof below is additional to the upper comparisons that permit structural zeros.

### The old periodic classes

Use exactly the two families in `pairedlanes/README.md`. Absorb fixed signs into L0 masks by their independent symmetric signs conditional on magnitudes. The raw noninvariance exception is below $2^{-53}$ by `oneextension/masks.md`. The two-early-row proof in `fiveactive/sources.md` then supplies all 56 pairs. For signed copies use the ten-template determinant of `signedcopies/rows.md`. The short unit in the tail keeps the first 256 tape entries free given the common x. The 44 T0 slots in a column have the signed-copy rule of `repeatcost/response.md`. The first four singletons of block 29 admit the stated comparisons by the period-dependent arguments cited in `pairedlanes/README.md`, including `cyclic29/README.md` and `signedcopies/sixteen.md`. Use `signedcopies/body.md` and `signedcopies/point15.md` for the other groups. Only the ordinary openings outside 96–111 enter. Thus no lane, span or high-digit condition from an earlier opening calculation is needed.

### A class allowing varying root rows

Use conditions 1 and 2 of `fullcost/inputs.md`.

1. Restricting M to columns $[1408,2560)$ preserves each of its two large-field ranks. The sum of the two deficits from 1,024 is at most 47.
2. In each column $0\le c<256$ the 44 labels i with $256r+c=16768+11i+u$, $0\le u<11$, have M rows independent in each factor. In each S1 row $65\le r\le108$ let h be the sum of rank increases in the two factors from T0 labels lying wholly in row r over all labels that touch earlier rows. Require $32h>6r$.

Require also that on the raw L0 draw the joint mass of passing and failing any required pair is at most $2^{-64}$. A pair fails if the two rows $E_r,E_{r+4}$ have rank less than two in either factor. Require all 56 pairs, or omit all pairs touching one fixed early row a. All choices are made before drawing L0 coins.

By `fullrankearly/README.md`, section Adding the remaining rows, each row 65–108 adds a dimension over **all** previous rows except on a loss below $2^{-94}$ after transfer. Its proof uses at most r preceding dimensions even if those rows have relations. Each sign's test costs at most $8^{2048r}q^{-1024h}$. On the good event fix $T_0$ and the needed independent coins. The first 256 tape entries are free by tail repair, and all S1 rows through 108 are then fixed. Surjectivity gives the required projections for every tested pair. Every other row through 108 is either zero or has a uniform T1 marginal. A full response row test against rows 60–64 is unnecessary.

Use `fullcost/estimates.md`, section Energy on the earlier part, with its 44 independent T0 label comparisons, and `fullcost/inputs.md`, section Opening moments, for blocks 0–11, 14 and 15–29. Every root label is active by condition 2, and rows 66 and 77 of S1 supply the independent-label difference for block 14. Its two labels are 12 and 268. The remaining T1 source activity is checked below. The local T2 laws follow from `repairclass/comparison.md` and `repairclass/opening.md`, with loss below $2^{-59}$ after transfer. These comparisons concern earlier raw observations, before the final L2 mask and point mean.

### Rank-one inputs with prescribed anchor columns

Here is a new family that does not require the preceding tail ranks. Let $M_{i,c}=s_i V_c$ with any fixed sign pattern of period eight and an admitted signed table. Use zero-based indices throughout. Let
$$
 H_a=64a+[4,12),\qquad
 J_a=\begin{cases}H_a+88&a=0,1,\\ H_a-88&a=2,3.\end{cases}
$$
Define $B=[0,4)\cup[12,34)\cup\bigcup_{a=0}^3(H_a\cup J_a)$. Allow a digit column c if every one of its six flattened response positions modulo 256 avoids B, except that $68,69,156,157$ are always forbidden as digit columns. Add the 60 anchor columns
$$
         c_r=(256r+12+8(r\bmod3))/6,\qquad 0\le r<60 .
$$
These are integers and distinct from the four forbidden columns. Require all anchors nonzero, all unallowed columns zero, and leave other allowed entries arbitrary subject to admissibility.

For the common signed mask sum m, the probability $m=0$ is at most $2^{-128}$ by fixing all but one mask. When nonzero it is a unit by the short-pair argument with $2\cdot2048^2<q$. A nonzero anchor therefore has at least one nonzero slot on every pass. Each row's only possible nonzeros in $[12,34)$ occupy its own anchor segment of length six. The segments of r and $r+4$ are disjoint. This gives rank two in each factor. All early rows vanish on columns $[0,11)$. There is a nonzero V entry after column 255, so the first 256 setup entries remain free given $x=VU$.

Apply the template determinant in `repeatcost/images.md` on the eleven columns $[0,11)$. Advancing eleven rows advances 256 labels and preserves signs. Vary the first 256 words of x on intervals fixing the digits above the lowest for **both** signs. The template slopes on these eleven columns are a signed permutation. The leading determinant coefficient is nonzero, the degree is eleven and the varying degree-below-256 polynomial identifies the choices on each piece in either field. Thus the raw exception is at most $22(2(\lceil q/8\rceil+2)/q)^{256}<2^{-507}$. The early rows vanish on the minor. This gives the required joint projection with every early pair.

For ordinary openings use the mixed-sign single-image comparisons of `repeatcost/response.md`, including the row-64 reference for block 14, and active halves on T1. The 44 occurrences for each L1 column are four per slot with identical signs at each slot. For the first 29 T2 groups use `signedcopies/body.md` and `signedcopies/point15.md`, valid for arbitrary signed copies.

For the remaining ten positions use `signedcopies/tail29.md` with these two replacements for its interval condition.

* To vary the last T1 product, use the opposite-change directions supported on $(156,68)$ and $(157,69)$ in each factor. The V entries there vanish and all early S1 rows there vanish. The directions preserve x and ordinary A0. Their separation 88 cancels B0, D0 and all full periodic rows 60–64 and 66–108. Both directions avoid the binary products below 32. The one additional equation for row 65 leaves a direction nonzero on $K=[153,184)$. All coefficients are chosen before the B0 reduction B is observed. This is exactly the hypothesis of the bit-plane argument there. If the last multiplier kills that direction, the first nonzero K coordinate fixes a whole 256-bit plane of the words of $-B$ given the other planes and x. The same loss $2^{-20000}+2(2^{31}/q)^{256}$ applies.
* For outputs 0–3, compensate each coordinate of $H_a$ by its opposite in $J_a$. They avoid the target band and $[216,224)$. The early rows vanish on both sets. Thus the old interval argument's allowance of one early product still suffices. The remaining ordinary products, rows 65 and 109 and binary observations have the same bounds there. The paired list dimensions and enumerated bits are at most $(11255,16384)$ for 0 and $(14841,0)$ for 1–3. Outputs 4–9 need only their old $H_a$ test beyond 255. The selected block-29 loss is consequently below $2^{-59}$.

These directions are used only in the rank tests on the original affine fibers. They do not move the sampled output. All 300 outputs have the same projection sizes as in the whole-singleton proof.

The enumeration in `families.py` gives 1,398 allowed digits including the anchors. For concrete choices use any of $-1,0,1$ independently in all coefficients of allowed polynomials, except force the constant term of each anchor to one and the constant term of column 1101 to two. Recombination is inside the centered range even after negation, and each of the prescribed five planes is recovered. The unique marker rules out every period through 1458 by comparing it with the position that far to the right, or any smaller positive shift. This leaves $3^{2048\cdot1398-61}=3^{2863043}$ choices per fixed sign pattern.

## Common activity and losses

Use the argument of `pooledcost/fourth.md`, section Submeasure and sources, for activity only. No lower bound on the mass of reaching the final proposal enters. In each of blocks 0–11 a whole L1 low cell vanishes on at most $\tau(16^{-128}+2^{-390})$ by the nonconstant character comparison for the zero indicator. In each of the two sets of early rows 0–31 and 32–59 there is a nonzero row from a retained pair. A Boolean slot and lane therefore select a nonzero scalar in the relevant E1 partial. In block 14 a late row has a whole nonzero label, with the earlier augmented-rank exception of at most $2^{-63}$ per label if used. Each chosen nonzero polynomial vanishes at the independent E1 point with probability at most $12/q^4$. The choices precede that point. Exclude also a zero common x when applicable.

For each T1 block 15–29 one full half of a live earlier row or of a late row through 108 is available. `families.py` checks the 64-cell intervals against the layout for every omission, even discarding all early rows without a retained pair. This supplies the ordinary opening affine test in `shifts/argument.md` and gives one chosen cell whose zero probability is at most $\tau16^{-128}$. Once these events are removed the image comparisons apply on their nonzero-source branches. The possible uniformly zero output halves have the old $600(251/250)q^{-64}$ loss. The inherited allowance of $432\cdot10^{-12}+2^{-39}$ covers the old source and image exceptions, including the four split positions, noninvariance and the ordinary opening losses. The new $2^{-48}$ reserve is checked separately in `families.py`, including the raw pair exception, new determinant, augmented-rank and activation terms. The old projection hypotheses for the two early E1 opening blocks are not used.

## Counts over canonical tables

All counts here weight free scalar assignments uniformly, prior to choosing one fixed input. They do not model an application's input law. A test with no ordinary-query dependence holds simultaneously for all ordinary queries on the counted input set.

### Static tail

Expose rows of the tail in either large factor. If a new row lies in the preceding span, at most 1,023 pivot columns chosen from that span determine it. Use the full last $n=1152$ digit columns starting at 1408 or $n=1150$ starting at 1410. In each participating raw polynomial vary $w=2048$ scalar positions for the ambient count or one prescribed scalar for the local count. All others in that row can be held fixed.

Enlarge the selected centered words to the full $2^{32}$ grid at density $(2^{32}/q)^{\lceil n/5\rceil w}$. A word has four independent lower digits of size 128, then its top digit is uniform on 16 consecutive values determined by the lower digits. In the 1152 case fix the discarded three lower digits of position 281 on this comparison grid. This does not change the grid size of the retained coordinates conditional on these three. Each top has at most 17 possible values even with the lower digits unspecified.

Let L be the number of retained lower columns. There are $L=921$ or 920. If the chosen pivots include $L-b$ lower digits then at most $1023-L+b$ pivots are top digits. At most b of those can lack some lower digit among the pivot and fixed digits. Hence the total number of short pivot assignments is bounded by
$$
 (128^{L-b}16^{1023-L+b}(17/16)^b)^w\le
 (128^L16^{1023-L})^w .
$$
Each assignment determines all missing short digits by the field projection. Division by the full retained grid cardinality and a union over the two signs and 1,024 rows give
$$
 2^{11}(2^{32}/q)^{\lceil n/5\rceil w}\,2^{-4(n-1023)w}. \tag{5}
$$
The finite check upper bounds the density by $[1-99\lceil n/5\rceil w/2^{32}]^{-1}$. For the ambient case with $n=1152$ expression (5) is less than $(3/4)2^{-1056756}$. Full tail rank gives both fixed-input conditions, including all whole-label gains.

### Two early rows

Fix the L0 masks. If two projected rows are dependent then one lies in the other's span, allowing either orientation to include a zero row. Fix the other row and choose a coordinate pivot of its span when nonzero. There are at most $8^{2048}$ possibilities for the projected target row on a pass. Each such possibility prescribes every complete response consisting of six slots in that row. Widths and activity are measured on the raw grid before imposing the pass.

In the ambient count use all raw positions h meeting a retained complete response in the target row. There are at most ten, disjoint from the other row four away. Freeze the exterior, then enlarge just these positions at density below two. For one lower or top plane use the balanced convolution estimate `maskrank/counting.md`, section All rows contributing independently, with its Lean lemmas `convolutionPeak`, `differenceMix` and `mixPeak`. The 1,024 mask multiplications are additive automorphisms. For interval length m the target probability per response is at most $A_m^{2048}$ with
$$
 A_m=m^{-1024}[x^{512(m-1)}](1+x+\cdots+x^{m-1})^{1024}.
$$
Inclusion-exclusion gives $A_{128}^2<2^{-23}$ and $A_{16}^2<2^{-17}$. First bound the retained lower columns. Conditional on all lower digits, the top intervals are translated independent intervals, giving the same uniform top bound. The prescribed responses are fixed by the pivot choice before applying these tests. If p and t are the lower and top counts, this gives the exponent $1024(23p+17t-6)$ after pivot choices. The 60 rows have $(p,t)=(33,9)$ or $(34,8)$, for a minimum of 927744.

Summing over 56 pairs, two factors, two orientations and density two gives $448\cdot2^{-927744}$. Averaging this count over honest masks and applying Markov at $2^{-64}$ proves the ambient $2^{-927670}$ exception after adding (5). Union over all $2^{131072}$ mask tuples instead gives $2^{-796662}$.

### Allowing one common omitted row

An edge is the pair $\{r,r+4\}$. Call it bad if some passing tuple fails its test in some factor. For a fixed pair of disjoint edges allow completely different mask tuples, factors and target orientations. In each target row retain seven whole raw positions h whose **thirty** slots lie in that row. Such positions exist for every row. They affect neither of the other fixed rows nor the other target. Freeze all other positions. The two target bounds now multiply on disjoint free raw variables, even when the two chosen prospective tuples share coins. One target has $p=28,t=7$, so its exponent after pivot choices is 775168. The two density factors are each below two.

There are 1,488 unordered disjoint pairs. Union over tuples and orientations gives the following upper bound on the fraction with any two disjoint bad edges.
$$
 1488\cdot16\,(2\cdot2^{131072-775168})^2 < 2^{-1288000}.
$$
The accepted `PooledCost.OmittedRow.mass` gives the same conclusion even replacing 1488 by 3136, checked in `families.py`. Apply it to the uniform law on all canonical tables with the bad-edge predicate quantified over all passing tuples. Its hypothesis is the disjoint two-edge bound above excluding the factor 1488. The graph consists of four paths. A family of edges on these paths with no disjoint pair has a common endpoint, by choosing any two distinct edges in the family. With zero or one edge choose any sufficient endpoint. Thus one **fixed** early row can be omitted for all prospective tuples. Adding (5) proves the $2^{-1056756}$ statement. This use of disjointness is about free input words in the count only.

### Arbitrary fixed exterior

Choose a distinguished root row and, for each early row r, the smallest h with $[30h,30h+30)\subseteq[256r,256r+256)$. In the distinguished row at this h vary w fixed coefficients in a single residue modulo 32. In all 1,024 root rows at every polynomial from position b through 511 vary one coefficient. If the two choices overlap, require one of the first w coefficients to be that single varied one. All choices precede the count.

| b | w | Free words | Exceptional fraction below |
|---:|---:|---:|---:|
| 282 | 24 | 236,933 | $2^{-496}$ |
| 281 | 25 | 238,017 | $2^{-504}$ |

For the static tail test freeze all extra choices in this count and use (5) with one coefficient. For a pair failure test, instead fix all but the w distinguished words in its target row's chosen polynomial. The other row is fixed. Since multiplication by its stride-32 mask preserves the lane, each pivot has at most $8^{64}$ possible projected slots. The pivot determines the full target row in the chosen factor, hence all five responses for that polynomial on a pass. Subtracting the fixed other mask contributions and using invertibility determines all w free words. Thus the joint mass of pass and a pair failure in the table count at a given tuple is at most $224\cdot8^{64}/q^w$. Markov again multiplies by $2^{64}$ for the prospective bound. The sum with (5) gives the two rows of the table. The argument never conditions the varied words on a pass or on an earlier test.
