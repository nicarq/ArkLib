# Counting tables with both early rank and opening witnesses

Use the [single-group direct schedule](../reference/model.py) with 73,231 proof bytes. Write F for the field of size q = 2^32 − 99. Arrange the canonical table of 2^30 field words as 1,024 rows of 512 polynomials, each with 2,048 coefficients. Use the following three tests on a prospective passing L0 mask tuple.

1. The first 60 rows of S1 have rank 60 in each large CRT field.
2. For W_b the raw E1 partial from [nextPartials](../moving/points.hpp#L87), the differences W_b − W_c with b,c in 0 through 31, evaluated at common Boolean choices of the four lane and eight position coordinates, span F^128.
3. The same difference span is full using only b,c in 32 through 59.

In tests 2 and 3 take the span **across** Boolean choices. Each difference uses the same choice on its two rows. The tests supply polynomial witnesses for [the four-coordinate comparison](../jointcost/normals.md#a-short-integer-normal). Indeed packing is invertible over F, so for any nonzero normal tested on the packed vectors, some difference gives a nonzero evaluation. This concerns the polynomials before drawing the fresh point. No rank of an evaluated difference matrix at a single point is assumed. Rows 60 through 63 of the second opening block need no test. None of these three conditions involves the ordinary query.

## Fixed-input consequences of a finite count

Fix the indices to vary and all other entries arbitrarily. Count assignments by the uniform measure on the indicated field words. Equivalently, independently sample 32-bit unsigned integers, retry values at least q and take the resulting field elements. This is a counting convention for input tables. It does not change the prover's randomness or require a random honest input.

| Free field words | Assurance for each table outside the exception | Exceptional fraction at most |
|---|---|---:|
| Any 128 complete rows, 2^27 words | All passing mask tuples pass the three tests | 2^-16714 |
| Same | The probability of a pass and any failed test on one prospective tuple is below 2^-64 | 2^-147722 |
| One row, indices 0 and 16 modulo 32 in every polynomial, 65,536 words | Same prospective probability below 2^-64 | 2^-5220 |

The first two bounds also hold for the whole table by averaging over the exterior. All claims concern admitted inputs outside exceptional sets measured in the **ambient** tables. No estimate for another distribution follows without a comparison of measures. For example, conditional atoms at most 2^d times the uniform mass for the chosen free coordinates multiply the corresponding bound by at most 2^d. The assumptions on T0 and the tail are separate. One can union their exceptions with these without requiring independence.

Use the resulting assurance after fixing the table and before drawing masks. For either prospective version, the [early first-passing comparison](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) gives a selected joint exception below (251/250) 2^-64. The first version pays nothing for these three tests. No union over queries is needed.

## Digits of one proposed response

Fix **any** L0 tuple. The [mask stream](../refs/stream.rs#L10) supplies 1,024 masks with 31 unit coefficients and ten coefficients of magnitude two in length 64, embedded with stride 32. Each is invertible modulo every power of two in the negacyclic ring of length 2,048. Modulo two the defining polynomial is (X+1)^2048 and the mask takes the value one at 1. Invertibility lifts by the finite geometric series for a multiple of two. This action preserves each residue modulo 32, and restricts to an automorphism on any union of lanes.

Write M for the five balanced radix-128 planes, c=5h+d for plane d of raw polynomial h, and Z_c for the integer negacyclic response at c. The original coefficient magnitudes are at most 1024·51·64 < q/2 even after convolution and addition. On a pass S1 slot 6c+u holds digit u of Z_c in balanced radix eight, 0≤u<6. For counting, extend the low digits to every draw by the same balanced remainder rule. The first t digits depend only on Z_c modulo 8^t, and this is a bijection of residues and digit strings. No admission event is conditioned on when using these facts.

On any specified a free coordinates, enlarge the centered words to the interval [-2^31,2^31) before taking the root digits. This costs density at most (2^32/q)^a for a nonnegative event. By the [symmetric centering convention](../independent/sources/akita-algebra/src/ring/cyclotomic/decomposition.rs#L19) all actual words use these same digits. The four lower planes are jointly independent uniform on [-64,63], since they encode residues modulo 128^4. Given all lower digits, the top digits are independent uniform on intervals of length 16, possibly with different translations. This conditioning is essential. We always use a bound on the top digits uniform over the translations.

## Early rank

Use the [complete-slot count](../maskrank/counting.md#the-early-rows-on-one-prospective-draw) with all 256 columns. For each r from 0 through 59 keep all columns c with

    30 floor(c/5) ≥ 256r,     6c+6 ≤ 256(r+1).

Let p and t count lower and top columns. Use just one free root row. At each of the at most nine involved raw polynomial positions vary w=2,048 coefficients for the large count or w=128 for the local count. Freeze everything else. The earlier S1 response rows are fixed on passing completions, since no digit at these raw positions feeds an earlier row.

On either sign, membership of the new row in the previous span requires its restriction to the retained slots to be specified by at most r pivot slots. Each such slot has at most 8^w possibilities, because only the chosen lanes can change. Projecting a short slot on one sign is injective by [shortness](../retained/argument.md#scope). Hence each allowed projection determines the complete retained responses on a pass. There are at most 8^(wr) possible projections.

On the enlarged grid, specifying the retained lower responses modulo 128 fixes the corresponding free lower digits by invertibility of the one mask. Given all lower digits, specifying the retained top responses modulo 16 fixes the top digits in the chosen columns. Therefore any prescribed retained responses have probability at most 2^(-w(7p+4t)). The density is below two. The [enumeration](check.log) gives minimum 7p+4t−3r equal to 79. Summing over rows and signs gives a joint fraction of passing and failing the early rank test at most

    240 · 2^(-79w).

## A grid for the opening witnesses

For the local count keep the first two response digits at lower root columns and the first at top columns, only on the two chosen lanes. On the enlarged grid these are independent uniform radix-eight digits by the mask automorphism modulo 64 and 8 respectively. The conditional law at the top has no dependence on the translated origins modulo eight. The density cost is below two.

For 128 complete rows keep the first three response digits at lower root columns and the first two at top columns on every lane. We bound the joint density relative to independent uniform radix-eight digits by **2^48**. First the enlargement of the raw words costs less than 2^8, since (q/2^32)^(2^24) > 1/2 by Bernoulli's inequality.

Next, at one root digit column let m=128 or 16 according as the plane is lower or top. Work on the additive group of 2,048 coefficients modulo 4m. Each of the 128 independent summands has the law of a product of uniform length-m intervals transformed by its mask automorphism, up to translation. For the top columns this statement is conditional on all lower input digits.

Apply the [balanced difference convolution bound](../maskrank/counting.md#all-rows-contributing-independently) on this finite group. To recall the proof, write Df(z)=sum_x f(x)f(x−z). A convolution atom is at most the average of Df(0), Dg(0) for its two halves, by 2ab≤a²+b². Since D commutes with convolution and automorphisms, seven balanced steps bound the atom by the seventh difference iterate of the original product law at zero. Its scalar probability is

    P_m = m^(-128) sum_{k ≡ 64(m−1) mod 4m} [x^k] (1+x+…+x^(m−1))^128.

Indeed the difference law has 64 positive and 64 negative copies. Reflect the latter. Reduction is cyclic here, so **all** the congruent coefficients are counted. Inclusion-exclusion and a separate cyclic recurrence both give (4m) P_m < 1+2^-18. Thus each atomic density has at most this factor per coefficient. Lower columns use independent inputs. Given all their digits the top columns are conditionally independent with the same uniform density bound. Multiplication gives a factor at most (1+2^-18)^(2560·2048) < 2^40, by splitting into forty groups of 2^17 and using Bernoulli on 1−2^-18. The two density costs give the promised factor. This is a bound on a joint distribution, with no independence asserted for the actual response coefficients.

## Counting independent differences

In either opening block, for each position j from 0 through 255 collect the rows b for which 256b+j=6c+u with u a retained digit at c. These rows may use different digit numbers since the Boolean evaluation selects the same **slot** j. Use all sixteen lane choices l for the large count or just l=0 for the local count. A Boolean choice supplies the 128 logical entries at indices 16i+l, i from 0 through 127. In the local case they are exactly the two lanes 0 and 16 modulo 32.

For each position and lane subtract the first available row from each of the others. On the independent digit grid, fix those reference vectors. The remaining entries are still independent, each uniform on eight translated field values, because all the triples of slot, lane and logical index used prior to differencing were disjoint. There are at least N=49,408 difference vectors in each block in the large count and N=1,893 in the local count.

If their N by 128 matrix fails to have full column rank, one column belongs to the span of the other 127. Fixing the others, at most 127 pivot coordinates determine that column. Its remaining entries hit with probability at most 8^(-(N−127)). A union over columns and blocks, followed by the density comparison, bounds the opening exception at fixed masks by

    2 · 128 · density · 8^(-(N−127)).

Combining this with the early rank fraction gives a bound f for each tuple. There are 2^131072 possible tuples. A union bound gives the first row of the table. Alternatively the mean prospective failure probability over tables is at most f by double counting. Markov's inequality gives the other two rows with multiplier 2^64. The [replay](check.py) verifies all numeric comparisons with integers and fractions.

Run `bash check.sh` in this directory. See [the joint bound](all.md) for the separate tail and E0 costs. The replay checks the schedule, addresses, cyclic counts, exact inequalities and small even-mask negative controls. The passage from these checks to the honest law is a written argument.
