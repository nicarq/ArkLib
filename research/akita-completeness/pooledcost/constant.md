# Actual response on all constant inputs

Use [the fixed ideal law](reach.md) and prior comparisons, with the direct 73,231-byte schedule, one ordinary query fixed independently before setup, arbitrary among admitted queries, all addresses and fresh labels unchanged. The $2^{30}$ original coefficients equal a fixed $c\in\mathbb F_q$, $q=2^{32}-99$. The following bounds use the written hypotheses below.
$$
  10^9\mathbb E[1_{R_2}D]\le 46647,\qquad
  10^9\Pr[H_3]\le 3056316\quad(c\ne0).
$$
Here D is the pooledcost/law.md preselection charge with the common opening point in its proposal, the original physical multiplier and all stops. $H_3$ denotes reaching and exhausting the L3 search. The separate $H_3$ inequality uses the archived direct denominator argument and already includes the response. For $c=0$ the charge is zero by zerorow/README.md.

The older fewlanes/README.md all-ones entry was 82,909 ppb. The extension uses three new steps. A short cyclic argument removes a restriction on the five digit columns. An augmented comparison allows a homogeneous digit test even when every column is nonzero. Finally, an exact bound for adjacent mask sums works for all signed balanced digits, including multiples of two. None of the tests is a new protocol operation.

## Where this uses earlier results

Use the image comparisons and transfers in oneextension/README.md § Image comparisons and exceptions. For period five the 39 groups consist of 29 ten-output groups and ten singletons, with whole outputs. These act on local nonnegative integrands on the retained raw law at fixed prospective L0 masks. The exceptional mass is unconditional. Use the previous 5 parts per trillion image reserve, the 427 parts per trillion old comparison reserve and the separate $2^{-39}$ early reserve. The first two are unchanged. For the rest of the proof use fiveactive/moments.md, fewlanes/moments.md and fewlanes/pricing.md. In particular the signed estimates in the early and late projections, the binary ceiling, the original support collision estimate, the conditional old-mask calculation, the 481-interval integration and the fixed-L0-mask treatment of the extra opening terms are prior written results. Their hypotheses remain necessary. We never place an independence assumption on the different projections in the same proof.

## Three templates or at least six successive shifts

Let $J=1+Y+\cdots+Y^{63}$ with $Y=X^{32}$. Write the centered field representative in five balanced radix-128 digits $d_j$ with $-64\le d_j\le63$. The root polynomial in each column of position j modulo five has every coefficient $d_j$. Across the 1,024 equal blocks write R for the sum of the stride-32 masks in the 64-dimensional negacyclic ring. Before the six-slot base-eight expansion the word for each lane of column j is $d_j S$ where
$$
 S=JR,\qquad S_t=2\sum_{i\le t}R_i-\sum_iR_i .
$$
There is no wrap modulo $q$. Each early slot on a pass is a polynomial with coefficients in $[-4,3]$ and the 30-slot string repeats. Apply [the cyclic calculation](orbit.md) at $p=5$ and $k=1$. If two of the $d_j$ differ, condition 1 there holds. Otherwise all five equal a nonzero $d$ with $|d|\le7$ by centering, so $5d$ is nonzero modulo 63 and condition 2 holds. We may use the three-template prices in both cases. All bounds allow the actual shared setup and fixed ordinary query.

## Augmenting the affine comparison

Use the full affine difference matrix for opening block 12 or 13, as in excess/argument.md. Fix the earlier coins through the L0 masks and consider one ordered r-tuple of physical coordinates, $1\le r\le4$. The comparison on the common L2 point first replaces these coordinates by the uniform affine span, at monomial error at most $9\cdot1200^r/q^4$ by fewlanes/moments.md. Repeated coordinates still coincide. Omit constant columns on the good set as in twoextension/opening.md. They vanish except on the separately paid event $256\cdot33\cdot12/q^4$.

Add to the direction space of the affine span the following rows. Select any $d_j\ne0$, write $d_j=8^s2^w u$ with u odd and $w\in\{0,1,2\}$. Then $s\le2$. For the three consecutive actual radix-eight digits $s,s+1,s+2$ of $d_j S$, take the 128-entry vectors with each of the 64 entries repeated twice in adjacent slots. Apply the packing P and each of the four maps $e_tP$ of fewlanes/moments.md. These are homogeneous rows, with the identity included as $e_0P$. Restrict to the tuple. They are Boolean readings of the common E1 polynomial prior to its own digit decomposition. Any early row sees every slot. Take the same affine translate and compare to the uniform law on this enlarged space.

For a fixed frequency vector v, summing frequencies at repeated positions, the two affine expectations differ only if v annihilates the actual differences and fails at least one added test. Their difference then has modulus one. For such a test, annihilating all actual differences would make the corresponding map constant at some $C\in\mathbb F_q$ across the original cells. Recombine the eight digits and four arrays of a complete early row. Then the raw E1 polynomial under that functional equals
$$
 C(1+16+\cdots+16^7)(e_0+e_1+e_2+e_3).
$$
At the witnessing Boolean specialization the left side is a nonzero base-field scalar. The right is either zero or outside the base field. Consequently the equality costs at most $12/q^4$ at fixed C. Choose the witnessing test from v and the L0 masks before seeing the E1 point. Summing over C gives $12/q^3$. This is the fixed-frequency argument of oneextension/opening.md. After multiplying by all Fourier weights, the additional fee is $12\cdot1200^r/q^3$ per monomial. The prior absolute price caps cover these fees even though costs and active subsets can depend on the E1 point. We take these small point errors before sorting. No simultaneous claim over all frequencies is needed.

On the augmented uniform law all retained singletons are still nonzero directions. Any dependence surviving augmentation, including a dependence with a specified nonzero coefficient, restricts to one on the homogeneous rows. The latter rows have entries of magnitude at most 16. Every minor through size four is smaller than q in absolute value by $24\cdot16^4<q$. Thus rank and rank after deleting any column agree over $\mathbb Q$ and $\mathbb F_q$ on the added tests. This permits the rational incidence argument in fewlanes/moments.md without a designated zero slot.

## A bound on adjacent mask sums

Every $S_t$ is even because $1024\cdot31$ is even. Set $T_t=S_t/2$ here only. The three digits above identify
$$
 T_t\bmod 2^{8-w}.
$$
Indeed the s lower digits vanish and the chosen digits read $2^{w+1}u T_t\bmod512$. In particular they identify the residue modulo 64 for every choice of the nonzero coefficient.

Fix one target group a and any n pivot indices from
$$
 \{2a,2a+1,32+2a,33+2a\}.
$$
Fix a set-valued rule depending only on the nonpivot T values, specifying at most L joint residues for the pivot T modulo 64. On the common good-support event below, its **joint raw mass** is at most $L/50^n$. This permits the other coordinates to select the test. The result is not a uniform conditional assertion at a specified rare value.

The pivot indices form disjoint consecutive runs of length one or two. Rotate the negacyclic coordinates so that no run crosses the last position or ends there. Such a rotation takes the pair $(R,T)$ to the signed rotation of each, since it commutes with J. Apply any sign changes to the target residues as well. Use no invariance of the colex probabilities under rotation. All support estimates are uniform at the original physical indices.

For each pivot t arrange one fair exchange of a unit and a zero between increment coordinates t and $t+1$. Use a different mask row for each exchange. By fewlanes/projection.md § A choice of pivots and exchanges, a qualifying row has either orientation, 30 more units outside this pair and ten twos in the first 30 remaining places outside the pair. Both colex ranks occur. The qualifying probability exceeds .175. Scan the 1,024 masks in order for each next requested edge. Success locations and unrevealed orientations are unchanged under any chosen swap because the search for the next edge uses only subsequent rows. Keep the sign of the moved unit after the possible negacyclic sign change. Given this exposure each swap changes just the corresponding $T_t$ by one up to sign, fixing all other T. It supplies a separate fair parity bit.

At every coordinate the probabilities of one and two are at least .484 and .133 by the exact enumeration in fewlanes/mask_law.py. Charge a common exception for fewer than 356 units or 56 twos at any of the 64 coordinates, or for failure of any needed search with at most four edges. The $64^4$ union allowance covers all fixed nonempty pivot subsets since there are only $16(2^4-1)$, each with deterministic order. The sum is below $3.812\cdot10^{-15}$. After fixing a target, retain only its own successful search and counts on touched coordinates, dropping any other restrictions. Outside the moving units there remain at least $a=352$ units and $b=56$ twos. Determine from the exposure, which hides only the moving units and fresh signs, whether the higher pair $(a,b)=(448,98)$ is available on all touched coordinates. There are at most six touched coordinates including the extra increments after runs. The mass of failure of the higher condition is bounded by
$$
 6\big(\Pr[\operatorname{Bin}(1024,.484)<452]
       +\Pr[\operatorname{Bin}(1024,.133)<98]\big)<.017831.
$$
If restricting to the common good event might reveal an orientation, replace it now by the necessary lower counts on the remaining fixed unit and two positions and by this target's own search success. These conditions are invariant.

Select exactly a and b of the remaining signs of their respective magnitudes at every touched coordinate, independently of their sign values. Reveal everything else except the exchange orientations. These selected signs are independent. For a run of length k keep its $k+1$ consecutive increments, ending just after the last pivot. At each increment the unrevealed sum has the form $-a-2b+2h$ with multiplicity
$$
                 w(h)=[x^h](1+x)^a(1+x^2)^b.
$$
Reveal the total H of the h values in this run. This fixes every nonpivot T contributed by the run, including the contribution from half the total R. Different runs use disjoint increments. Given the totals and an allowed target residue vector, each parity fixes its own exchange orientation. Consecutive subtraction then fixes the h of each of the first k increments modulo 32, and H fixes the residue at the last. The probability calculation sums over H.

Define $B_0=w$ and for $j=1,2$ let
$$
 B_j(H)=\max_{r\bmod32}\sum_{h\equiv r\bmod32}w(h) B_{j-1}(H-h).
$$
For one fixed total H the largest multiplicity of any specified joint residue vector is at most $B_k(H)$. This follows by choosing the first residue and bounding the remainder, allowing the latter residues to depend on the first exact h. Divide the summed multiplicity by $2^{(k+1)(a+b)+k}$, including the orientation bits. The resulting maxima for $k=1,2$ are at most $.02352^k$ at the lower counts and $.01975^k$ at the higher counts. The exact convolutions are in [bridge_checks.py](periodic/bridge_checks.py) and [constant_checks.log](periodic/constant_checks.log). Across runs multiply these unnormalized bounds by summing over all the totals. The prescribed target rule can depend on all totals. At each tuple of totals use at most L times the maximal product. Finally
$$
 .01975^n+.017831(.02352^n-.01975^n)\le(1/50)^n,\qquad 1\le n\le4,
$$
as verified with the exact binomial bound. This proves the joint statement.

## Incidence and integration

Use the orientation matrices $M_j$ of the twin case in fewlanes/incidence.py. They map four formal words to the four readings at an orientation. Equal adjacent slots have already been identified. The same integer matrix applies to each of the three digits. Use the same partition weights and singleton criterion as fewlanes/moments.md. For all-even orientations one can restrict each relation to either of the two complementary planes there. In other tuples use every orientation together.

For a target group and type with l distinct orientations, let d be the smaller of the number of other columns of that type and the imposed rank ceiling. As in that proof, a rational relation with some nonzero target coefficient gives a projective vector $\lambda$ over $\mathbb F_{11}$ on the target columns, after dividing those target coefficients by their gcd. The image belongs to the reduction of the integer vectors in the rational span of the other columns. This reduced space has dimension at most d, and is fixed from other groups. Let n be the rank modulo 11 of $\sum_j\lambda_j M_j$. The finite check gives $2\le n\le4$. Choose n pivot words. After fixing every other word the map on the $3n$ digit variables of these pivots is injective over $\mathbb F_{11}$, acting separately on each digit. The preimage lies in an affine space of dimension at most d. Project it injectively onto at most d digit positions. Since the eight balanced values are distinct modulo 11, there are at most $8^d$ joint digit assignments and hence at most that many joint residues of the pivot T modulo 64.

Apply the preceding bound separately at each projective point. Sum $8^d/50^n$, cap at one, then minimize over eligible targets. All limits and target choices use the tuple alone. The common support loss is already charged once. The enumeration of up to four orientations in [constant_checks.py](periodic/constant_checks.py) gives the following ceilings for the normalized incidences $(b_2,b_3,b_4,f_3,f_4,e)$ of fewlanes/moments.md, in billionths:
$$
 (464242,\ 1026834,\ 3510633,\ 349941,\ 2026161,\ 32115).
$$
Use the actual rational values in bias.json. The monomial errors for powers 1 through 4 are at most $0,.177876,8.452549,494.990118$. The uniform augmented space has precisely the affine-space properties used in the singleton, one-dimensional kernel and pair estimates of fewlanes/moments.md. For failed pairs of a deficient four-tuple one may use the same augmented matrix in the two-coordinate calculation by projection. Its selected added rows are common to all tuples. This avoids any separate normal exception.

Apply fewlanes/pricing.md on each earlier raw L0 mask fiber to the nonnegative structural errors. These depend on R alone after the point fee is removed. The original three-template, general-support prices are 3,037,354 ppb for direct L3 exhaustion and 27,377 ppb for D. The aggregate rates including transfer through the four powers are respectively $(37440,4698,217,33)$ and $(38056,4775,220,34)$. The maximum-price estimate with $(9+12q)1200^r/q^4$ at power r costs less than $2.1\cdot10^{-11}$ ppb. The signed error on constant columns, the early orbit and support losses and the late determinant remain within $2^{-39}$ after the $251/250$ earlier selection transfer. With the rates and bases rounded up first, the results are 3,056,359 and 46,916 ppb. Instead retain the rational base and all four rational rates through the final addition. [The replay](periodic/constant_price.py) checks all 512 placements, including the 16 affected openings, and reconciles the intermediate ceilings with the prior tables. Rounding only the final sum gives **3,056,316** and **46,647** ppb.

The bound uses the original proposal expectation before its credit. The conditional additive term is handled by the positive-part inequality of fewlanes/pricing.md. These computations never substitute the high-input statistic from fourth.md for a lower bound on charge.
