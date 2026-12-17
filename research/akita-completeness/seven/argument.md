# Six rows of image and partial-opening energy

Private research, 16 December 2026. The aim is to remove the recursive completeness heuristic in [Akita, Appendix K](../refs/akita.pdf#page=169) while keeping the selected schedule. The current argument is restricted to particular honest roots. The proof format remains [73,231 bytes](../refs.md).

## Statement and scope

Use the [earlier 56-entry family](../placement/argument.md#honest-inputs), the direct 30-variable fp32 dense schedule with one group and one chunk, ordinary point zero and the [independent ideal experiment](../carry/argument.md). The root is fixed before the shared setup is drawn. All reads at a given address use the same word. Distinct fresh ideal labels supply independent tape values. Use the actual early selection and up to 4,096 L3 candidates. This argument gives no statistical guarantee for a fixed deployed seed.

Assume the fixed placement passes either of the [two deterministic tests](setup.md). This includes every choice using at most five distinct eligible root blocks. The second test alone covers at least 99.93% of the $306^{56}$ ordered block assignments. Signs are arbitrary. Coverage is a combinatorial count within this sparse family. It is not an estimate of the probability of an honest witness, and choices outside the tests need a separate argument.

Number rows from zero. Let $U$ denote the weighted low plane energy of the **entire** L3 response selected by the prover. Let $T_i$ denote the weighted base-32 digit energy of the eight A3 products from S3 row $i$ and $P_i$ the corresponding partial opening at the same fresh endpoint. All contributions enter the L4 input. Set
$$
 X=U+\sum_{i=6}^{11}(T_i+P_i).
$$

| Joint event | Upper bound on ideal probability |
|---|---:|
| L3 selects a response and $X>17,480,000$ | $2^{-174}$ |
| L3 selects a response, the [histogram test](../joint/admission.md) holds, and $X>17,430,000$ | $2^{-173}$ |

The [corrected calculation](../zrows/repaired.json) using the [uniform row-8 test](../zrows/energy.md) gives 39,546 and 77,269 millionths of $2^{-170}$ respectively. These are joint bounds before normalization. They cover 48 image polynomials and six partials, up from 32 and four on the broader [previous family](../nine/argument.md). The [remaining six rows](energy.md) and other completeness conditions are open. This is a written proof with finite checks, subject to [scope and verification limits](review.md).

## From response digits to independent field coordinates

One big tape slot contains 2,048 field scalars, or 16 consecutive small $R_{128}$ slots. Use $q=2^{32}-99$ and $R_d=\mathbb F_q[X]/(X^d+1)$. Work first at uniform field tape before the likelihood comparison. The physical S1 witness on each row $r=4,\ldots,59$ contains just one polynomial, a signed embedded L0 challenge at position $2r$. No other S1 row has an entry at this position. T0 segments start at column 120 or later and the suffix begins at column 128. This uses the [root construction](../placement/argument.md#honest-inputs).

At this position the L1 response is an ordinary integer negacyclic product of that signed challenge $A$ with the embedded L1 challenge $C_r$. The two embeddings multiply exponents by 32 and 16 as in [the subring map](../independent/sources/akita-challenges/src/challenges.rs#L526). Each output coefficient has at most 31 terms of magnitude at most two. The centered lift therefore agrees with the integer product, with no field wrap. Two balanced base-16 digits represent the entire interval $[-62,62]$, so the third digit vanishes.

**The first digit alone determines the entire L1 challenge.** In $(\mathbb Z/16)[X]/(X^{2048}+1)$ it gives the product modulo 16. Modulo two, $X^{2048}+1=(X+1)^{2048}$ and $A(1)=1$ since $A$ has 31 odd entries. A mod-two inverse lifts to $B$ with $AB=1+2w$. Multiply $B$ by $1-2w+(2w)^2-(2w)^3$ to obtain an inverse modulo 16. See [liftInverse and recoverLow](Response.lean). The residues of $-1,0,1$ are distinct, so both the signs and support of $C_r$ are recovered. Modulo two alone would lose the signs.

Each low digit slot becomes 16 small polynomials after [trace packing](../independent/sources/akita-types/src/field_reduction.rs#L185). This encoding remains injective after projection onto either CRT factor of $R_{128}$. Indeed a nonzero difference has a nonzero packed polynomial, and its physical coefficients are bounded by 30 in absolute value. A zero projection would imply $a\pm ib=0$ in every coefficient pair with $i^2=-1$. Then $a^2+b^2=0\bmod q$, hence $a=b=0$ as $2\cdot30^2<q$. Apply this to all 16 polynomials.

## A rank test requiring only two unobserved challenges

The [Z address code](../independent/sources/akita-params/src/witness.rs#L363) places the first digit at big index $6r$ in S2. Divide by 64 into source block $b$ and local big index $j$. A2 row $a$ reads big address $64a+j$. The second digit is at $j+1$ and every $j$ is even. Block 5 can have other entries from position 120 onward. The [layout certificate](geometry.json) gives

| Target block $b$ | Challenge rows $r$ | Low indices $j$ | Other possible block among 0–4 on these indices | Required intact low slots |
|---:|---|---|---|---:|
| 1 | 11–21 | 2, 8, …, 62 | 4 | 8 |
| 2 | 22–31 | 4, 10, …, 58 | None | 7 |
| 3 | 32–42 | 0, 6, …, 60 | 0 | 8 |
| 4 | 43–53 | 2, 8, …, 62 | 1 | 8 |

Choose an even $a\in\{4,6,8\}$ and the pair $a,a+1$ by the setup test, independently of the tape and challenges. In either row restrict the setup to the intact low slots for one target. At one CRT factor, take the span of the vectors of the **other** nine source blocks 0 through 9 on the retained taps. This subspace has dimension at most six, or five for block 2, by the table and five possible additional vectors from blocks 5 through 9. All its entries are fixed after holding S1 and the L1 challenges outside the target range fixed. No varying challenge can influence a different block since each of its rows has one entry and the third digit vanishes even at the boundary at position 106.

A coordinate restriction to at most that many pivots is injective on the subspace. Choose it before the remaining challenges. Each pivot touches at most one of the independent challenge rows. On the bad event the pivot challenges determine the entire target vector by the subspace restriction. The injectivity of each intact segment then determines at least two more challenges. By the [unfiltered stream bijection](../refs/stream.rs#L10), $2^{129}\le {128\choose31}2^{31}<2^{130}$ and each independent draw is uniform on $2^{129}$ signed challenges. Thus bad mass is at most $2^{-258}$ per test. There is no cost for guessing field-valued linear coefficients. The count is before nonce selection.

Union over four targets, two output rows and both CRT factors. Off mass $16\cdot2^{-258}$, no target lies in the span of the other nine blocks on its restricted set, hence also on all available taps. A dependence involving any target would solve for that target in the relevant field. Thus all four are linearly independent modulo the other six, even though different restrictions were used in the tests. This is a field rank calculation in **each CRT factor**, separate from invertibility modulo 16.

Use the uniform tape directions from [the setup proof](setup.md). Conditional on the remaining products of blocks 0–9, the eight T2 outputs $10b+a,10b+a+1$ for $b=1,2,3,4$ are jointly uniform. Indeed the independent input taps project bijectively onto pairs of field taps, and both component maps have the required joint increment. This statement is only for the reduced observations specified there. In particular it does not keep all 300 T2 products fixed.

## What can be reused outside this family

The pivot argument applies whenever intact source segments encode independent, injectively recoverable choices with at least 129 bits each, the competing row span is fixed without those choices and at most $m-2$ pivot coordinates are needed for $m$ such segments. A different witness would need a proof of those hypotheses or a replacement. Matrix rank by itself does not establish them. The separate observation argument also needs setup directions preserving the earlier data.
