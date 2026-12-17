# A bound on the contribution of sparse histories to L4 exhaustion

The target comes from [Akita, Theorem 10.9 and the rare-history argument on pages 73–74](https://eprint.iacr.org/2026/1983#page=73). Use the concrete profile, ring convention and fresh-tape assumptions in [the constructed prefix](prefix.md). This calculation uses the earlier [filtered covariance draft](../proof.md) for the positive bound. The negative result on the other page uses the paper's support bound alone.

## Restricted result

Let $\mathcal C$ be the set of L3 input arrays with at most 24 nonzero **ring elements** across all 12 blocks of 512 positions. Each is obtained from 128 logical base-16 balanced digits by the scheduled trace packing. Require the $12\times512$ array to have a right inverse over $R=\mathbb F_q[X]/(X^{128}+1)$. This last condition is genuine. A sufficient condition is a distinct pivot column per block with a unit on its diagonal and zeros off the diagonal. The [construction](forward.py) has exactly twelve such pivots, with explicit checked inverses.

Under the stated hypotheses,
$$
\Pr[\mathrm{Reach}_{4}\ \land\ S_3\in\mathcal C\ \land\ \text{L4 exhausts all 4096 attempts}] < 2^{-170}.
$$
This is a joint event. Dividing by the probability of reaching the class could lose the bound. The theorem covers no histories outside this class and no other retry stages. It leaves the proof format, the caps and the prover unchanged.

## Step 1. Charge exceptional setup vectors once

Start with a uniform setup prefix of $8\cdot512\cdot128$ field elements. The L3 matrix consists of eight independent uniform rows over $R^{512}$. For each **fixed** array $s\in\mathcal C$, the map from one uniform row to the twelve images is surjective by the right inverse, with equal-size fibers. The 96 image polynomials therefore have jointly uniform coefficients. This is a counting argument in the unconditional setup space. No claim about uniformity conditioned on earlier honest messages is needed.

A scalar has six lower balanced base-32 digits and one upper digit. For the centered representative, the upper digit has absolute value at most two since the lower-six bias is $16(32^6-1)/31$ and $q=2^{32}-99$. The six lower digits specify a unique residue modulo $32^6$. Each residue has at most four representatives, so comparison with six independent uniform digits costs at most $2^{32}/q$ per scalar. The packing energy has one coefficient of weight one and three of weight two per group of four by (22) and (329). Both endpoints of a packed pair are counted, so mixed terms cancel.

Let $t=2509/2500$, $B_j=32^{-1}\sum_{u=-16}^{15}t^{ju^2}$. There are 3,072 groups of four scalar values, with upper digits contributing at most $12288\cdot7$ in total. Since $16700000-12288\cdot7\ge3072\cdot5408$, the Chernoff bound for total packed T energy above 16,700,000 at a fixed $s$ is at most
$$
\left[(2^{32}/q)^4 B_1^6 B_2^{18} t^{-5408}\right]^{3072}<27^{-3072}.
$$
The ordered list of up to 24 nonzero position-value pairs, padded by a sentinel, has at most $(1+6144\cdot16^{128})^{24}$ possibilities. A union bound gives
$$
\Pr_{\rm uniform}[\exists\,s\in\mathcal C\ \text{with excessive T energy}]
\le(1+6144\cdot16^{128})^{24}27^{-3072}<2^{-2000}.
$$
The existential quantifier is important. Earlier challenges, a successful nonce and the root request may all select an input dependent on that same setup. Off this one exceptional set the T bound nevertheless holds for all the arrays at once.

Now use independent setup addresses, each of TV distance at most $\epsilon=q/2^{64}$ from uniform, as in the ideal expansion in Section 4.3. For a marginal density ratio $L$, $\mathbb E_{\rm uniform}(L-1)^2\le2q\epsilon^2<2^{-31}$ since the positive and negative masses of the probability difference are each at most $\epsilon$. The second moment of the product density is at most $(1+2^{-31})^{2^{19}}<2$ by the geometric-series bound. Cauchy–Schwarz transfers the exceptional-event **upper bound** to less than $2^{-999}$. No claim about a fixed deterministic XOF is used.

## Step 2. Bound admission for every remaining fixed prefix in this class

The following estimates apply to each history separately, after selection at L3, as long as the setup is outside the exceptional event. At most 24 positions of the L3 response can be nonzero because polynomial multiplication stays within positions. There are two base-32 planes for Z. The twelve partial opening polynomials each have six ordinary base-32 planes and one upper plane bounded by two. The final 24,576 binary or alignment entries contribute at most twice their length after packing. The total physical L4 source energy therefore obeys
$$
E\le16700000+\frac74[24\cdot2\cdot128\cdot256+
12\cdot128(6\cdot256+4)]+2\cdot24576=23641184.
$$
The factors $7/4$ here multiply a **common pointwise** bound on every logical entry of a complete polynomial, by summing the exact weights. We need no exchangeability. In any one output position, each of the first seven blocks supplies a packed polynomial of squared energy at most $7\cdot128\cdot256/4$. The eighth supplies only binary or zero entries. Thus the scalar row energy is at most $L=7\cdot57344+256$. No field wrap is possible since $8\cdot31\cdot32<q/2$.

Conditional on successful construction of the eight fresh accepted challenges, the [one-sided covariance result](../proof.md) and Markov bound the energy failure by $31.02821 E/776026197<0.945257$. This statement already uses the filtered law. The later response acceptance is the event to be proved.

For encoding use the [without-replacement exponential bound](../witness/analysis.md). Let $r=51/50$. The positive power series for the hyperbolic cosine implies
$$
\cosh(a\log r)-1 \le (a/32)^2(\cosh(32\log r)-1)\quad (|a|\le32).
$$
With $1+x\le e^x$, union over all 32,768 coordinates and both asymmetric tails gives
$$
q_{\rm enc}\le32768(r^{-2016}+r^{-2081})(25/12)^8
\exp\left(\frac{31L}{128\cdot1024}\left[\frac{r^{32}+r^{-32}}2-1\right]\right)<0.024997.
$$
The two failure bounds leave over 0.0297 success probability. The ideal implementation stream needs a sampler-success lower bound of at least $1-2^{-79}$ for this calculation, available for eight D128 draws under the [certified stream bound](../refs/stream.rs#L25). In fact any lower bound at least 0.977 suffices for the rounded $0.029$ rate used below. For another sampler use its own guaranteed construction probability.

## Step 3. Average only after accounting for retries

Condition on the full prior history. The next fresh nonce attempts use independent oracle addresses for fixed sources by Lemma 10.7. At each good prefix in this class the exhaustion probability is at most $(1-0.029)^{4096}$. On the exceptional event use the trivial bound one. The joint contribution therefore satisfies
$$ 2^{-999}+(971/1000)^{4096}<2^{-170}. $$
[rare.py](rare.py) checks the integer comparisons, upward exponential enclosure and rational arithmetic. [Exhaustion.lean](Exhaustion.lean) proves the finite weighted aggregation given its hypotheses. It does not formalize the entire chain.

## Limits and next target

Dense inputs defeat the list-counting step. At 30 nonzero positions the present counting certificate already fails. Losing right invertibility also changes the distribution of the matrix images. The next useful object is the conditional law of the L3 matrix images given *only the earlier observations needed to fix the input*, preserving correlations from shared setup views. A proof would have to bound the number and rank of the exposed linear constraints or replace this method entirely. It would also need corresponding estimates at the remaining folds, and the terminal payload bound. Simply applying the uniform-row calculation to a source chosen after observing the setup is unjustified.
