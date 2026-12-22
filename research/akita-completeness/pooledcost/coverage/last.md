# Weighted erasures in block 29

Fix any admissible request and ordinary query before the shared ideal setup as in [the honest experiment](../../historymass/README.md#experiment), with the same direct 73,231-byte schedule, six L0 radix-eight slots, all labels, draws, stops and retry limits. Write Δ for the sum of the root row deficits from 1024 over the two large fields. For **Δ ≤ 20**, for each of the ten targets of block 29 and each nonconstant character χ on its image, the unnormalized restricted one-proposal law of [box/comparison.md](../box/comparison.md) with the changes below satisfies
$$
  |\mathbb E[I\chi(\mathrm{image})]|<2^{-91}.
$$
This is uniform on the setup-independent early data fixed there, including a passing L0 draw, leaving the Stage 2 point fresh. The raw mass to omit per target is at most
$$
  2^{-21}+2^{-29}+2^{-120}+2^{-54}.
$$
The last summand can be replaced by $2^{-982}$ for Δ ≤ 8 or $2^{-131}$ for Δ ≤ 19. Charge these on the clipped price before transport. The lost mask mass is paid once, before the fourth power. No additional exclusion depends on a character. This gives a comparison for one image at a time. Neither the total unrestricted response charge nor all other image comparisons follow from this result.

## Law and order of the comparison

Set $q=2^{32}-99$, $F=\mathbb F_q$, $K=\mathbb F_{q^4}$ and $Q=q^4$. Use the original ideal uniform setup U with identical values at every reused address. Use one unselected proposal per level L0 and L1. Keep the extensions of the image factors $A(m)D(y)C(m,y)$ in [box/comparison.md](../box/comparison.md) on all L1 inputs. Here m is the original L1 mask tuple and y is the outer three-coordinate part of the fresh point, with remaining nine coordinates ρ. C contains the consistency quotient alone. The product agrees with the original image character on passage by [the corrected six-digit response](../../reference/model.py), [suffix placement](../../reference/profiles.cpp#L63), [opening map](../../moving/points.hpp) and [block layout](../box/layout.py). It suffices to use the extension on dropping L1 stops against a nonnegative price. The restrictions are

1. The B0 map is onto on variations preserving the required data, as proved below.
2. The three y coordinates are outside $\{0,1\}$, costing at most $6/Q<2^{-120}$.
3. Keep the point product test of [deficit/comparison.md](../deficit/comparison.md), computed with the actual pivot erasures, losing at most $2^{-21}$.
4. Keep the single-mask order test below, losing at most $2^{-29}$.

For fixed U and ρ first apply the two Cauchy–Schwarz inequalities of [box/comparison.md](../box/comparison.md), then Jensen in U and ρ. Use the box expectation over independent mask copies m,n and independent copies y,z of the restricted outer point. For the mask test of mass w, normalize if positive and multiply the bound by $w^4$, retaining two factors in the two raw restricted masks and dropping $w^2\le1$ on their nonnegative box expectation. Thus there is no division by w remaining. The point test on y works identically using the normalized restricted point law and dropping the mass factor. The two masks may later be bounded above by the unrestricted pair on exceptional events. Apply the B0 substitution on the nonnegative box expectation after these two Cauchy steps, drop the success indicator there and recompute the common-point test on the substituted data. This is the same ordering as [shifted/prefixes.md](../shifted/prefixes.md). No moment bound is asserted under a law conditioned on passage.

Fix substituted B0 and observe A0, D0 and both levels of both binary chains. Freeze native T0 words outside the retained complete groups as in [box/comparison.md](../box/comparison.md). The conditional retained list has codimension at most
$$
 c=2047+511+2(255+127)+1024\Delta=3322+1024\Delta.
$$
This uses the full native deficiency before observations, which cannot increase on fixing coordinates outside the retained list, followed by scalar affine observations whose coefficients are fixed by earlier answers. Choose the two pivot sets as there. Erasing at most $2c$ words removes at most $18c$ relevant factors because at least one of ten adjacent differences per word was already omitted at layer seven. These locations depend only on observations before the point and masks. The same locations may be computed before substitution with B0 supplied. For fixed locations, use the simultaneous point product bound from [deficit/comparison.md](../deficit/comparison.md) on the complement of restriction 3's failure. Thus with L deletions in a table, the nonzero table frequency incurs at least $\max(0,10.1-.065 L)$ bits. At zero frequency use one. This uses the two-pivot additive tilt comparison, with no conditioning on unobserved words.

## Substituting B0 for the larger deficits

Use [shifted/rotation.md](../shifted/rotation.md) with 34 protected big addresses. Keep the bases of [deficit/pairs.md](../deficit/pairs.md) maximizing the common omissions k and let $S=\Delta-2k$ count singly omitted labels. Exclude the eleven addresses for each residue with a common omission. Set
$$
 n=1408-34-11k,\qquad s=2n-(2048-\Delta),\qquad D=2558.
$$
Take the fixed allowed space of variations with tail zero that preserve T0, A0 and D0. The projected rank on it of each common evaluation is at least $r=4s-511-\lfloor(2047+255n)/256\rfloor$ by the 256 shifted observations in [shifted/rotation.md](../shifted/rotation.md). Two distinct evaluations have joint rank at least $8s-D$. At most one evaluation can be below $t=\lfloor(8s-D)/2\rfloor$. With $P=(63/100)2^{22}$, the previous one-evaluation proof costs at most
$$
  2\frac{q^8-1}{q-1}P^{4S}\left(4^{-r}+(q+1)4^{-t}\right).
$$

For the other tuples of dual band functionals we can keep **the very same allowed addresses**. Let h be the maximum Hankel rank. The formal pullback rank R is at least $4hs-D$ by [strips/repair.md](../strips/repair.md), increased to $8s-D$ when $h=1$ but two distinct evaluations occur in different bands. A fixed tuple costs at most
$$
                       2\,4^{-R}P^{4hS}.                     \tag{1}
$$
To prove this let the singly omitted labels supply rank u in the formal image. Project out their entire image. For the good labels the ordered grid argument of [strips/repair.md](../strips/repair.md) gives at most $2\cdot4^{-(R-u)}$. The doubly omitted labels never enter because all their addresses were excluded. Conditional on the good labels, the remaining singly omitted products have the independent paired law of [deficit/pairs.md](../deficit/pairs.md). In the band of each such label choose at most h offsets indexing a column basis of its Hankel matrix. Use the same offsets in each of the eight chunks of 256 words, for every radix layer of that label. Each ordinary multiplication maps one vector of 256 formal scalar digits through that same Hankel matrix. Hence the chosen columns still span the entire u-dimensional image after all restrictions on tape variations. Freeze the other offsets, leaving at most $4hS$ independent word pairs at offsets separated by 1024. In a fixed order, project out the span of later pairs, giving rank increments summing to u. The 22-digit affine estimate in [deficit/pairs.md](../deficit/pairs.md) costs at most P times four to the negative rank increment per pair, proving (1). This uses the formal column basis just to select whole pairs. It assumes no independence within a pair and conditions on no doubly omitted values.

Use the Hankel tuple counts of [strips/repair.md](../strips/repair.md) to add at most
$$
  4q^{16}4^{D-8s}P^{4S}+4\,4^D\frac{v^2}{1-v},
  \qquad v=q^{16}4^{-4s}P^{4S}.
$$
The arithmetic in [the checker](erased.py) verifies $0<v<1$ and the total claimed bound for all 121 choices of $(\Delta,k)$ with Δ ≤ 20. On success the specified map is onto, so translation on the actual affine fiber permits the independent uniform substitution. The support of the binary chains and the two target addresses is preserved just as in [box/comparison.md](../box/comparison.md).

## Distance with erasures already in the moment

Use the row reversal and the 4816 entries
$$
 D_{r,t}(L,N)=[X^{t+14}](1-8X^{16})(f_rL+g_rN),\qquad
 66\le r\le108,\quad 0\le t<112
$$
of [box/masks.md](../box/masks.md). Here L,N have length 126 over K. Call a pair early if at least one coefficient at an index below ten is nonzero. For one of the eight outer indices u, assign a loss fraction
$$
     e_i=\min(1,13 L_i/2020)
$$
to each entry $i=(r,t)$, where $L_i$ counts erased factors in that table. Write $E_u=\sum_i e_i$. Uniformly for **every fixed** loss pattern chosen before the masks, the probability that some early pair satisfies
$$
       \sum_i (1-e_i)1_{D_i\ne0} + (11/30) E_u \le 734          \tag{2}
$$
is below $2^{-369}$. This allows the offending pair to depend on both entire masks.

Set $z=7/100$, $b=(1+2z)/3=19/50$, $T=3/(1-z)$. For any fixed binary erasure pattern with E deleted sites, use the normalization of the leading nonzero coefficient in [box/masks.md](../box/masks.md). The twenty choices of leading index and active polynomial leave at most 251 affine dimensions per choice. Freeze the opposite mask column and expose the 645 entries outside the scan in the chosen column. On an undeleted entry the fresh symbol has coefficient one, and all remaining dependence is affine using earlier and frozen symbols. A constant prediction gives weighted factor at most $1+2z$, choosing equality whenever possible. A nonconstant prediction gives at most $3(z+1/T)=1+2z$ by either skipping at weight z or imposing equality and lowering the dimension. At a deleted site just expose its symbol without imposing an equation, giving factor three. This step remains valid at dimension zero. Therefore the sum of $z^d b^E$ under the raw mask law for any chosen witness on any event is bounded by
$$
 C=20\cdot3^{645} T^{251}(1+2z)^{4816} 2^{-129\cdot43},
$$
where d counts its nonzero undeleted entries. Each witness follows a counted branch fixing its entire scan, so the sum over witnesses chosen one per mask input is bounded by the branch count even when choices are made adaptively. The numerator counts ternary strings, whereas the denominator uses the original $2^{129}$ allowed rows.

Take 2020 binary layers deleting i in exactly $2020e_i$ layers. On event (2) select one same witness in all layers. With $d_j,E_j$ its unweighted layer distances and deletion counts, (2) gives $30\sum d_j+11\sum E_j\le30\cdot734\cdot2020$. Since $z^{11}\le b^{30}$, the geometric mean of $z^{d_j}b^{E_j}$ is at least $z^{734}$. The arithmetic mean is at least that large too. Sum against the raw mass of the failing inputs and use C per layer. This proves the probability estimate $C z^{-734}<2^{-369}$, **without a union over layers**. The union over all eight u costs less than $2^{-366}$. The pattern need not remain valid against masks sampled first. Here it is fixed on each substituted observation fiber before the draws.

## Average rank over all ordered pairs

For one reversed row write $a=\operatorname{ord} f$, with zero assigned 126 in the truncated ring. Define $A=(a-14)_+$. Require $\sum A\le75$ over the 43 rows of a single tuple in restriction 4. For $0\le t\le126$ define
$$
 p_t=2^{-98}\binom{127-t}{31},\qquad
 p_t^*=\max_{0\le h\le\min(t,31)}
          2^{-98-h}\binom{127-t}{31-h}.
$$
These bound the all-zero prefix and any specified signed prefix under the original colex law, respectively. Indeed a prefix having h nonzeros leaves at most the displayed support count and $2^{31-h}$ sign choices. With $M(x,p)=1+\sum_{j=1}^{112}(x^j-x^{j-1})p_{14+j}$, the finite tail identity gives $\mathbb E x^A\le M(x,p)$ for $x\ge1$. By independence across rows the single-tuple exclusion is at most
$$
          (7/5)^{-76} M(7/5,p)^{43}<2^{-29}.
$$

For each anchor row i in two raw tuples, permute the mask columns so $f_i$ has smaller order $a_i$, breaking ties deterministically. Write $g_i=f_i v_i$ modulo $X^{126}$, taking a fixed representative. For every other row j use the same column order as for this anchor and write $b_{ij}=\operatorname{ord}(g_j-f_jv_i)$. The map from a pair of length-126 frequency polynomials into the 224 table entries on i,j has rank at least
$$
                 r_{ij}=224-(a_i-14)_+-(b_{ij}-14)_+.
$$
Indeed change input variables to $L=X_0-v_iY_0,N=Y_0$. The first output from $X_0$ has rank $126-\max(14,a_i)$ after projection. With $X_0=0$ the second output alone supplies rank $126-\max(14,b_{ij})$. The factor $1-8X^{16}$ preserves both ideals. This works **for every anchor**, including when the partner has smaller order. No action mixing projected and discarded output coordinates is used.

Freeze the two anchor masks and all $f_j$. If $b_{ij}\ge t$ then $g_j$ has a prescribed t-prefix. The 42 other $g_j$ are independent on the raw law. Consequently the probability that any anchor has $\sum_{j\ne i}(b_{ij}-14)_+>670$ is at most
$$
            43(31/20)^{-671} M(31/20,p^*)^{42}<2^{-374}.
$$
This two-draw exception is paid inside the fourth-power estimate on the raw restricted submeasure by relaxing both restrictions. On the retained event $\sum_i(a_i-14)_+\le75$ by either single-tuple restriction. The mean loss in rank over all $43\cdot42$ ordered pairs is at most $(42\cdot75+43\cdot670)/(43\cdot42)<18$. This gives mean rank at least 206 without any disjoint matching.

## Spending the distance and rank together

Use the four consistency equations and frequencies $\lambda\in K^{504}$ of [box/comparison.md](../box/comparison.md). Discard the collision $y=z$ and the two exceptions above before expansion. The eight outer indices can now be grouped into four pairs by flipping a differing bit of y,z. Within each pair the two coefficient mixes on each column are invertible. Thus for every λ with an early coefficient at least four of the eight projected pairs $(L_u,N_u)$ are early. The complementary λ are treated by orthogonality as in [box/comparison.md](../box/comparison.md), replacing the first ten K entries of each consistency array and retaining a bound $q^{-20}$. This term only uses the unrestricted setup after taking absolute values, so the observations and mask restrictions may be dropped in its second moment.

Across all 38,528 tables let n count nonzero D entries, d their summed retained weights $1-e_i$ and e the summed loss fractions over *all* tables. Then
$$
 n\le d+e,\qquad d+(11/30)e\ge4\cdot734,\qquad
 e\le(13/2020)18(3322+1024\Delta).
$$
The middle inequality uses (2) for four early projections and nonnegativity elsewhere. The point estimate gives a factor at most $2^{-10.1d}$. Even when individual tables lose all weight, for Δ ≤ 20 these three inequalities give
$$
           10.1d\ \ge\ 12255+(132/86)n.                       \tag{3}
$$
Thus it suffices to sum $2^{-(132/86)n}$ over **all** λ after taking out $2^{-12255}$ for the early frequencies.

Make one set for each ordered row pair and each outer pair. There are $m=4\cdot43\cdot42=7224$ sets and each table belongs to exactly 84, since its row may occur in either role and its outer pair is unique. For set s let $n_s$ be its number of nonzero D entries. Then
$$
 2^{-(132/86)n}=\prod_s\left(2^{-132n_s}\right)^{1/m}
$$
because $m=86\cdot84$. Hölder on counting measure gives the geometric mean of the individual sums of $2^{-132n_s}$. By invertibility of the outer mixes, set s has at least $R_s=2r_{ij}$ independent K coordinates. Keeping those coordinates alone bounds its sum by
$$
     Q^{504-R_s}(1+(Q-1)2^{-132})^{R_s}.
$$
The mean of $R_s$ is at least 412. Since $Q<2^{128}$, the entire early contribution is at most
$$
     2^{-12255+128\cdot92}(17/16)^{504}<2^{-434}.
$$
No joint independence of the overlapping sets enters this calculation. For Δ ≤ 8 equation (3) even permits 18,911 bits using the same argument.

The fourth-power bound is therefore
$$
 q^{-20}+(Q-2)^{-3}+2^{-366}+2^{-374}+2^{-434}<2^{-365},
$$
proving the claim. The clipped one-proposal loss and the earlier first-success transport remain separate from the fourth root.

## Smaller exclusions through nineteen missing ranks

For each line below the absolute bias on the resulting raw restricted law is **below $2^{-95}$**. The exclusion exponents apply separately per image before the first-success transport.

| Δ cap | Point bound in bits on an active table | Point exclusion exponent | Mask exclusion exponent | Extracted bits | Early sum exponent |
|---:|---:|---:|---:|---:|---:|
| 8 | $7.6-.050L$ | 41 | 41 | 12,536 | 459 |
| 12 | $8.4-.055L$ | 34 | 41 | 12,536 | 459 |
| 15 | $9.1-.059L$ | 29 | 41 | 12,635 | 558 |
| 19 | $10.1-.065L$ | 21 | 41 | 12,604 | 527 |

As before take the positive part of each table bound. For the point term use the same 29 layouts, the improved one-bit split and the higher splits from [deficit/powers.py](../deficit/powers.py). Write W,C for the indicated intercept and loss in thousandths of a bit. For every integer L with $CL<W$ choose powers p as listed in [the table check](erased.log). The checked base B and per-cell upper log cost H from `powers.moment`, in thousandths for H, give
$$
   \left(56/Q+B\,2^{HL/1000}\right)
       2^{p(W-CL)/1000}<2^{-16-f},
$$
where f is the indicated point exclusion exponent. The function `cubes.power` rounds up the two exponential factors by chords between consecutive integers. The rank-one and zero probabilities in the base B are for the original layouts. Conditioning their removed independent indices to equal zero costs at most the stated $2^{HL/1000}$. All powers used are strictly below q, just as required for these moment estimates. Markov and the union over the 38,528 tables suffice. For the weighted count use W binary layers with $\min(CL,W)$ deleted at that location.

In the single-mask test use cap 100 in place of 75 and in the per-anchor two-draw test use 700 in place of 670. The two tail bounds now have exponents 41 and 393, and $42\cdot100+43\cdot700\le43\cdot42\cdot19$. Thus the mean ordered-pair rank is at least 205. In the weighted erasure inequality use threshold 728, with z, b and slope unchanged. The all-eight exception has exponent 389. For $t=132/86$ extract the integer part of
$$
 (W/1000-t)\left(4\cdot728-(11/30)e\right)-te,\qquad
 e=(C/W)18(3322+1024\Delta).
$$
Use the same 7224 sets of multiplicity 84 with mean independent rank at least 410. The frequency cost is at most $2^{128\cdot94}(17/16)^{504}$ before subtracting the extracted bits. With the collision exponent 383 and the later-frequency exponent 630 the resulting fourth moment is below $2^{-380}$. [The executable calculation](erased.py) checks all these assertions. The Lean theorem `PooledCost.WeightedDeletion.interpolate` applies at this integer threshold, and `PooledCost.SignedEnvelope.extract` proves the first line's extraction from the displayed premises.

The all-zero admissible table from [the zero input](../../zerorow/README.md) also illustrates a necessary boundary. The nonconstant character on a zero image is identically one. No uniform tiny absolute bias statement with a small exclusion can extend to all rank deficits, even though that particular input has zero actual response charge. Any further extension at arbitrary rank must handle such images separately.


## Checks and source

[WeightedDeletion](../pool/modules/WeightedDeletion.lean) checks the layered comparison and the charge at 20 missing ranks under the stated distance and rank premises. [SignedEnvelope.extract](../pool/modules/SignedEnvelope.lean) checks the first extraction in the smaller-error table. The law, choice of witness in the scan, average physical ranks, table products and application to the actual setup use the written arguments and [integer calculations](erased.py).

A local IACR Graphify search on errors and erasures led to [Sharp Minimum-Distance Lower Tails for RAA Codes](https://eprint.iacr.org/2026/1075), pages 4 and 22–23. The snapshot was `42e3510924888a4a21dbb5a8d8c09db639c15328f832146ea597e8d5511f19a2`. Its generating functions suggested carrying the weights through the cancellation count. No interleaver assumption or estimate from that paper enters the proof.
