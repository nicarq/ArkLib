# Sharper raw reach and the cost of removing guards

Use the experiment and exclusions of reach.md. The inequalities here improve its elementary exponential estimates. The weighted fourth-power and constant-price arguments retain their original, more conservative numbers. This calculation is separate from both price arguments.

On **every** admitted input the probability of an honest stop before L2 under one earlier proposal per level is below **.000420623**. The first-passing density bound through L1 for selected values and independent continuing draws is **1.000421**. For the periodic families, the table also includes failure of the allowance and positive multiplier guards plus retained source tests.

| Fixed input | Total raw excluded mass upper, ppb | Cost for capped $T'$ tests, ppm |
|---|---:|---:|
| Period coprime to 5 | .180 | .012 |
| Period 5 | 822 | 53.959 |
| Period 10 | 1,644 | 107.905 |
| Period 20 | 3,287 | 215.797 |
| Period 40 | 6,573 | 431.582 |
| Nonzero constant c | 2.592 | .171 |
| All ones | .180 | .012 |
| Selected earlier values, any covered period | .006820 | .000448 |

The periods in the table must belong to the unsigned or signed list of reach.md. When rows meet multiple conditions, any corresponding bound applies. For bounded events, the probability lost on removing guards is at most the second column. Thus for every listed period it is smaller than the 8,078 ppb sufficient threshold. In particular a large unguarded event stays large after the original guards. This observation alone cannot establish that sufficient upper bound.

## Convex comparison

For a fixed scalar and fixed supports before earlier selection, write the contribution of a sign as $\epsilon a$. If $|a|\le b$, the mean of $(z+\epsilon a)_+$ is at most that of $(z+\epsilon b)_+$ for a fair independent sign. Apply this to each sign separately, including signs multiplying zero. On any one scalar these are all distinct. For an integer threshold t and a comparison sum Z of the maximal weights,
$$
       \Pr[X\ge t]\le \mathbb E(Z-v)_+/(t-v),\qquad v<t.
$$
The same comparison holds in the other direction of the tail by symmetry. Pool.SignedHinge.dominate proves the sign comparison on the unnormalized sum over sign assignments, and tail proves the pointwise step. Supports may have the actual truncated law. There is no randomization of the root.

Take $a=31744=1024\cdot31$ unit signs and $b=10240$ signs of magnitude two at L0. The upper scale for a general digit column is 64. At L1 use $a=3410,b=0$ at scale 4. For Z before scaling let $c_j=[x^j](1+x)^a(1+x^2)^b$. The probability of value $a+2b-2j$ is $2^{-a-b}c_j$. Differentiating the generating polynomial gives the exact recurrence
$$
 (j+1)c_{j+1}=(a-j)c_j+(2b-j+1)c_{j-1}+(a+2b-j+2)c_{j-2}
$$
with $c_0=1$ and negative indices zero. The code checks integer divisions and symmetry by recovering the full mass. At the L0 thresholds 149797 and 112348 use the hinges 147840 and 109696. At the L1 thresholds 2185 and 1912 use 2160 and 1880. The L0 union over 2560 by 2048 scalars would be below .000525779 at full scale. The L1 union is below $1.7272\cdot10^{-10}$.

A centered input at each coefficient uses five balanced radix-128 digits. The top digit has magnitude at most eight, since
$$
 \lfloor q/2\rfloor+64(1+128+128^2+128^3)<9\cdot128^4.
$$
This uses the full-field source packing in refs/akita.txt lines 2102–2112 and the symmetric threshold in independent/sources/akita-algebra/src/ring/cyclotomic/decomposition.rs lines 15–34. Here five times seven is 35 bits, strictly above the field width of 32. The same rule is in reference/profiles.cpp and law/prefix.hpp. At scale eight the smaller of the two L0 squared thresholds divided by $2\cdot1024\cdot71\cdot8^2$ exceeds 1300. Thus even the full scalar union at that scale costs less than $2^{-1800}$ by the conditional sign moment estimate. Only 4/5 of the full L0 bound remains. With $d_0,d_1$ the two level bounds, $1/((1-d_0)(1-d_1))<1.000421$. This transfer is for the same selected values as in carry/argument.md.

On a p-periodic root the L0 response is p-periodic as well, including when the row signs are absorbed. If 5 divides p, at most $4p/5$ of the 2560 columns need a full-scale test. Otherwise every residue occurs at some top digit, so every column can use scale eight. The code checks all 2560 positions for every listed period. Other than L0 and L1 proposal stops, use $6.82\cdot10^{-12}$ as in reach.md including pricing and source exclusions. The earlier-selection case still uses the direct response exhaustion calculation there.

## Adjacent overlap on the constant table

For c constant use $S_t$ from constant.md. A positive $S_t$ can overflow only if $S_t\ge1784$. Here a positive digit is at most 63, a negative digit has magnitude at most 64, the positive endpoint is 112347, the negative endpoint is −149796, and $S_t$ is even. A negative $S_t$ requires $-S_t\ge1756$. On all supports each $S_t$ is exactly the unscaled L0 sign sum. The 64-fold union over the two tails gives $3.613393\cdot10^{-9}$.

For fixed direction and threshold h, write $A_t=\{S_t\ge h\}$, or reverse all signs. The union indicator is bounded by the number of runs of consecutive hits,
$$
             \sum_{t=0}^{63}1_{A_t}-\sum_{t=1}^{63}1_{A_t\cap A_{t-1}}.
$$
The pair $S_{t-1},S_t$ is $M-R_t,M+R_t$ with M using all other positions. Conditional on the supports these two inputs M and $R_t$ are independent sign sums. The intersection is $M\ge h+|R_t|$.

At a given position the probabilities of magnitude one and two obey, respectively,
$$
  .484<p_1<.485,\qquad p_2<.167.
$$
For units count complete colex ranks and at most one remaining partial rank. For twos use $\binom{63}{31}\binom{32}{9}/2^{87}$. Hence the chance the unit count is below one or above 580, or the two count is above 220, is below .000030 by exact marginal binomial sums. No independence of the counts is needed.

On the complementary event let e equal the parity of the unit count. Replace $R_t$ by the sum with $580+e$ units and 220 twos, and M by the remaining $31744-580-e$ units and $10240-220$ twos. This can only lower the probability of intersection. Indeed a sum with at least one unit and any number of twos is symmetric unimodal on its parity lattice. With one unit its coefficients are the binomial coefficients of the twos repeated twice, and each additional unit forms adjacent sums preserving symmetry and unimodality. Adding any independent symmetric even increment decreases the mass of a centered interval, by maximality of that interval under each translation on the same lattice. The replacement increases $|R_t|$ in stochastic order and decreases each positive tail of M, preserving the two parities.

Use the recurrence to sum the exact replacement probabilities, minimize over the two parities and multiply by one minus the bad-count probability. The two directions and 63 adjacent pairs save more than $1.2017169\cdot10^{-9}$. The L0 stop probability is therefore below $2.4117\cdot10^{-9}$. This is an upper bound on a union of necessary conditions, even when not all extreme digits occur.

## Units for the two weighted tests

Use any extension on stopped paths bounded between zero and the stated cap, for example zero. For a nonnegative raw statistic F the difference upon inserting E is $\mathbb E[1_{E^c} F]$. The same cap suffices for $(F-1480)_+$.

For T, $Y\le4\cdot14336$, $U\le60\cdot14336$ and the block fee is at most 42622. Equation (2) of fourword/residual/README.md gives $T\le1408010034$. Thus the loss is at most 3.649 ppm for constants, .253 for c equal to one, and .010 on the selected earlier periodic law. The other periods can have a much larger cap times loss, recorded in [hinges.log](periodic/hinges.log).

For $T'=A+B$ of envelope.md equation (3), use either of its two numerical polynomial choices and the corresponding displayed k,s bounds, or smaller ones. Here A is capped by $10^6(S/V-3/5)$ and $V\ge7726610880$. The larger B from the two stated numerical bounds is below 1109. Together they give $65665608$ as a cap. On paths where a numerical comparison requires an extra source test one can pad it by zero outside that test, or separately charge the test's own failure probability. The table concerns guard removal for a bounded statistic. It does not promote a conditional source comparison to an unconditional one. Arbitrary polynomial choices with larger B need their own cap.
