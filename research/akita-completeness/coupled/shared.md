# Replacing the compression products on a shared tape

## Experiment

Use the [original 30-variable direct fp32 profile](../overlap/argument.md#statement-and-scope) and [corrected response radices](../reference/model.py), with an admitted root and ordinary query fixed independently of the ideal paged setup and honest draws. The challenge rules, coefficient limits, verifier and 73,231-byte proof stay fixed. The calculation treats one proposed draw at each earlier stage, retaining a passing L0 proposal where required. The first-passing comparison is applied at the end. All root tests are fixed before the draws.

Write $q=2^{32}-99$, $F=\mathbb F_q$, $R=F[X]/(X^{2048}+1)$ and $P_j=F[X]_{\le j}$. Let $M\in R^{1024\times2560}$ be the digit matrix, $U$ the single uniform setup tape and $T_0=MU$. Calling a root scalar means its entries are constant polynomials. A compression band consists of the 128 ordered rows $M[128b+s,:]$ with a common $b$. Keep one representative per distinct nonzero band, as in the [previous reduction](../residual/late.md#dependent-rows-and-identical-bands). Use $r\ge1$ for their number and expand back to eight products by copying exact duplicates and filling zero bands with zero. A relation that only holds at one position does not justify copying whole products.

For each $a=0,\ldots,9$ take $H_a=64a+\{36,\ldots,43\}$, $L=\{1408,\ldots,2559\}$ and $N=M[709,\ldots,1023\,;\,*]$. Keep the two remaining [observation tests](../residual/late.md#sufficient-tests).

* There is an active column $k_0$ with $256\le6k_0\le6k_0+5<512$.
* Sum the rank increases on passing from $N[:,L]$ to $N[:,L\cup H_a]$ over the two degree-1,024 CRT fields and add ten for $a<4$. Require the result $m_a$ to be at most 14 for scalar roots or ten in general.

We give two alternatives for the compression part of the proof. Both produce arbitrary increments to the $r$ ordinary B0 products, preserving all the other inputs to the local statistic, outside an exceptional event. The choice of alternative is made before setup.

## Where changes can go

In the [ordinary product layout](../moving/history.hpp#L119) a piece of width 256 has number $p=88s+11c+\ell$ for $0\le c<8$ and $0\le\ell<11$. Its big address is $\lfloor p/8\rfloor$ and its offset is $p\bmod8$. Use any selected positions $59\le s<128$. They occupy addresses $11s$ through $11s+10$, between 649 and 1,407. [lateOffsets](Coupled.lean) checks the indices. This gives up to 69 positions. The previous test used 34 starting at $s=94$. The first 640 setup entries suffice for the ten T2 outputs and the earlier direct setup reads. Neither the shifts below nor their corrections on $L$ change these entries.

Let $x_{p,b}\in P_{255}$ be plane $\ell$ of chunk $c$ of $T_0[128b+s]$ and $e_p$ the same plane of ordinary opening chunk $E_0[8s+c]$. The opening is fixed by the root and query. Compute $t$ as the **base-field** dimension increase of the columns of $M$ on adjoining the selected big addresses to $L$, retaining every polynomial coefficient. For any coefficients $v_p\in F$, impose at each offset $j$ the constraint
$$
      \sum_{p\bmod 8=j} v_p M[:,\lfloor p/8\rfloor]\in
            \operatorname{span}_F M[:,L].
$$
This costs at most $8t$ constraints. Choose scalar corrections on $L$ to make the sums zero.

A variation $v_p z$ with common $z\in P_{255}$ and matching corrections leaves $T_0$ unchanged. For the ordinary response quotient the same identity among columns also kills the corresponding combination of the reduced response entries. That combination of canonical coefficient vectors is zero. Multiplying by the same $X^{256j}z$ at offset $j$ thus gives zero even before reduction in the ordinary product. See the [full cancellation argument](../residual/late.md#obtaining-directions-that-preserve-all-the-other-required-observations). We can superpose these changes, since the multipliers depend only on the unchanged images or the fixed input. The tail $L$ is outside the B0 and D0 reads.

## Alternative A. Joint digit test

Also require $\sum_p v_p e_p=0$. This imposes at most $e=256$ constraints, or four for scalar roots because [the opening](../moving/points.hpp#L77) is supported at $0,64,128,192$. Let $C$ be the span in the piece space of all constraint columns. Its dimension is at most $d=8t+e$. The digit matrix $D$ has row $p$ equal to the 256 coefficients of each of the $r$ multipliers $x_{p,b}$ side by side. We include **all eleven** planes, allowing exact reconstruction of a raw field word in the probability proof.

If $D$ has full column rank modulo $C$, the map $v\mapsto D^Tv$ from $C^\perp$ is onto. Use $z=1$ for output coefficients 0 through 254 and $z=X^{255}$ for 255 through 510. Superposition realizes every element of $P_{510}^r$ with D0 unchanged. See [completeDirection and shiftCover](../residual/Late.lean).

Use [the per-line test](pairs.md#which-positions-count) and one of the following sufficient budgets. The $k$ counted positions may vary by line. The dimension $t$ is computed for the entire selected set.

| Positions counted per line, at least | Maximum scalar $t$ | Maximum general $t$ |
|---:|---:|---:|
| 69 | 33 | 2 |
| 66 | 15 | No bound from this estimate |
| 64 | 3 | No bound from this estimate |

[The group estimate](pairs.md#combining-words-without-assuming-independent-digits) gives a probability below $2^{-96}$ of rank loss. This covers rank-seven bands with one varying relation, some rank-four families, and cases where every position contains a duplicate.

## Alternative B. Recombine before testing the directions

Suppose each position used here has $t=0$, so each individual address admits a correction on $L$. Some roots share a single random image across every selected position. They can fail the digit rank test identically. Use all eleven planes with coefficients $8^\ell$ instead. For each chunk $c$ of a chosen position $s$, vary the eleven tape pieces by $8^\ell z_c$ for arbitrary $z_c\in P_{255}$, with the corrections just described. The ordinary changes become
$$
 B_b' - B_b=\sum_c T_{s,c,b} z_c,\qquad
 D_0'-D_0=\sum_c E_0[8s+c] z_c ,
$$
where $T_{s,c,b}$ is the raw chunk of $T_0[128b+s]$. Each equality is in $P_{510}$. Only the scalar word coefficients were recombined. No cyclic reduction of the product was used.

First suppose $M[128b+s,:]=v_{s,b}R_s$, with $v_s\in F^r$ and $R_s U$ a uniform big image. Choose $r$ such positions whose vectors form a basis. The same $R_s$ can serve at all positions. Write $X_c$ for the eight chunks of $R_s U$ and $A_c=E_0[8s+c]$. To get arbitrary increments along $v_s$, we need the map $z\mapsto\sum_c X_c z_c$ to be onto $P_{510}$ on the kernel of $z\mapsto\sum_c A_c z_c$. Otherwise a nonzero functional $f$ annihilates this restricted image. Its pullback factors through the opening map and extends linearly to all $P_{510}$. With the sign incorporated in $d$ this yields
$$
       f(X_c z)+d(A_c z)=0\quad\text{for every }c,\ z\in P_{255}.
$$
The [earlier functional count](../defect/elimination.md#counting-the-lists) applies with $p=1,m=8$. Each position can fail with probability at most $B(1,8)$. The union over eight costs less than $2^{-188}$. No independence between positions is required.

More generally let $W\subseteq F^r$ be a fixed space of directions already attainable with arbitrary ordinary polynomial increments. At the next position suppose that modulo $W$ the root rows split into $p$ new independent directions with $p$ generator rows giving jointly uniform big images, $1\le p\le3$. The same argument in $F^r/W$ uses the tuple of functionals in the [one-step proof](../defect/elimination.md#one-step). On success, first realize the desired change modulo $W$, then cancel the discrepancy in $W$ with previously attainable shifts. Up to eight strict steps reaching $F^r$ cost less than $2^{-124}$ by [exact arithmetic](bounds.py). This bound is over the original uniform tape for each fixed step. Conditioning on success of earlier steps could invalidate it.

## Returning to the real draw

On success the required shifts can be chosen deterministically from the root, query, unchanged images and requested increment $y$. Use zero shift on failure. Define success by actual rank of the maps just used, which is invariant under the shifts. Any fixed auxiliary data used to estimate the probability of rank loss have now been averaged out. In particular we do not keep the shared $Z$ from the digit estimate as an observation.

For fixed $y$ the shift is a permutation of tapes because it is constant along its own action. On good tapes it adds $y$ to the B0 vector while keeping $T_0$, the ordinary response quotient, D0 and the first 640 setup entries fixed. The [local replacement](../residual/late.md#a-replacement-for-one-local-statistic) uses the B0 candidate when evaluating the nonlinear suffix and both binary chains. Apply [replaceOnGood](../residual/Late.lean) to the payoff multiplied by the good indicator. Charge the probability of failure and drop the indicator on the independent side. This gives a comparison with an independent uniform product vector for this statistic only. It preserves no claim about a transcript reading the changed setup coordinates.

In that comparison retain only $NU$, the five early products, D0, the response quotient where needed and the chains in order. The [remaining observation proof](../residual/late.md#the-remaining-observation-space) applies unchanged. On the original proposal the active anchor exception costs at most $2^{-128}$. With $c=511$ for scalar roots or $2558$ otherwise, the per-row rank loss is at most
$$
 q^{-2048}\big(q^{128}16^{1024m_a+c}+2q^{64}256^{512m_a+c}\big)<2^{-2051}.
$$
Use the [packed energy moment and first-passing comparison](../fifteen/argument.md#cost-at-the-original-parameters) with the actual inputs and fixed attempts. Write $J$ for reaching L3, $E_{15}$ for the combined energy of the ten block 15 images and $E_{136}$ for their union with the [previously designated 126](../foldlaw/README.md). [The exact check](bounds.log) gives
$$
 \Pr[J\land E_{15}>427000]
 \le 1.009(2^{-95}+2^{-96}+2^{-128}+10\cdot2^{-2051})<2^{-94},
$$
$$
 \Pr[J\land E_{136}>5958000]\le 2^{-90}+\Pr[J\land E_{15}>427000]<2^{-89}.
$$
The last union bound is on the original experiment. It requires no joint replacement of block 15 and the other images. These are joint reach-and-energy bounds for roots meeting the stated hypotheses. They do not estimate the chance of exhausting all attempts or cover arbitrary deterministic setup seeds.
