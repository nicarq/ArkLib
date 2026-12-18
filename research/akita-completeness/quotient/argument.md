# Bounding the combinations left after partial replacement

## Claim and scope

Work in the [same pinned experiment](../overlap/argument.md#statement-and-scope). Fix an admitted root and an ordinary query independently of the ideal paged setup and honest coins. Keep the 30-variable direct fp32 profile, [corrected response radices](../reference/model.py), coefficient caps and 73,231-byte proof. Set $q=2^{32}-99$, $F=\mathbb F_q$, $R=F[Z]/(Z^{2048}+1)$ and $P_n=F[Z]_{\le n}$. The root digit matrix is $M\in R^{1024\times2560}$. Let $U$ be the single uniform tape and $T_0=MU$. Write $J$ for reaching L3 and $E_{15}$ for the energy in the ten T2 outputs of block 15.

Under the tests below,
$$
 \Pr[J\land E_{15}>427000]<2^{-94},\qquad
 \Pr[J\land E_{136}>5958000]<2^{-89}.
$$
The second event uses the same ten outputs plus the [older 126](../foldlaw/README.md). These are joint probabilities averaged over earlier draws and setup. We do not condition the result on a particular earlier transcript.

The [previous replacement](../coupled/shared.md) used late setup changes to realize every requested change in all the ordinary compression products. Here some combinations may be fixed forever. We count how many test functionals survive the available changes. We never sample the remaining products independently.

## Address and rank tests

Use zero-based indices. Set
$$
 L=\{1408,\ldots,2559\},\qquad H_a=64a+\{36,\ldots,43\},\quad 0\le a<10.
$$
Take all spans of columns of $M$ over the **base field**, keeping every polynomial coefficient. Define $t_a$ as the rank increase from adjoining $H_a$ to the columns in $L$ and put
$$
           m_a=2t_a+10\mathbf1_{\{a<4\}} .
$$

1. In the baseline test require $m_a\le12$ in every row. Rows with $m_a\le10$ can skip the compression test altogether. [Counting local bands](local.md) also covers some rows with $m_a=14$.
2. Choose an active column $k_0$ with $256\le6k_0\le6k_0+5<512$. For each $j=6k_0-256,\ldots,6k_0-251$, require $M[:,j]$ to belong to the span on $L$. This is a sufficient way to obtain the uniform readout below.
3. If any $m_a=12$, choose a position $59\le s<128$ for which the columns numbered $11s,\ldots,11s+10$ lie in the span on $L$. Call such positions helpers. At this helper assume $M[128b+s,:]=v_b R_*$ for $0\le b<8$, with $v\in F^8$ and $R_* U$ uniform in $R$. A unit entry of $R_*$ suffices. Select $k$ distinct nonzero coordinates of $v$ passing the [word test](words.md#a-test-on-one-input-word) with $\beta\le18/25$. Extra coordinates may repeat or vanish. The following table gives sufficient alternatives.

| Root | Distinct weights $k$, at least | Extra opening requirement |
|---|---:|---|
| General | 6 | None |
| General | 5 | One nonzero available raw opening |
| General | 4 | Two available raw openings with normalized maximum degree at least 32 |
| Scalar | 5 | None |
| Scalar | 4 | One nonzero available raw opening, or D0 vanishes identically as a map on the tape |
| Scalar | 3 | [Triple test](triples.md), plus one nonzero available raw opening or D0 identically zero |
| General | 3 | [Triple test](triples.md), plus two available raw openings with normalized maximum degree at least 64 or D0 identically zero |

A scalar root has only constant polynomials in $M$. An available raw opening is $E_0[8s'+c]$ for a helper $s'$ whose rows are $v_b R_{s'}$ with the **same** direction $v$. The original helper suffices if its openings meet the condition. Extra helpers need no randomness assumption. Normalizing two nonzero openings means dividing by their common polynomial gcd. All choices are fixed from the root and ordinary query. Where choices use setup-independent point coins, the tests must hold for every allowed choice of those coins or their failure must be charged separately.

## The readout before fixing observations

Start with one proposed draw per earlier stage and the [observation order of block 15](../fifteen/argument.md#exposing-just-the-data-needed-by-this-block). Fix the coins and require a passing L0 proposal when using its digit identities. The five early T1 multipliers are now fixed. Let $Y=T_1[1]$. The strip $H_a$ multiplies the packed digits of this same $Y$ against eight big tape entries in output row $a$.

Except for a [joint anchor event](../fifteen/argument.md#root-conditions-that-suffice) of mass at most $2^{-128}$, one of the six slots at the anchor is a nonzero digit polynomial. It is a unit in both large CRT factors by the short-coefficient bound. Vary the corresponding tape entry and use a base-field column identity on $L$ to cancel its entire effect on $T_0$. This varies $Y$ arbitrarily because its multiplier is a unit and it only reads the first 256 addresses. Hence $Y$ is uniform conditional on $T_0$ by equal fiber sizes. This assertion is made **before** retaining the five early T1 values, B0, D0 or any adaptive products.

After fixing $T_0$, all ordinary B0 multipliers are known. The ten outputs are affine once the remaining earlier observations have been fixed in order, including the binary chains and opening values. Failure of joint surjectivity implies some nonzero tuple of output functionals pulls back into the span of these earlier observations. Choose an active row $a$. It suffices to count a necessary condition on $Y$ given $T_0$ and the fixed coins. The resulting lists must be independent of the actual value of $Y$.

## Variations and the observation space

Test that pullback equality with arbitrary inputs on $H_a$ and on the chosen helpers, repaired on $L$ as follows.

* On the strip, the columns modulo the tail span give $t_a$ base-field scalar equations applied coefficientwise. Represent their values as $t_a$ big polynomials. On the kernel of these equations the strip variation can be repaired using $L$.
* Each helper address can be repaired individually on $L$. Helpers start at address 649 by [lateWidth](QuotientChecks.lean). They do not enter the ten outputs, which end at 639. No ordinary B0 or D0 product reads $L$.
* A repaired variation leaves both $T_0$ and the ordinary response quotient unchanged. Indeed for each fixed coefficient of the varying tape the exact base-field relation among columns of $M$ holds among the corresponding reduced response polynomials as well. Their canonical coefficient vectors add to zero before multiplication by the common monomial. This is the [ordinary cancellation argument](../residual/late.md#obtaining-directions-that-preserve-all-the-other-required-observations). It also holds for nonconstant roots. Rank measured only in the CRT fields would not justify this step.

The binary products read addresses below 32. The five early T1 observations can see the strip only when $a<4$. Thus on the kernel of the $t_a$ equations the target pullback agrees with a functional of at most five whole T1 products, the eight ordinary B0 products and the ordinary D0 product. Both sides are linear in the uncorrected strip and helper variables. Their difference vanishes on this kernel, so factors through the $t_a$ equations and extends to their full codomain. This explains why we charge these equations once and need no extra 2,047-dimensional response term.

The ambient observation space therefore consists of $m_a/2$ copies of $R$ and the ordinary product spaces. Its dimension is bounded by
$$
           D=1024m_a+8\cdot511+e .
$$
Use $e=511$ generally. For scalar roots the [ordinary opening formula](../moving/points.hpp#L77) puts every digit multiplier at indices $0,64,128,192$. Multiplication by a tape piece of degree at most 255 gives degree at most 447. Hence $e=448$ by [scalarDegree](QuotientChecks.lean). When D0 is the zero map use $e=0$.

The target functional vanishes on all helper variations. It must therefore annihilate every subspace $C$ of observation changes available from helpers alone. Whole products and strip equations have zero coordinates on these variations.

## The raw direction and the remaining polynomial directions

The 88 pieces of the helper are indexed by $88s+11c+\ell$, with $0\le c<8$, $0\le\ell<11$. Each is an arbitrary member of $P_{255}$. Write $X_c$ for chunk $c$ of $R_*U$. Vary the eleven pieces belonging to chunk $c$ by $8^\ell z_c$, including the corresponding repairs on $L$. Recombination yields the simultaneous ordinary changes
$$
        \left(v\sum_c X_c z_c,\quad
                \sum_c E_0[8s+c]z_c\right)\in P_{510}^8\times P_{510}.
$$
The [earlier dual count](../defect/elimination.md#counting-the-lists) for $p=1,m=8$ shows that on the opening kernel the first sum attains every member of $P_{510}$ except with probability below $2^{-191}$. This gives the full 511-dimensional pure direction $(vP_{510},0)$. The estimate permits arbitrary fixed opening multipliers.

Separately, [the chunk rank estimate](words.md#one-big-image-supplies-eight-independent-chunks) gives $k-1$ digit columns independent over $F(Z)$ modulo $v$, outside a set of probability at most $8\beta^{256}$. Proving independence on the selected coordinates suffices for the eight-coordinate columns. Each such column consists of the eight actual B0 digit polynomials at one tape piece. It comes with the D0 digit polynomial of that piece. Retain this ninth component. A multiplier in $P_{255}$ on each chosen piece now gives $256(k-1)$ more independent shifts. Indeed project to the first eight components modulo the rational span of $v$. Any zero combination would be a rational relation among the selected columns, forcing every coefficient polynomial to be zero. This proof works even if the selected pieces are also used for the raw direction. No claims of independent tape draws are needed.

For each available opening $A$, recombining its chunk gives a B0 change in $vP_{510}$. Subtract a pure raw shift to cancel that change and keep the D0 change $A z$. See [separateOpening](QuotientChecks.lean). These pure opening shifts are independent of the raw and additional directions by the same projection argument.

For one nonzero $A$ the dimension of $A P_{n-1}$ is $n$. For two nonzero openings $A,B$ with normalized maximum degree $d$, the intersection of their two product spaces has dimension $\max(0,n-d)$. After dividing by the gcd, equality $A'z=B'z'$ forces $z=B'u,z'=A'u$ by coprimality. Hence the sum has dimension $n+\min(d,n)$. Write $o_n$ for the chosen opening contribution, zero if unused. For a single nonzero opening use $d=0$.

For the initial estimate define $C$ by the three sets of changes just constructed. The [three-weight refinement](triples.md#returning-to-the-opening) adds another 225 dimensions to $C$ while keeping $S$ below unchanged. Define $S\le C$ by keeping the full raw direction and shortening the remaining multipliers to $P_{191}$. Their dimensions are
$$
       g=511+256(k-1)+o_{256},\qquad
       h=511+192(k-1)+o_{192}.
$$
If the strip has $m_a\le10$ we may use $C=S=0$. A variant with $p$ full raw directions and $k-p$ additional independent polynomial columns replaces the first summands by $511p$ and $k-1$ by $k-p$. It requires separate proofs for these directions. The [checks](estimates.log) give the dimension budgets also for $p=0,k=7$ and $p=3,k=4$.

## Why the short space matters

With both small CRT factors active, the functional is determined on the observed span modulo $C$, using at most $D-g$ field parameters. For one active factor each pair of 64 consecutive coefficients of the pullback has the form $(x,\sigma x)$ with $\sigma^2=-1$. A dimension bound for this paired list needs to account for the helper constraint.

Let $T$ act on each big observation by the negacyclic shift $Z^{64}$, and on each ordinary output by the shift $Z^{64}$ truncated to its declared length. On a strip, testing a tape coefficient in the second half of a small polynomial produces exactly $T$ times the observation obtained by testing its companion in the first half. There is no truncation loss on those pairs. Let $A$ be the span of the first-half observations. Put $D_\sigma=T-\sigma I$. It is injective. On the big components $T^{32}=-I$ and on the ordinary components $T^8=0$. Hence $T^{40}+T^8=0$, while any vector with eigenvalue $\sigma$ would give twice itself under this sum. See [mixedShift](QuotientChecks.lean).

The full raw direction is stable under truncated shift. For the other columns shifting any multiplier of degree at most 191 by 64 keeps degree at most 255. Thus $D_\sigma S\subseteq C$. This is the only stability needed. Set
$$
            B=C+D_\sigma A,\qquad V=A+B .
$$
Paired functionals must annihilate $B$ by [pairedAction](QuotientChecks.lean). The strip and helper observations in use span $V$ by [shiftSpan](QuotientChecks.lean). Injectivity implies $\dim(A+S)\le\dim B$ since $D_\sigma(A+S)\subseteq B$. Also $S\subseteq(A+S)\cap B$. The dimension formula gives
$$
      \dim V\le2\dim B-\dim S,\qquad
      \dim V-\dim B\le\left\lfloor(D-h)/2\right\rfloor .
$$
[pairedDimension and observedRank](QuotientChecks.lean) prove these bounds at the subspace level. Halving $D-g$ directly can be false. The [three-dimensional control](controls.py) has one paired dimension remaining when such a shortcut would give zero.

## Counting and transfer

Let $u=D-g$ and $w=\lfloor(D-h)/2\rfloor$. The [packed digit list estimate](../frequency/argument.md#how-many-patterns-can-cause-a-loss-of-output-rank) bounds a bad row by
$$
          q^{-2048}\big(q^{128}16^u+2q^{64}256^w\big).
$$
Here $Y$ has conditional mass $q^{-2048}$, both-factor multipliers are invertible, and one-factor pivots recover pairs of short digits. The good helper spaces are chosen using only $T_0$ and fixed data. We can count these lists on the $T_0$ fibers without observing any T1 values. Drop the good indicator after charging helper failures.

| Worst case with eight global bands | $u$ | $w$ | Per-row bound |
|---|---:|---:|---:|
| $m_a\le10$, no helpers, general | 14,839 | 7,419 | $2^{-2083}$ |
| $m_a=12$, six weights, general | 15,096 | 7,708 | $2^{-1055}$ |
| Five weights plus one opening, general | 15,096 | 7,708 | $2^{-1055}$ |
| Four weights and $d\ge32$, general | 15,320 | 7,788 | $2^{-159}$ |
| Five weights, scalar | 15,289 | 7,772 | $2^{-283}$ |
| Four weights plus one opening, scalar | 15,289 | 7,772 | $2^{-283}$ |
| Four weights and D0 zero, scalar | 15,097 | 7,644 | $2^{-1051}$ |

For the first five lines of the address test use the same helper for every row needing it. The [three-weight calculation](triples.md#returning-to-the-opening) gives separate costs for the final two lines. Count its failure once. [The exact bounds](estimates.py) use a conservative $2^{-124}$ for the raw-direction loss, $2^{-128}$ for the anchor and the digit loss at $\beta=18/25$. Including ten row bounds of $2^{-159}$ gives total preselection loss below $2^{-118}$. The [energy moment and first-passing comparison](../fifteen/argument.md#cost-at-the-original-parameters) give
$$
 \Pr[J\land E_{15}>427000]\le1.009(2^{-95}+2^{-118})<2^{-94}.
$$
Use the [126-image bound](../foldlaw/README.md) on the original experiment and $5{,}531{,}000+427{,}000=5{,}958{,}000$ to get the claimed $2^{-89}$ bound by a union. No independence between blocks is invoked. The remaining L3 costs, selection through L4 and the probability of honest rejection for arbitrary witnesses are open.
