# Setup projections and earlier digits

Use the [law](README.md#law-and-geometry) and [L2 mask gain](local.md). All address, rank-budget and cost checks are in `support.py` and `aggregate.py`.

## Short multipliers and how the projection is used

For $n=64,128,256,2048$ the two factors of $X^n+1$ are $X^{n/2}\pm i$ with $i^2=-1$ in $F$. The factors are irreducible by the two-factor calculation of `carry/argument.md`, local linear observations. Equivalently $v_2(q-1)=2$ gives order $n/2$ for $q$ modulo $2n$ by repeated squaring, the degree of a primitive $2n$-th root. A nonzero integer polynomial of degree below $n$ and coefficient magnitude at most 64 is a unit in $R_n$. A vanishing projection would give $a^2+b^2=0\bmod q$ for pairs of corresponding coefficients in its two halves. The size bound forces both to vanish. The same argument recovers short digit arrays from either component by considering their differences. A polynomial of degree below $n/2$ times a monomial is also a unit if nonzero, without a coefficient size restriction.

I use the following elementary fiber argument from the same source repeatedly. Observe a fixed linear function of the uniform tape. Freeze coefficients determined by the observation, then apply a second linear map on that fiber. If the second output is not onto, a nonzero output functional pulls back into the first observation's row space. If it is onto, translation by the kernel gives a uniform output on that affine fiber. Row spaces of whole ring-linear observations in $R_n$ have the two component-field row spaces on taking the constant-product pairing. This pairing is nondegenerate since pairing with $X^{-j}$ reads coefficient $j$. The same spaces can be expressed in coefficient-dot-product coordinates by reversing exponents with the appropriate signs slotwise. In particular, when both component ranks are at most $R$, restriction to at most $2R$ whole pivot slots determines a vector in that row space. Pivot selection uses the original fixed observation map. For a scalar $D$-dimensional space, projection onto $D$ pivot scalar coordinates is injective, so binary points in it number at most $2^D$.

All uniform projections below are used on their own fibers, dropping unrelated restrictions from nonnegative tests before comparing them. In particular the full collection of S2 cells need not be independent.

## From a uniform input to a mean low price in energy units

For $d(v)^2$ on the 16-cycle the constant Fourier coefficient is $43/2$, the coefficient at frequency 8 is $1/2$, and the sum of absolute nonconstant coefficients is $85/2$. Indeed frequency $h\ne0$ has coefficient $(-1)^h/(2\sin^2(\pi h/16))$, by taking the second finite difference at the wrap. At $v=8$ all signs agree. Each scalar output and frequency factors across L2 masks conditional on S2. A single chosen block suffices to bound its modulus.

If a chosen logical cell is independent uniform modulo 16 on the comparison grid, first apply Cauchy to the **conditional mask average** $\psi$. Its squared modulus expands using two independent mask indices, giving zero after grid integration unless the input frequency vanishes. For a single scalar frequency the mask difference, after permutation and signs, must lie in the kernel of the packing transpose modulo two, since a nonzero frequency modulo 16 can be divided by its common power of two. The transpose has binary rank $32+48=80$, or at least 79 after omitting one fixed logical entry. Given one support there are at most $2^{128-79}$ other possible supports, each of mass $2^{-98}$. Thus the square has expectation at most $2^{-49}$, or $2^{-50}$ with all 128 entries. The square is nonnegative, allowing a grid density $(2^{32}/q)^{128}$ before the Fourier expansion. For an input with raw nonconstant character bias $\epsilon$, use $2^{-50}+\epsilon$ directly in the full cell. This is the one-site version of `lowcost/low_charge.md`, actual mask average.

For fewer independent words we also use a different estimate. At fixed masks' supports first integrate the signs of the chosen block and take absolute values. Each selected position contributes $|\cos(\pi h x/8)|$ at its physical input $x$, ignoring negacyclic signs. Of 31 distinct positions, retain 16 in different packing orbits, possible since each orbit has size at most two. The product on those 16 is bounded by the average over subsets of $k$ of the product raised to $16/k$, by the arithmetic-geometric mean. For $k=3$ or 7 the exponent is at least two. Each subset reads at most $2k$ logical sites. On the independent digit grid these $k$ physical outputs are independently uniform modulo 16 since each uses its own singleton or pair with a coefficient of absolute value one. At $h\ne0,8$ the expected squared cosine is $1/2$, giving $2^{-k}$. At $h=8$ use one. With nonparity upper estimate $b$ after errors, this gives
$$
 \mathbb E L(p)\le224(22+42 b).
$$
The chosen subsets depend on one support and one scalar, not on any observed digits. An exceptional estimate for each subset is averaged, with no union over subsets.

## Ordinary T1, T0-fed lows and E1

A row $r<109$ of S1 is live when it has a nonzero fixed slot or meets a T0 slot of an active root row. This is known before reading the setup. Otherwise T1[$r$] vanishes. On a live row choose just the half containing the desired logical cell of T1 digits. The projection proof of `shifts/argument.md` gives uniformity on its own good fibers with joint raw exception at most $218\cdot 2^{-289}$. Each logical cell reads 128 of those field words in one plane. The preceding squared-character estimate gives gain 9519, including that exception.

For an L1 low cell whose column meets an active T0 slot, I use the one-slot marginal of `lowcost/activity.md` and `lowcost/low_charge.md`, L1 marginal. Its hypotheses are exactly one such slot with its own L1 row mask, the corrected T0 digit placement, arbitrary other inputs fixed before the mask average and an extended low residue on failures. Sign contraction for nonparity and the parity support collision cost give $\epsilon\le7.189\cdot10^{-6}$ (`lowcost/singlelow.py::bias(1)`). The square comparison above gives gain 9494. The eleven slots of one active row mark 176 positions via this route.

Each of the same slots also marks an E1 group. To see this take any six distinct logical times from one E1 basis array in its S1 row. A chosen active T0 slot contributes 16 Boolean samples per time from its 16 lanes. In the slot numbered $v$ the digit of lane $j$ at time $t$ has group and plane from dividing $8v+\lfloor t/16\rfloor$ by 11 and offset $16(t\bmod16)+j$. Each time uses a different set of digits, although raw words can repeat. There are at most two native groups, hence 512 raw words. Each active T0 image is uniform by the unit calculation. Dominate the words by the full centered 32-bit grid at density $\rho^{512}$, $\rho=2^{32}/q$. On this grid the ten lower radix-eight digits are independent uniform, and given all of them the top digit is uniform on four consecutive possibilities independently for each word.

The six length-16 columns of Boolean samples, together with the all-ones column, have rank seven except on mass
$$
 e_6\le\rho^{512}\sum_{j=1}^6 4^{j-16}<1.272\cdot10^{-6}.
$$
Reveal lower-plane columns first, then the remaining lower digits before revealing any top-plane columns. At step $j$ the earlier span has dimension at most $j$, and each new column has independent coordinates of maximum atom at most $1/4$. A pivot count gives the stated sum. If fewer than six times are needed, extend them to six.

Off that exception every nonzero field combination of the six E1 outputs comes from a nonconstant polynomial, by its Boolean evaluations. The fresh-axis argument in [the local proof](local.md) bounds each nontrivial additive character by $11/q^4$ on the chosen basis component. Parseval and Cauchy give total variation at most $q^3(11/q^4)/2=11/(2q)$ from six independent field words. Thus use $k=3$ with $b=\rho^6/8+e_6+11/(2q)$, yielding gain 8231.

## Each active B0 reduction

Fix an active slice $b$ of 128 root rows. Observe their T0 images **only**. Let $R\ge1$ be the greater of the two component ranks of their fixed matrix. On this fiber the B0 product is linear, pairing the 88 native 256-digit arrays of each row with consecutive width-256 tape chunks starting at local index zero. This follows from `moving/history.hpp::first` and `reference/profiles.cpp`. Its reduction is in $R_{256}$.

For a fixed nonzero output dual $g\in R_{256}$, all width-256 chunks of the pullback are $g$ times the corresponding digit arrays in the constant-product pairing. Choose a component where $g$ is nonzero. The shortness calculation above recovers every array from that component and hence all the observed T0 images. If the dual lies in the observation row space it is determined at at most $2R$ big pivot slots. Each such slot has eight width-256 chunks and hence at most $8^{2048}$ possibilities for its pullback. This remains true on converting each native pairing to the big coefficient pairing, a fixed invertible transformation per big slot. Each complete T0 assignment has mass at most $q^{-1024R}$. The union over $g$ costs at most
$$
 q^{256}(8^{4096}/q^{1024})^R<2^{-12000}.
$$
Thus the B0 reduction is uniform on its own good fibers. Its 256 words, negated modulo $q$ before taking bits, have density at most $\rho^{256}$ on the full binary grid there. The upper bound does not require independence from the rest of the suffix.

## The last T1 row

Let $J_r=\{153\le j\le183:256r\le6j,\ 6j+5<256(r+1)\}$ for $r=3,4$. The respective sizes are 17 and 13. These are setup addresses, and simultaneously possible root column indices. S1[109] at any of those column positions consists entirely of negative bits of the eight reduced B0 products. Each contains 256 consecutive bits of each slice. Indeed the first bits start at scalar 50688 after S1 row 109 column 128, and offset $50688\bmod2048=1536$. For slice $b$ at slot $j$ one reads bit $j-152-\lfloor(6+b)/8\rfloor$ of **every** word at offsets $256((6+b)\bmod8)$ through that offset plus 255. Viewed across different $j$, these are distinct bits.

### One address set free

Suppose all root columns of $J=J_3$ or $J_4$ vanish. Freeze all setup addresses outside $J$. This fixes **all T0** and the response high quotient A0, because the root response in those columns is zero. E0 and Q0 were already fixed. Observe the eight full B0 products and the full D0 product, which are affine on the remaining variables. This fixes S1. The two further bit-compression stages read only addresses below 32 after those products are known. Now T1[109] is linear on this fiber.

Let $d$ be the larger component rank of the eight reduced B0 maps restricted to the free width-256 tape chunks. The observations use dimension at most
$$
 256d+8\cdot255+511=256d+2551.
$$
Indeed each B0 formal polynomial can be reconstructed from its reduction and 255 high coefficients, while D0 has length at most 511. Choose any $w\le14$ coefficients of the last T1 lying in a 128-consecutive interval as needed by one digit cell. A nonzero output functional on these coefficients is a unit $g$ in $R_{2048}$ by its short span. Rank loss implies that the tuple $g\,S_1[109,j]$, $j\in J$, belongs to the fixed observation row space. Invert $g$ in each slot and use the bit projections just described.

If $d\ge1$, choose a nonzero reduced B0 row, which has a short unit among these free chunks and is uniform in both components. Extend it to $d$ independent rows in the component of largest rank. The full 256 words of the first row and the first 128 words of each other row are jointly uniform. In fact the first row's opposite component is independent of all chosen components. After fixing the remaining opposite components, the first halves of the other rows give invertible coordinates on their chosen components since the factors are $X^{128}\pm i$. Thus there are $m=128(d+1)$ independent words for this test. Projection onto their bits gives at most $2^{256d+2551}$ binary patterns coming from the fixed space. Each pattern prescribes $|J|m$ distinct grid bits. The union costs
$$
 q^{14}\,\rho^m\,2^{256d+2551-13m}<2^{-72}\quad(1\le d\le8).
$$
The row choice here is fixed by the observations **outside** $J$ before sampling the free chunks.

If $d=0$, all B0 coefficient polynomials on $J$ vanish so even the full B0 products are unaffected by the variation. The D0 row space is fixed before the setup, of dimension at most 511. Project to one fixed active slice, drop the requirement $d=0$, and apply the preceding marginal B0 reduction. This costs at most $q^{14}\rho^{256}2^{511-13\cdot256}+2^{-12000}<2^{-2300}$. The strict $2^{-72}$ bound has room for this additive term. Thus use $k=7$ with $b=\rho^{14}/128+2^{-72}$ for each needed projection separately, giving gain at least 9333 on the entire last T1 group.

### Both address sets occupied

For one occupied column $j\in J_r$ select a nonzero root stride-32 lane in it. Holding the supports and other masks fixed, its 41 signs give rank 41 on the 64 scalar positions of that response lane by shortness in $R_{64}$. Each sign changes that scalar array linearly, and two sign assignments differ in any scalar by at most $2\cdot41\cdot2\cdot64<37449$.

At an E1 time whose Boolean polynomial is constant all six response digits for this root column must agree there, since all six slots lie in row $r$. The corresponding response scalar on a pass is therefore a multiple of $\sum_{i=0}^5 8^i=37449$. The 64 scalars use distinct E1 times of one parity. If the nonconstant times meet at most three packing orbits, delete up to six scalar positions in those orbits. The remaining positions each have at most one possible multiple. The map there still has rank at least 35. Fixing the nonpivot signs shows that at most a $2^{-35}$ fraction of assignments have these values. There are at most $\binom{64}3$ padded choices of excluded orbits. This proves the exceptional bound at each $r$ even when keeping the L0 pass requirement.

Otherwise four disjoint orbits are available, and the E1 scalar argument gives $2149u$ expected gain with $u=1-\rho/8-11/q^4$. This covers $32r+[0,32)$ at $r=3,4$, namely $[96,160)$. Also each of these fixed rows is then nonzero, so it supplies a live ordinary T1 row. For the unconditioned 1474 per-position figure the sparse-lane error is absorbed in $2149u$.

## Two early B1 groups

B1 groups 0 and 1 use rows $[0,27)$ and $[27,55)$ of T1, respectively, by `law/prefix.hpp::B`. Those rows have S1 inputs fixed before setup. If the group is entirely inactive then its high quotient is zero and the ordinary case of [the local proof](local.md) applies. Otherwise observe these T1 products and let $R$ be the greater of their two component ranks.

For the 255 potentially nonzero high coefficients of this group's formal product, take a dual whose first nonzero index is $h$ counted from the beginning of the high half. Write $k=255-h$. In coefficient-dot-product coordinates its pullback on every native width-256 tape chunk determines the last $k$ digits of the corresponding multiplier, by triangular back substitution starting with the first nonzero coefficient. The whole pullback is determined by those digits. A pullback in the observation space is fixed by its values on at most $2R$ big pivot slots, hence by at most $16^{16kR}$ patterns. The same pivot argument applies after converting pairings.

The eight native digit planes in each original chunk therefore give the last $k$ raw words of every 256-word group. Choose $R$ rows independent in one big component and fix the opposite components. Their first halves supply $4kR$ independent words at those coordinates. For $R=1$ instead take one nonzero row with its full marginal, giving $8k$ independent words. Each fixed pullback has probability at most $q^{-\max(4kR,8k)}$. Including the at most $q^k$ possible duals for each $k$ and summing the geometric bound gives below $2^{-95}$. This proves uniformity of the 255 words on good fibers. The final word is zero. Use the rank-79 squared-mask estimate, including the error, to obtain gain 9519 on any active group.

## D1 positions

The cells $[416,432)$ also read E1 from row 109. Fix one active B0 slice. Its bit interval has four times divisible by four among its sixteen times. At each such time the 16 lanes range over all 32 planes as the S1 column varies. Lack of any one bit there requires all 16 corresponding words to be zero, with probability at most $q^{-16}$ on the good reduction. A zero Boolean vertex exists at the padding columns 195 and above. Hence all four time polynomials are nonconstant except on mass at most $2^{-12000}+4q^{-16}$. The four singleton marks give $2149u(1-2^{-12000}-4q^{-16})>1474$, without any condition on the D1 high quotient itself.
