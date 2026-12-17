# Unequal root rows reading the same setup entries

## Setting

Keep the [block 15 experiment and affine observations](../fifteen/argument.md#exposing-just-the-data-needed-by-this-block). The root and ordinary query are fixed independently of ideal paged setup and honest coins. Work first with one proposal at each earlier level. Fix the setup-independent coins, including a passing L0 draw. Keep all repeated setup addresses identical. Earlier stops can be dropped for a joint upper bound. Write $q=2^{32}-99$, $F=\mathbb F_q$, $R_d=F[X]/(X^d+1)$. The root digit matrix is $M\in R_{2048}^{1024\times2560}$ with active columns $A$, and $T_0=MU$ on the uniform tape $U$.

Choose $r\in\{0,1,2,3\}$ and $k\in A$ with $256r\le6k\le6k+5<256(r+1)$ before the draws. The six digits of response position $k$ land in row $S_1[r]$, at columns $C_k=\{6k+i-256r:0\le i<6\}$. For use below define
$$
 P(j)=\{v\bmod256:6j\le v<6j+6,\ v<1280\},\quad
 H_a=\{64a+28+8r,\ldots,64a+35+8r\},\qquad H=\bigcup_{a=0}^9 H_a.
$$
The addresses in $H_a$ are the eight big groups of $T_1[r]$ in the source of T2 output row $a$ of block 15. Each group encodes 256 raw words. The indices refer to the [digit layout](../fifteen/argument.md#the-two-raw-readouts). We use two support restrictions.

* For the two-row result require $(A\cup\bigcup_{j\in A} P(j))\cap (H\setminus\{0,\ldots,31\})=\varnothing$.
* For the arbitrary-row result require $(A\cup\bigcup_{j\in A} P(j))\cap H=\varnothing$.

Both tests exclude the root product, ordinary response quotient and all five early T1 multipliers from the projected addresses used below. Both allow support elsewhere. Only the first test for $r=0$ permits reads at 28 through 31. Choices are fixed before setup. No extra message or check is performed by the prover.

## Projecting the observations

Condition on the [earlier observations](../fifteen/argument.md#exposing-just-the-data-needed-by-this-block) to fix the block source. A failure of the ten-output map to be onto gives a nonzero functional on some output row $a$. Project the pullback to selected whole groups $J\subseteq H_a$. All other output rows disappear. When $J$ avoids the first 32 addresses, the projected observation space contains at most $511c$ scalar dimensions where $c$ counts the ordinary B0 products touching $J$ plus one if D0 touches it. Each has degree at most 510. D0 multipliers are fixed by the root and coins. The B0 multipliers use digits of $T_0$ only.

For fixed projected B0 digits the [packed list proof](../fifteen/argument.md#why-a-bad-pullback-forces-a-short-list) gives at most
$$
 L(D)=q^{128}16^D+2q^{64}256^D,\qquad D=511c,
$$
possible raw readouts of $T_1[r]$ on $J$ causing a bad projected pullback. We allow the full dimension in the single-factor case. This loses some sharpness and avoids a shift-invariance requirement. No value of a different coordinate of $S_2$ enters this list. For $n$ groups the readout is in $F^{256n}$.

The list depends on earlier digits of the same tape. Suppose that before revealing those digits the readout is uniform, possibly on each fiber of an auxiliary averaging argument, and that the digits take at most $B$ distinct patterns there. The probability of a hit is then at most
$$
                    B L(D)/q^{256n}.                         \tag{1}
$$
Indeed, take the union of the lists for all patterns before evaluating the readout. [listWithAdvice](Advice.lean) is the finite atom version. It allows the readout and the pattern to be fully dependent. We use this calculation before conditioning on the entire observation history.

## Two active rows

Assume $M$ has exactly two nonzero rows $i_0,i_1$. On a passing proposal the six selected digits all vanish with joint probability at most $2^{-128}$ before selection. A nonzero digit entry in column $k$ of $M$ is a unit, so with every other mask fixed at most one value of that mask gives response zero. See [the mask law](../fifteen/argument.md#root-conditions-that-suffice). Off this exception $S=S_1[r]$ is fixed before setup and has a short unit entry in $C_k$. Hence $SU=T_1[r]$ is uniform on $R_{2048}$ before observations.

Row $i$ contributes to B0 product $\lfloor i/128\rfloor$ at big addresses $B(i)=\{11(i\bmod128),\ldots,11(i\bmod128)+10\}$ and can contribute to D0 at $D(i)=\{\lfloor(11i+j)/8\rfloor:0\le j<11\}$. Each big address contains eight pieces of width 256. For address $j\in B(i)$ and piece $v<8$, put $u=8j+v-88(i\bmod128)$. The local piece reads plane $u\bmod11$ of chunk $\lfloor u/11\rfloor$ of $T_0[i]$. Every plane contains 256 base-eight digits. These address sets include any digits that happen to vanish.

Use the first applicable rule per output row.

1. If an address in $H_a$ at least 32 lies outside both $B(i)$, take it alone. A D0 product is allowed. In (1) use $n=1$, $B=1$ and $c\le1$.
2. If the strip starts at 28, the remaining covered case uses residues 2 and 3. Take just addresses 33 through 35. They read the first 24 pieces of residue 3. Two complete chunks each admit at most $q^{256}$ encodings, and the last two planes use at most $2^{6\cdot256}$ patterns. Neither root row reads D0 there. Thus $n=3$, $B\le2^{70\cdot256}$ and $c=1$.
3. If the two rows have different residues modulo 128, take all eight groups. Each of 64 pieces comes from at most one row, so $B\le 2^{192\cdot256}$. At most two ordinary B0 products and one D0 product contribute.
4. Otherwise the eight groups lie in one residue shared by the two rows. Here we use the common variation below. Both ordinary B0 products count, and the D0 addresses of these two rows miss the strip. The [enumeration](addresses.py) checks this last fact separately for every covered pair. We do not merge unequal products.

Cases 1–3 need no further condition on the root polynomials. Case 4 needs the common variation. For the four choices of $r$, respectively 112, 112, 84 and 112 of the 523,776 unordered row pairs encounter case 4. The [independent check](independent.py) loops through the row pairs directly. [The counts](addresses.log) concern deterministic placements, with no probability distribution on inputs.

## A common variation for case 4

It suffices that a vector $w\in R_{2048}^{2560}$, chosen before setup, has $Sw$ a unit and each of the two entries of $Mw$ a constant polynomial. The choice may use $S$. Write the uniform tape as $U=U'+wV$ for independent uniform $U'$ and uniform $V\in R_{2048}$. For any $V$ the translation preserves uniformity. The extra variable is used only to evaluate the original expectation. See [averageShift and parameterLine](Advice.lean).

Fix $U'$. Then $SU=SU'+(Sw)V$ is uniform by [unitReadout](Advice.lean). For the two earlier images, the coefficient at index $j$ of each is an affine function of the **same single word** $V_j$. Consider one chunk of 256 words and suppose the projected B0 multipliers use $e$ planes from it for each image. The pair of digit arrays has at most
$$
             \min(q^{256},8^{2e\cdot256})\le 2^{256\min(32,6e)}
$$
possibilities. The first count uses the common 256 raw words and the second uses the digit alphabet. The offsets $MU'$ can be arbitrary. Rounding, negative digits and modular wrap do not affect this cardinality argument. The 64 consecutive pieces intersect at most seven chunks. Over every start modulo eleven the sum of these capped costs is at most 214 bits per lane. See [rangeCap, independentCaps and twiceRead](Advice.lean). Starting at 6 or 7 gives 214, so a bound of 210 for all starts would be false.

Three sufficient conditions for this variation are useful.

* **A column test on the root.** For each $h\in C_k$, the two entries in column $h$ must be scalar multiples of a common unit $v_h$. The zero pair uses $v_h=1$. Choose a nonzero $S_h$ on the passing draw and set $w_h=v_h^{-1}$ with other entries zero. This includes all scalar polynomial entries, and also any such column with only one nonzero short entry.
* **Two independent rows.** Suppose $M$ has row rank two in each large CRT factor. In each factor independently choose preimages under $M$ of the two coordinate vectors. The functional $S$ can be made nonzero on at least one preimage. Otherwise it would vanish on the chosen lifts and the kernel, contradicting its nonzero short entry. One may add a kernel element to a preimage. If the same index works for both factors use that coordinate vector. If the nonzero supports are disjoint use the sum of the two coordinates. The images of the lifts now agree in the two factors and have constant entries, and $Sw$ is nonzero in both. Recombine by CRT. See [adjustLift and sharedIndices](Advice.lean).
* **An unused coordinate.** If $S_h\ne0$ for $h\notin A$, take $w$ the coordinate vector there. Then $Mw=0$. This last case works with any number of root rows under the full strip restriction below.

With case 4 using $B\le2^{214\cdot256}$ and $c=2$, the [four bounds](addresses.py) all give probabilities below $2^{-515}$ per row before selection. [listMargin](Advice.lean) checks the bit margins relative to a power of two and the exact integer comparison uses the actual $q$. One may use a different integration order for each of the ten tests since the probability of their union is at most the sum.

### The unequal pair at rows 14 and 142

Take $M_{14,0}=1$ and $M_{142,0}=2$, all other entries zero. Here $r=k=0$. Row 2 has physical addresses 156–163, reading pieces 16–79 in both B0 arrays. The chunks have lengths $6,11,11,11,11,11,3$. Counting each array independently costs 374 bits per lane and gives a vacuous estimate. With the shared word the cost is $32+5\cdot32+18=210$. The row-2 obstruction alone is below $2^{-1550}$. This does not include the other rows, early-mask exception or energy tail.

[The fixture](fixture.py) chooses two legal L0 masks with matching positions and flipped signs on the weight-two coefficients. Their weighted sum fits in the first base-eight digit. Thus all five early T1 outputs are already determined by T0 and the masks. Both earlier ordinary products have different digit multipliers. [The check](lift.cpp) selects 1,280 setup coefficients from the eight addresses, finds rank 1,150 for the combined $2\cdot511+128$ equations, solves for a unit change and replays both histories. It checks both unreduced B0 products, D0, $S_1$, the five T1 values, $E_1$, the entire source of block 15 and all ten output differences. An uncontrolled change to one setup word alters both B0 products. The controlled change adds one to coefficient zero of output row 2 alone. This constructed local test uses the archived corrected model. It makes no claim that a particular fully selected transcript occurs with significant probability.

## Arbitrarily many active rows

Use the full strip restriction. Whenever $S$ has a nonzero entry outside $A$, $T_1[r]$ is uniform conditional on $T_0$ by varying that setup entry alone. All B0 multipliers are then fixed. Project to the whole strip $H_a$ and allow all eight B0 products plus D0. For row zero the first binary product may remain on 28 through 31. Use the [earlier adaptive union](../fifteen/argument.md#why-a-bad-pullback-forces-a-short-list) over all $2^{8192}$ bit patterns, with 255 additional scalar functionals per bit pattern. In the worst case (1) costs
$$
                  2^{8192} L(9\cdot511+255)/q^{2048}<2^{-16462}.
$$

When $C_k\cap A$ is empty this applies outside the usual $2^{-128}$ mask exception. For a root supported on just one active digit column, 117 different column choices pass for any number of active rows and any admitted polynomials there. When $C_k\cap A$ contains exactly one position, the [sign calculation](activation.md) estimates the probability that the other five digits all vanish. More occupied positions need another bound.

## Selection and energy

Let $J$ mean reaching L3. For the two-row result with the relevant hypotheses, or the unused-column test with $C_k\cap A=\varnothing$, the preselection exception is at most $2^{-128}+10\cdot2^{-515}$. The [earlier energy comparison](../fifteen/argument.md#cost-at-the-original-parameters) uses the original first-passing factor 1.009 and the uniform moment below $2^{-95}$. Thus
$$
 \Pr[J\land E_{15}>427000]<2^{-94},\qquad
 \Pr[J\land E_{136}>5958000]<2^{-89}.
$$
For the latter use the union bound with the earlier $2^{-90}$ tail. These estimates never divide by the probability of the preceding successful search. The more general one-position overlap uses its own exception probabilities.
