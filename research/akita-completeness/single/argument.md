# One fresh input per position suffices for the joint low-plane and image estimate

Private research draft, 15 December 2026. The [pinned fp32 dense profile](../witness/input/fp32_dense.aks) stays at [73,231 proof bytes](../refs.md). Everything below is a way to analyze the existing distribution. No additional messages, prover tests, randomness, nonce attempts or verifier changes are used.

## What changed

The [earlier proof](../placement/argument.md) supplied one row of reference digits for a family of honest roots and gave a selected L3 low-plane tail at 16,000,000. The [previous general calculation](../rank/review.md) had only 103 bits for the combined 22,200,000 threshold with two image groups and the smaller selection factor 26. The new argument controls the aggregate signed shift correlations of **one** weight-31 challenge. It covers all masks in the existing sampler, including arithmetic progressions. It handles the other rows as arbitrary offsets independent of the fresh digits in the reference law.

Use $U,H$ for the packed low and high L3 response planes, $T$ for the digit energy of the 96 T3 images, $P$ for the partials and $C_{\rm bin}$ for compression and padding. L4 input energy is their sum. Under the assumptions below, each row of the table bounds the joint probability of reaching the class, selecting an L3 response and exceeding the indicated threshold. The exponent $b$ means a strict upper bound $2^{-b}$ after early selection, setup transfer and **all 4,096** L3 candidates.

| Quantity and threshold | T3 groups needed | One fixed anchor row | Anchor may vary by position |
|---|---:|---:|---:|
| $U>11,000,000$ | None | 207 | 204 |
| $U+T>22,050,000$ | 1 | 177 | 177 |
| $U+T>22,150,000$ | 2 | 177 | 177 |
| $U+T>22,200,000$ | 2 | 186 | 186 |
| $U+T>22,250,000$ | 3 | 176 | 176 |

[Fixed-row certificate](bounds.json), [mixed certificate](mixed.json), [new L4 admission and budget calculation](admission.md), [checks and scope](review.md). The first row applies to the [306-block family](../placement/argument.md) with its previous rank exceptions. For the remaining rows we have not established the required T3 law on that family. One cannot condition on a fixed setup and then declare the witness random.

## Model and conditions

Use the [same direct one-group, one-chunk ideal experiment](../carry/argument.md) with a fixed honest request independent of the shared setup. L0 is the root. Defer independent oracle values at fresh addresses. First count under uniform setup in the one-draw experiment. The independent ideal scalar likelihood and the first passing nonce are handled at the end. The statement concerns a subprobability, with no division by the probability of reaching a selected class.

Assume the [joint comparison](../rank/argument.md) at uniform setup, before L3 selection. Up to density $(2^{32}/q)^{32768}$, $q=2^{32}-99$, the relevant earlier labels and source are dominated by a reference assembly. It uses independent vectors $x_j$ of 128 uniform digits in $[-8,7]$ for positions $j=0,\ldots,511$. Each position has one unmixed occurrence up to a signed shift. Its index $i(j)$ is determined by the labels before candidate challenges. After fixing the challenges, the response at that position modulo 32 is
$$
 z_j=C_{i(j)}\,\psi x_j+a_j\quad\bmod(X^{128}+1).
$$
Here $\psi$ is the [physical packing](../independent/sources/akita-types/src/field_reduction.rs#L401). The offset may depend arbitrarily on the labels and challenge tuple. It cannot depend on the free digits. Absorb a signed rotation in the chosen mask. Relative shifts and the estimates below are unchanged. Each of the 12 challenge polynomials is signed weight 31, with point masses at most $2^{-129}$ under the [pinned stream](../refs/stream.rs#L10). The same tuple is reused at every position.

For terms containing $T$ also use the [group hypothesis](../joint/argument.md). On the eligible affine fibers with S3 fixed, split the T3 products into at most $c$ groups. Within each group the designated nonzero-source images must be jointly uniform. Fixed zero images are allowed. Dependence across groups is unrestricted. The test may be made by rank increment on the residual shared setup. Apply Hölder over groups and integrate this part **before** dropping its test indicator. A test disclosing the entire first A3 row usually fails this hypothesis. The [compression translation](../placement/argument.md) alone does not supply the ranks.

## 1. A heavy-tail bound using only the low four bits

At one position let $w_i$ be the output digit weights, 32 ones and 96 twos. Put
$$
 X=\frac{\sum_i w_i(\operatorname{bal}_{32}(z_i)^2-85.5)}{M},
 \qquad M=224\cdot170.5=38192 .
$$
Then $U=9805824+M\sum_j X_j$ and $X\le1$. For a fixed candidate the positions are independent in the reference law. We will bound their exponential moments uniformly over offsets.

An odd-weight $C$ is a unit modulo two since $X^{128}+1=(X+1)^{128}$ there. Lifting the inverse gives a unit modulo 16 and 32. The packing consists of singletons and signed two-by-two Hadamard blocks. Its image modulo 16 contains every even vector since its transpose recovers each paired coordinate times two. Thus $C\psi$ has the same containment. The input is uniform modulo 16, so the output modulo 16 is uniform on an affine coset of a subgroup containing every even vector. Conditional on a feasible parity pattern, the residues $l_i=z_i\bmod16$ are therefore independent uniforms in their parity classes.

Always $\operatorname{bal}_{32}(z_i)^2\le\max(l_i,16-l_i)^2$. Use that upper bound in $X$ to obtain $V$. This substitution has a large mean bias. We use it only for the far upper tail. At $h=0.48$ and $L=100$ the [arithmetic](proof.py) gives
$$
 D=\mathbb E e^{L(V-h)}
 \le e^{-L(h+19152/M)}
 \prod_{w=1,2}\left(\max_{p=0,1}\frac18
 \sum_{l\equiv p\bmod2,\,0\le l<16}e^{Lw\max(l,16-l)^2/M}\right)^{n_w}
 <0.00623 .
$$

For $0<t<L$ and $x\le h$, the quadratic $Q(x)=1+tx+(e^{th}-1-th)x^2/h^2$ dominates $e^{tx}$. This follows from the integral remainder $t^2\int_0^1(1-s)e^{stx}ds$ after dividing by $x^2$. For $x>h$ the quadratic is increasing and at least $e^{th}$. Now
$$
 e^{tx}-e^{th}\le t(x-h)e^{tx}
 \le \frac{t}{L-t}e^{th-1}e^{L(x-h)} .
$$
The last step uses $v\le e^{v-1}$ and is [checked in Lean](Single.lean). If $\mathbb E X\le m$ and $\mathbb E X^2\le v$, then
$$
 \mathbb E e^{t X}\le
 1+tm+\frac{e^{th}-1-th}{h^2}v+
 \frac38\frac{t}{L-t}e^{th}D .
$$
Here $e^{-1}<3/8$. The next step gives $m,v$ from the signed mask without any offset assumption beyond the reference assembly.

## 2. Two frequencies and a signed shift

Use the [earlier Fourier formula](../selection/transition.md). Normalizing absolute nonconstant coefficients of the centered square by 170.5 gives a probability mass $\alpha(r)=1/(341\sin^2(\pi r/32))$ on $1\le r<32$. The site probabilities are $p_i=w_i/224$. The characteristic magnitude of one input digit is zero at nonzero even frequencies, one at zero, and $1/(16|\sin(\pi r/32)|)$ at odd $r$. The last is at most $\rho=319/500$, and at most $\rho^2$ unless $r=\pm1$ modulo 32.

One odd frequency at one site produces 31 odd entries before the packing transpose. Two odd entries on one Hadamard pair kill the character because both results are even and cannot both vanish. Every other odd entry gives at least one odd factor. For an even frequency $r$ survival requires $\psi^\top C^\top r e_i=0$ modulo 32. Undoing the pairs forces $r$ divisible by 16. At 16 the binary vector of weight 31 would have to lie in the packing kernel, whose vectors have even weight. Thus $m=\rho^{31}$ suffices. In the square, the same reasoning handles repeated sites after adding their frequencies and mixed even-odd pairs. For distinct sites with both frequencies even, only $(16,16)$ needs an allowance, at most $1/341^2$.

Represent one shifted signed row of the multiplication matrix by $A\subset\mathbb Z/256$, using index $j$ for $+1$ and $j+128$ for $-1$. There is no antipodal pair. The other rows are translates. Put
$$
 d(s)=31-|A\cap(A+s)|,\qquad
 g=\min_{s\ne0,128}d(s).
$$
For two distinct sites and odd frequencies $r,r'$, a common physical coefficient can cancel modulo 16 only for $r'=\pm r\bmod16$. In that case use the signed shift $s$ giving cancellation, adding 128 for sign reversal as needed. Otherwise take $d=31$. Write $2a$ for the number of exclusive positions and $b$ for the common positions that fail to cancel modulo 16. Then $d=a+b$.

Each exclusive position has odd frequency. Each of the $b$ positions has even frequency nonzero modulo 16. For survival it must pair with an odd position. A singleton or an even partner would give a nonzero even output. In such a mixed pair the two odd results cannot both be $\pm1$ modulo 32. Their difference would force the even entry to be 0 or odd modulo 16. Thus the pair contributes at most $\rho^3$. The other odd entries cost at least one power each. Positions with value 16 can pair harmlessly in some cases, which the count allows. The bound is $\rho^{3b+2a-b}=\rho^{2d}$. [Finite identities](Single.lean).

For each relative sign the total matched mass is
$$
 A_*=\sum_{r,r'\ {\rm odd},\ r=r'\bmod16}\alpha(r)\alpha(r')=2048/10571.
$$
To see this, fold the odd part of $\alpha$ modulo 16. Its Fourier transform at $j$ is $(F(2j)-F(2j+16))/2$ for the transform $F(k)=(2(16-\min(k,32-k))^2-171)/341$ with arguments reduced modulo 32. Parseval gives the [exact sum](proof.py). Each physical displacement and both signs together run through all signed shifts other than 0 and 128 once. At each displacement $\sum_i p_i p_{i+s}\le416/224^2$ by Cauchy–Schwarz. The zero accumulated frequency gives the independent-uniform second moment exactly. Consequently
$$
 v\le \frac{416}{32M^2}\sum_{i=-16}^{15}(i^2-85.5)^2
 +\rho^{31}+\rho^{62}+341^{-2}
 +\frac{416 A_*}{224^2}\sum_{s\ne0,128}\rho^{2d(s)}.
$$
Here the right side is used as an upper bound for $\mathbb E X^2$.

## 3. One mask cannot nearly match too many shifts

For $k\le15$ put $B=\{s:d(s)\le k\}$, including zero, and $r=\lfloor15/k\rfloor$. The distance is half the symmetric difference and is subadditive, so $rB$ contains only shifts with overlap at least $31-rk\ge16$. No two of these are antipodal because the two intersections would be disjoint subsets of $A$.

For nonempty $D,E\subseteq\mathbb Z/256$ with $D+E$ free of antipodal pairs, $|D+E|\ge|D|+|E|-1$. Here is a direct proof. Induct on $|E|$, with singleton base. If some translate $E+s$ intersects $D$ in a nonempty proper subset of that translate, replace the sets by $D'=D\cup(E+s)$ and $E'=E\cap(D-s)$. Their cardinality sum stays fixed, their sumset is contained in $D+E$ and the second cardinality decreases. Otherwise for each $x\in D,e\in E$, the translate $E+x-e$ is contained in $D$. Every difference of two members of $E$ then preserves $D$. Any nonzero difference generates a subgroup containing 128, impossible for $D+E$. This proves the induction.

Apply the inequality successively, since zero belongs to $B$. There are at least $r(|B|-1)$ nonzero shifts in $rB$. Their overlaps sum to at most $31\cdot30=930$ by counting ordered distinct pairs. By symmetry the number $N_k$ of nonzero shifts with $d(s)\le k$ is even, giving
$$
 N_k\le2\left\lfloor\frac{930}{2r(31-rk)}\right\rfloor .
$$
For $k=16$ charge all 254 shifts. Given $g$, put zero mass below $g$ and fill these cumulative counts as early as possible, capping $g$ at 9 for the last class. This maximizes the decreasing weighted sum in the second moment.

Finally a nonzero shift with gap $g$ breaks $A$ into $g$ runs along that shift. Whole cycles cannot occur since they contain antipodes. The starts have distinct physical sites and signs, and the ordered lengths sum to 31. The signed mask is recovered from that information. Hence for $1\le g<9$ the mass of this class under the truncated sampler is at most
$$
 254\binom{128}{g}2^g\binom{30}{g-1}/2^{129}.
$$
This is an upper count over the full shell divided by the actual space of draws. No uniformity over the full shell is presumed.

## 4. Combining the estimates and first-success selection

Use the [earlier four-moment estimates](../rank/argument.md) through band 52 only. The grid is $16,32,40,44,46,48,49,50,51,52$. On the remaining event, of mass at most $2^{-52}$ per label, use the nine gap classes above. For a fixed anchor the upper mass is the smaller of the gap bound and $2^{-52}$. If the anchor changes across columns take the minimum gap over used masks and multiply the gap bound by at most 12 **before** taking this minimum with $2^{-52}$. No independence across positions is required for this union. The earlier band estimates use an average across positions before bounding the shared challenge tuple, so the same first ten bands apply.

Use $t=M\theta$ in the new moment estimate. Multiply over positions at fixed candidate and labels. Apply exactly the [previous T3 moment and band transfer](../rank/bands.md) with the resulting per-position bound. A band with actual candidate mass at most $m_b$ for every label and exponential tail factor $2^{-k}$ has joint uniform bound $m_b2^{-k}$. The tenth likelihood moment restricted to the band is at most $64m_b$ because the candidate is fresh at each earlier tape. Hölder yields $m_b\min(1,2^{(6-9k)/10})$. Sum over the bands, then charge 1.009 for earlier selection and 4,096 for L3. The [rational program](proof.py) rounds exponential upper bounds upward and denominator series downward. It includes the previous density allowance. The exceptional rank mass of [the placement family](../placement/argument.md) adds less than $2^{-6906}$ separately.

For partially covered positions $J$ apply the same calculation to
$$
 U^*=\sum_{j\in J}U_j+19152(512-|J|).
$$
Uncovered centered terms equal zero, so their exponential factors are one, bounded by the same estimates. Count their actual excess separately as $\Delta=\max(0,\sum_{j\notin J}(U_j-19152))$. Each costs at most 38,192, and any set averaging at most 19,152 costs nothing. The labels and comparison must be valid for the chosen positions without conditioning on their digit values. The [residual allowance](admission.md) must pay for $\Delta$. This observation does not bound the probability that a root supplies enough positions.
