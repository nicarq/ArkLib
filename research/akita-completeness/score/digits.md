# A signed fourth moment before the L2 search

## What the column certificate means

Use the [direct ideal experiment](../residue/argument.md#statement) with fixed root and ordinary query independent of setup and coins. Freeze a prefix which has reached L2 search. Its physical $S_2$ and $T_2$ are fixed. Keep one prospective L2 mask vector and the single common opening point fresh, including draws that a stop could otherwise suppress.

At each column $j$, let $e$ denote the sum of the actual T2 cell energies there. We want
$$
 E_j\le e+u+R_+ + |Y| \quad\text{on a pass},\qquad
 0\le R_+\le7520,\quad \mathbb E R_+^2\le v,\quad \mathbb E Y^4\le w^4.
$$
$E_j$ is the physical L3 column energy. Both moment bounds use the unconditional law of the fresh draws at this fixed prefix. Below, $X$ without a subscript is the **low** proxy. We use $R_+$ for the positive part of the **middle remainder** $R$.

Use the [existing layout and joint calculation](../harmonics/argument.md#experiment-and-event) at pair indices $171(j-d)\bmod512$ for $d=0,1,2$. The low pair costs at most $9856+X$, with $X=\sum_i w_i(x_i^2-22+p_i)$ for low digit $x_i$ and parity $p_i$. The [carried middle pair](../harmonics/argument.md#splitting-the-middle-digit) is $9632+A+R$ for first harmonic $A$ and remainder $R$. Keep the existing $v$ for $R$, the high center $h$, the zero-mean raw high proxy $Z$ and the [opening charge](../residue/argument.md#one-shared-opening-point) $c+D$. Thus
$$
 u=9856+9632+h+c+224\,1_{80\le j<272},\qquad
 Y=X+A+Z+D.
$$
This uses the same signs at all three pairs. The only independence used in adding $D$ is between the prospective masks and the common point.

## The cubic cross term

The [previous calculation](../harmonics/argument.md#mixed-moments-with-the-low-pair) bounded $\mathbb E X^3 A$ by Cauchy–Schwarz. Expand the cube in low characters conditional on the supports instead. A nonconstant low term at one position has frequency $16k$, $1\le k\le7$, in characters with denominator 256. The sum of the deterministic coefficient envelopes over the seven labels is 42. Each first harmonic has two frequencies with total envelope at most 27. Write $W=448$ for the sum of weights on a pair.

Combine labels **at each index** modulo eight. Absorbing multiples of eight into the parity phase preserves absolute values. When the combined labels all vanish, three copies of one index are necessary since a singleton label is nonzero. The constant terms of the cube on its two parity grids are 7104 and 3072 by [direct summation](controls.py). For every fixed support the conditional expectation of $A$ is nonpositive. Each summand is minus a positive amplitude times a nonnegative parity cosine and a product of nonnegative cosines, since all coefficients have magnitude at most 16. The all-zero labels contribute a nonpositive quantity, even when parity depends on the support.

For the other terms let $b_i$ be the 3,840-entry integer rotation rows of the low pair. Take a lower bound $L$ on
$$
 \sum_s \operatorname{dist}\left(\sum_{i\in B} k_i b_{is},8\mathbb Z\right)^2
$$
using the mod-four comparison below. Here $B$ has one to three distinct indices with nonzero combined labels. The actual lower bound needed uses weights 245, 190 and 0 on the [three shift ranges](../harmonics/argument.md#loss-for-signed-rows). Each entry of the smaller squared-distance test is at most four. Removing mass $2\cdot245+5\cdot55=765$ per block therefore gives squared weighted distance at least
$$
 D_3=256(245L-4\cdot765\cdot30)_+ .
$$
This deletion is applied to the **smaller** distance before multiplying by 256. Let $m$ bound the weighted squared norm of any single middle row. The [distance inequality](../harmonics/argument.md#mixed-moments-with-the-low-pair) gives
$$
 \mathbb E X^3 A\le (42W)^3(27W)
 \exp\left(-\frac{(\sqrt{D_3}-\sqrt m)_+^2}{4096\cdot1000}\right).
$$
This counts all ordered triples, also allowing repeated indices. Phase collisions between distinct rows are covered by the minimum, even when it vanishes. Take the smaller of this one-sided estimate and the previous Cauchy–Schwarz bound. [fourth_joint](cubic.py) substitutes it into the fourth-power expansion with the earlier two mixed bounds and no shift of $A$.

## Computing the minimum

When at least one label is odd, keep the labels modulo four, dropping zeros. Reduce distances from $8\mathbb Z$ to $4\mathbb Z$. After simultaneous negation one distinguished coefficient is 1. All other surviving labels are 1, 2 or 3. If all labels are even, keep only those of least 2-adic valuation. On every site with odd parity of the sum of their rows the original squared distance is at least four. Use four times that parity as the site test.

A common translation to shift zero in the distinguished row permutes shifts within every block. A simultaneous site sign has no effect and individual wrap signs merely permute the other labels. Either cell of the low pair can supply the distinguished row. For a start index $i$ enumerate all unordered choices of up to two other distinct indices, with missing rows filled by zero. The nine mod-four costs and the parity cost are invariant as a set under exchange of the two others. [triples.cpp](triples.cpp) takes the minimum over all such choices. It stores the lowest two bits of each entry. Addition uses the XOR of parity bits and carries into the next bit when both parities are one. The squared-distance sum is the number of odd residues plus four times the number equal to two modulo four. [compare.cpp](compare.cpp) checks the bit calculations against direct integer enumeration on 24 synthetic inputs, including repeated rows.

## The sign of the opening correction

Let $P$ be the projected set at this block, $d=|P|$, $s=\sum_{i\in P}w_i$, $r=(2^{32}/q)^{128}$ and $\epsilon=9/q^4$ for $q=2^{32}-99$. If $P$ is empty put $D=0$. On the independent digit grid the centered square has third moment 5151. By independence and centering, the weighted sum has third moment $5151\sum_{i\in P} w_i^3$. The 99 omitted strings per coordinate have total excluded probability at most $99d/2^{32}$. Since $|D|\le85s/2$, the remaining unnormalized third moment is at least
$$
  5151\sum_{i\in P} w_i^3-\frac{99d}{2^{32}}(85s/2)^3.
$$
This is positive, so dividing by the retained mass only increases this lower bound. The [one-block character comparison](../excess/argument.md#the-shared-point) subtracts at most $\epsilon(224\cdot1200)^3$. For all 3,200 nonempty weight counts the result remains positive. These counts allow zero to 32 weight-one and zero to 96 weight-two sites.

With $v_D=(1513/4)\sum_{i\in P}w_i^2$ put $n=\lceil v_D\rceil+1$. The [same grid calculation](../powers/argument.md#the-shared-partial-opening-point) gives $\mathbb E D^4\le3r v_D^2+\epsilon(224\cdot1200)^4\le3n^2$. [controls.py](controls.py) checks both comparisons with fractions. Keep $|\mathbb E D|\le.001$ and $\mathbb E D^2\le n$.

Write $U=X+A+Z$. The earlier low bias $a_X$ bounds $|\mathbb E X|$. Since $\mathbb E A\le0$ and $\mathbb E Z=0$, the cubic term satisfies $4\mathbb E U\,\mathbb E D^3\le8a_X n\sqrt n$. This uses $\mathbb E D^3\ge0$ and Cauchy–Schwarz. If $\mathbb E U^4\le u_4^4$ and $\mathbb E U^2\le u_2^2$, we obtain
$$
 \mathbb E Y^4\le u_4^4+.004u_4^3+6u_2^2 n+8a_X n\sqrt n+3n^2 .
$$
Take $n=0$ for the empty projection. [bounds](cubic.py) combines the low and middle moments with the [raw high trace estimate](../harmonics/argument.md#raw-fourth-moment-from-rotations) by the norm triangle inequality. The [Lean checks](Prefix.lean) cover the scalar sign and expansion steps. The character comparison, physical layout and enumeration are mathematical and computational inputs to this argument.
