# Fourth-order terms with one common mask draw

## Center the square before comparing columns

Use the [raw proposal and column layout](../residue/argument.md#column-layout). At history $h$ reached just before the L2 search, the 30 supports are independent. Each is uniform on the first $2^{98}$ colex sets of size 31, with independent fair signs at its positions. All 512 columns see **the same** 930 signs. Denote this inner expectation by $E_h$. A scalar response is an integer dot product between a signed mask and a negacyclic rotation of its cell in each block, summed over blocks.

For column $j$, let $r=171j\bmod512$. Low rows use cells $r,r+512$. Leading middle rows use the two cells for $r-171\bmod512$. On either pair the 256 weights are 1 on multiples of four and 2 elsewhere. Their sums and sums of squares per cell are 224 and 416. With $x_i$ the balanced low digit and $p_i$ the parity of its response, put
$$
 X_j=\sum_i w_i (x_i^2-22+p_i),\qquad
 A_j=\sum_i w_i h_i,\qquad
 U_j=(X_j^2+2X_jA_j)/10^6 .
$$
Here $h_i$ is the [pair of leading modes](../harmonics/argument.md#splitting-the-middle-digit) of the middle digit after its actual carry, on its own pair. No bound on the high digit or on the pass indicator is used in this calculation.

Freeze the supports. The parities are now fixed, since both signs equal one modulo two. Use characters $\exp(\pi\mathrm i k z/128)$ on the raw response $z$. The low labels are $16a$, $1\le a\le7$. Their [deterministic coefficient bounds](../harmonics/argument.md#mixed-moments-with-the-low-pair) in order are
$$
 (8+4\sqrt2,4,8-4\sqrt2,2,8-4\sqrt2,4,8+4\sqrt2)
$$
with total 42. The leading pair uses labels $\pm1$ with total bound 27. These are bounds on each coefficient valid at either parity. In particular they may be taken outside support averages.

In $X_j^2$, if both labels hit the same output, combine them modulo eight, absorbing a parity sign if needed. The sum with all labels canceled is exactly $\sum_i w_i^2(378+42(-1)^{p_i})$ by averaging the square over the eight digits of that parity. Only identical output indices are combined. Distinct outputs with accidentally equal rows stay distinct. Thus
$$
 W_j=10^6 U_j-378\cdot832=P_j+F_j,\qquad
 P_j=42\sum_i w_i^2(-1)^{p_i}.
$$
$F_j$ consists of the remaining low-square characters and all low times leading characters. The sum of coefficient bounds including $P_j$ is at most
$$
 T=(42\cdot448)^2+2(42\cdot448)(27\cdot448)+C,\qquad C=42\cdot832.
$$

## Which one cell is needed

Use the following rule for each term of $W_j W_l$, $j\ne l$, and of either one-column mean.

* For a pure low term with any singleton, choose a cell with exactly one surviving label. It may be a merged label. Otherwise, when all occupied low cells have two distinct rotations, choose a cell with a label $a\ne4$ if one exists. These choices use the first estimate below.
* With one mixed factor $X_j A_j$, choose the low cell of that factor. Its leading cell is elsewhere and no cell for the other column's low pair can equal it. With two mixed factors, choose a low cell disjoint from **both** leading pairs. The map $r\mapsto r-171\bmod512$ has neither fixed points nor two-cycles. Thus one of the two low cells works even if the other is also a leading cell. A sole mixed factor in a mean has the same choice.
* The remaining nonconstant case has exactly two distinct rotations in every occupied cell, each with $a=4$. Prefer a cell whose lag is outside $\{32,64,96\}$ whenever there is one. Use the parity-only estimate below.
* For a product containing only the parity terms, select any one parity row after expanding $P$. This uses the last estimate below. In the other cases any factor $P$ is bounded by $C$ without introducing extra phase rows.

The word projection in [the local condition](projection.md#one-cell-at-a-time) is required for a legal choice. For the first two bullet points, an offset in a site phase can contain all the other cells with their actual mutual dependencies. It must be fixed when the chosen logical digits vary on the comparison grid. A support-dependent coefficient such as a parity sign is removed by its absolute envelope.

## Each term can choose its own blocks

For a nonconstant term let $v_{bs}$ be the sum of its labeled signed rotation entries at site $s$ of block $b$. Averaging the signs first, then using the triangle inequality, charges its coefficient envelope times $\prod_b f_b$ with
$$
 f_b=E_{S}\prod_{s\in S}|\cos(\pi v_{bs}/128)|\in[0,1].
$$
Here $S$ is one colex support. This formula uses **one cosine of a sum** at each site. All signs of the negacyclic rotations are included in $v$. Taking a product of separately averaged columns would change the result.

Take $n$ candidate blocks and $g$ required blocks. For this term let $D_b$ be a locally measurable successful projection test, and let $H$ imply at least $g$ successes. Write $p=1$ for the joint term, $p=2$ for a one-column term to be charged in second norm. Dropping the factors outside any $g$ successes and using AM–GM gives
$$
 {\bf1}_H(\prod_b f_b)^p\le \frac1g\sum_{b=1}^n {\bf1}_{D_b} f_b^{pg}.
$$
This is [selectBlocks](FourRows.lean). We can discard all other tests **before** taking the conditional expectation on block $b$'s own information. On this event a nonnegative grid estimate $K$ on $f_b^{pg}$ costs at most $DK$, $D=(2^{32}/q)^{128}$. Hence the integrated bound under the one-proposal law is $(n/g)DK$. There is no product assumption on block projections. The event $H$ may include eligibility or other history tests. All tests are on the prefix before drawing the fresh L2 masks.

## The first estimate

The packed cell consists of 32 singleton digits and 48 disjoint pairs $(x+y,y-x)$ of logical digits. A uniform logical digit on $[-8,7]$ is uniform modulo eight. A packed pair modulo eight is uniform on the 32 pairs of equal parity because the map has kernel of size two. Thus **conditional on the packed parity vector, the upper two residue bits of all 128 physical entries are independent and uniform**. Parity itself can be duplicated.

At a singleton rotation we use the original independent logical digits. Each enters at most two sites. At each site the phase modulo 128 is uniform on a translate of the subgroup generated by $16$, $32$ or $64$, since one fresh logical digit has coefficient $\pm16a$. In the two-rotation case condition on the packed parities and use the independent upper two bits of each physical entry. Each now enters at most two sites. The two entries at a given site are distinct. A label $a\ne4$ supplies step $32a$ modulo 128 and the other entry cannot shrink its subgroup. The same three translates suffice, even when the entries came from one packing pair.

Write $m=pg$. Use the [30 colex layers](../powers/argument.md#two-facts-about-the-colex-law) with $k$ free positions among the first $a$ sites and weight $\pi_{ak}=\binom ak/2^{98}$. Drop the forced factors. Put $\ell(v)=1-|\cos(\pi v/128)|$, $u=a^{-1}\sum_{s<a}\ell(v_s)$. The elementary symmetric mean inequality gives at most $(1-u)^k$ in the layer. Apply Jensen to raise the mixture to $m$ and for $0\le t<1$ use
$$
 (1-u)^{km}\le (1-t)^{km}\exp(km(t-u)/(1-t)).
$$
The endpoint $u=1$ also satisfies this. For nonnegative functions of independent variables, if each variable is read at most twice, the expectation of the product is at most the product of the second norms. To see this, integrate one coordinate at a time by Cauchy–Schwarz, inserting a factor one if only one function uses it. Replacing each function by its conditional second norm preserves the remaining read bounds. The same induction works with Hölder for four reads. This is a finite version of [Finner's inequality](https://arxiv.org/abs/1205.1478).

For $\lambda=2mk/(a(1-t))$ define
$$
 S(\lambda)=\max_{d=16,32,64;\ 0\le v<d}
    \frac{d}{128}\sum_{i=0}^{128/d-1}\exp(-\lambda\ell(v+id)).
$$
The preceding product inequality bounds the grid expectation of $f_b^m$ by
$$
 K(m)=\sum_{a,k}\pi_{ak}
 \min\{1,(1-t)^{km}e^{kmt/(1-t)} S(\lambda)^{a/2}\}.
$$
The layer-specific calculation retains the curvature of the elementary symmetric mean. It uses $t=.19,.12,.07,.05,.02,.01$ at orders $3,4,5,6,8,10$ respectively. Only the inequality matters for these choices. No change of the support sampler occurs.

## Two top labels in a cell

In the remaining pure low case each of the two labels in a cell is 64 in phase units. Site phases are multiples of 64. A parity bit is read at most four times. Except when the two entries are packing partners, the selected two parities are independent fair bits. After fixing the other cells the site loss is then a fair bit. This argument does not condition on all packed parities.

In [the packing map](../law/prefix.hpp#L35), partners have indices $16j+i$ and $64+16(4-j)+i$, $1\le j\le3$, $0\le i<16$. Hence at each of the three exceptional lags exactly 32 sites collide, and at every other lag there are none. Drop the colliding sites. Apply the [colex exponential bound](../powers/argument.md#two-facts-about-the-colex-law) followed by four-read Hölder. For zero or 32 dropped sites this gives
$$
 K_e(m)=\left[\left(\frac{1+e^{-4m\cdot.245}}2\right)^{121-e}
                \left(\frac{1+e^{-4m\cdot.190}}2\right)^5\right]^{1/4},\qquad e=0,32 .
$$
Dropping the largest weights is conservative. For a single column the total coefficient mass of these terms, allowing the parity constant, is at most $T_0=2(224\cdot2)^2+C$. If every lag is exceptional it is at most $T_{32}=2\cdot3\cdot416\cdot2^2+C$. For each such ordered lag the sum of weight products is 416. The factor 2 outside counts the two cells. When at least one cell has a regular lag we use $K_0$ and the full $T_0$ allowance. Otherwise use $K_{32}$ with the smaller allowance. [controls.py](controls.py) checks all 16,256 distinct ordered rotations in a cell.

## The support parity term

For a row in $P_j$, or a product of one row each in $P_j,P_l$, factor its expectation across independent supports into biases $\beta_b$. At a good block fix the other digits on the comparison grid. The selected rotation uses the 32 independent singleton bits and 48 independent bits duplicated at the two members of each pair. In the joint term the two physical cells are different. Squaring the bias uses two independent copies of **one block's support**. The mean over the selected bits is zero unless both copies agree at the singleton positions and have the same two-bit XOR at each packing pair. Given the first support this leaves at most $2^{48}$ choices for the second. All other signs have modulus one. Consequently
$$
 E_{\rm grid}|\beta_b|^2\le 2^{48}/2^{98}=2^{-50}.
$$
Use the same AM–GM inequality on $|\beta_b|$ and drop powers above two, since $g\ge3$. We may use $2^{-25}$ for the first moment and $2^{-50}$ for the second. This is a bound on the **support-averaged bias**. The individual parity signs all have absolute value one.

## Centering and integration

Set $d=nD/g$. The bounds for the joint product and each marginal are
$$
\begin{aligned}
 J &=T^2K(g)+T_0^2 K_0(g)+T_{32}^2 K_{32}(g)+C^2 2^{-25},\\
 M &=T\sqrt{K(2g)}+T_0\sqrt{K_0(2g)}+T_{32}\sqrt{K_{32}(2g)}+C2^{-25}.
\end{aligned}
$$
Under the earlier one-proposal measure the integral over $H$ of $|E_h W_jW_l|$ is at most $dJ$. By Minkowski the second norm on $H$ of either $E_hW_j$ or $E_hW_l$ is at most $\sqrt d M$. Thus the integral of their absolute product is at most $d M^2$. The constant translation cancels in the covariance. Apply the [early selection comparison](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) to these nonnegative costs once through L1. Keep the early pass restrictions until each local estimate permits dropping them. The result for the actual reached submeasure is
$$
 \int_{R_2,H}|\operatorname{Cov}_h(U_j,U_l)|\,d\Pr
 \le 1.009\,d\,(J+M^2)/10^{12}.
$$

[The exact calculation](moments.py) raises $1/(1-x/2^{32})$ to $2^{32}$ with upward rounding to bound $e^x$. It uses integer upper square roots and the inherited downward [loss prices](../powers/fees.txt). [The independent checks](controls.py) verify those prices by Machin's formula and an upper cosine polynomial and compare selected exponential bounds with Taylor estimates. All reported costs round up. The [Lean file](FourRows.lean) proves finite inequalities under their explicit hypotheses. The character expansion, grid argument, rank tests and physical model in this note remain written mathematics.
