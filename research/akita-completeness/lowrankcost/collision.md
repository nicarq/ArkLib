# Averaging the mask before charging a term

## Full-grid coefficients

Use the [shared-mask law](../residue/argument.md#a-fresh-l2-proposal) and the [statistics](../fourrows/moments.md#center-the-square-before-comparing-columns) $X_j,A_j,U_j,V_j$ at the reached prefix $h$. $E_h$ averages one raw L2 proposal. Every column uses the same supports and signs. A response at index $i$ uses the signed negacyclic rotation at $i$ of its physical cell in each of 30 blocks. Cells $r,r+512$ for $r=171j\bmod512$ supply the low pair, and the pair at $r-171\bmod512$ supplies the first middle harmonic. Each cell has 128 outputs. The weights $w_i$ are one on multiples of four and two elsewhere, summing to 224 with squared sum 416.

Use the entire 16-point grid for the low response. Write $x=((z+8)\bmod16)-8$, $p=z\bmod2$, $f(z)=x^2-22+p$. In the basis $e^{2\pi ikz/16}$ the coefficients are
$$
 a_0=a_8=0,\qquad a_k=\frac{(-1)^k}{2\sin^2(\pi k/16)}\quad(k\ne0,8).
$$
Indeed the cyclic second difference of $x^2$ is $2-32{\bf1}_{z=8}$, and adding parity cancels its label 8. The mean is zero. By the signs, the absolute sum equals $f(8)=42$. Labels 4 and 12 together cost 2. The mass at a given residue modulo eight is at most $8+4\sqrt 2<14$, by pairing the two inverse sine squares. For the [first harmonic](../harmonics/argument.md#splitting-the-middle-digit) expand $-\beta\cos(\pi z/128+\delta_p)$ using $\delta_0=\pi/128$ and $\delta_1=0$. Its labels on the 256-grid are $\pm1,128\pm1$. Their total absolute coefficient is at most $\sqrt{683}(\cos(\pi/256)+\sin(\pi/256))<27$.

Expand $X_j^2+2X_jA_j$. Only combine the two low labels when they occupy the same output index. In this diagonal square the coefficients on 0 and 8 are 378 and 42, since the two parity means of $f^2$ are 420 and 336. Write
$$
 W_j=10^6 U_j-378\cdot832=P_j+F_j,\qquad
 P_j=42\sum_i w_i^2(-1)^{p_i}.
$$
$F_j$ contains the other merged terms, the distinct-output low products and the low times leading terms. One may keep the original ordered summands in each nonconstant merged coefficient. The absolute coefficient budgets for $P_j$ and $W_j$ are
$$
 C=42\cdot832=34944,\qquad
 T=(42\cdot448)^2+2(42\cdot448)(27\cdot448)+C=809273472 .
$$
All coefficients are fixed before drawing the supports, including the phases originating in the carries.

## One target per term

Consider a term of $W_j W_l$ with $j\ne l$, or a term of either mean. If an $F$ occurs choose a low cell of an $F$ disjoint from every leading cell of the term. When a factor is mixed its own low cell works unless the other leading pair coincides. With two mixed factors the shift by 171 has no fixed point or two-cycle. At least one of their low cells works. The distinct columns have disjoint low pairs. If there is only $P$, choose a parity row. Every other participating cell is allowed to contribute a fixed offset on the comparison grid.

Let $v_b$ be the integer vector of 128 phase coefficients in block $b$ in 256-grid units. This adds all signed rows first, with a factor 16 on low labels. Put
$$
 \gamma_b=E_\varepsilon e^{2\pi i\langle v_b,\varepsilon\rangle/256},\qquad
 Z=\prod_b|\gamma_b|.
$$
Here $\varepsilon$ is a single signed weight-31 vector on one of the first $2^{98}$ colex supports, with fair signs. Block masks are independent given $h$, so $Z$ is the modulus of the expectation of the whole character. In particular $Z\le|\gamma_b|$ for any one block, even when all its cells depend on the same setup as the other blocks.

On the full logical grid in that block, keep the other participating digits fixed. Let $P$ now denote the [physical packing matrix](../law/prefix.hpp#L35). The target contributes frequency
$$
 P^t(a R_i+b R_j)\varepsilon\bmod16
$$
on 128 independent uniform logical digits. $R_i\varepsilon$ has entry $s$ equal to $\varepsilon_{i-s\bmod128}$ with a minus sign for $s>i$. For two rotations $R_j=R^{j-i}R_i$ with $R$ the forward shift satisfying $R^{128}=-I$. Use $b=0$ for a singleton and $a=8$ for parity. All offsets give factors of modulus one depending on the mask. Expand $|\gamma_b|^2$ using two independent mask copies. Orthogonality of the 16-grid characters kills every pair with different frequencies. The triangle inequality on the surviving pairs gives
$$
 E_{\rm grid}|\gamma_b|^2 \le \Pr[\text{equal frequencies}].
$$
The comparison copies exist only in this calculation. The actual experiment draws a single mask per block.

## Counting signed collisions

Divide by the common factor $g=\gcd(16,a,b)$ to obtain modulus $m=16/g$. For $F$ this is 4, 8 or 16. Write $\Delta=R_i(\varepsilon-\varepsilon')$. With divided labels $u,v$ a collision requires $P^tY=0$ modulo $m$, for $Y=(uI+vR^d)\Delta$ and $d=j-i$ up to a sign change of $v$ on wrapping. The packing has 32 singleton indices and 48 pairs. The two equations on a pair say that both its sum and difference vanish. Hence $Y=0$ coordinatewise modulo $m/2$, and modulo $m$ on the singletons.

**Ordinary terms.** If exactly one divided label is odd, reduction modulo two forces agreement of the two supports. At $m\ge8$, dividing the equations by two gives agreement of signs as well. At $m=4$ this case is a singleton, since both original nonzero labels in a double of order four must be 4 or 12. For a singleton of order four, sign differences can occur only on fully occupied packing pairs, simultaneously on both members. Over all weight-31 supports the count is at most
$$
 [x^{31}]\, (1+2x)^{32}(1+4x+8x^2)^{48}.
$$
Divide by $2^{258}$, the squared number of signed proposals in one block, to obtain less than $2^{-124}$.

If both divided labels are odd and $m\ge8$, follow the congruence modulo four around a cycle of the shift by $d\ne0$. The length $n=128/\gcd(128,d)$ is even and its sign product is $-1$, since $d/\gcd(128,d)$ is odd. The ratio of the odd labels raised to the even cycle length equals one modulo four. Hence $\Delta=-\Delta\bmod4$, forcing support agreement. The signs can differ only on a union of entire cycles by the same equation divided by two modulo two. Choose the flipped cycles before the rest of the support. The ordered count is at most
$$
 2^{31}\sum_{jn\le31}\binom{128/n}{j}\binom{128-jn}{31-jn}.
$$
The normalized count is below $2^{-123}$ for each length. Use $2^{-123}$ for all ordinary terms.

**Both labels of order four.** Write $d_0=\gcd(128,d)$. The support XOR is constant on each cycle by the equation modulo two. Its size $h$ is at most 62 and the first support must take half of it. The unrestricted ordered support count is
$$
 \sum_{h=128j/d_0\le62}\binom{d_0}j\binom h{h/2}\binom{128-h}{31-h/2}.
$$
Outside $d=32,64,96$, $d_0\le16$. Dividing by $2^{196}$ gives less than $2^{-95}$.

Fix such supports. On every site in their union the upper bit of $\Delta\bmod4$ is independent and fair, including where both masks are present. Given their lower bits, the remaining requirements on $Y$ say that the upper bits vanish on singletons and agree on each pair. Over $\mathbb F_2$ these are affine equations. Their matrix is a graph incidence matrix with vertices obtained by identifying packing partners, and an edge from the class of $s$ to the class of $s+d$ for each occupied site $s$. Outside the three exceptional lags it has no loops. Parallel edges are allowed. The maximum degree is four and there are at least 31 edges. At least 16 vertices are used. Every connected component on the used vertices has size at least two. A spanning forest therefore supplies at least eight independent equations, by deleting leaves. The conditional cost is at most $2^{-8}$, giving $2^{-103}$ overall.

For lags 32 and 96 use the two groups $(0,32,64,96)$ and $(16,48,80,112)$, each translated by $0,\ldots,15$. For lag 64 split the first group into $(0,64)$ and $(32,96)$. Each group is closed under the shift and packing partners. Divide the congruence by $u$ to use relative sign $\pm1$. For each group enumerate the two signed vectors on it and count the valid assignments by the two support weights. Multiply the resulting bivariate polynomials and retain coefficient $(31,31)$. [The enumeration](signed.py) includes the wrap signs and both relative signs. Dividing by $2^{258}$ gives less than $2^{-116}$ at 32 and 96, and less than $2^{-106}$ at 64. Thus $2^{-103}$ works throughout. The coefficient mass in a column that can require this larger bound is at most $H=2(224\cdot2)^2=401408$. A product of two columns can use the combined allowance $2TH$.

**Only parity.** Here $m=2$. Two supports must coincide at the singletons and have the same XOR on each pair. With $s$ occupied singletons and $t$ pairs of odd occupancy the count is
$$
 \sum_{s,t}\binom{32}s\binom{48}t
    \left(2^t\binom{48-t}{(31-s-t)/2}\right)^2
$$
with invalid choices omitted. [Exact arithmetic](price.py) puts the normalized bound below $2^{-66}$. This last estimate is needed for the [result before eligibility](sparse.md). The eligible calculation handles parity even with no available projection.

All counts that enlarge the support family keep the original denominators. The estimates on frequencies apply to arbitrary fixed offsets on the logical grid. The [next step](projection.md) controls the cost of obtaining that grid on one block per term.
