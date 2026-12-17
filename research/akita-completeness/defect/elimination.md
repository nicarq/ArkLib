# Removing compression terms with dependent images

## What the projection must prove

Keep the [fixed input, ideal setup and one proposed draw experiment](../planes/projection.md#experiment-and-notation). All choices in this calculation are made from the root and the fixed ordinary query before setup and mask draws. The earlier rank proof exposes [the same affine observations](../fifteen/argument.md#exposing-just-the-data-needed-by-this-block). If the ten T2 outputs in block 15 lack joint surjectivity on a final observation fiber, a nonzero output functional has a pullback in the earlier row space. Let $y_0,\ldots,y_7$ be the functionals on the eight ordinary B0 products in any such representation. Let $d$ be the functional on D0. Both kinds of product are ordinary polynomial products before reduction.

Write $F=\mathbb F_q$, $q=2^{32}-99$, $P_j=F[X]_{\le j}$ and $P=P_{255}$. The functionals $y_b,d$ act on $P_{510}$. View $y$ as the linear map $F^8\to P_{510}^*$ taking $v$ to $\sum_b v_b y_b$. Starting with $W=0$, we build a sequence of subspaces $W\le F^8$ on which every such $y$ must vanish outside an explicitly bounded exceptional event. At most eight strict increases are possible.

Call an index $s\in\{59,\ldots,127\}$ usable if the root digit matrix $M$ has no active column from $11s$ to $11s+10$ inclusive. On these addresses only B0 and D0 survive in the projected equality. At piece $88s+11c+\ell$, for $0\le c<8$ and $0\le\ell<11$, the multiplier arrays are the respective $\ell$-th balanced digits of the 256-word chunks $T_{s,c,b}$ of $T_0[128b+s]$ and $E_{s,c}=E_0[8s+c]$. The latter are fixed by the ordinary query and root. Summing with coefficients $8^\ell$ gives the [necessary equalities](../planes/later.md#recombining-eleven-projected-equations)
$$
     \sum_b y_b(T_{s,c,b}z)+d(E_{s,c}z)=0,\qquad z\in P.                 \tag{1}
$$
These linear equalities allow arbitrary $F$-linear combinations **after** recombination. The individual digit arrays need not satisfy the same linear relations.

## One step

Choose $p$ vectors $w_j$ independent modulo the current $W$. The following is a sufficient test for adding all of them.

* Use (1) on one or more usable indices, optionally taking fixed linear combinations across indices. For each resulting equation, the eight polynomial inputs modulo $W$ must have the form $\sum_{j=1}^p w_j X_{ij}$, meaning that equality holds coefficientwise in $F^8/W$.
* For this step only, the family of $mp$ polynomials $X_{ij}\in P$ must be jointly uniform before conditioning on the earlier images. Here $1\le p\le8$ and $m$ is the number of resulting 256-word equations. The corresponding opening values $A_i$ must be fixed. Require $m\ge p+3$ and $256m>511(p+1)$.

Here are two ways to certify the second hypothesis.

**Whole images.** For each chosen combination of indices, express the eight corresponding root rows modulo $W$ in the indicated directions $w_j$, with coefficient rows over the big ring. If all the coefficient rows, across every combination in the step, are independent in both large CRT fields, the resulting big images are uniform by equal fiber sizes. Each combination gives eight chunks. Independence between different steps is unnecessary.

**One component at a time.** Pair chunk $c$ with chunk $c+4$ for $0\le c<4$. Take (1) on the first plus $\sigma$ times (1) on the second, with $\sigma^2=-1$. These are exactly the coefficient projections in the factor $X^{1024}=\sigma$. The four chunks are jointly uniform when the projected coefficient rows are independent over that field. One may combine indices separately in the two factors and use the independence of the two pieces of the original uniform tape. The product directions $w_j$ must still be common $F$-vectors across the chosen equations. One component with $p=1$ suffices. See [crtChunks and combine](Defect.lean).

**Scalar roots.** If a usable band's eight rows have constant polynomial entries, take their ordinary $8\times2560$ scalar matrix. Let $C_s\le F^8$ be its column span. If the dimension increase from $W$ to $W+C_s$ is $p$ between one and three, use a basis for the increase. The coefficient rows have rank $p$ over $F$ by construction, hence rank $p$ in both extension fields. One such band gives $m=8$. In particular, when each usable scalar band has rank at most three the procedure reaches $\sum_s C_s$. This includes matrices whose entire usable part has rank one. Repeatedly using the **same** underlying random image on separate steps is allowed.

If $y$ kills $W$, put $f_j=y(w_j)$. Equation (1) implies
$$
                 \sum_j f_j(X_{ij}z)+d(A_i z)=0
                 \quad\text{for every }i,z.                         \tag{2}
$$
The bad event for the step is existence of some nonzero tuple $f$ satisfying (2) with some $d$. We bound that event over the original uniform setup. If a failure occurs in the sequence, the first failing step must have such a tuple. Use a union bound with no conditioning on earlier steps. This is the point of [step, extend, firstFailure and dimensionStep](Defect.lean).

## Counting the lists

Fix a nonzero tuple $f$ and let $h$ be the rank of
$$
     L_f:P^p\longrightarrow P^*,\qquad L_f(x)(z)=\sum_j f_j(x_jz).
$$
It is positive since products span $P_{510}$. A given opening list $z\mapsto d(A_i z)$ costs at most $q^{-mh}$ by uniformity. For $h<256$ the [common polynomial annihilator argument](../planes/later.md#counting-the-compression-functionals) gives $K=(\mathrm{im}\, L_f)^\perp=g P_{255-h}$ for a monic $g$ of degree at most $h$. There are at most $q^{h+1}/(q-1)$ choices and each $f_j$ has at most $q^h$ choices. Identifying tuples up to nonzero scalar removes a further factor $q-1$ since $d$ scales with the tuple. This step uses [projectiveCount](Defect.lean).

We can save one more field word in the opening list. Write $D=\mathrm{span}\{A_i\}$, taking the zero case separately with a single list. Divide $D$ by its gcd and let $e\le255$ be the maximum degree in the result. As in [the two-generator proof](../planes/later.md#a-polynomial-span-calculation), it contains two relatively prime polynomials with maximum degree $e$ between them. Here and below products of spaces mean their linear span. Thus $\dim DP=256+e$. For $DK$ take the two corresponding elements times $K$. The two images have dimensions $256-h$ and intersection dimension $\max(0,256-h-e)$ by divisibility. Multiplying both by the common gcd and $g$ preserves these dimensions. Any feasible $d$ annihilates $DK$, while its restriction to $DP$ determines the list. The dimension of choices is at most
$$
      256+e-2(256-h)+\max(0,256-h-e)\le2h-1.
$$
See [openingRank](Defect.lean). In particular the old estimate $2h$ can lose a factor $q$ on every rank.

For $h=256$ use all $q^{511p}$ tuples and at most $q^{511}$ lists, retaining the scalar saving. Combining both cases gives the per-step bound
$$
 B(p,m)=
 \frac{\sum_{h=1}^{255}q^{-(m-p-3)h}}{(q-1)^2}
 +\frac{q^{511(p+1)-256m}}{q-1}.
$$
[The exact check](bounds.py) uses the sum 255 for gap zero and otherwise the larger infinite sum. It gives $B(1,4)<2^{-56}$ and $B(p,8)<2^{-127}$ for $1\le p\le3$. The [small-field enumeration](check.py) includes cases reaching dimension $2h-1$.

## Getting another direction from carries

Suppose one usable band has image vector $bvX+awX$ for disjoint nonempty indicator vectors $v,w$ and one uniform big image $X$. Take coprime integers $a,b$ with $0<|b|<|a|=A\le64$. In particular the two distinct nonzero rows can be a short row and a rational multiple of it. If the first is $R$ and $b$ times the second is $aR$, use $X=b^{-1}RU$. A nonzero short entry of $R$ is a [unit in both large factors](../fifteen/argument.md#root-conditions-that-suffice). The choice of $a,b$ and of the band is fixed before sampling.

Suppose $bv+aw$ is already in $W$, for example by a whole-image step. If $y$ kills $W$, then $b y(v)=-a y(w)$ and (1) forces $d(E_{s,c}P)=0$. Let $f=y(w)$ and write $D_\ell(x)$ for the $\ell$-th balanced digit of a centered field word. Multiply the **original eleven** projected equations by $b$. This gives
$$
 f\left((bD_\ell(aX_c)-aD_\ell(bX_c))z\right)+
 b\,d\left(D_\ell(E_{s,c})z\right)=0
$$
with digits applied coefficientwise. Bounding the probability that a nonzero $f$ works allows us to adjoin $w$ and hence $v$.

### How many words have the same residual?

Write $u_\ell=D_\ell(aX)$ and $v_\ell=D_\ell(bX)$ at one word. Two digit pairs with the same residual $b u_\ell-a v_\ell$ are equal in this expression as integers because $7(|a|+|b|)<q$. By coprimality their difference has the form $(at,bt)$ for an integer $t$. The diameter of the possible $t$ values relative to a fixed pair is at most $\lfloor 7/A\rfloor$. For the last digit, once the lower ten digit pairs are known, the centered words for $aX$ differ by $8^{10}at$. The difference has absolute value at most $q-1<4\cdot 8^{10}$, reducing that diameter to $\lfloor 3/A\rfloor$. The digit pairs identify $X$ uniquely. Thus the maximum number of preimages of an eleven-digit residual is
$$
 M_A\ \le\ (1+\lfloor7/A\rfloor)^{10}(1+\lfloor3/A\rfloor).
$$
This allows either sign and modular wrap. At $A\ge8$ recovery is exact. At $A=2$ the bound is $2^{21}$. See [scaledDigits, topWidth, doublingTop, carryChoices and ratioEight](Defect.lean).

### Counting the unknown opening list on the digit alphabet

Fix $f\ne0$ and let $h$ be its multiplication rank. Let $D$ be the span of the digit opening polynomials. It contains the raw openings by recombination. If the raw openings vanish then the digits vanish. Otherwise choose a nonzero raw opening $C\in D$. There exists $B\in D$ such that $CP+BP=DP$. After dividing by the gcd of $D$, choose $B$ of maximum degree avoiding every irreducible factor of the normalized $C$. This excludes at most 256 proper subspaces over $F$. The same intersection calculation as above proves the claim. The restriction $d(CP)$ is zero. By the projected equations $d(B\,\cdot)$ must belong to the $h$-dimensional image of $L_f$. Thus all feasible lists lie in a common linear subspace of dimension at most $h$, including when $h=256$. The argument also applies to a union of the openings from $t$ usable bands with the same $a,b,v,w$ and jointly independent underlying images.

Fix $h$ pivot columns of $L_f$ whose images give a basis of its image. In each of the $8t$ chunks freeze every raw word except those at the pivots. Subtract the corresponding fixed terms from each of the eleven equations per chunk. Inverting the pivot map gives the entire table of $11\cdot8th$ residual digits as an affine function of the opening list. Its dimension is at most $h$. This works with a single shared $d$ and a single shared $f$ across all chunks and digits.

Each residual coordinate has an alphabet of at most
$$
 N=\min(64,1+7(|a|+|b|))
$$
values, by the 64 ordered pairs of digits and the integer range of the expression. An affine subspace of dimension at most $h$ has at most $N^h$ points on this alphabet. Indeed some set of at most $h$ coordinates distinguishes all the points of the subspace, by choosing independent rows of a basis matrix. See [determiningSet and affineAlphabet](Defect.lean). This is where the field-sized estimate $q^h$ for the number of lists loses too much at doubling. Count the feasible **pivot tables** instead.

The raw words at the $8th$ pivot positions remain mutually independent and uniform before testing the equations. A fixed table therefore costs at most $(M_A/q)^{8th}$ by the joint preimage bound per word. There is no independence assumption between digits of a word. For $\rho=q^2 N(M_A/q)^{8t}<1$, summing over the projective classes for $p=1$ yields
$$
 B_{\mathrm{carry}}\ \le\ \frac{q}{(q-1)^2}\frac{\rho}{1-\rho}.
$$
This includes rank 256 since $q^{511}/(q-1)$ classes are within the rank formula there. The first-failure argument permits reusing exactly the same $X$ in a preceding linear step and this carry step.

[Exact bounds](bounds.py) for one band are below $2^{-51}$ at $A=2$, $2^{-84}$ at $A=3$, $2^{-137}$ at $A\ge4$ and $2^{-217}$ at $A\ge8$. For two independent images even $A=2$ gives less than $2^{-139}$. No restriction on the fixed ordinary opening list is needed. At $a=-b$ the preimage bound is too large to use this calculation. This is a remaining case.
