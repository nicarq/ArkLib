# Fourteen active slots without a rank hypothesis

Use the [same 128 low digits, fixed test and raw means](README.md). Keep any h active T0 slots in this S1 column. The images may have arbitrary dependencies, including exact repetition. For any real f fixed before drawing the setup and L1 masks, the error satisfies
$$
 \mathbb E_U\left|\mathbb E_{\rm L1}(f\mid U)-\mathbb E_*f\right|
 \le 2^{-b}\sqrt{\operatorname{Var}_*f}.
 \tag{1}
$$
Stars denote independent uniform residues modulo 16. The table gives certified pairs. More slots can always be discarded.

| h | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| b | 6 | 13 | 20 | 26 | 31 | 36 | 41 | 46 | 51 | 55 | 59 | 61 |

In particular, the reached mass of **any** cell with at least 17 active slots exceeding 8200 in energy or 38000 in the spectral test is at most $4.949\cdot10^{-12}$. Use the same [grid comparison](README.md#an-energy-consequence), apply (1) to the union in one cell, then pay selection and sum over 4,096 cells. The ceiling at 20 slots is $3.234\cdot10^{-12}$. At least 997 nonzero root rows guarantee 17 active slots in all cells by $44-(1024-997)=17$. This estimates a resource event on the original 73,231-byte plan. It does not imply a joint product law of these cells or finish the response bound.

## Two products for the actual mask

Use the [one-slot phases](README.md#one-frequency-and-one-slot) $z_s$, $c_s=\cos(2\pi z_s/16)$. Write $\psi(c)$ for the mean over the first $2^{98}$ colex supports of the product of selected $c_s$. Position 127 is absent. For a vector of rates $r_s\in[0,1]$ put
$$
 F_r(u)=\frac{1+r}2+\frac{1-r}2u,\qquad
 P_r(c)=\prod_{s=0}^{126} F_{r_s}(c_s).
$$
On positions $[0,121),121,122,[123,126),126$ use the two lists
$$
 A=(.518,.560,.640,.680,.820),\qquad B=(.770,1,1,1,1).
$$
The following bound permits taking high powers without raising an additive constant to a fractional power.
$$
 |\psi(c)|\le P_A(c)+P_A(-c)+.0019\,(P_B(c)+P_B(-c)).
 \tag{2}
$$

First take signs $c_s=\pm1$. Reverse all signs if necessary so that n, the number of negatives in the first 121 places, is at most 60. Reversal preserves the modulus since the support weight is 31. Let $x,y,z,b$ count the other negatives in the four remaining groups. [colex.py](colex.py) proves the stronger bound $|\psi|\le.518^n .560^x .640^y .680^z .820^b+.0019\cdot.770^n$ in this orientation, for all 1,952 tuples.

Indeed peel the largest full block $\binom Nk$ off the remaining colex count, then include sign N and continue at weight $k-1$. The full block contributes $[t^k](1-t)^j(1+t)^{N-j}$ if j of the first N signs are negative. With m negatives below the previous width W, the next number j and sign indicator d at N obey $0\le m-j-d<W-N$. Hence one can propagate extrema, keeping both signs for the residual contribution whenever feasible. Below width 122 the calculation permits all strings of weight $n+x$, an enlargement. [recount.py](recount.py) instead adds positions in increasing order, maintaining both extrema at each weight, then checks every six-sign suffix. Both verify the inequality over the integers. Independent auxiliary signs of means $c_s$ now give (2) by multilinearity and the triangle inequality.

Let $Q_K(r)$ denote the largest coset mean of $F_r(\cos(2\pi z/16))^h$ on the subgroup of order K. With 127 independent coset entries, for either rate list R set
$$
 A_K(R)=\left(2\prod_s Q_K(R_s)\right)^{1/h}
           +\left((1+R_0)/2\right)^{121},\qquad
 U_K=(A_K(A)+.0019 A_K(B))^h .
$$
Indeed the larger orientation to power h costs at most the sum of both powers. Bound the smaller orientation by the geometric mean and use $F_r(u)F_r(-u)\le((1+r)/2)^2$. Minkowski gives $\mathbb E|\psi|^h\le U_K$. An upper density D relative to that grid gives $D U_K$. All offsets are free.

## Keep 127 shifts of a primitive lane

Take a lane of order $K\in\{2,4,8,16\}$. Divide its eight taps by $16/K$ to obtain a primitive vector modulo K. Let v be the order of vanishing of its reduction modulo two at 1. Thus $0\le v\le7$. The image of the map to the 127 shifts has index
$$
 d_v=2^{(v-1)_+}.
$$
To see this, work in $R=(\mathbb Z/K)[X]/(X^{128}+1)$ and write $\pi=1+X$. Negacyclic reversal of the input and a monomial shift identify the full map with multiplication by the tap polynomial. The binomial expansion gives $\pi^{128}=2u$ with u a unit. In the integer expansion the only inner binomial coefficient of 2-adic valuation one is the coefficient at 64, so the quotient reduces to $X^{64}$ modulo two. Units modulo two lift since 2 is nilpotent. The tap polynomial is $\pi^v$ times a unit modulo two. Lift the factorization and absorb the error in $2R=\pi^{128}R$ into the unit factor. Its image is therefore $\pi^v R$, which contains $2R$ and has index $2^v$ by reduction modulo two. Forgetting one coordinate adjoins a monomial to the image as an additive generator. Its class has order two if $v>0$ and order one otherwise. This proves the index and also the size of the character kernel of the projected transpose.

The [field-word grid](../slots.md#a-single-field-word) has 128 lower entries of width eight or 112 lower and 16 top entries of width four. The top intervals can shift. When using a top digit condition on all ten lower digits of its word, including any outside the slot. The top digit then has four equally likely consecutive values. Any lane of order K alone gives a density bound $d_v H_K$ with
$$
 H_2=H_4=1,\qquad H_8=2^{16},\qquad H_{16}=2^{144}.
$$
Indeed reduce the entries modulo K. For K at most four they are independent uniform, even given the shifts arising from the lower digits for the top entries. Otherwise compare point masses to the uniform K-grid before projecting, using at most $2^{16}$ for eight and $16^{128}/(8^{112}4^{16})$ for sixteen. Other lanes supply arbitrary offsets. We use only the marginal grid of this slot.

## Combining primitive lanes

For $t\ge2$ lanes of order 16, let $L_w(t)$ be the sum over the sixteen frequencies of the t-th powers of the absolute Fourier means of a uniform interval of width w. The density bound improves to
$$
 \left(\prod_{i=1}^t d_{v_i}\right)^{1/t}
 H_{16,t},\qquad H_{16,t}= L_8(t)^{112} L_4(t)^{16}
 \tag{3}
$$
for even t. If $X_i$ is the full input to lane i and $A_i$ its map to the 127 observations, Fourier inversion and Hölder bound the density by
$$
 \prod_{i=1}^t\left(\sum_{\lambda}|\widehat X_i(A_i^T\lambda)|^t\right)^{1/t}.
$$
Each full frequency occurs at most $d_{v_i}$ times. On the full input, the sum of t-th powers is $16^{128}$ times the collision probability for two independent sums of $t/2$ copies. First require equality on the lower coordinates. Given the lower data, every top comparison is a translated collision of two sums of width-four digits. [IntervalCollision.conditional](../pool/modules/IntervalCollision.lean) bounds the weighted average of the translated collisions by the unshifted collision times the total weight, for any finite group, fixed mass function, permutations and nonnegative weights. The top digits are independent conditional on the lower data. This yields (3) and explains why it is valid for the actual shifted encoding. Without tops one can replace $L_4$ by $L_8$, which is smaller at the checked even orders. At odd t use $L_w(t)=\sqrt{L_w(t-1)L_w(t+1)}$ as an upper bound by Cauchy on the full frequency sum. The same $d_{v_i}$ costs apply.

## Accounting over the labels

For the t lanes of exact order K use the geometric mean of their single-lane bounds or (3) as appropriate. Among primitive tap strings there are $2^{7-v}$ parity strings of valuation v, each with the same number of lifts. Thus the mean square of the factor involving the v's is
$$
 G_t=\left(\frac1{255}\sum_{v=0}^7 2^{7-v}d_v^{2/t}\right)^t .
$$
For a fixed y let $B_y$ be the setup mean of its absolute conditional bias. Apply Hölder over the h active slots, all in distinct S1 rows. Every slot needs just its own density $\rho=(2^{32}/q)^{512}$, once inside its h-th moment. Therefore for any nonempty order class in y the average of $B_y^2$ over its tap choices is at most
$$
 \rho^2 G_t\,H_{K,t}^2 U_K^2,
$$
where $H_{K,t}=H_K$ outside (3). In a stratum specifying multiple orders, take the minimum of the available bounds on the same average. The order counts use $K^8-(K/2)^8$ strings per lane of order K, and one zero string. After summing all $2^{512}-1$ labels, [powers.py](powers.py) gives $\sum_{y\ne0}B_y^2\le2^{-2b}$ as recorded in [powers.log](powers.log). Conclude by [the earlier Parseval argument](README.md#summing-the-errors) and [DependentCell.average](../pool/modules/DependentCell.lean). This Lean result assumes both square sums and the Fourier comparison. The derivation above is a written argument with exact arithmetic.

The [second calculation](recount.py) computes each $Q_K$ by a lazy walk on the group of order K with probabilities $(1+r)/2,(1-r)/4,(1-r)/4$ for steps $0,1,-1$. The return probability after h steps equals the coset mean at zero by Fourier inversion. That mean is maximal since the coefficients are nonnegative. It recomputes even collisions by bounded compositions and sums over all 4,844 nonzero profiles of lane orders. Upward root rounding is checked by powering or integer bisection. Both paths run under [the shared checks](../check.sh).
