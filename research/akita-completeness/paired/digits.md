# A bound uniform in the second digit phase

Use the [paired scalar phase](README.md#why-the-two-halves-can-be-kept-together) $H(x)=h_a(x)h_b(\sigma x+c)$. Write $\Delta_s f(x)=f(x)\overline{f(x+s)}$, $M_1(f)=|\mathbb E f|^2$, $M_{r+1}(f)=\mathbb E_s M_r(\Delta_s f)$. We need a pointwise envelope for $M_{r+2}(H)$ for $r=2,3$, small on average over the first octet $a$. Keep $b,c$ arbitrary throughout.

## Two lists of translations

For any list of translates $s_i$ and any $j\ge1$,
$$
 M_{j+1}(f)\le \mathbb E_{i,i'}M_j(\Delta_{s_i-s_{i'}} f).
$$
Indeed Jensen applied to the average of the translated functions gives
$|\mathbb E f|^2\le\mathbb E_{i,i'}\operatorname{Re}\mathbb E_x\Delta_{s_i-s_{i'}} f(x)$. Apply this to $\Delta_t f$ and average over uniform $t$. The two differences commute and the mean autocorrelation of a function is its squared absolute mean. This proves the first case. Averaging in the remaining directions proves the rest. [moment_translate and sparse_pair](Translates.lean) prove these comparisons with replacement.

Use the lists $\sigma i$ and $\sigma 16^4 i$ for $0\le i<128$. Either difference zero costs one. Otherwise write $u,v$ for the absolute differences of the indices and $h=\sigma u$, $k=\sigma 16^4 v$. Negating a difference only translates and conjugates the result, leaving its moment unchanged. We can use the positive root of $-1$ for the first phase's estimate for either sign. Both differences in the second phase act with negative signs since $\sigma^2=-1$, so the same error bound applies by translation.

Put $S=16^4$. Adding $u$ to a canonical representative and adding $Sv$ affect disjoint sets of digits unless the former crosses an $S$-boundary or the sum crosses $Q$. Outside that event their mixed difference on the second phase is one. The argument of that phase is uniform in the basepoint whatever the offset. The exceptional proportion is at most
$$
 \varepsilon_{u,v}=(Su+u+Sv)/q.
$$
There are $Q/S=S$ intervals of length $S$ before the missing representatives are deleted.

The first phase's double difference $G=\Delta_h\Delta_k h_a$ therefore differs from the whole double difference by at most $2\varepsilon_{u,v}$ in mean absolute value. Each further difference at most doubles this distance for unit functions. After $r-1$ further differences use $(x+y)^2\le(17/16)x^2+17y^2$. Thus [perturb](Translates.lean) gives
$$
 M_r(\Delta_h\Delta_k H)\le
 \tfrac{17}{16} M_r(G)+17(2^r\varepsilon_{u,v})^2 .
$$
This is the required pointwise comparison before averaging $a$. It uses no union over $b,c$.

## The alternating sum for the first phase

For uniform $a$ the expectation of $M_r(G)$ is the probability of a zero alternating sum of all eight digits at the vertices
$$
 x_0+\sum_{i\in T}x_i+\alpha h+\beta k \pmod q,\qquad
 T\subseteq\{1,\ldots,r\},\qquad \alpha,\beta\in\{0,1\}.
$$
Here $x_0,\ldots,x_r$ are independent uniform words and the sign is $(-1)^{|T|+\alpha+\beta}$. This follows from character orthogonality. The sums are small enough that equality holds over the integers. We retain only the bottom $\ell$ positions, with $\ell=6$ for $r=2$ and $\ell=5$ for $r=3$.

First define a calculation on the cyclic group of order $B=16^\ell$, using ordinary digits $D_\ell$. For a triple of offsets $(u,v,w)$ put
$$
 g(x)=D_\ell(x)-D_\ell(x+u)-D_\ell(x+v)+D_\ell(x+w).
$$
Let $P_\ell(u,v,w)$ be an upper bound on the probability that $g$ has alternating sum zero on a uniform $r$-cube. If each vertex has its own triple and its own fixed input translation, the mixed probability is at most the geometric mean of the corresponding $P_\ell$.

To prove that statement, insert one uniform character on the digit vector. For each fixed character apply the [cube reflection inequality](../residualrank/cubes.md#one-digit-in-an-additive-cube) to the vertex functions. The resulting diagonal moments are nonnegative and translation invariant. Hölder in the character gives the geometric mean of their averages, which are diagonal zero-sum probabilities by orthogonality. The same argument applies to the vector of remaining digits after some lower positions are fixed.

## Recursion for one triple

Use $P_0=1$. For a one-digit basepoint $x$, let $n_x$ count the $16^r$ step tuples making the bottom digit of $g$ pass. The array [base_hits](paired.py) computes all sixteen counts by repeated cyclic differences. Then use the recurrence
$$
 P_\ell(u,v,w)=16^{-(r+1)}
 \sum_{x=0}^{15} n_x
 P_{\ell-1}\left(\left\lfloor\frac{x+u}{16}\right\rfloor,
                  \left\lfloor\frac{x+v}{16}\right\rfloor,
                  \left\lfloor\frac{x+w}{16}\right\rfloor\right).
$$
To justify it, first fix the bottom digits of the cube inputs. The higher digits of these inputs remain independent uniform. At each vertex the higher word has an input translation from the lower addition. Its triple is given by the indicated quotients at that vertex's bottom digit. The mixed comparison bounds the remaining probability by their geometric mean. Bound this by their arithmetic mean. The low pass event is unchanged on exchanging the two faces in any direction, by translating the basepoint and negating that step. Hence each summand in the arithmetic mean gives the same total as the basepoint, proving the recurrence. The code stores the numerator with denominator $16^{(r+1)\ell}$ throughout.

## Modular wraps

Choose representatives for $h,k$ in $[0,q)$. Write $A=Q/B$. Enlarge the $r+1$ input words to independent uniform words in $[0,Q)$ at cost $(Q/q)^{r+1}$. Split each input into $Bv_i+t_i$ and write $h=Ba+h_0$, $k=Bb+k_0$ in this paragraph. At a vertex $T$ write
$$
 v_0+\sum_{i\in T}v_i=A m+z,\qquad 0\le z<A.
$$
The four high offsets $s$ are $0,a,b,a+b$. For corresponding full integer sum $y=x_0+\sum_{i\in T}x_i+\alpha h+\beta k$, the canonical representative is $99+y-q\lfloor y/q\rfloor$. The possible values of $\lfloor y/q\rfloor-m$ lie in
$$
 \left[\left\lfloor(z+s)/A\right\rfloor,
       \left\lfloor(z+s+D)/A\right\rfloor\right],\qquad
 D=\left\lfloor(r+3)(B+98)/B\right\rfloor .
$$
Indeed $y$ has at most $r+3$ summands, so $\lfloor y/q\rfloor\le r+3$ even on the padded grid. Use $\lfloor y/q\rfloor=\lfloor(y+99\lfloor y/q\rfloor)/Q\rfloor$ and bound all low parts by $B-1$. This identity uses the representative of $y$ before adding the canonical 99.

For each allowed quadruple $(w_0,w_1,w_2,w_3)$ subtract $w_0$ to get a triple $(i,j,l)$. Since $0\le h,k<q$, necessarily $i,j\in\{0,1\}$ and $\max(i,j)\le l\le\min(i,j)+1$. After the common translation the triple for the low digits is
$$
 (h+99i,\ k+99j,\ h+k+99l)\pmod B.
$$
For each $z$ sum $P_\ell^{1/2^r}$ for these triples, counting each **quadruple** once even when two triples agree. Call the sum $C(z)$. The intervals are constant between the breakpoints $-s,-s-D$ modulo $A$. [wrap_options](paired.py) groups exactly these residues. All roots are rounded up to a multiple of $2^{-20}$ with integer square roots.

Given all the high inputs, take a union over possible wraps at every vertex. On each choice drop the constraints that the low inputs realize these wraps. Use the mixed comparison on the independent low inputs. The resulting upper bound is $\prod_T C(z_T)$. At $r=2$ split the four vertices into two disjoint pairs. At $r=3$ use the basepoint and three singletons, and their four complementary vertices. In each part the $z_T$ are independent uniform modulo $A$. Indeed the singleton differences recover the steps, and the complementary set has the opposite steps. For pairs, a step present in exactly one vertex and the common basepoint suffice. Cauchy–Schwarz across the two parts now gives
$$
 \mathbb E_a M_r(G)\le
 \min\left(1,(Q/q)^{r+1}
          \left(A^{-1}\sum_{z=0}^{A-1} C(z)^2\right)^{2^{r-1}}\right).
$$

Finally [estimate](paired.py) averages the pointwise comparison over the two lists. Each positive pair $u,v$ occurs $4(128-u)(128-v)$ times among $128^4$ ordered draws. The [resulting fractions](paired.log) are below $0.049$ and $0.041$, respectively. The [target count](README.md#why-the-two-halves-can-be-kept-together) uses the fractions without decimal rounding.
