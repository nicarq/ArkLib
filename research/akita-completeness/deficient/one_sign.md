# A T0 image with only one random component

Suppose a degree-2,048 T0 image has one fixed component and one independent uniform component, over the two large fields of `carry/argument.md`. Split its 2,048 words into eight native groups of 256 and write their eleven consecutive balanced base-eight planes as in `law/prefix.hpp`. Regroup the resulting 88 planes into eleven slots, each containing eight planes. Project each slot on either one of the two large signs, chosen the same for all eleven. For **any fixed nonzero linear combination over that field** of these projected slots and any prescribed value, the hit probability is below $2^{-137}$. The bound is uniform in the fixed component, the two signs, the linear combination and the prescribed value.

The probability bound is for a given equation. For instance, given the full earlier images in a subset S of rows, a new row can have $\Delta_s$ independent additional images on sign s. Choose such a basis before reading their values. Their projections on sign s are jointly uniform, even after fixing the entire opposite component. For any known candidate space for that row on *either* sign, its projection onto the positions of these chosen images must be onto, up to this exception. A deficient projection yields a fixed linear equation. Hold the other chosen images fixed and apply the result to one with a nonzero coefficient. There is no need to condition the unchosen images. In particular if c pivot positions and m unobserved slots complete the newly touched images as in `six.md`, then
$$
                  \Delta_s\le\lfloor(c+m)/11\rfloor
$$
on **both signs**. For this statement the projected space used to define c must contain all differences of the candidate rows and be known before exposing the new images. A single equation suffices per tested space. In a fixed coordinate projection of $H$ with known zeros, one uses the affine translate with those entries fixed.

## Coordinates of the equation

Write $q=2^{32}-99$. The 1,024 coefficient pairs are $(x,\sigma x+b)$ with independent uniform $x\in\mathbb F_q$, $\sigma^2=-1$ and fixed offsets b. The roles can be interchanged within each pair, changing the slope to its inverse. Use X for the generator of the field on which slots are read, $X^{1024}=\eta$ and $W=X^{256}$. Thus $W^4=\eta$ and $1,W,W^2,W^3$ are linearly independent over the prime field.

Let $\alpha_l$ be the coefficient of slot l. In native group g, scalar index $j<256$, digit r has weight
$$
 X^j\alpha_l W^{11g+r-8l},\qquad l=\lfloor(11g+r)/8\rfloor .
$$
Call the digit active if its weight is nonzero. A run is the consecutive digits of one native group in a single active slot. Opposite groups are $g$ and $g\mathbin{\mathrm{xor}}4$.

If some group has a run of length at least $t+1$ and its opposite has only $t<4$ active digits, record those t digits in the opposite and every digit of the first except $t+1$ consecutive digits of the run, at all 256 positions. Fix the other group pairs. All omitted digits have linearly independent weights by the monomial basis and $W^4=\eta$. The relation recovers them and hence all 256 uniform inputs. Its probability is at most $(8^{10}/q)^{256}<2^{-511}$. The check covers 1,988 nonempty masks this way.

## Four translated inputs

For the other masks use one scalar variable of a native pair. Denote its vector contribution by F(x). Translate centered representatives by $4(8^{11}-1)/7$ to make the digits ordinary digits on a consecutive interval of length q. This only changes additive constants and offsets.

Take adjacent digits r and $r+1$ in one run. Let $v$ be the second weight minus eight times the first. This is nonzero. Fix any prime-field subspace H missing v. We bound the largest mass of a coset of H under F.

Take $h=4\cdot8^r$, $R=2h$, $w=8^l$, $k=\sigma^{-1}w\bmod q$ in $[0,q)$. Consider $x,x+h,x+k,x+h+k$ over the prime field. In the opposite word both translations by k add w. Write $d(z)=2\min(z\bmod R,(-z)\bmod R)/R$. With probability at least
$$
 (1-k/q)d(k)+(k/q)d(k-q)-R/q
$$
the carry at digit r under addition of h differs between x and $x+k$. Indeed the half-interval indicator of the upper half modulo R flips with frequency $d(z)$ under a step z. Split the canonical interval at the wrap of $x+k$. Each part loses at most half a period in count because the flip indicator itself has period $R/2$.

Remove the following possibilities by a union bound.

* Either addition by h wraps modulo q, costing $2h/q$.
* For $r<9$, either addition by h carries beyond digit $r+1$, costing at most $1/8+2h/q$. One addition can only do this on the final h residues modulo $8^{r+2}$. For $r=9$ a nonwrapping addition stays inside the eleven-digit interval.
* Either addition by w wraps or fails to have its usual constant difference on the opposite active digits. If digit l is active, the difference is constant unless it carries into the next digit. Otherwise it is zero unless it reaches the next active digit. Let $z=1/8$ in the first case, $z=8^{l-l'}$ for next active position $l'>l$ in the second, or zero if none remains. The two additions cost at most $2z+4w/q$, including incomplete periods and wraps.

Denote the resulting lower bound by $\delta$. On the event left, the mixed difference of F on the four inputs equals $v$ or $-v$. Therefore not all four outputs belong to the same chosen coset of H. Since the four inputs are each uniform, a union bound gives the coset probability at most $1-\delta/4$. Optimize l separately for each r. The two slopes give equal bounds.

## Combining independent scalar variables

Choose G distinct native pairs. In each choose one of its groups and a single run with at least G usable adjacent-digit choices r in distinct residues modulo four, each with gap at least $\delta_g>0$. There are $256G$ selected independent scalar variables. Each variable in group g has G possible witnesses v with coset bound $p_g=1-\delta_g/4$.

There is a simultaneous independent choice of one witness per variable over the prime field. For any subset of the variables, some group contributes at least a $1/G$ fraction. The witnesses in that group are all independent. They have a common nonzero factor times $X^j W^r$, with distinct j and r modulo four in their respective ranges. Thus their span has dimension at least the size of the subset. The independent-choice induction of `affine/bases.md` applies.

Here is why the point probability of the vector sum is at most $\prod_g p_g^{256}$. Order the selected variables. Start with the independent witnesses. At a step, take H spanned by all differences already selected and all witnesses still to be processed after this step. It misses the current witness by independence. Pair as many of the q possible scalar inputs as possible into disjoint pairs whose outputs have different cosets modulo H. If the largest coset count is M, this makes $\min(\lfloor q/2\rfloor,q-M)$ pairs. Sort by coset and pair the first such number of positions with the last such number in order. The distance is at least M, so the two cosets differ.

Choose a pair with probability $2/q$ each, or a remaining singleton with probability $1/q$ each. For a pair, put its difference in the selected list in place of the witness. For a singleton remove the witness. In both cases independence persists. Defer every fair choice within a selected pair until the end. This procedure reproduces independent uniform inputs because each scalar has its original uniform conditional law and future grouping uses no deferred choices. For the selected sets, the differences are independent. Hence at most one assignment of the deferred bits can give the prescribed sum. Each step contributes in conditional expectation a factor at most
$$
 \max\{ M/q,\lceil q/2\rceil/q\}\le p_g
$$
to two to the negative number of selected pairs. Successive expectations prove the product bound.

The standalone `one_sign.py` checks all 2,047 masks. It uses exact fractions for the choices of l, residue classes of r, runs, orientations and sets of native pairs. Of the remaining 59 masks, four use two pairs, ten use three and 45 use four. The largest bound raised to the 256th power is below $2^{-137}$ as checked in `one_sign.log`.
