# Finite digit counts for the group test

Use the uniform affine fibers and Gowers product estimate of `residualrank/cubes.md` at bb6b6699e62c8eff258f879c5868e3b03209b3de. Write $Q=2^{32}$, $q=Q-99$. For one scalar word and order $d$, let $B_d$ bound the mean of $M_d$ over a uniform coefficient octet. By digit orthogonality this mean equals the probability that all eight ordinary hexadecimal digits of $99+x$ have zero alternating sum on a random affine $d$-cube in $\mathbb F_q$. Digit differences are small enough that equality in the field is equality in the integers.

## Order three

Use the four independent canonical representatives $a,b,c,e$ at the origin and singleton vertices. These are uniform in $[99,Q)$. Their three pair vertices have representatives
$$
 b+c-a-w_1q,\qquad b+e-a-w_2q,\qquad c+e-a-w_3q,
$$
where $w_i\in\{-1,0,1\}$. The origin plus the three pair vertices minus the three singleton vertices must give the last vertex digit by digit. In particular every resulting digit lies in $[0,15]$.

For each of 27 vectors $w$ start the three carries at $99w$. For each of eight places, read any four independent input digits in $[0,15]$. Add each carry to the corresponding pair expression and divide by 16 with remainders $h,l,m$. Use the three quotients as the next carries. Retain this step precisely when $0\le a-b-c-e+h+l+m<16$, where the four letters here denote current input digits. Require the final carries to equal $w$. The output pair words consequently equal the displayed expressions because $99w-Qw=-qw$.

The recurrence counts every successful cube and also permits some invalid representatives below 99. With denominator $q^4$, [cube_three.py](cube_three.py) gives
$$
 B_3=4310388124879127346294362976003323888/q^4<2^{-6.3}.
$$
[controls.py](controls.py) checks this integer and the direct count at several small radices. The transfer count is exact without the 99 gap.

## Orders four and five

Let $p_d$ be the one-digit probability from `residualrank/cubes.md`. The same proof by reflection covers any fixed carry at each vertex. Pad each input to a uniform word in $[0,Q)$ at cost $(Q/q)^{d+1}$. Split the inputs as $x_i=Bv_i+t_i$, $B=16^3$, $A=Q/B$. For each vertex include index zero and write the sum of the $v_i$ as $Aw+r$, $0\le r<A$. The canonical vertex word equals
$$
 Br+\sum_i t_i+99(1+w)
$$
whenever this expression is below $Q$. Indeed it is at least 99 and agrees with $99+\sum_i x_i$ modulo $q$. The low part contributes a carry at most
$$
 D=\left\lfloor(d+1)(B+98)/B\right\rfloor.
$$
All exceptions require $r\ge A-D$ for some vertex, at cost at most $2^dD/A$. Given all $v_i$, the three low positions in these expressions pass with probability at most $p_d^3$, by exposing low digits in increasing order with fixed offsets.

For the high positions compare with the leading $u$ digits of $r$ in its five-digit representation. At a first mismatch at depth $j$ the residue of $r$ modulo $A/16^j$ is within the last $D$ positions. The union over vertices costs at most $2^dD16^j/A$. The event depends only on corresponding residues of the $v_i$. Given these residues, the previous $j-1$ high digits pass with probability at most $p_d^{j-1}$, by the same digit argument. Each such event and every ideal high digit depends only on the $v_i$. Thus the bound $p_d^3$ for the low digits applies before integration. This proves
$$
 B_d=(Q/q)^{d+1}\left[\frac{2^dD}{A}+p_d^3
 \left(p_d^u+\frac{2^dD}{A}\sum_{j=1}^u p_d^{j-1}16^j\right)\right].
$$
Use $u=3$ for $d=4$ and $u=2$ for $d=5$. [cube_bound.py](cube_bound.py) computes these bounds with rational arithmetic.

## Choosing a target

Fix the physical output and one character. The product argument in `residualrank/cubes.md` gives $|b|^{2^d}\le\prod_j M_d(h_{a_j})$ for a specified target of $N$ scalar words. Under the original tape the coefficients are independent within each logical side. For any fixed target, Cauchy–Schwarz across the two sides bounds the mean of the square root of this product by $B_d^{N/2}$. This also holds if only one side is used. If a test can select one of $L$ fixed targets, include its indicator in $|b|$, sum the upper bounds for $|b|^{2^{d-1}}$ and apply Jensen. The mean absolute bias is at most
$$
 (L B_d^{N/2})^{1/2^{d-1}}.
$$
The offsets, directions, sections and group assignments cost no labels. If they depend on the observed tape, the bound reads only the selected target coefficients. The final mean uses the original tape, with no conditioning on reaching the next level.
