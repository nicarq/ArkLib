# Two digit carries with a common phase

Keep the notation and digit convention of the [single-pair argument](../deficient/endpoint.md#a-single-pair-of-field-words). For any nonzero scalar $c$ and any fixed octet $b$,
$$
 \mathbb E_a A_c(a,b)^{16}\ \le\ (19/25)^8,\qquad
 A_c(a,b)=\max_{r,t}\left|\mathbb E_x h_a(x) h_b(cx+r)\psi(tx)\right|.
$$
Here $a$ is uniform on eight field elements, $Q=2^{32}$ and $q=Q-99$. Use the standard character, absorbing any nonzero scale in the octets and modulation. The tensor comparison there with eight copies of $f\otimes\bar f$ gives
$$
 (\mathbb E_a A_c(a,b)^{16})^2\le\mathbb E_{a,a'} A_1(a,-a')^{16}.
$$
We bound the sixteenth norm on the right by $19/25$. In this slope-one calculation write $b$ for $-a'$, independent of $a$.

## The two paths inside one block

Fix a frequency $t$ and use $\theta_j=a_j+b_j+16^jt$ with signed representatives. These variables are independent uniform and independent of $b$. For $x=\pi|\theta|/q$ put
$$
 d_l(x)=|\sin(lx)|/(16\sin x),\qquad \rho(x)=\max_{0\le l\le16}(d_l(x)+d_{16-l}(x)).
$$
Use $d_l(0)=l/16$. Call $x\le\pi/16$ near. There $\rho(x)=2d_8(x)$ by concavity. It decreases since it is a sum of centered cosines with nonnegative arguments below $\pi$. In particular $\rho(x)\ge1/(8\sin(\pi/16))\ge5/8$.

For $j=0,2,4$, let $x,y$ be the angles at $j,j+1$. Bound the sum over **outgoing** carries of the absolute normalized two-digit sums, uniformly in the incoming carry and in both digits of the addend. The separate bound $\rho(x)\rho(y)$ always works. When both angles are near we keep the relative phase of the two paths that end at the same carry.

At the low digit the paths with internal carry zero and one have input intervals $[0,l)$ and $[l,16)$ with normalized magnitudes $p=d_l(x), w=d_{16-l}(x)$. At the high digit write $u_h,v_h$ for the corresponding magnitudes for final carry $h\in\{0,1\}$. Their intervals differ in length by one, so $|u_h-v_h|\le1/16$. Set $U=\sum u_h,V=\sum v_h$, both at most $\rho(y)$.

For any nonempty pair of paths the two low interval centers differ by 8. The high centers differ by $-1/2$ for either final carry. The centered geometric sums are nonnegative on the near range. The change in output digit offsets is $(-16,1)$. Thus for both final carries the relative phase is the same
$$
 z=\exp\left(\frac{2\pi i}q\left(b_{j+1}-16 b_j+8\theta_j-\theta_{j+1}/2\right)\right).
$$
The half angle uses ordinary division on the signed representative. Empty paths have zero magnitude. Conditional on all the $\theta$'s, the three $z$'s are independent rotated uniform $q$-th roots. In particular their rotations need no dependence on the addend or carry.

Write $D=p+w-|p+wz|$. Using triangle inequality on the unmatched part of each path gives
$$
 \sum_h |p u_h+z w v_h|
 \le p U+w V-D\sum_h\min(u_h,v_h)
 \le \rho(y)|p+wz|+D/16 .
$$
Indeed $\sum_h\min(u_h,v_h)\ge(U+V)/2-1/16$ and $D\le2\min(p,w)$. By the lower bound on $\rho(y)$ we can use the envelope $\rho(y)E(x,z)$, with
$$
 E(x,z)=\min\left(1,\ \max_l\frac{9\sqrt{p^2+w^2+2pw\max(0,\Re z)}+p+w}{10}\right).
$$
This is uniform over both branches of the representative addition. Capping at one is valid because $\rho(x)\le1$.

## Sixteenth moments

Use the near envelope for two near angles and the separate bound otherwise. Denote this block bound by $B$. Each block sum is normalized by 256. Bounding the row sums of absolute values of the three carry matrices bounds their product by $B_0 B_2 B_4$. The [last two digits](../deficient/endpoint.md#a-uniform-bound-on-shifts-of-slope-one) still use the two different incoming carries and addends $r,r+99$ jointly. Hence the original absolute slope-one mean is at most
$$
 (Q/q) B_0 B_2 B_4(\rho_6\rho_7+2/256)+198/q.
$$
The top bound applies after taking the largest incoming row separately on each branch. For fixed $t$ the three blocks and two top angles are independent. No shift $r$ occurs in the bound.

Let $g=[X^{56}]\,(1+X+\cdots+X^7)^{16}/8^{16}$. Orthogonality bounds $\mathbb E[1_{\rm near}\rho(x)^{16}]$ by $g$, using the full normalized sum of eight characters. Let $f$ bound $\mathbb E[1_{\rm far}\rho(x)^{16}]$ and $u$ bound $\mathbb E[1_{\rm near} E(x,z)^{16}]$ uniformly in the rotations. Thus
$$
 \mathbb E B^{16}\le gu+(2g+f)f=:v .
$$
Take the norm of the maximum over $t$ using $q^{1/16}<4$ on the product term only. Minkowski's inequality gives
$$
 \|A_1\|_{16}\le (Q/q)\,4v^{3/16}\big((g+f)^{1/8}+2/256\big)+198/q
 <0.759721<19/25 .
$$

[The exact calculation](blocks.py) gives the [rounded bounds](blocks.log). For the far range use $\rho(x)\le1/(8\sin x)$ on cells of width $\pi/1024$ and evaluate at left endpoints. For the near range use 512 cells of width $\pi/(16\cdot512)$ for $x$ and 128 of width $\pi/128$ for $|\arg z|$. Each absolute angle interval of width $h$ has probability at most $2h/\pi+2/q$ for $x$ or $h/\pi+2/q$ for $|\arg z|$, even after the fixed rotation. Each $d_l$ in the near range is a sum of centered cosines divided by 16. They decrease on each cell. The envelope increases with these magnitudes and the nonnegative cosine bound. Use the left endpoints again. The cosine Taylor polynomial through degree 20 bounds from above, and sine through degree 15 from below, with the rational lower bound on $\pi$ checked by Machin's identity and alternating sums. All grid rounding is outwards.

[Direct sums](controls.py) traverse all 256 input pairs for each addend and both incoming carries at boundary and sampled angles. They check the common phase and both bounds, and compute the central coefficient by convolution.
