# Counting digit pairs for the low addresses of block 29

Fix the earlier coins, a passing L0 proposal and the actual [pre-mask observations](../maskrank/comparison.md#the-affine-fiber). The deletion loss $\tau$ is at most three and at most 23 native labels are inactive. Work on the **raw** law. Keep every ordinary and adaptive binary observation, on the common tape U, without any early T1 product.

## Reducing the width without revealing the low part of U

Project the conditional variations onto the first 256 big entries and call the direction V. Let L be the dual in these entries just after $T_0$ and the ordinary observations, before the binary ones. Its dimension is at most
$$
       D=3072+6646=9718 .
$$
This follows from [the deletion formula](../pairgrid/rows.md#how-many-equations-concern-one-target). The binary functionals are supported in $S=[0,32)$. Thus $V^\perp$ is L plus their actual span. The direction and all spaces here are known at the transcript before drawing L1 masks. Write $Z_J$ for the functionals supported on J.

For $a=0,1,2,3$ set $J_a=64a+[12,22)$ and $p_a=\dim(V^\perp\cap Z_{J_a})$. For $a>0$ any such functional lifts to $L\cap Z_{S\cup J_a}$ with the same projection on $J_a$. Take these lifts for a basis at each a. They are independent together with a basis of $L\cap Z_S$ by projecting onto each higher band in turn. For $a=0$, only the [first product on the B0 bits](../../fifteen/argument.md#exposing-just-the-data-needed-by-this-block) contributes to $J_0$ among the binary measurements. It reads at most 255 scalars. The other three use at most four big entries. This gives
$$
 p_0\le \dim(L\cap Z_S)+255,\qquad
 \sum_a p_a\le9973 .
$$

For the simultaneous **rank test** on a given target restrict to variations in V zero on $S\cup J_a$, viewed only on the remaining addresses. Call this subspace W. Its codimension in those remaining addresses is the dimension of the projection of L there, since the binary functionals restrict to zero. Thus the codimension is at most
$$
 d=D_a-p_a,\qquad D_0=9973,\quad D_1=D_2=D_3=9718 .
$$
The discarded subspace of L has dimension at least $p_a$ on a higher band and at least $p_0-255$ at zero. We still average the character over V. Actually observing the first 32 entries at this step would remove the needed cancellation at target zero.

Use [the label count](weighted_list.log) with the union of S and all four $J_a$ excluded. Each of the 43 rows 66–108 has at least thirteen usable complete labels. Killing two such rows requires 26 deletions. Fix 42 surviving rows and one active label per row from the request. The same labels work for all four rank tests. Only their eleven actual slots enter [the product comparison](../maskrank/slots.md).

## Testing two masks

Use the [reversed high quotient](../maskrank/rank.md#the-reversed-product) $A_m$ with 2,047 scalar outputs, and the module map B on the retained addresses. All 42 rows can be varied on the first t taps. Let $\ell=2048-16t$. Use
$$
 r_1=\lceil (10(2048-16\cdot22)-d)/11\rceil,\qquad
 R=\lceil(9\ell-d)/9\rceil,\qquad
 J=\max(r_1,\lceil(8\ell+7r_1-d)/8\rceil).
$$

Keep the [common indicator](../maskrank/comparison.md#character-cancellation), with the row choices here, lengths 22–29 and parameters in [weighted_list.py](weighted_list.py). The common first test $\operatorname{rank}(A_m|_W)\ge r_1$ uses 22 taps in the original coset argument, costing at most $\mathcal R(22,9,1)$ per target. The second mask n in the Cauchy estimate shares the outside information of m at the length t prescribed by $p_a$. The first rank and the chosen t can refer to different lengths. The rank concerns the same full linear map.

* Failure of rank R for $(A_m-A_n)|_W$ costs $\mathcal R(t,8,2)$. The module of bad differences is fixed before both draws.
* For m of rank $h\ge r_1$ on W, failure of joint rank J on W costs $\mathcal R(t,7,1)$. Indeed restrict to $W\cap\ker A_m$, of codimension at most $d+h$. There $A_n$ equals the **prefix difference** $A_n-A_m$. When $h<J$, [the inequality](../pool/modules/DigitOverlap.lean) $8(J-h-1)+d+h<8\ell$ permits the linear difference test with eight generators. Its bad prefixes for n therefore lie in one translate of a module with at most seven generators. This translate can depend on m. Average over the original suffix weights as in [the 42-row estimate](../maskrank/masks.md#forty-two-rows). At $h\ge J$ there is nothing to charge.

## Charging compatible pairs

For a fixed pair with these ranks, take the same character on either 64-word half of the target. [Canceling the other terms](../maskrank/comparison.md#character-cancellation) and averaging over the joint kernel forces the digit difference l of the high quotients into a space of dimension
$$
                  w\le M=p_a+4094-J .
$$
This space is fixed before seeing their values. The pullback on offsets 14–21 is invertible because a half character has both components. Discard the known zero at the last coefficient on recomposition. Its two equal sets of digits have zero difference. The remaining $8\cdot2047$ coordinates are integers in $[-15,15]$. Select w scalar pivots determining l.

Write $Y=A_m-A_n$ for the difference reading. On V it has some rank $r\ge R$. The rank of the pair $(Y,A_m)$ on V is at least J, since its restriction to W already has that rank. Consequently given Y, some $s=(J-r)_+$ coordinates of $A_m$ are independent uniform field values. Choose the coordinates by the linear part alone. Recomposition of a proposed l fixes Y at cost at most $q^{-r}$. On the s selected words, each further digit constraint $l_i=b$ allows at most $16-|b|$ choices of the first digit. This just counts pairs in the alphabet $[-8,7]$. The digit decomposition is injective, so these tests together cost at most
$$
            (2^{32}/q)^s\prod_i(1-|l_i|/16)
$$
on the conditional law, with i over these $8s$ digits. This upper bound allows every one of the $16^8$ possible encodings of a single word.

Keep only the factors on pivot digits among them. There are at least $P=(w-8(2047-s))_+$ such pivots. For those digits use $\sum_{b=-15}^{15}(1-|b|/16)=16$. The other digits used as pivots cost 31 each. Summing before either answer is observed bounds the hit mass by
$$
          q^{-r}(2^{32}/q)^{2047}31^{w-P}16^P .
$$
[DigitOverlap.weighted](../pool/modules/DigitOverlap.lean) checks this product summation under the per-list bound. Impossible assignments count zero.

The exponent before the density factor, in thousandths of a bit, is at least
$$
           31999r-4955w+954P .
$$
It increases with r and decreases with w, including when a positive part changes branch. Use $r=R$, $w=M$. [The exhaustive table](weighted_list.log) checks the rank inequalities and margins at all 19,693 local widths. The least margin is 72.818 bits. The density is below two, so $2^{-68}$ suffices.

Use the Cauchy estimate with these three costs. On each transcript the absolute nonconstant character mean, with the common indicator inside, is at most
$$
 \sqrt{\mathcal R(t,8,2)+\mathcal R(t,7,1)+2^{-68}}.
$$
The [common exception formula](../maskrank/comparison.md#from-the-pair-to-the-test) now uses (22,9,1) and both triples for each length 23 through 29. Including the incomplete suffix intervals and four first-rank tests costs at most **441399 trillionths** after selection. This estimate uses the original colex order and no independence between targets.
