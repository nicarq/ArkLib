# Charging the observed joint rank in block 29

Use the [low-address setup fibers](../maskrank/comparison.md#the-affine-fiber) with deletion loss at most four and at most 23 inactive labels. Keep the six [radix-eight slots](../../reference/model.py#L41), the ordinary quotient of the [full response relation](../../reference/profiles.cpp#L60) and the actual candidate, including the [extension on stopped proposals](../box/comparison.md#the-part-depending-on-both-draws). The calculations concern the raw law. Each target $a=0,\ldots,3$ uses $J_a=64a+[12,22)$, consisting of the two consistency slots followed by the eight slots of the high ordinary response quotient.

## Two ranks on the same setup fiber

Fix $T_0$, the 6,646 ordinary observations, the adaptive binary observations and the L1 opening point. Let V be the direction projected to the first 256 big setup entries. For one a let f project V to $J_a$ and p be the codimension of its image. Restrict to changes zero on both $J_a$ and the first 32 entries and let W be this subspace with the frozen positions removed. By the [support calculation](../thirdloss/ranks.md#reducing-the-width-without-revealing-the-low-part-of-u), its codimension d in the remaining coordinates satisfies
$$
                    p+d\le4096+6646+255=10997.
$$
The last 255 need only be included at $a=0$. We may use the same bound for all four. No low entries of U are revealed during this restriction. The remaining equations defining W are known before the L1 masks. The 42 rows and complete labels used in the [mask test](../thirdloss/weighted_list.py) are unchanged.

Apply [Cauchy with a shared suffix](../maskrank/comparison.md#character-cancellation) to a fixed nonconstant character of one 64-word half of target a. The masks m and n differ only at the first 26 taps of the 42 rows. Given these masks, write $A_m,A_n$ for the two length-2,047 readings of the reversed high quotient and set
$$
 Y=A_m-A_n,\quad r=\operatorname{rank}_V Y,\quad
 s=\operatorname{rank}_{V\cap\ker Y} A_m,\quad
 j=\operatorname{rank}_W(Y,A_m).
$$
The rank of the pair on V is **exactly** $r+s$. Observe this pair. On its fiber the character difference is linear in the remaining setup, and vanishes on averaging unless the pullback lies in the annihilator of the projected kernel on $J_a$. The dimension there is
$$
              w=p+r+s-\operatorname{rank}_{\ker f}(Y,A_m)
                 \le p+r+s-j .
$$
This is rank-nullity applied to the two maps in both orders. See [JointWidth.pair and charge](../pool/modules/JointWidth.lean). In particular at small r the dimension charge also falls.

## Paying for the differences

Use both small factors of the fixed half-character to undo multiplication, and undo packing. On the last eight slots the logical digit differences at a hit must lie in a space of dimension at most w, fixed before observing Y and $A_m$. Use w for an upper bound on the number of digit pivots, reducing it to the actual count if needed. The known final zero yields no pivot.

Recomposition of the difference digits fixes Y at cost $q^{-r}$. Conditional on Y, choose s independent scalar readings of $A_m$ by pivots in its linear map. These are uniform on the field grid. Among w pivots at least
$$
                   h=(w-8(2047-s))_+
$$
come from those s words. For these use the [overlap count](../thirdloss/ranks.md#charging-compatible-pairs), since a prescribed digit difference b allows only $16-|b|$ values of the first digit. Summing the joint costs over the pivots gives
$$
               q^{-r}(2^{32}/q)^{2047}\,31^{w-h}16^h .
$$
For the exponent of the two alphabet sizes use the following inequality in thousandths of a bit,
$$
            4955 w-954h \le \frac{8\cdot4955}{9}(p+r+2047-j).
$$
Indeed $9w\le8(p+r+2047-j)+h$ by adding eight copies of the width inequality to $w+8s\le h+8\cdot2047$. This holds even if s is unknown.


## The prefix ranks

At the first mask use the same 22-tap test, requiring $\operatorname{rank}_W A_m\ge u$ with $u=\lceil(10\cdot1696-d)/11\rceil$. It costs $\mathcal R(22,9,1)$ per target. On the 26-tap coupling use
$$
 r\ge \lceil(8\cdot1632-d)/8\rceil,\qquad
 j\ge \max(u,\lceil(7\cdot1632+6u-d)/7\rceil).
$$
The [reversed product](../maskrank/rank.md#the-reversed-product) gives 1,632 dimensions per generator before restriction. Thus failure of the r test on W costs at most $\mathcal R(26,7,2)$, and a passing rank on W also holds on V. For the second estimate fix m with rank $u'\ge u$ on W. Restrict to $W\cap\ker A_m$. There $A_n$ is a prefix difference, so the [linear module test](../thirdloss/ranks.md#testing-two-masks) with seven generators costs $\mathcal R(26,6,1)$. Indeed if $u'$ is below the displayed joint threshold J, then $7(J-u'-1)+d+u'<7\cdot1632$. Otherwise the desired rank is automatic. The three risks average the complete suffix intervals with their original weights.

By [JointWidth.rank](../pool/modules/JointWidth.lean) these inequalities imply
$$
                 31999r-(4955w-954h)\ge400000 .
$$
The [integer check](paired_width.log) gives a minimum above 404 bits in the calculation before the density factor, using the least integer ranks and the displayed bound eliminating s. The factor is below two, so $2^{-399}$ suffices. The same file checks the common label and incomplete interval costs as in [the original calculation](../maskrank/masks.md#forty-two-rows), now using just the three triples above. Selection and the four first-mask tests included, the probability of the common exclusion is at most **.000000441175**.

The raw character bound with the common indicator inside the integral is
$$
    \sqrt{\mathcal R(26,7,2)+\mathcal R(26,6,1)+2^{-399}}
                     \le 25037/10^{12}.
$$
This bound is separate for each half and character. The subsequent [column price](../taper/curve.md) uses only the resulting linear bounds on the Fourier expansion of each test.
