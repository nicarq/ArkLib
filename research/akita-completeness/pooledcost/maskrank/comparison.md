# Four outputs on low addresses

We bound each nonconstant character on either 64-word half of any one of the first four images of block 29. The setup, masks, point, candidate and [extension on stopped draws](../box/comparison.md#the-part-depending-on-both-draws) are the same ones as for the [other six images](../jointten/high.md). All native rows are active and the sum of the two rank losses on deleting the first 640 columns is at most two. No lower bound on the early readouts is needed.

## The affine fiber

Use [the six radix-eight response slots](../../reference/model.py#L41) and [the full A0 calculation](../../reference/profiles.cpp#L60). The sparse fixture in [history.hpp](../../moving/history.hpp#L111) supplies the placement and order only. Its example uses radix 128 and omits general quotient values.

Fix the independent earlier coins including a passing L0 proposal. On the original uniform setup U observe $T_0$, then the 6,646 ordinary measurements and 764 binary measurements in [the suffix calculation](../partials/exposure.md#zero-d). Omit the early T1 readings entirely, including when they would vary. These observations fix $S_1$. Every consistent transcript leaves an affine uniform setup fiber, since each step uses linear measurements specified by the preceding answers.

Project the variations onto the first 256 big setup slots, with direction V. The [deletion calculation](../pairgrid/rows.md#how-many-equations-concern-one-target) gives
$$
 \operatorname{codim} V\le 2048+6646+764=9458 .
$$
The projection of the conditional law is uniform on its image. For each of the four targets a let $J_a=64a+[12,22)$ and let $p_a$ be the dimension of the functionals supported on $J_a$ annihilating V. The disjoint supports give $\sum_a p_a\le9458$. Fix one a and write $J,p$ for its set and dimension. The direction W in the [rank calculation](rank.md) is the kernel on V of projection to J, viewed on the 246 remaining slots. Its codimension there is $\operatorname{codim}V-p\le9458-p$ by rank-nullity. These widths and spaces are fixed before the L1 masks.

## Which factors use the masks

Also fix the independent L1 partial-opening point. On target a, the only terms that can vary with the masks in the character are as follows.

* The consistency quotient on offsets $[12,14)$ is determined by $S_1$, the point and masks.
* The ordinary response quotient on offsets $[14,22)$ uses [the high part](rank.md#the-reversed-product) $A_m(U)$ of length 2,047 with a final zero. This is 2,048 words in eight digit planes.

Indeed the full [source order](../../moving/history.hpp#L160) starts this block with twelve big slots of the last T1 digits. Products on those digits, the opening product and both later binary chains use no masks from this draw. The [digit and packing rules](../../law/prefix.hpp#L11) and [row map](../../law/response.hpp#L4) act within the indicated address ranges. In the stopped extension we still compute $A_m$ from the reduced ring response. No overflow in unused digit encodings needs to be tested. Thus even when fixed in m but nonlinear in U, all other factors cancel upon taking a difference at the same U.

## Character cancellation

Use a common indicator I requiring the good label tests in [the mask estimate](masks.md#a-uniform-estimate-for-the-observed-digit-maps), complete prefix intervals in all 42 rows at all t used in the calculation and the [first rank](rank.md#the-first-mask-and-a-second-draw) for all four outputs. These tests on the transcript and m do not inspect any additional U. At a fixed transcript outside the label exclusion, choose t by p. Fix all masks except the first t taps of the 42 rows. Denote this outside information by H. Draw m and n independently conditional on H. For the character value $C(U,m)$, Cauchy–Schwarz over U and H gives
$$
 \left|\mathbb E_{U,m}[I_m C(U,m)]\right|^2
 \le\mathbb E_{U,H}\left|\mathbb E_{m\mid H} I_m C(U,m)\right|^2
 =\mathbb E_{H,m,n} I_m I_n\,\mathbb E_U C(U,m)\overline{C(U,n)} .
$$
All expectations here use the conditional transcript and point. Omitted intervals give zero when their indicator fails. All later restrictions on prefixes can be dropped in nonnegative estimates of failure mass.

For a fixed pair satisfying the rank bounds r and u in [the rank calculation](rank.md#the-first-mask-and-a-second-draw), observe $A_m(U),A_n(U)$. The resulting direction in V is the joint kernel. The space of functionals supported on J which annihilate this kernel has dimension at most
$$
                 p+4094-u.
$$
Indeed restriction to the joint kernel reduces the dimension of the projection to J by the rank of the pair on V minus its rank on W. These two ranks are at most 4,094 and at least u, respectively. This space is fixed before the two answers.

On each such fiber the remaining difference is an additive character of U supported on J. Its mean vanishes unless its functional is in this space. Restrict the space to offsets $[14,22)$. A nonconstant test on one half uses both small components by [the half argument](../fullgroups/products.md#early-t1-readout-in-block-15). Thus pullback by the fixed character multiplier is invertible on each small slot, by the two field components. Undo [the invertible packing](../../law/prefix.hpp#L32) as well. The logical digit difference must then lie in a space of dimension at most $p+4094-u$ known before the answers.

Each digit difference lies in $[-15,15]$. At most $31^{p+4094-u}$ choices of pivot values suffice, and each full difference determines $(A_m-A_n)(U)$ by linear recomposition in F. This last reading has rank at least r already on W. Averaging the list condition **before observing the two answers** costs at most
$$
                 31^{p+4094-u}q^{-r}\le 2^{-70}.
$$
The calculation uses neither uniformity of the digit differences nor independence of the two readings.

## From the pair to the test

Use absolute value at most one on either bad pair event, keeping the first-mask test for the joint-rank estimate. The resulting conditional character bias bound is
$$
      \eta(p)=\sqrt{\mathcal R(t,k-1,2)+\mathcal R(t,s-1,1)+2^{-70}} .
$$
This applies on the raw law with I inside the average. On a transcript failing the label tests the average is zero. The [table](response_rank.log) rounds each bound up. Maximizing the sum over four choices of intervals whose lower endpoints sum to at most 9,458 gives $\sum_a\eta(p_a)\le489252\cdot10^{-12}$. This controls the sum of the four separate character errors at every transcript.

Charge $1-I$ once on a probability bounded by one. Write $\mathcal C$ for the triples $(t,g,a)$ of [the calculation](mask_atoms.py). The [first-passing estimate](../guards.md) gives total selected loss at most
$$
 1.000421\left(
 42\sum_{\mathcal C}(t+1)(t-g)2^{-50}
 +42\sum_t I_t\,2^{-98}
 +4\mathcal R(22,9,1)\right)
 \le 441473\cdot10^{-12}.
$$
All t in the second sum are distinct. These bounds concern the four outputs only. The other prices may drop I when bounding nonnegative tests, so no other comparison requires conditional uniformity after this exclusion.
