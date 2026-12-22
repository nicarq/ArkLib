# The two partial openings at loss four

Use [the observed order](../partials/exposure.md) and [alignment counts](address_bounds.log) on one raw proposal. Let T be the dual span of the native readings and Z the functionals supported on entries 0–639. In every target band split the 64 entries into offsets $J=[0,28)$ and $K=[28,64)$. Let $x,y$ be the large-field dimensions of the two components of $\pi_K(T\cap Z)$, using the K offsets of all ten bands. Write $\mu=x+y\le4$. These spaces and all choices in the next paragraph depend only on the fixed input.

## Block 14

Choose an aligned active label with a complete interval in one of rows 78–95. Its partial opening occupies two big entries in K. The [missing component argument](../fullgroups/opening.md) needs a missing large component only on the first of these entries in each retained target. It therefore suffices to kill that component of the joint projection onto the K offsets of the retained bands. For a relation supported on those bands the discarded K coordinates automatically vanish.

* At $\mu\le2$ omit one target on which restriction kills the smaller component when set to zero. This is possible because that component has dimension at most one. If it is zero take the first target. Use the joint nine-target comparison and the [single projector](../partials/price.md#a-single-position-under-the-projector-estimate) at width 2,048 for the omitted target on its own. Indeed the K part of the full supported space has at most this dimension.
* At $\mu\ge3$, if projection onto the K entries of one band has total large-field rank at least three, omit it. The kernel now has total rank at most one, so one component vanishes and the other nine targets have the same joint comparison. Charge this omitted target with [its four partners](../overlap/price.md#the-new-column-payments). It has three whole partners and one response partner in block 7 or 8.
* Otherwise each K band has scalar projected dimension at most 2,048. Omit two targets, choosing them to kill the smaller component. This component has dimension at most two, and some band is nonzero on each successive nonzero kernel. Complete the pair arbitrarily if needed. Price the other eight jointly and the two omissions by their individual projectors.

The same row and point suffice in all the separate tests. The last-component list and exceptional set are common to every retained target. No claim of independence between omitted and retained images enters the sum of their centered prices.

## Block 15

Use [the same three possibilities](../thirdloss/openings.md#block-15-with-positive-early-rank) for the early readout rank d. At $d\ge2048$ joint uniformity in each half costs at most $2^{8192}10q^{128}16^{10997+d}q^{-d}<2^{-1000}$ for the failure. At $d=1024$ keep the previous test at widths 4,800 and 7,000. The total before the binary charge is at most $10742+1024=11766<4800+7000$, so at most one omission is needed.

When $d=0$, let H be the full observation dual before sampling the opening point, as in the [zero-rank calculation](../thirdloss/openings.md#block-15-with-zero-early-rank). For target a let $p_a$ be the dimension of its space of functionals in H supported entirely on J in that band. Its K contribution at a fixed character is known, so a hit on the J part lies in one affine translate of that space. The K projection on $T\cap Z$ removes $1024\mu$ dimensions. Thus
$$
        \sum_a p_a\le 4096-1024\mu+6646+764=11506-1024\mu .
$$
Keep 11,506 through $\mu=2$ and 8,434 otherwise. For every target use the same row between 96 and 108 with a complete aligned label. The [count](address_bounds.log) allows all 23 missing labels to lie in these rows.

## Limiting the length of the digit vector

Use the [actual partial opening phase](../partials/phase.md) of the chosen row with common exception C, before any mask or point selection. Denote by l its $n=4096$ logical digits. On the original measure remove also
$$
                    \|l\|^2>25 n .
$$
To bound this event take the twelfth moment of $D=\sum_i(l_i^2-21.5)$. On the independent digit grid compute it by twelve doublings of the exact one-digit moments. The constant Fourier term is at most that value times $(2^{32}/q)^{512}$ by nonnegativity. For the nonconstant part use the [linear digit spectra](../partials/spectrum.md). At $X_i=(2l_i+1)/\sqrt{85}$ the average squared Fourier norm is at most 1,507, so the average Fourier norm is at most 39. From
$$
  l_i^2-21.5=(85/4)(X_i^2-1)-(\sqrt{85}/2)X_i
$$
we obtain $\|\widehat D\|_1\le33000n$. The twelfth power has Fourier norm at most $(33000n)^{12}$ and support on at most twelve times. Its coefficients are fixed before setup. Hence the [fixed frequency estimate](../partials/phase.md#a-stronger-estimate-for-a-fixed-frequency), integrated with $1_{C^c}$, costs at most $(33000n)^{12}(3Q^{-3/2}+6\cdot2^{-105}/Q)$ for $Q=q^4$. Divide by $(3.5n)^{12}$ and apply the earlier selection factor. [The exact calculation](digit_norm.log) gives at most **.000000002147** for the new exclusion, paid once.
