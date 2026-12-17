# One complete row after compression and reuse of the setup

Private research note, 15 December 2026. The [30-variable fp32 dense schedule](../witness/input/fp32_dense.aks) stays at [73,231 bytes](../refs.md). There is no change in the proof, setup, sampling rules or verifier. Number everything from zero. L0 is the root.

## Claim and scope

The [earlier result](../joint/rows.md) gave a marginal law for T2 images 160 through 229. The 64 images **162 through 225** fill the 512 positions of S3 row 9 exactly. For the explicit family below we can now use that row while treating **all eleven other rows** as offsets in the [single-input calculation](../rank/argument.md). This is a comparison of joint measures. At a fixed public setup the witness can be completely determined.

Use the [one-draw experiment](../carry/argument.md), with a fixed honest root independent of setup, a single group, one chunk, direct folds, fresh ideal coins at distinct addresses and the ordinary point specified below. Start with independent uniform setup scalars in $\mathbb F_q$, $q=2^{32}-99$, addressed from one flat tape. All repeated reads return the same value. The conclusion for the actual early selection rule in the independent ideal scalar model uses the earlier likelihood and nonce bounds. Use of a deterministic seed in production does not by itself imply this probabilistic model.

* The 70 images are jointly uniform conditional on a specified earlier observation leaf and the other 230 T2 images, except on leaves of uniform mass below $2^{-15862}$.
* After the compression argument below, outside a combined exceptional mass below $2^{-7677}$ at uniform setup, the relevant joint subdistribution is dominated by independent balanced digits for row 9 and independent labels specifying the offsets. Domination costs $(2^{32}/q)^{8192}<2$. The claim is before normalization or postselection. It also allows a particular joint replacement involving the next products.
* In the ideal scalar model the joint probability that an L3 response is selected and its weighted low base-32 plane energy $U$ exceeds 16,000,000 is below $2^{-182}$. At 15,700,000 the bound is $2^{-174}$. These include the rank exceptions and a union over 4,096 L3 attempts. They use the [earlier band proof](../rank/bands.md) and do not require a histogram bound.

These are energy tails. They do not bound L3 or L4 exhaustion for this family. The [dense two-input argument](../rank/argument.md) requires more than one row. There is no argument here that all honest roots supply even one such row. The all-zero root, for example, has identically zero T2 and needs a different proof.

## Placement

Each $R_d$ is $\mathbb F_q[X]/(X^d+1)$. Count witness and tape addresses in $R_{128}$ units unless indicated. The [T index](../independent/sources/akita-params/src/witness.rs#L337) is block first, then A row, subcolumn, plane. At L2 the source and outer ring dimensions agree. Z2 and E2 take $1024\cdot3+30\cdot8=3312$ positions. Image $i$ contributes positions $3312+8i+d$, $0\le d<8$, divided by 512 into a row and column.

| T2 range, inclusive | S3 row | S3 columns, inclusive |
|---|---:|---|
| 160–161 | 8 | 496–511 |
| 162–225 | 9 | 0–511 |
| 226–229 | 10 | 0–31 |

All seven consecutive runs of 64 cover the columns modulo 512. Only one occupies a single row. We retain the other six images in the labels. Even the complete 70 give two planes at only 48 positions and one everywhere else. [Checked layout](layout.py) and [coordinate lists](bounds.json).

## Honest inputs

Use the zero ordinary opening point. For each $4\le r\le59$, set $k=43r$. At position $\lfloor k/5\rfloor$, coefficient zero of root block $b_r$, put the scalar $\pm128^{k\bmod5}$. All remaining entries vanish. Choose signs and blocks before drawing the setup, allowing repetitions of blocks. Require

$$
 256\le b_r<1024,\qquad b_r\bmod128\ge24,\qquad
 120\le(16768+11b_r)\bmod256\le245.
$$

There are **306** eligible blocks in 27 later S1 rows. Taking every $b_r=1000$ gives a root matrix of rank one. In general the occupied rows have disjoint nonempty sets of signed unit entries, so both component ranks equal the number of distinct assigned blocks. Every rank from 1 to 56 occurs. This is a sufficient support condition on the [earlier family](../joint/rows.md). It does not say that an arbitrary rank-one matrix has the needed law.

All assigned positions are distinct, positive and fit the [source layout](../independent/sources/akita-params/src/witness.rs#L363). Every E0 partial vanishes by [equation (57)](../refs/akita.pdf#page=41) since the point selects position zero. A root position uses just one base-128 digit. Z0 at column $k$ is the corresponding signed embedded challenge, a unit by the [short-unit proof](../extension/notes.md) or the same norm argument at degree 2,048. Its entries fit the bottom base-8 plane. Thus S1 rows 4 through 59 each contain one unit in column $2r$, since $6k=256r+2r$. The T0 segment starts at big slot 16,768 and occupies eleven big slots per block. The block restriction keeps every nonzero segment in columns 120 through 255 without crossing a row boundary. The suffix is in row 109, columns 128 through 194. All other rows outside 4 through 59 and the indicated later rows are zero.

## Observation order

A big slot $U_h$ contains 2,048 setup scalars, or 16 consecutive small slots. Every matrix reads a prefix in [row-major order, equation (35)](../refs/akita.pdf#page=32). Use [equations (43)–(46)](../refs/akita.pdf#page=35) for the sliced outer images and compression. Fix the independent coins for the one-draw analysis. The construction uses linear observations with coefficients determined by previous answers. Each leaf is an affine space with its uniform measure. We never condition on an arbitrary full transcript. Extend local calculations by deterministic values on an invalid input if needed and drop the corresponding failure gates in upper bounds.

1. Reveal $U_0,\ldots,U_{31}$ and all $U_h$ for $h\in P=\{2r\}$ or $h\in I=\{43r\}$. This fixes the raw T0 images, A0 products, the zero opening path, Z0 and E0. Observe all eight formal B0 products (up to $8\cdot512$ scalars). Each active block uses only big slots starting at $11(b_r\bmod128)\ge264$. The first F0 map reads at most 32 big slots, from $8\cdot256\cdot32$ bits. The second reads two. This fixes all of S1 including quotient rows. H0 has zero input.
2. T1 in rows 4 through 59 is known. Observe T1 on at most $27+1$ later rows. Their entire support avoids $P$. Z1 and E1 are determined by S1 and the coins. Observe the high half of the formal A1 product with Z1, at most 2,048 scalars. Its reduced value is determined by T1 and the challenges by [equation (104)](../refs/akita.pdf#page=54), so this fixes the formal product. Observe four formal B1 products and one formal D1 product, at most 512 scalars each. The two compression ladders read only the already known prefix. The first F1 and H1 maps have widths of 16 and four big slots respectively. All S2 entries are now known.
3. Z2 and E2 follow from S2 and the independent coins, including the direct sum-check endpoint under [equation (66)](../refs/akita.pdf#page=42). D2 and the F2/H2 matrices use at most the first 480 small slots, already fixed. Reduced evaluation has no L2 quotient segment. Expose the A2 products next. The only additional input to assemble S3 is the pair $Y$ of raw B2 products. Write $S_3(y)$ for the assembly at an arbitrary pair $y$. It includes both compression stages.

The tree fixes what the proof needs. Anything further using setup must be handled separately. In particular the setup variables used to bound the probability of a bad leaf below are varied **across** leaves, never claimed fresh inside that leaf.

## Why all 70 survive the earlier data

See the [rank proof](rank.md) for the count, including the dependence of the earlier B1 observations on the same digit stream. The test is that stacking the 70 products on top of the earlier linear constraints and other 230 products adds $70\cdot128$ scalar dimensions. On a passing earlier leaf, a surjective linear map sends uniform measure on each nonempty residual affine space to exact uniform measure. There is no division by the probability of obtaining a particular earlier answer. Put the other six of the 70 into the labels as well.

## Preserving the next products through compression

Now fix all T2 values. Write $A_y=A_3 S_3(y)^\top$ as a function of the tape on this last affine fiber. It is affine for fixed $y$. We construct directions in that fiber which change $Y=B_2\widehat T_2$ arbitrarily and leave each fixed $A_y$ unchanged. It is enough to do this in each B row and each embedded CRT component of $R_{128}=K_+\times K_-$ separately. Each field has scalar degree 64.

| B row | Small slots, half open before exclusions | Surviving big slots | Row 9 digits read by B | Columns read by A3 | Free scalar dimension at least |
|---|---|---|---|---|---:|
| 0 | [1296,1536) | 81,83,…,95 | subset of [0,240) | subset of [272,512) | 2,944 |
| 1 | [4096,4208) | 256,257,259,260,261,262 | subset of [400,512) | none | 4,224 |

Exclude every previously fixed big slot. Neither window reads B0. The first uses odd columns below 120, absent from all S1 rows and Z1. The second starts beyond the A1 matrix. The first can see all B1 and D1 formal constraints, the second sees none. Each window belongs to one A2 output row, costing at most 30 component equations. A3 sees only the first, in one output row, costing at most 12 component equations. Its columns avoid the variable compression suffix in row 11, columns 80 through 271, **for every $y$**. Thus in each embedded component the two lower bounds on remaining scalar dimensions are

$$
 128\cdot64-5\cdot512-30\cdot64-12\cdot64=2944,\qquad
 96\cdot64-30\cdot64=4224.
$$

For a given test the direction space is determined without viewing its own B digits. The earlier homogeneous maps depend on the earlier leaf. The A2 constraints have coefficients S2. A3 reads row 9 only at columns disjoint from these B digits. Its other inputs at those columns are fixed by the labels. This is a test of the linear parts, so the T2 right sides themselves impose no further dependence.

For the failure probability, go back before fixing the 64 selected images. By injective field digitization, 8,192 uniform field scalars compare with independent uniform logical digits in $[-8,7]$ at cost $(2^{32}/q)^{8192}$. Under this comparison fix everything except the digits used in the current test. A nonzero scalar dual $\ell$ of the chosen component annihilates all increments if

$$
 \ell\left(\sum_j w_j\,\pi(\widehat T_{2,j})\right)=0
 \quad\text{for every allowed direction }w.
$$

These equations have scalar rank equal to the dimension $d$ of the direction space. The map from $w$ to the displayed linear functional of the digits is injective. Use one nonzero component of $w$, the surjective CRT projection and the nondegenerate multiplication pairing ([Lean step](Placement.lean)). The space need only be scalar-linear. There are at most $q^{64}$ nonzero duals. Scalar elimination fixes $d$ pivot digits given the others, so the probability is at most $q^{64}16^{-d}$ in the comparison. The two margins are 9,728 and 14,848 bits. Union over four tests with the density factor. Together with the earlier rank exception the [exact sum](certificate.py) is below $2^{-7677}$.

On passing fibers the two windows affect disjoint B outputs. Adding the four embedded increments gives every desired pair. The [finite translation identity](../compression/Decouple.lean) therefore gives

$$
 (Y,A_Y)\ \overset{\rm law}=\ (Y',A_{Y'}),\qquad
 Y'\text{ uniform on } R_{128}^2\text{ independently of the residual tape}.
$$

It holds with the earlier data and all T2 values retained. The joint replacement does not make the realized next products independent of $Y'$. It gives no right to retain arbitrary further functions of the tape. For the low-plane bound discard the next products, replace $Y$, then drop the good-fiber indicator from the positive measure. The remaining labels fix all other S3 rows. Apply the digit comparison once on that branch. No conditioning on successful rank tests or selected nonces enters this step.

## Consequence for the selected response

Use the [one unmixed input plus arbitrary offsets](../rank/small.md) calculation. The fresh challenge multiplying row 9 is independent of the earlier labels in a single trial. The [band estimates](../rank/bands.md) permit arbitrary offsets fixed by those labels and the challenges. They already include a larger digit-density allowance. The exceptional setup term is bounded separately. For the earlier independent scalar model with $\mathbb E L^{10}<64$, Hölder gives at most $2^{-6908}$ for the exceptional mass before early selection. Charge this once, since the rank tests precede the L3 trials. Use 1.009 for early selection and 4,096 for the selected L3 tail. The [rational certificate](bounds.json) sums the earlier rounded band bounds with the new exception. The two totals are below 0.568 and 0.537 times their respective announced limits.

This supplies one source of randomness for this family. The next question is the combined energy of the low plane, high plane, T3 images, partial openings and compression at the L4 input. [Previous diagnostics](../rank/review.md) show why a single unrestricted anchor does not yet close that budget. A second independent anchor or a sharper single-input concentration argument would help. A separate proof is needed for roots whose inputs do not have the prescribed positions.
