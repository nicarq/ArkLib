# Separating the shared setup from compression at L2

Private research draft, 15 December 2026. The question is whether the low-digit argument for the selected L3 response survives the shared setup of the [pinned 30-variable fp32 dense schedule](../witness/input/fp32_dense.aks). The result below gives sufficient conditions and an exact way to verify the separation on some individual histories. The full completeness claim for arbitrary honest roots remains open. All changes are in the analysis. No prover, nonce rule, public parameter, cap or proof byte changes.

## Results

* An exact finite counting identity allows replacing the L2 outer image by an independent uniform value in a specified joint law. It applies even if the next matrix product has a different rank for each value of the outer image. [Lean proof](Decouple.lean).
* Two ranges of the actual setup give a sufficient condition for the identity. Under the earlier fresh-T2 hypothesis and the dimension tests below, failure of the two ranges costs less than $2^{-253}$ in the uniform setup experiment. The test does not ask for the 256 outer-image scalars to be fresh after disclosing the whole setup.
* A second projection argument gives the required T3 rank under explicit earlier rank conditions. With the other [selection hypotheses](../selection/transition.md), the joint L4 exhaustion contribution of this dense class remains below $2^{-170}$. This is a bound for the class, with no normalization by its probability.
* A complementary test bypasses the fresh-T2 hypothesis for certain sparse and dependent inputs. Both [saved histories](examples.md) pass it. It allows an arbitrary value of the complete B image, including both stages of its negative-binary compression.

## Data and order

Use the uniform setup experiment before changing measure to the independent ideal scalar law of [the earlier analysis](../extension/notes.md). Write $R=\mathbb F_q[X]/(X^{128}+1)$, $q=2^{32}-99$. Count setup offsets in full polynomials of 128 scalars. Each read refers to the same flat vector $U$. All ranges below are half open.

| Map at L2 or L3 | Setup indices | Result relevant to S3 |
|---|---|---|
| A2 | $[0,10240)$ as 10 rows of width 1,024 | 300 polynomials before digitization |
| B2 | $[0,4800)$ as two rows of width 2,400 | $Y=(Y_0,Y_1)\in R^2$ |
| D2 | $[0,480)$ as two rows of width 240 | Two opening-image polynomials |
| First F and H | $[0,64)$ as one row | 128 scalars per image |
| Second F and H | First 4,096 scalars, interpreted at degree 64 | 64 scalars per final payload |
| A3 | $[0,4096)$ as eight rows of width 512 | 96 image polynomials |

The private suffix stores the bits of the inputs to the two compression maps. The [map order](../independent/sources/akita-params/src/witness/tail.rs#L442) places F before H within each layer. The first F, first H, second F and second H spans have lengths 64, 64, 32 and 32 polynomials. They occupy columns $[80,144),[144,208),[208,240),[240,272)$ of row 11. First F is the plane-major negative binary encoding of $Y$. Second F is the encoding of its first image. The last transmitted payload needs no further recursive digit segment.

For the general argument freeze an independent tape for earlier coins. Use an adaptive linear observation tree determining S2, the L2 response and opening information, the first 64 setup polynomials, the D2 image and all other necessary offsets. A product with a fixed input is a linear observation. Any transformations of revealed answers are permitted. A leaf is an affine space only if every setup-dependent decision so far is determined by the observed answers. The tree is an analytical exposure order. It must accurately reproduce the honest experiment including selection, or bound the desired event by dropping other restrictions. In particular the order does not license arbitrary conditioning on future successful openings. The assumption of fresh independent oracle answers matters here.

In the dense argument require that designated T2 outputs are uniform conditional on these earlier observations and the other T2 outputs. This can be tested by rank increment of the corresponding linear maps. We give a version using 256 such polynomials and a version using all 300. For the first, the selected polynomials are indices $[34,290)$ in block-major, A-row-minor order. Write $d[0],\ldots,d[2047]$ for their eight balanced base-16 digit planes in order. After fixing the other outputs the full B input $v$ satisfies $v[272+p]=d[p]$. The physical input to A3 has rows
$$
 S_{3,i}[j]=\psi(d[512(i-7)+j]),\qquad 7\le i\le10.
$$
Here $\psi$ is the trace packing. Rows 0 through 5 hold response digits. Row 6 holds partial openings and the beginning of T2. Row 11 holds the last 80 T2 digit polynomials, the compression suffix and padding. These addresses follow from the [T ordering](../independent/sources/akita-params/src/witness.rs#L337), [paper Appendix L.1](../refs/akita.pdf#page=173) and [checked geometry](geometry.py).

## What can be resampled exactly

After fixing all T2 outputs, write the remaining setup as $U=u_0+x$ with $x$ uniform in a finite vector space $K$. Let $B(U)$ be the B image with those digits, and let
$$
  A_y(U)=A_3(U) S_3(y)^\top .
$$
For fixed $y$, all inputs to the product are known, including the possibly nonlinear compression of $y$, because the F/H setup prefix and D image have been fixed. Each $A_y$ is affine in $x$.

Assume that for each $y$ and each desired increment $t\in R^2$ there is a direction in $K$ that adds $t$ to $B$ and leaves the fixed map $A_y$ unchanged. In linear algebra terms, $B$ maps $K\cap\ker A_y$ onto $R^2$, using the linear parts. Then
$$
(B(U),A_{B(U)}(U))\ \overset{\rm law}=\ (Y',A_{Y'}(U)),\qquad
   Y'\text{ independent and uniform on }R^2.
$$
For fixed $y$ and any function $f$, translate the slice $B(U)=y$ to $B(U)=v$ using the direction for $v-y$. This is a bijection preserving $f(y,A_y(U))$. Average over $v$ and sum over $y$. No comparison between the ranks of $A_y$ and $A_v$ occurs. In particular the proof does not require the *adaptive* map $A_{B(U)}(U)$ to stay unchanged while translating. The exact summation is [AkitaCompression.translatedOutput](Decouple.lean).

The replacement preserves the pair displayed above. It also preserves functions of this pair and of already fixed data. It does not preserve the pair together with every other unobserved setup entry. Any later dependency on additional setup values must either be included in the preserved map or bounded uniformly. For the L4 application, later compression contributes a deterministic energy upper bound and the remaining energy conditions can be dropped as indicators when bounding the large-energy event.

## Why the two setup ranges work

The [short-unit calculation](../extension/notes.md) gives $R\simeq K_+\times K_-$ for two fields of degree 64 over $\mathbb F_q$. All dimension statements here apply separately to **embedded** single-component subspaces. For each sign, an allowed direction has zero in the other component. Knowing just that a projection onto each factor is large would not suffice. If earlier observations are only scalar-linear, a field-linear subspace contained in their kernel is sufficient. Unread whole polynomial coordinates give such subspaces.

In each of these windows and each component assume at least 13 dimensions of allowed perturbations **after** imposing all A2 images and the earlier observations. The spaces must be fixed before varying the reference digits. This holds when the A2 inputs and the earlier observation maps are fixed at the preceding leaf.

| B output | A3 row | Global U indices | Local columns $J$ | B input among $d$ | Those indices modulo 512 |
|---|---:|---|---|---|---|
| 0 | 1 | $[784,1024)$ | $[272,512)$ | $[512,752)$ | $[0,240)$ |
| 1 | 6 | $[3344,3456)$ | $[272,384)$ | $[672,784)$ | $[160,272)$ |

Each window stays within one A2 row and one B row. The A2 images impose at most 30 field equations per component there. In the absence of other constraints, subtracting both those and 12 A3 products leaves at least 198 and 70 dimensions. These spare dimensions are **before** counting any other earlier restrictions. A sufficient coordinate test is 43 whole freely variable columns in each window before A2 is imposed.

Inside a window add the at most 12 homogeneous equations that preserve the A3 products of its row. The compression suffix is absent from $J$ and row 11 is zero there. The coefficients of the four selected rows involve only $d$ at indices modulo 512 in $J$. The B coefficients on this same window involve indices outside $J$. Thus one can choose a nonzero surviving direction by deterministic linear elimination without consulting those B digits. This direction works for every $y$ simultaneously.

Under the comparison law of independent balanced digits, fix the direction and all B digits except one polynomial on a nonzero entry of the direction. Projection to the selected CRT field has scalar rank 64. Multiplication by the nonzero component is invertible. Fix all but 64 pivot coefficients of this polynomial. At most one of their $16^{64}$ assignments gives zero B increment. Thus the chance of a failed component is at most $2^{-256}$. This randomness argument is **before** fixing the T2 values. After fixing them, a nonzero increment is a deterministic certificate. Scaling separate surviving directions in the two components gives all increments for that B row. The two windows do not affect each other's B outputs. Their sets of random digits may overlap, so we use a union bound.

The comparison with independent digits costs $(2^{32}/q)^{32768}<2$ by injectivity. For 300 fresh polynomials use exponent 38,400, also below two in total multiplier. Four tests therefore cost less than $2^{-253}$ altogether. The stronger exact test on a realized leaf simply requires the directions to exist and needs no digit randomness.

## Deriving the T3 rank

Use the preceding replacement first. Discard its exceptional event at its full upper probability. For a nonnegative bad-event estimate on the good leaves one can now extend the independent-$Y'$ reference experiment to all T2 digits. This avoids conditioning the digit distribution on a successful direction test.

For each of the eight A3 rows and each CRT component, use only allowed directions supported in that row. The following tests are sufficient.

1. On columns $[272,512)$, let $W$ be a component subspace of allowed directions after fixing T2. If the first seven S3 rows have rank $e$ on $W$ and $\dim W\ge e+4$, the next four rows add four dimensions except with probability at most $4\cdot2^{-256}$ in the independent digit reference. For the all-300 version start with the first six rows and require $\dim W\ge e+5$. Row 6 on those columns is then also fresh T2. To see the bound, before each fresh row choose a nonzero direction annihilating all preceding rows on $W$. One pivot polynomial in the new row has an invertible trace packing over $\mathbb F_q$ and rank 64 after CRT projection. Apply the same 64-pivot count. The direction is chosen before seeing this row's independent reference digits.
2. Row 11 is identically zero on the preceding columns. On $[80,144)$ require four component dimensions of allowed directions. These columns are precisely the first 64 binary input polynomials of the F chain. Under independent $Y'$ their 8,192 bits compare with independent bits at cost $(2^{32}/q)^{256}<2$. The four independent component functionals on these columns have scalar rank 256, since the packing is invertible and projection is onto the field. At most a $2^{-256}$ fraction of independent bit strings kill all four. Any nonzero response adds one rank to the preceding rows, since row 11 vanishes on their certifying columns.

For full rank require $e=7$ or $6$, respectively. Otherwise each missing component dimension can be charged as 64 lost scalars, using the earlier $3072h$ residual allowance. The row supports are disjoint across A3 rows, and the component subspaces are independently embedded. The linear-algebra step only lower-bounds the rank. It needs no independence between the tests. For the dense 300-polynomial version the union bound on all setup tests is at most
$$
 2(4+16\cdot5+16)2^{-256}<2^{-248}.
$$
The designated version needs at most four fresh rows in the middle term. The tests precede the L3 nonce search. The [previous joint estimate](../selection/transition.md) for $U_{\rm low}+T-3072h>22,000,000$ already charges 4,096 attempts and gives $2^{-206}$ under uniform setup. The sum is below $2^{-205}$. The previous eighth-moment transfer gives less than $2^{-179}$ under the stated independent ideal setup law. Here $U_{\rm low}$ means digit energy, distinct from the setup vector $U$.

Retain the previous four-coordinate challenge test and require $H+P+C+3072h\le2,200,000$. Then the joint contribution of this class to L4 exhaustion is below $2^{-179}+0.971^{4096}<2^{-170}$. The proof removes the earlier separate conditional-uniformity assumptions on the compression suffix and full T3 image **when the new upstream rank tests hold**. It does not bound the probability of the remaining histories.

[conditions.py](conditions.py) constructs a synthetic S2 at the actual dimensions showing that the rank hypotheses can hold together. It has 30 distinct short unit pivots untouched by a pre-read of 64 setup polynomials. All A2 images are then free, the six response rows have distinct pivots, and the windows have spare directions. This verifies feasibility in the intermediate model. No honest root producing that synthetic S2 with the stated observation space has been established.
