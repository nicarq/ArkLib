# Charging the original response

We use [the original $D$](../residualrank/response.md#the-response-multiplier)
and [the two guard comparisons](../signed/README.md#two-charges-and-their-denominators).
The ordinary query and the repeated row are fixed before setup. Work
on the retained prefixes of the original ideal experiment. Assume the
39 whole image group comparisons with the following timing. Before
selection each nonnegative test on a group, restricted to the retained
submeasure, has its stated comparison also at fixed prospective L0
masks. The exceptional masses removed in forming that submeasure need
only hold in the original unconditional law. In particular we never
divide a cost for removing masks by the probability of those masks.

Write T for the raw mask contribution to a column after the binary cap
in [the earlier price calculation](../fiveactive/moments.md),
$$
     T=X+Y+A+B+I+(5/4096)(16Y_H+X_H).
$$
The independent opening O at this prefix is from
[the local projection](moments.md) or the earlier rank test below.
Call its independent-coordinate reference $O_*$. All other columns
retain their previous estimates. The following calculation concerns
the 16 physical columns 96 through 111, all in band one.

## Separating the opening correction

On a passing raw draw use the same upper comparison by the positive
fourth power, then the full fourth power. Removing negative centered
contributions from constant-zero coordinates only raises the passing
energy bound. The mean inequality for the raw price has factor
$Z=R_i(h)^4\mathbb E_{m,\rho}(T+O)^4$ in this column, where $R_i$
is the increasing tariff and h the high center. The independent
reference moments give exactly the ordinary fourth-norm price with
$O_*$ and no deficient tuples. The additional amount in Z is at most
$$
 R_i(h)^4\sum_{r=1}^4\binom4r224^r
       |\mathbb E_m T^{4-r}| G_r .
$$
Here $G_r$ is the weighted monomial error, upper-bounded in
[moments.md](moments.md) by a function of R alone plus the separately
charged point terms. The point is shared and we use only its
one-tuple comparison, without conditioning the other cells on any
observed digit. Given the prefix, its independence from the raw
L2 masks is valid after the binary cap.

By $(x+y-1)_+\le (x-1)_++y$ for $y\ge0$, the original $D$ pays
its usual price on the reference and the additional amount with the
same $1/(1-B_D)$ guard. Direct exhaustion pays the same increase
with $1/(1-B)$. No positive part is moved inside the raw expectation.
The two guards retain their original definitions.

## Keeping the raw mask mass

Use the [first-pass comparison](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2)
on this extra **nonnegative** term. The selected reached submeasure
is bounded by $\lambda=251/250$ times the retained raw law. Equivalently
divide it by $\lambda$, disintegrate over the raw L0 masks and extend
each resulting submeasure to unit mass by harmless padding. The desired
cost is at most $\lambda$ times the raw average of the costs on these
fibers.

At fixed prospective masks, the earlier image and T1 upper comparisons
remain on their own retained fibers. In particular the T1 comparison
uses the uniform first 256 setup entries after repair at fixed common
root image. The [earlier L1 comparison](../carriedcost/repeated.md)
uses the common uniform image and fresh L1 signs and supports. The
dense E1 test uses its one marginal label. The L1 high bound uses its
deterministic slot count. The other setup-independent coins and the
fresh partial point still have the raw law before the retained
restrictions, and one drops unrelated restrictions on each nonnegative
test. Thus the original upper means, image cell quantiles and inverse
guards are conservative on each padded submeasure. Their selection
allowances can be left in place. This is why the structural errors in
the new formula may be averaged over R **after** a fixed price for
each power. It does not assert those errors are independent of prices
in the actual law.

## Rates for each power

Use the notation of [the five-pair proof](../fiveactive/moments.md#event-means-and-prices)
on every prefix event of mass p, with $c=85/4096$,
$\mu=F_1$, $v=F_2$, $s=S_2+2\mu d_1+d_2$. The variables we sort for
powers $r=1,2,3$ of O and their respective upper means are

| r | Variable | Upper mean |
|---:|---|---|
| 1 | $\|T\|_{4,m}$ | The previous fourth-norm estimate without an opening |
| 2 | $\|T\|_{2,m}$ | $\sqrt{s}+\bar b+11+c\sqrt v$ |
| 3 | $|\mathbb E_m T|$ | $(1+c)\mu$ |

For r one cube the sorted norm. For r two square it. For r four
use the constant one. To see the second estimate, the same
[edge square bound](../jointcost/masks.md#split-the-centered-high-quadratic-by-edges)
used on the old edges applies to the complementary edges with
$\|B\|_{2,m}\le b_0$. Indeed their squared coefficients total
at most $16b_0^2$ and the distinct sign-pair inclusion probability
is at most $1/16$. Use the triangle inequality after the estimate
for $X+Y+A$. For the last row A and B have zero mean by signs and
I is centered. Each high residue has its own first and second
upper bounds $\mu,v$. The absolute calculation for Y alone is
included in $F_1,F_2$, and that for X alone uses at most the
low-reference terms plus the low projection error. Both projections
are available on the high pair. These arguments use no independence
between high and ordinary residues.

Apply the [sorted price argument](../signed/README.md#combining-dependent-prices)
to the resulting nonnegative product. The increasing convex functions
of the norms here are the first, second and third powers. Prefix
domination of the sorted variables implies prefix domination after
any such convex transformation, by writing it as a nonnegative
combination of the identity and $(x-t)_+$ on the finite grid.
Integration against the remaining decreasing factors then preserves
the bound. The same argument handles the high center with
$R_i(\max(296,h))^4$. The cap 51,000 from the earlier proof dominates
all three norms or absolute means. The inverse guards, cell prices
and high variable have the same caps and decreasing lists as before.

[price_openings.py](price_openings.py) performs the integration with
the archived 481 probability intervals, each affected column's actual
placement, the previous guard lists, and the reciprocal of the
interpolated budget. All prices are in parts per billion. For a column
in band i, the common multiplier is
$10^9\lambda\gamma\beta_0 m_i/g_D$, where $g_D=S-\alpha M$ is
the original response gap and $m_i$ counts image cells. Include
$\binom4r224^r$ for the r-th error and round each aggregate rate upward.
For example, with separate pairs and general support the rates for
$D$ are 49,783, 5,462, 270 and 34. With the three-template price
they are 38,056, 4,775, 220 and 34.

For all exceptional polynomial tests use 43 to the r-th power for
the error on one monomial as in [the previous scalar bounds](../fiveactive/opening.md#errors-in-the-four-signed-moments).
The point contribution summed over powers uses
$$
 \binom4r224^r 51000^{4-r}
      (43^r\epsilon_r+9\cdot1200^r/q^4).
$$
Multiply by the preceding common multiplier for 16 columns, the
maximum cell price at 14,336, maximum inverse five and maximum
tariff fourth power at 1,557. It costs less than one ppb. The
ordinary prices retain the $432\cdot10^{-12}+2^{-39}$ allocation
from [the previous source proof](../fiveactive/sources.md#openings-old-cells-and-total-loss).
The new sources stay within it. Extra image losses, if any, must
be paid separately.

## The previous rank test also improves

Use the [original list of lanes](../fiveactive/sources.md#the-root-test),
without the new local source conditions. Keep its noninvariance and
early comparison hypotheses. In the [rank calculation](../fiveactive/opening.md#normals-surviving-every-polynomial-test)
put the same primitive relation through all four maps, as in the
first section of [moments.md](moments.md). For each surviving parity
class this gives **two** independent row vectors $w,w'$ on the even
logical coordinates modulo 19. For an even physical part use
$P,e_2P$. For an odd part use $e_1P,e_2e_1P$ with
$e_2e_1=e_3+e_1$. Opposite parities vanish in the chosen pair.
Both initial maps are isomorphisms on the relevant 64 coordinates.
As $e_2^2=2$ and 2 is nonsquare modulo 19, the extra row is
independent for every nonzero chosen part. No extra normal is counted.

Let L denote the involuted lane list, viewed in the product of the
two degree-32 fields over $\mathbb F_{19}$. The two batches of tests
have coefficient span generated by $wL$ and $w'L$. If each projected
span of L has dimension at least an odd d, this combined span has
dimension at least $d+1$. Indeed if some field sees two nonzero
multipliers with ratio outside $\mathbb F_{19}$, equality at d would
force the projected span to be closed under multiplication by that
ratio. Its dimension would be a multiple of the field degree of the
ratio, an even divisor of 32. Otherwise the two projected multiplier
pairs each have a scalar projective ratio, allowing a zero entry.
They cannot be the same ratio or have one field identically zero,
since that would make the original rows dependent. Scalar combinations
therefore isolate the two fields and give dimension at least $2d$.
Without the oddness hypothesis the original rank lower bound remains.

In particular rank three pays the rank-four price, and rank five the
rank-six price. In the previous error formulas use the old
[weak errors](../fiveactive/weak.py) at this effective rank. Their
structural indicators, including failed singletons, depend only on
R after the point tests. We leave their extra selection and point
allowances in place and also pay the separate point upper bound.
For this calculation all coordinates are retained and the
independent reference uses the full set. No constant-zero deletion
or local zero-slot condition is needed.
