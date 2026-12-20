# Full event masses on the original tariff

Use the [fixed input and comparisons](README.md). The
[separate-pair calculation](../fiveactive/moments.md) gives the low
deviation X, carried middle Y, high quadratic parts A, B, I and
carried high residues $Y_H,X_H$. At a reached prefix the centered
mask contribution after the binary cap is
$$
 T=X+Y+A+B+I+(5/4096)(16Y_H+X_H).
$$
The fresh opening point is independent of the raw L2 masks here.
Use its ordinary moment bounds, or the independent-coordinate
reference on the active subset in columns 96 through 111.

## Which orders can start at one

Let E be any prefix event with mass p in the unit experiment.
Extend all nonnegative restricted envelopes by zero. If a term
has unnormalized s-norm at most $\tau^{1/s}K_s$ with
$\tau=201/200$, its conditional q-norm on E for $1\le q\le s$ is
at most $(\tau/p)^{1/s}K_s$. This follows by Hölder on E, including
equality of the exponents. For $s=q=1$ divide its integral by p.
Every powered comparison here acts on the earlier masks and setup,
with the actual raw L2 masks already integrated for the term.
Nothing in this step requires $p\le1/8$.

Use the [whole-draw signed deletion](../fiveactive/moments.md#signed-terms-on-the-entire-draw)
for $S_2,S_4$ and the middle-only signed fourth upper mean.
Only their event means are used. The nonnegative envelope of each
retained part therefore permits the old order list with one added,
keeping $ms\le64$ for m nonconstant sites. The
[shift comparison](../middlecost/middle.md#paying-a-mixed-fourier-term-on-the-reached-law)
uses nonnegative functions and still applies at s one. The constant
coefficient is independent of s. Minimize the bound separately
at each m and each total power. Keep order two on the low
projection error, including the low-only fourth upper mean.

For mixed terms with A use the absolute envelopes $F_1,F_2,F_3$
of [the earlier proof](../fiveactive/moments.md#replacing-low-powers-inside-moments).
They must still bound conditional second norms, so the minima
there use only $s\ge2$. Both sorts of Fourier calculation use
the actual p on the entire 481-point grid. Only the high resource
inputs $d_1,d_2,d_3,\bar b$ and the high center increment use
$\min(p,1/8)$, by the [logarithmic bound](../jointcost/energy.md#subsets-of-reached-prefixes).
Upper means at $1/8$ also bound those at larger masses by decreasing
rearrangement. Keep the high boundary groups and earlier general
digit support in [resources](../fiveactive/costs.py).

## Independent reference

Write $\mu=F_1$, $\eta=1.774$, $N=157353$ and
$c=85/4096$. For $X+Y+A$, the old conditioning and Cauchy step
give the upper second and fourth means
$$
 \begin{aligned}
 v &= S_2+2\mu d_1+d_2,\\
 f &= S_4+4F_3d_1+6F_2d_2+4\eta^2\mu d_3+\eta^4 d_2^2 .
 \end{aligned}
$$
At the ordinary opening or on any active subset of the independent
reference use absolute values after expectation. The four upper
moments are $.001,N,4300000,3N^2$. To check these, start from
scalar moments $0,378.25,5151,331263.0625$ for a uniform balanced
digit square minus $43/2$. Add $198(42.5)^r/q$ at degree r, this
time with $q=2^{32}-99$. Convolve 32 weights one and 96 weights
two with nonnegative coefficients. This upper calculation covers
every subset. The [control](controls_mean.py) includes even the
ordinary projection error $9(224\cdot1200)^r/q^4$.
The signed third moment of the whole sum is at most 4,300,000
in absolute value. The masks satisfy $\mathbb E_m A=0$, so the
cubic opening term costs at most $4\cdot4300000\mu$ in the
event mean.

Use
$$
 f'=f+.004 f^{3/4}+6Nv+4\cdot4300000\mu+3N^2
$$
with an opening and $f'=f$ otherwise. Write $M_4,L_4$ for the
middle-only signed and low-only fourth upper means. The sorted
fourth norm uses upper means
$$
  (f')^{1/4}+\eta\bar b+11+
          (5/4096)(16 M_4^{1/4}+L_4^{1/4}).
$$
For the extra opening terms sort also the corresponding fourth
norm without the opening, the second norm and the absolute mask
mean. The last two have bounds
$\sqrt v+\bar b+11+c\sqrt{F_2}$ and $(1+c)\mu$ by the
[separate power comparison](../fewlanes/pricing.md#rates-for-each-power).
Keep the 51,000 cap, the original 76,272 shift range and the high
center $6405/32$ plus its sorted increment, with total height at
most 1,557. Jensen for each root and the same upper-list proof
apply on padded events.

## The two priced quantities

Use the original [two guards](../signed/README.md#two-charges-and-their-denominators)
with the four split comparisons in [splitprice](../splitprice/README.md).
For the image-only transfer the normalized passing L0 law and
the remaining L1 transfer allow density 1.000030 on each grid.
That same density works at fixed raw L0 masks after discarding
unrelated restrictions. It covers all 1,280 native words of the
largest grid group. In the 32 affected columns, 0 through 31,
replace one of the five whole-cell price lists by the half-cell
price list including its added unit. This follows by comparing
each half on its own marginal and averaging. The other columns
keep their whole-cell quantiles at density 201/200.

Use the [split guard norms](../splitprice/split.py) through order
24 with both truncation levels set at $4/5$. The direct and
response 24th norm bounds round up to .213524 and .227616.
Use the resulting inverse lists d and r for $x_V$ and the original
$x_D$ respectively. The direct branch discards $x_V>4/5$ at
its whole Markov cost. For the original D the reciprocal list
caps at five on the upper branch. Include the same exceptional
mass conservatively in that calculation too.

At each sorted point let $a=(\text{norm}/\text{budget})^4$.
Interpolate the budget after raising the height to 296 where
needed. Multiply the cell price by $d a$ for direct
exhaustion and by $r(a-1)_+$ for D, then integrate and multiply
by $10^9\gamma\beta_0/g$ per cell. This is the [sorted upper
bound](../signed/README.md#combining-dependent-prices) after the
original positive part and credit. There is no positive part
inside the raw expectation.

Retain $432\cdot10^{-12}+2^{-39}$ for the earlier exceptions,
including $5\cdot10^{-12}$ for image losses. Add the full new
direct guard tail $(\|x_{V,+}\|_{24}/.8)^{24}$ on the retained
measure. Charge the combined loss once at one on the direct
branch and at $5\gamma S/g$ for D. Add $2^{-490}$ to direct
exhaustion for the retry term. The [reference ceilings](prices_mean.log)
are 2,652,401 ppb direct and 177,687 ppb for D.

## Additional opening terms

At a given prefix correct the fourth power of the reference by
the [extra opening comparison](../fewlanes/pricing.md#separating-the-opening-correction).
For power j of the opening, multiply the normalized tuple error
by $\binom4j224^j|\mathbb E_m T^{4-j}|$. For the fourth power
error it suffices to bound the positive part. Its coefficient is
one apart from the stated weight. For D move each nonnegative
addition outside the positive part using
$(x+y-1)_+\le(x-1)_++y$.

To price the structural errors, pay $251/250$ once and disintegrate
over all the prospective L0 masks. Use the [fixed-mask comparison](../fewlanes/pricing.md#keeping-the-raw-mask-mass)
on every retained fiber, padding by zero. The original exceptions
remain unconditional. The upper error as a function of these masks
can now use its raw mean at the fixed rate. No independence from
the actual price is required. The moment powers in order are the
cube of the fourth norm without an opening, the squared second
norm, the absolute mean and one. The guard and image lists and
the fourth power of the reciprocal budget are as before. Use
both physical columns of each digit, all in band one. The
[eight rows per price](prices_mean.log) round their rates up
to millionths of one ppb.

Price the point and Fourier remainders at deterministic maxima,
using the same [per-power allowances](../oneextension/opening.md#from-tuple-counts-to-the-response)
$9\cdot1200^j/q^4+12\cdot1200^j/q^3+
6\cdot120^2\cdot12\cdot331500/q^3$. This costs less than one
ppb. The rates below round each term independently for display.
The [totals](totals_mean.py) sum the finer enclosures before
taking the final ceiling.

| Price in ppb | Direct | Original D |
|---|---:|---:|
| Independent reference | 2,652,401 | 177,687 |
| Rank-two spectrum at degree two | 14,584 | 14,835 |
| Rank-two spectrum at degree three | 28,223 | 28,732 |
| Rank-two spectrum at degree four | 317,255 | 322,435 |
| Recentring and point terms | 76 | 77 |
| Per unit cubic incidence | 2,425,237 | 2,468,975 |
| Per unit quartic incidence | 10,972,107 | 11,151,250 |

The [calculation](totals_mean.log) checks the three quoted
incidence choices. With no higher-rank credit, even a common
incidence .072 plus the .002 exceptional quartic charge fits
the .004 diagnostic. The direct bound is a separate calculation
from the original D, so it already accounts for the response.

## Unit in the span

Under the [span condition](../oneextension/README.md#the-span-condition)
on repeated signed rows, absorb the fixed signs into the masks.
The [previous per-digit error bounds](../oneextension/incidence_one.log)
use the same independent reference on the active subset, with the
same point errors priced separately. They bound the additional raw
moments before the tariff, so they may be multiplied by the new
per-digit rates. The [calculation](span.log) starts from the same
2,652,401 and 177,687 ppb baselines. It rounds each previously
computed normalized error up to a millionth and each rate up to a
millionth of a ppb. Adding the point allowance and taking one
ceiling gives 2,718,061 ppb direct and 244,444 ppb for D.
