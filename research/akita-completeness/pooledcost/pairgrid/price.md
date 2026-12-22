# Integrating with dependent choices of test

Use the [weighted estimate](../eightrows/means.md) on the retained histories. Put $v=\int u$ with $0\le u\le1$ the point and attempt weight including the L2 selection factor. We only need the following inequalities when $v>w$, with w the target left by that estimate. Use $w_0=.003982<w$ for the new costs and $d=1.000421$ for the [transport on nonnegative tests](../guards.md).

## Four at a time

For each of blocks 0–5, 10 and 11 take the four positions of [the list argument](rows.md#the-other-eight-response-blocks). Bound their centered sum z by using
$$
 u z\le t u+(z-t)_+ .
$$
On the uniform comparison use the [piecewise linear grid calculation](../eightrows/excess.md#whole-groups-and-split-images) with share $w_0$, threshold t and hinge price f. Thus the contribution per unit v is at most $t+d\rho_{1280} f/w_0$ apart from list failures. Take the maximum over the possible classes before adding the eight costs. On failures we charge the actual hinge by the maximum unscaled integer in the tariff, since the threshold and references are nonnegative and there are just 32 planes per group. All eight failures together add less than $10^{-9}$ per unit v by [the exact check](window_prices.py). The total for these 32 images is at most **.020578655**.

## Remaining response positions

The [table comparisons](../bridge/README.md#what-to-measure) use the five original classes. Blocks 6–9 have classes 0 through 3 only. For each plane in an image of class i put $x=(E-4816)/400$. [window_prices.py](window_prices.py) verifies at all integer energies from 0 through 14,336 that
$$
 \frac{1000(b_i(E)-\nu_i)}{512m_i}\le a_i+b_i' x+c_i x^2+d_i x^6,\qquad d_i\ge0.
$$
The coefficients appear as fractions in [the log](window_prices.log). Write Z for the sum of the first three terms over eight planes and J for the sum of the last term. These variables express a single image in thousandths. For an origin o, $r=2$ or 4 and $h>0$, use
$$
 1000\,u z\le \left(o+\frac{r-1}r h\right)u
      +\frac{(Z-o)^r}{rh^{r-1}}+J .                              \tag{1}
$$
This follows by convexity of the even power at h, also checked by [WindowMeans.two and four](../pool/modules/WindowMeans.lean). The final two terms are nonnegative, so one may drop u on them. On a structural zero the first term suffices because $z\le0$. The same nonnegative tests are permitted on the zero output as well. All response positions here are outside the designated block adjustment.

For each test $(Z-o)^r$ or J compute the independent grid mean M, full absolute Fourier norm bound N and nonconstant norm bound P on one paired sign by the [linked moment calculation](../centered/pricing.md#counting-mixed-moments-without-assuming-independent-planes). The degree is at most eight. In particular `polypowers` groups the symmetric monomials of the eight planes, `dotpoly` applies the independent or linked table, and `mag` uses the sum of the per-plane spectral bounds. For the sixth-power correction use one monomial per plane.

Apply the [conditional hit bound](projection.md#a-test-with-restricted-frequencies) to every nonconstant frequency. Fix the transcript first. The output character at fixed masks averages to zero unless there is a hit, on which its absolute value costs at most one. The hit estimate applies to the conditional mask average for this transcript since the relevant native products were observed. The widths depend only on the transcript, and the masks are still fresh. Thus a test costs at most
$$
 \rho_{128} M + A_1 N + 2 A_2 P
 + B_1 N Y_{b,L_1}+2 B_2 P Y_{b,L_2}.                            \tag{2}
$$
The first term bounds the constant by nonnegativity and the uniform field density. Use the full norm for two-component characters and allow both signs for the linked ones. At this stage the means of the Y variables are known only on the original tape law.

### Summing over the ten bands

Take the first cap at least $p_a$ in [the cap list](window_rank.log). Choose the origin from $0,.050,.100,.150$ and the exponent from 2 and 4. For each option take h equal to an upward-rounded r-th root of $d/w_0$ times the sum of coefficients in (2) for $(Z-o)^r$, temporarily replacing each Y by one. This specifies a positive rational test parameter. It does not require any conditional mean claim.

Form a seven-entry vector from (1) and (2). First take the coefficient of u. Then take the constant term of (2) for the two nonnegative test terms combined with their coefficients in (1), followed by one coefficient per length L, adding both contributions if the lengths coincide. Multiply the last six entries by $d/w_0$. Round every entry upward to $10^{-9}$ in these thousandth units. Use the vector with least sum, breaking ties in the enumeration order. This choice is a function of class and cap only.

For each of the seven columns separately the script maximizes the total over the ten actual target classes. The first cap consumes zero width and any later cap consumes the preceding cap plus one. The recursion keeps the largest total at each consumed width after each target and allows at most $2048+\beta$ in all. [The actual width sum](rows.md#how-many-equations-concern-one-target) ensures the realized choices are among these cases.

Now integrate. The maximum in the first column multiplies v. The other columns are integrated after transport to the raw law, using that the sum of coefficients in each column is bounded pointwise before averaging its single common Y. Each Y has raw mean at most one. Dividing by v costs at most $1/w_0$, already included in the vector. This order also works after restricting the retained law to a prefix event, provided its restricted v still exceeds w. See [WindowMeans.adaptive](../pool/modules/WindowMeans.lean) for summing the weighted bounds. Conversion back from thousandths yields **.083961038** for the forty images together.

## Thirty scores left

The allowance per unit v is therefore $.157045+.020578655+.083961038$ on 270 images. On the joint event where the other thirty scores sum to at most $.192600$, the total is at most $.454184693$ by [WindowMeans.residual](../pool/modules/WindowMeans.lean). Apply the [same 135-line calculation](../eightrows/means.md#integrating-the-line) with the retained response mean at most $.000919375$ from [activity](../activity/README.md). The selected line is 5 at scales .765 and .785. This proves the joint bound of .004. For the full event the same calculation permits replacing the cutoff by a threshold s and a positive excess integral smaller than $w_0$ times the difference between the unrounded cutoff and s. The [script](window_prices.log) rounds permissible positive excesses down to billionths.
