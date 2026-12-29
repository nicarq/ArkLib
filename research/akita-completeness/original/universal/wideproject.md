# Response bins and projection without the root opening independence

Use the original L4 estimate in [dependentfour](dependentfour.md). This replaces the uses of T independent of (P₀,D) in [rawcaps](rawcaps.md), [projectedmean](projectedmean.md) and [sharedpoint](sharedpoint.md). The phase and opening estimates appear separately. Run [wideproject.py](wideproject.py) after those checks and [rawlinear](rawlinear.md). No matrix or rank test on the request is introduced.

## Omitted columns

At fixed P₀ and independent substituted B₀ extend T to the independent digit grid with the same 1.05 density as before. Keep an arbitrary conditional law of D,A given these observations, extending it to any unused digit words if needed. This is marginal domination, without conditioning the T grid on an output of these variables. Use the original prospective L1 masks. As in [dshift](dshift.md) only row 109 of X₁ can use D,A and only on

    J=[129,141) ∪ {151,152} ∪ ([184,195) except 191).

All other nonraw X₁ entries are fixed. Here and below indices start at zero. The actual X₁ entries on that row have modulus at most four. The 24 omitted columns have all three roles in one X₂ row each. Their counts kⱼ on rows 6,7,8,9 are 12,2,7,3 respectively, and zero elsewhere.

## Bins on the original prior

Use the same high-energy comparisons and H_k of [activity](activity.md). The nonraw norm estimates are deterministic and use only the magnitude cap. The raw terms are controlled under the full grid marginal with no reading of D,A fixed. In applying the prospective mask estimate the entire X₁ may then be held fixed, since none of the setup readings above uses those masks. This preserves the uniform auxiliary costs at P₀ and the earlier exclusions. The 43-opening estimates use only the ordinary exposure of [prioropen](prioropen.md) after dropping unnecessary low terms.

Use the lower-digit estimates only outside J. The same letter exposures, mask exclusions and individual moment estimates of rawcaps apply there because no used scalar needs either D or A. With 3712 retained cells on each low plane the energy bound is now

    3712·224·50.191 + 384·2·14336 + √(110·31·3712·416·128²/2) < 59312000.

For the spectral estimates retain the previous 3904 count as an upper bound for the positive log costs and charge the omitted cells deterministically. Relative to S_k this adds (7/4)·384·818745=550196640. The failure allowances at every k, prior to the last rank and passage tests, remain those of rawcaps. Thus the first successful index has the same mass bound min(1,exp(1.694−k)) on the grid given P₀ and B₀. All exclusions still concern the same original bounded events with the indicated new thresholds and are charged before using exponential weights.

In the matrix calculation of [maskshare](maskshare.md) these changes replace the operator allowance on Z by S_k+550196640+112 H_k and the total energy allowance by

    152712000+H_k−458752(65−n)−687165 max(0,60−n).

The D block of X₂ here and in maskshare is distinct from the root product D.

## Included projection and its conditional mean

Write sⱼ=.46,.82,.65,.79 respectively on rows 6,7,8,9, and one otherwise. Use [projectedmean](projectedmean.md), enlarging its omitted set to J. For the projected row means with the full 1024 divisor retain in U all contributions outside J, and on J retain just the raw term divided by 256 without the summand from X₁ row 109. Divide these rows by √sⱼ. Let Vⱼ be the omitted remainder before scaling. By convexity

    Q_Z ≤ ‖U‖² + R,      R=Σ_{j=6}⁹ ‖Vⱼ‖²/(1−sⱼ).

For U use the full grid without sign exposure as in projectedmean. None of its needed nonraw terms involves D,A. The proxy of its centered fluctuations has trace at most .16567 and norm at most .008571. Indeed count each distinct retained column once at full weight and each raw-only column at 1/103 since this scalar proxy is below one. Divide each row count by sⱼ before taking the sum and maximum. The incidence bound stays 62. The calculation in constants() multiplies by the same factors as in projectedmean.

Write the conditional mean as m+e+W as there. For l,b,h the numbers of included low, middle and high roles outside J, each row of m is L(M₀)(l+b−17h/256)/(64√sⱼ). For e use

    .291 (.0001(l+h/256)+.827(b−h/16+1/8))²/(64² sⱼ)

as the squared bound on that row. In fact if middle and high from one column are present, the same centered middle digit enters with net coefficient 1−1/16. At most one high is present without its middle. This gives b−h/16+2/16 as an upper bound for the sum of absolute middle coefficients. The low term may use the triangle inequality. Thus ‖m‖²≤.33272 and ‖e‖²≤.21798.

For W the shift argument of sharedpoint with 1.697 applies unchanged to all high roles. Count all such columns per row, square the count, divide by sⱼ and sum. Both the norm and trace of the proxy are at most

    T_W=.09146(16n+27)/1067.

In particular B=‖m+W‖² is fixed given P₀, substituted B₀, the request, root proposal and prospective L1 masks. Its grid letters have already been replaced by unconditional means. It does not involve D,A or the prospective point. Thus the phase transfer arguments in both sharedpoint and maskshare still apply with these numerical bounds and with 2·.008571=.017142 replacing .0162.

## Pricing the entire omitted remainder

Use the same periodic function f of a response scalar as in rawlinear. For each omitted column, Vⱼ includes a constant of norm below .102/12 and the raw summand from row 109 of norm below .05/12 by projectedmean. The remaining terms are the periodic f at its 2048 scalar positions with the projected coefficients there. In particular R is at most

    b=Σ_{j=6}⁹ (1.79 kⱼ/12)²/(1−sⱼ).

Indeed the two low digits minus their high-role fractions, with no centering, give at most 16 in absolute value. Use 16√(224·.001446)/64 per column plus .05/12. This cap uses the extended high digit defined by the exact scalar identity, without any clipping.

For each moment Rᵃ through a=80 apply Jensen to the combined vector of rows before taking its 2a-th norm power. Average over one common orientation u among 128, keeping periodic sites 16u through 16u+15 in every omitted column with coefficients multiplied by 128. Leave constant and row-109 terms as they are. In a given orientation the 16 coefficient norms per column are at most √(16wᵢB₀′)/8 with four weights one and twelve weights two, where B₀′=.000001759 is the column bound of rawlinear.

Expand the products of squared norms, then each power of f at a distinct site into its Fourier series modulo 256. The nonperiodic vectors may depend arbitrarily on the setup and mask 109. At fixed setup and all masks other than 66 through 108, average these 43 masks first. Only now take absolute values, bounding each product of inner products by the product of its vector norms. The nonperiodic coefficient contributes at most .152/12 per occurrence per column. The other masks' constant phases disappear and the retained factor is the modulus of the product of the 43 characteristics. This order permits the full row-109 dependence. Use Cauchy in T and the replica argument of rawlinear on that modulus. No conditional law of T given D,A or the row-109 term is used.

For each a≥1 choose N the first of 8,16,32,48,64,96,128,160 with N≥2a. At most N distinct nonconstant sites occur, so use Hölder exponent N and unit fillers on the replica masks. As in rawlinear the orientations ensure distinct digit addresses and the product bound on a shared word holds. The tariff() bounds apply its two support estimates with N in place of 64 and 1536 missing taps out of 43·128 per site. The fugacity is chosen by a numerical trial and the final inequalities use integer powers. For the first estimate, if two taps meet, their averaged joint factor is at most (1+x(2h))/2, so its square root suffices per tap. Both estimates work for all h. Use one at h=0.

For precision, z in spectra() equals 512f on each residue. The sine and cosine enclosures of rawlinear therefore give an upper bound on the absolute Fourier coefficients of fⁱ, dividing the computed modulus by 256 P·512ⁱ with P the trigonometric scale. Count paired frequencies twice. Sum against the single-site tariffs and divide by i! to form the exponential generating series of each site's moment bounds. Scale by the corresponding vector norm to power i. For the additional constant vector use the series of exp(.152x/12).

Multiply the series within a row to obtain p. The coefficient at 2i multiplied by (2i)! bounds the moment of its norm to power 2i by the multinomial expansion above. Use these coefficients divided by (1−sⱼ)ⁱ i! in the product over rows. Thus the resulting coefficient at a bounds E Rᵃ/a!. This is one joint expansion, with the same N on all factors contributing to that coefficient. The arithmetic rounds positive convolutions up at denominator 10⁴⁸⁰. Use the coefficients up to a=79 and at tilt t bound the remaining series by

    exp(tb) E R⁸⁰ / b⁸⁰.

This proves price(t) for the omitted part. For a fraction f of the projection exponent as in sharedpoint and maskshare its weighted log cost is f·price(⌈16t/f⌉/16), with t the internal projection rate before this split. No separate Young bound on the omitted row-109 terms is needed.
