# Arithmetic for the four-row comparison

[Statement and suffix proof](argument.md) · [rational code](four.py) · [all 209 band entries](bounds.json)

## Centering and caps

For a uniform physical scalar extend the centered representatives to the full grid $[-2^{31},2^{31})$ at density cost $2^{32}/q$. The low six balanced digits are independent uniform on $[-16,15]$ there. For each low residue the four lifts have top squares $0,1,1,4$ in some order, as in the [grid proof](../trio/residual.md). The mean grid cost is $514.5$, hence $115248$ per weighted polynomial. This saves 560 per polynomial over charging the maximum top plane. Use
$$
 B(s)=32^{-1}\sum_{j=-16}^{15}e^{s(j^2-85.5)},\qquad
 D(s)=(e^{-1.5s}+2e^{-0.5s}+e^{2.5s})/4,
$$
$$
 M_n(s)=\left[(2^{32}/q)^{128}B(s)^{192}B(2s)^{576}D(s)^{32}D(2s)^{96}\right]^n.
$$
The absolute centered scalar score is bounded by 1026. A pair of outputs therefore has radius $R=459648$. Use the [Taylor and cap proof](../trio/images.md#capped-exponential-estimate) with $S(s)=M_2(s)+M_2(-s)$ and the following parameters.

| Pair source | Even order $k$ | Normalized moment error $\delta$ | $v$ | Cap $g$ |
|---|---:|---:|---:|---:|
| Row 8 | 102 | $2^{-414}$ | 0.0018 | 142000 |
| Row 11 | 156 | $2^{-560}$ | 0.0022 | 108000 |

Use $C=k!S(v)/(vg)^k+\delta(R/g)^k$ and
$$
 K(s)=S(s)+\delta\sum_{j=0}^k (Rs)^j/j!+C e^{sg}.
$$
The code majorizes the sum by $e^{Rs}$ for $Rs\le k$ and by $(k+1)(Rs)^k/k!$ otherwise. Each cap costs less than $2^{-205}$ per pair in its reference experiment. Row 8 uses an averaged error, so that comparison is last. Row 11 uses the uniform good-seed test proved separately.

## The half bounds

Hölder with two weights $1/2$ evaluates each half at $2s$. The two halves have identical upper bounds. Under uniform coordinates the centered moment of either half is bounded by $M_1(s)^{1/2}$ at tilt $s$. For a strong or scalar test respectively the whole partial thus contributes at most
$$
 A_1(s)=(257/256)^8 M_1(4s)^{1/4}+2^{-500}e^{2s\cdot114912},
$$
$$
 A_8(s)=(65/64)^8 M_1(16s)^{1/16}+2^{-500}e^{2s\cdot114912}.
$$
In the latter inequality apply eight equal Hölder weights within each pair at tilt $2s$. The scalar density factor appears once per pair. Each half has eight pairs. Both formulas include the additive leakage error **inside** the half expectation before taking its square root. The radius is $112\cdot1026$. The density cost for actual negative bits is separate.

## Coupling with the response

Use the [earlier position allocation](../trio/argument.md#allocating-the-positions) on the common auxiliary measure. The four A3 comparisons have weight .16 each, the comparison for side partials .28, and the row-9 partial .08. In regular classes with $h>0$ the latter is split across four disjoint reserved faces, weight .02 each. Use a full reserved row otherwise. The two availability weights are $(.82,.98)$ or $(.76,.92)$ on 256 positions each, respectively. All face tests use the same endpoint. The two new integrations are placed as follows.

1. For each A3 pair freeze its taps, the designated earlier observations, the other T2 products and the fresh B2 input. Remove the reserved T9 products in the last two pairs and then the available response factors as in the earlier proof. The row-11 pair stays fixed during those operations because its T2 indices are 290–299 and the F/H taps are within the earlier prefix. Now average over the fresh B2 input using the row-11 bound. The remaining row-10 and row-8 products do not depend on it. Integrate those in that order by the earlier argument.
2. In the .28 comparison first remove the response using row 9 at fixed fresh B2 input. Average over that input for the row-11 partial with the whole remaining setup and other T2 fixed. Then handle partials 8 and 10 as before. The comparison for partial 9 is unchanged.
3. In every comparison retain only the test indicators used there. All failed seed and cap tests have already been charged on the probability event. No seed is asserted to be random conditional on the fine observation leaf. All seed errors were bounded on the uniform tape marginal, and uniformity in offsets is what permits their use here.

For joint tilt $t$ write $u=t/.16$, $s=t/.28$ and $J=M_2(u)+2^{-1500}e^{Ru}$. The centered image factor is
$$
 M_4(t)\left[J^6 K_8(u)^4K_{11}(u)^4\right]^{.16},
$$
where the subscripts of $K$ name source rows. The row-9 partial costs $[(513/512)^{32}M_1(t/.08)]^{.08}$. Each strong side partial costs $(9/8)^{16}M_1(2s)^{1/2}$ inside the .28 comparison. A weak row-10 partial uses $(3/2)^{16}M_1(8s)^{1/8}$. Add the appropriate $A_1$ or $A_8$ factor in the same comparison. Uncontrolled partials have no moment factor and are charged 344,960 in place of 115,248. The earlier density allowance $1.001^4$ outside the partial factors becomes $1.001^5$ since each comparison uses at most one additional whole-input comparison. The code keeps the earlier extra partial density factors too.

## Endpoint partition

The recorded tuples are $(h,\mathrm{mode})$. The positive modes 1 and 8 mean the strong and scalar tests for partial 11, and 0 charges its maximum. Use the first passing test. The respective upper bounds on mass are $1,2^{-53},2^{-111}$. Intersect other bounds by taking the smaller mass.

* On regular endpoints require all four reserved row-9 face tests. With strong row-10 test, $h=2$ if row 8 also passes and $h=1$ otherwise, of mass at most $2^{-60}$ in the latter case. If the strong row-10 test fails use $h=0$, mass at most $2^{-124}$. Charge both side maxima in that case except when mode is 0, where the weak row-10 test is used.
* With exactly one degenerate axis, one of the side faces survives with at least four free axes by the [opposite fixed bits](../trio/images.md#weak-partials-at-one-common-endpoint). If its strong test passes use $(0,-1)$ with that one strong partial, and charge the maxima for the other side and row 11. Mass at most $18/Q<2^{-123}$.
* Use $(0,-2)$ and all three maxima for any regular reserved-face failure, regular weak row-10 failure, one degeneracy followed by a failed surviving test, or two or more degeneracies. Their sum is below $2^{-178}$. In all $h=0$ cases use the full-row test for partial 9. Failure of that test already belongs to the earlier pre-candidate exceptions.

These are upper bounds on the joint mass of each class, without conditioning on any other test. Where tests overlap prioritize the last exceptional class.

## Selection and change of measure

Use the [same challenge bands](../trio/argument.md#a-common-challenge-band) with each recorded choice of tilt. The index $i$ in the second column gives $t=.82i/10^6$ for positive $h$ and $.76i/10^6$ otherwise. The earlier two-tilt argument handles the two weights of the response. Each band entry lists the band, index, uniform excess bits before mass factors and ideal bits after charging the band, endpoint, selection and transfer.

With the [scalar likelihood assumptions](../extension/notes.md) the order-$r$ moment on at most $2^{23}$ independent addresses is at most $\exp((2^r-r-1)/256)$ by binomial expansion. Use upper bounds $2^6,2^{24}$ at orders 10 and 12. The joint endpoint and candidate labels have their mass bounds at every setup, so the same upper bounds times those masses hold for the restricted likelihood moments. For a uniform exponential bound $z$ apart from the mass factors, pay those masses times
$$
 1.009\min\{1,(2^6 z^9)^{1/10},(2^{24}z^{11})^{1/12}\}.
$$
Use 4,096 for the candidate union or 26 on the [histogram class](../joint/admission.md). The latter follows by summing first-pass probabilities at each fixed history before dropping the success gate. It does not replace a selected nonce by an unbiased nonce.

Charge once before this multiplication the transfer of
$$
 2^{-220}+4(156)2^{-272}+2\cdot2^{-268}+4(1.001)(C_8+C_{11}).
$$
This includes the earlier rank, endpoint and seed allowances. It is below $2^{-183}$ after transfer. Summing all terms gives the [results](argument.md).
