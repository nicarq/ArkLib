# A unique maximum omitting a loop

Continue `rankfive.md`. This branch assumes the **only true maximum** is $T=T_z$ where z is a loop on the chosen sign. It includes the case of only six live interiors. Test every numerical record permitting that omission, even if its upper mask E allows more. In every such record the loop is unique and $N_z$ contains a member of J, checked by `growth.cpp`.

If z is active on the other sign, adding it to any genuine five-basis gives a different full set by the one-circuit argument. Thus z is fixed on both signs before K. Write V for the live addresses of T and the endpoints. At the earlier observation of local T0 labels, the z contribution to the necessary pullback is fixed. Subtract it from the equation. The possible pullbacks on V then belong to an affine translate with direction $W_V=P\cap Z_V$. The circuit test on T applies unchanged and gives full projection from $W_V$ on both signs, because $N_z$ meets J. Hence $\dim W_V\ge48$.

## No increase in remaining rank

Suppose the chosen product rank after V remains one. Then on that sign
$$
         P\cap Z_K=(P\cap Z_V)+(L\cap Z_K).
$$
Indeed the increment in dimension of the first intersection over the smaller one equals the corresponding increment for L by the two rank equalities. The projection to the addresses of z is therefore known from L before observing any local values. It has dimension below eight since $\dim W<56$. If z is live apply `lateone/rankone.md`, “A local test for a known projection”, to this singleton with no earlier rows. Its two cuts lose at most nineteen slots in total since 256 is three modulo eleven. The whole width is at most one. An absent row satisfies this as well. `X.fixed` gives this cap to z even just after T, testing every genuine basis. None pass all the tests.

## Increase in remaining rank

Let $r\ge2$ be the chosen rank after V. The same test below is also used with both endpoints deleted in a case where they are fixed on both signs before K. For that case a rank of one on the still smaller exposure implies rank one after V also, already treated. For either exposure write R for a lower bound on its supported intersection and put $q'=p+5-R$.

Apply the projective class argument of `twolive/marked.md` on the **chosen** sign. The rows at the reduced exposure are the six interiors and at most two endpoints. All increments were zero. Deleted products are already fixed at the earlier T0 observation. Their unexposed contributions to the phase are linear, so the group differences, including the modulated two-row endpoint test, apply. No conditional uniformity of the omitted multipliers is required. In the independent numerical tests restrict only to exterior columns of the actual sets or a superset of the removed columns, using both physical endpoints for V even if one was absent. All rank and motion assertions pertain to the actual sets.

Partition the nonzero rows after this exposure into k projective classes. Passing to K preserves or kills whole classes. At rank two at most one class dies. Require the interior survivors to equal M. The necessary conditions of `twolive/marked.md` give no singleton when $k\le6$, and rank two when $k\ge7$. At $k\le3$ no size-two class contains an endpoint. At rank at least three the same exclusion holds at $k=4$, since among the other three classes two have independent images modulo the target. Use these two together and the remaining class alone in the endpoint comparison of `interiors/starting.md`. Thus rank at least three implies exactly three independent classes. The partition loop in `growth.cpp` enumerates all these possibilities.

For every pair moving after K, endpoints included if prescribed by the classified motion, use the original K pair bound. Within one reduced class take also the pair bound off the reduced exposure with budget $q'-r+1$. Use the smaller. One may simultaneously give any disjoint pair of reduced-active rows stationary after K in one common reduced class the next priority, adding its own $q'-r+1$ pair rank bound. The sum overestimates the joint rank. On labels avoiding these initial rows use the following exterior charges.

* Reduced-inactive rows have cap $q'-r$ off the reduced set.
* Classes represented by a held row have cap $q'-r+1$ there.
* If the held classes span, the other rows have cap $q'$ there. This is tested by the number of distinct represented classes since either $r=2$ or all three are independent.
* Otherwise for unrepresented active classes return to the original K cap Q, decreased by one when stationary after K. There is a held K mover.

As in `rankfive.md` test the prefix bounding both ranks on T, and all the true bases in T, followed by the remaining local caps. When testing an earlier cap the additional held pair need not be known to the space used for that cap. It only decreases the set of labels charged to it.

## Endpoint refinement and last records

Variant 2 uses V with $R=48$. In mode 0 just two assignments pass. Both have three independent classes. A class meeting $N_z$ in exactly one member is impossible, by projecting the original dependence with all coefficients nonzero on its support. This rejects both.

In mode 1 the same variant passes 9,732 assignments on 1,725 records. Every one has one of the following forms.

* There are three marks. At least one endpoint uses two marks, so the two-group split forces at least four added dimensions above T on both signs.
* There is at least one mark and $|N_z|\ge3$. If the dimension were below 52, take an endpoint using a mark. The necessary equation on T and this endpoint would give the restriction of `rankfive.md`, forcing $|N_z|\le2$.
* There are no marks, $N_z=T$ and all of T belong to J. If the dimension is below 52, take the necessary equation on T and each live endpoint in turn. Every interior occurring needs a common parallel there, using the four groups of `rankfive.md`. None has one in T, hence at most one can occur as the partner of the endpoint. This would give the excluded local pair by the whole-pair comparison. The endpoint alone forces it to be inactive on both signs. Thus both endpoints are fixed.

In the last alternative when both endpoints are fixed, subtract their known contributions as well and apply the reduced test to T only. Full projection on T follows again from the circuit. Variant 0 uses $R=48$ there, testing all 9,016 mode 1 records permitting the hypothesis. None pass.

Otherwise use variant 1 on V with $R=52$. Among 717,532 assignments just 17 pass. All have three independent classes. Fifteen fail the dependence check used in mode 0. In the last two there are three marks and a class consisting of both endpoints and one mark. Both endpoints must therefore use that mark in their earlier expansions. This contradicts the disjoint two-and-one split of `rankfive.md`.

The output `growth.log` gives variant, mode, records, assignments, numerical survivors, dependence exclusions, split exclusions, counts of variant 2 mode 1 assignments without and with marks, and records with numerical survivors. The assertions check the hypotheses for each exclusion individually.
