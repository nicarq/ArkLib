# A single pooled two-digit test

This is an alternative to the per-slot conditions in [the multiplier calculation](multiplier.md). It concerns one subprobability on 45 outcomes. Everything uses the unchanged fixed-request experiment. Sampling indices below means a finite weighted sum in the analysis only.

On each raw history reaching L2, use the actual designations of the 124 unresolved positions $J$. Pick one uniformly and pick one of its eight planes uniformly. Give stops and structural-zero positions no mass. Within this plane let $d_i$ be the 128 logical digits before packing and $w_i=2-1_{4\mid i}$, so $e=\sum_iw_i d_i^2$. Draw indices $I,J'$ independently with probabilities $w_i/224$. Record the unordered pair of absolute values $|d_I|,|d_{J'}|$. This construction uses the actual digits on a single history, including whatever correlations or aliasing occur. Let $P$ denote this raw histogram integrated over all histories, with mass $p\le1$.

The exact check in [two_digits.py](two_digits.py) shows
$$
 (\pi_i(e))_+\le375(e-4640)^2
$$
for every integer energy of every band. Here $\pi_i$ is the same centered quartic as in the multiplier calculation. The coefficient 374 fails at this center. For
$$
 T(u,v)=(224u^2-4640)(224v^2-4640),
$$
the conditional index average of $T$ is exactly $(e-4640)^2$ by expansion, even with repeated indices. Hence
$$
 \int Z\le1.000421\cdot992\cdot375\sum P(u,v)T(u,v).
$$
The first-success transfer of `pooledcost/guards.md` applies to the nonnegative square at each prefix, before expanding into signed products. There is no division by $p$.

In particular, an upper bound 500000 on this single raw squared statistic would imply $\int m(x_D)\le3.956619651$ and $\int D\le9.425010488$. For a distributional test, take $Q$ of mass $p$ from the full uniform balanced digit grid. With probability $416/224^2$ repeat one digit and otherwise take two independent digits, then sort the absolute values. This only defines the comparison measure. Its mean contribution is $p(157352+176^2)=188328p$. The 45 scores lie in $[-44989440,94012416]$, so
$$
 \sum P T\le188328p +139001856\sum_{u\le v}(P(u,v)-Q(u,v))_+.
$$
The final sum is half the $\ell^1$ distance since the two masses agree. Thus a bound **0.00225** on this total variation would imply $\int m(x_D)\le3.962484074$ and $\int D\le9.438539567$. Accepted `TwoDigitProjection.same_plane`, `variation` and `pooled` verify the kernel identity, the difference inequality and the resulting multiplier bound under the stated comparison and integration hypotheses. [two_digits.log](two_digits.log) gives other cutoffs.

The original choice of input remains unrestricted. The 45-entry histogram bound is open for general inputs. Large deviations of different pairs need not be charged separately since their signed differences already combine in the histogram.
