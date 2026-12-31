# Comparing lifts of the same low differences

[The paired bound](paired.md) retains differences modulo 16. That
information alone supplies no bound below 64 for a middle square.
Lift every low digit l to l−128. All lifts pass the L2 range test,
all low differences are unchanged and every middle digit is −8.
This demonstrates information loss only. The lifts need not be
realizable jointly as convolutions.

A stronger experiment keeps the difference modulo 256. For two
words and one output site write z for their raw response difference.
For a periodic price F define

    P(z) = max over 0 ≤ x < 256 of (F(x)+F(x+z))/2.

This removes the unknown contribution from the other rows. The
maximum is taken after observing z. It need not be attained with
the same translation at different sites. The following are exact
averages or outward intervals for three fixed mask pairs at one
site of an active T₁ segment under the uniform digit grid.

| Change from positive taps 0 through 30 | Low square | Middle square | Sum of squares |
| --- | ---: | ---: | ---: |
| Reverse the sign of tap 0 | 43 | 61.890625 | 104.890625 |
| Reverse all 31 signs | 43 | (47.39,47.40) | (90.39,90.40) |
| Move to positive taps 31 through 61 | 42.75 | (51.77,51.78) | (94.52,94.53) |

Run `python3 -I -B lifts.py`. All supports are legal by the colex
count. At rotation 127 the coefficient of packed entry i is the
difference at tap 127−i. The checker takes the transpose of
[pack](../../StockSource.lean) on these coefficients and convolves
the 128 independent uniform digits modulo 256. It maximizes F for
the low and middle prices separately and also for their sum.
The full grid is the reference law of [paired](paired.md) before
paying the field density. The checker also tries an ideal uniform
difference on each coset of 4ℤ or 8ℤ modulo 256. Even this gives
a worst coset middle price 44.75 under the same scalar maximization.

The first trial expected disjoint supports to win. For these taps
the reverse-sign pair gives the lower middle price. Reversing signs
doubles each selected coefficient, and the middle digit is sensitive
to the resulting carries. This is a candidate for a distributional
calculation, with no claim of optimality. A pair bound per site
does not handle the common shift across sites, average the original
support law or pay for the joint orientation event. No unrestricted
hypothesis is removed by this experiment.
