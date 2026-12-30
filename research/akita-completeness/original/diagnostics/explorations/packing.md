# What sparse lists remove from (75)

Use the original prior of [(75)](../sign_carry.md). Let the earlier data include the fresh supports but no L₂ signs. On each such leaf define
\(C(s)=J(s)1_{V^c}(s)\) with the original coverage, minimum count and all gates evaluated separately on each sign vector. Keep failed proposals with zero cost. The 930 bits are independent and uniform here.

Choose one of the [three list rules](06.md) per leaf. We may pad the chosen syndrome by zeros. There is no surjectivity hypothesis. For each s let its neighborhood consist of other signs within distance 2h with identical chosen syndrome. Write N(s) for the eighth highest cost among them, padded with zeros.

The following bound is sufficient, with the same prior on both sides.

\[
  E\min(C,N)\le 4060/2^{150}
    \quad\Longrightarrow\quad E C < 4061/2^{150}.
\]

The strict slack comes entirely from the cost we can remove. To see this, use Hamming **spheres** of radius h. The sphere size is the number of h-subsets of 930 coordinates, since flipping the differing positions is bijective. At a common sphere point and fixed label, take a minimum-cost center among those with positive excess. All other such centers are neighbors of this center and have at least its cost. Eight others would violate positivity. Hence the sum of excesses at that point is at most eight times the charge cap per label. Sum over sphere points and divide by the sphere size. The average excess is strictly below \(2^{-150}\) even if all earlier histories survive.

[The private Lean checks](../SignCarryScope.lean.in) separate three claims.

* `sign_list_excess` proves this incidence estimate for a finite mean with a common volume, cost cap, nonnegative cutoff, local count at most eight and the stated price comparison.
* `sign_list_price` checks the exact binomial comparisons at (rank cap, radius) equal to (0,27), (80,44) and (512,195) by kernel reduction.
* `sign_list_budget` averages strict leaf bounds under the unchanged finite mean given the displayed remaining estimate.

The Hamming interpretation, the split of the stock prior and application to C above are written deductions. The Lean checks do not verify a stock instantiation. No additional payment is available for combining the three choices. Nothing changes (33), the first-passing distribution or later stages.

## Necessity of the residual information

A cost depending only on the chosen syndrome is unchanged by truncation. Indeed, in each sphere through s, the whole neighborhood need not be present. Instead fix any h-subsets of the 930 positions and group them by syndrome. Some class has more than eight elements by the price comparison. XOR any one with the others to obtain eight different nonzero kernel vectors of weight at most 2h. Translate these vectors by s. This argument needs linear labels, including the zero map. Thus the estimate removes isolated excess but cannot help with clusters on which the cost is constant. It gives no evidence about whether those clusters occur under the actual folds.
