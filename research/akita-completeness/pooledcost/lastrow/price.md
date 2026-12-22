# Paying for the marked channels without a moment cutoff

Keep the [experiment and charge](../narrow/README.md#experiment-throughout), [last-row hypotheses](README.md), [parity prices](../coupled/README.md) and [sparse energy comparisons](../narrow/energy.md). The free-slot test only changes which existing low channels receive the marked price. It changes no part of the prover. The zero root has zero charge by the [zero-root calculation](../../zerorow/README.md).

## An additive error for every mask event

Use the original prospective L2 masks at a fixed prefix. For a marked low energy B define
$$
 X=B-4816,\quad\mu=\mathbb E_m X,\quad \nu=\mathbb E_m X^2,\qquad
 e=(\mu-4)_++(\nu-425^2)_+/1700 .
$$
For any event of mask probability p, the integral of B on the event satisfies **all** the marked affine upper bounds in [the column calculation](../coupled/README.md#pricing-a-common-event) plus e. The cap $14336p$ is immediate, and $\mathbb E_m B\le4820+e$. For the other lines take $a,b\ge0$ with $4ab\ge425^2$. Center X at its actual mean. Its second moment after centering is at most $\nu$. Applying [SlotDeviation.price](../pool/modules/SlotDeviation.lean) at $\sigma=425$ and adding the mean gives
$$
                 (4820+a-b)p+b+e .
$$
[LastWindow.event](../pool/modules/LastWindow.lean) checks this in shifted coordinates.

Use precisely the same decreasing slopes and common interval as before. In bounding a hinge, take the actual event that the energy sum is above the threshold. Its integral is bounded by the initial segment of the aligned sum of slopes plus the sum of the errors. Subtract the threshold times p and enlarge the initial segment to the positive part on the whole comparison interval. Thus **each hinge costs at most the sum of the errors**. An increasing convex polygon on the nonnegative range is a constant and a nonnegative combination of hinges, including the hinge at zero. Its largest slope bounds the sum of their coefficients. [SharedError.hinge and price](../pool/modules/SharedError.lean) check this implication. The ordinary unrounded guide has maximum slope $712260113/50$. With the opening comparison multiply this by at most $(2^{32}/q)^4+9/(2q^2)$, giving a common ceiling $L=14246000$. Charge the additive fee against this unrounded guide before taking upper chords and integer roundings.

On the appropriate raw good event suppose the second norms of $\mu$ and $\nu-157352$ are bounded by $b_1,b_2$. Extend both deviations by zero off the event. The inequality $(x-h)_+\le x^2/(4h)$ for $h>0$ gives
$$
 \mathbb E e\le b_1^2/16+b_2^2/158256400,
 \qquad 158256400=16\cdot425\cdot(425^2-157352).
$$
[SharedError.allowance](../pool/modules/SharedError.lean) proves the weighted inequality. At each fixed passing raw L0 choice use the following bounds before first-success transfer.

| Mark | $b_1$ | $b_2$ | Maximum count |
|---|---:|---:|---:|
| [T0](../slots.md) | 0.001734790 | 16.629482 | 176 |
| [T1](../coupled/side/overlap.md#integrating-the-marks) including [row 109](README.md#passing-to-the-low-cells) | 0.000000193 | 0.011369 | 1024 |
| [B0 high quotient](../slice/channel.md) | 0.676 | 6591 | 16 or 128 |

Each local comparison is applied to the nonnegative squared deviation after removing the other restrictions. In particular, when i is chosen using A, its T0 image is still marginally uniform for each fixed L0 choice. The setup has not been sampled when choosing i. At an overlap any single mark suffices. Counting all allowed fees overpays them.

## Enumerating the layouts

Use the live set A **modulo eight** in [the row argument](README.md#choosing-the-free-positions). Choose one occupied root column once to guarantee nonemptiness outside raw cost $2^{-128}$, together with the at most two choices for the free-slot test. For $d\ge3$ use the previous [multi-residue prices](../coupled/quote.log) without any new marks and with the error treatment above. Their maximum before error is 99,403,674,103.

For $d=1,2$ mark each T1 window for a residue in A. Add residue five from $109\bmod8$ if either three or four is missing in A, using the free positions on good draws. The windows are the groups $(28+8r+v)\bmod64$ for $0\le v<8$. This extra window applies only to the low energy. Use the original upper comparison for the other planes. When $d=1$ use the [narrow prices](../narrow/energy.md#conditional-prices) with $s=|A|$. When $d=2$ retain the [earlier prices](../coupled/README.md#from-energies-to-column-prices). Both are already verified for any resulting number of marked sides and the applicable F0 parity case.

For each active B0 slice b being used, add the 16 channels in group $3c_b\bmod64$ from the [quotient placement](../slice/channel.md), where
$$
                  (c_0,\ldots,c_7)=(141,142,143,145,146,147,149,150).
$$
Also mark a single active T0 row i, giving groups $(33i+3u)\bmod64$ for $0\le u<11$. The possible rows in a slice must have all the residues of their slots through row 108 in A. We use all rows passing this necessary test as candidates. The F0 side in each pair uses one group from $3c\bmod64$ for 32 successive c as in [the placement proof](../coupled/side/digits.md#which-side-to-choose).

* With one through seven active slices take b to be the first active one for both the quotient and the T0 row. The F0 range begins at 152 if $b<2$, otherwise 153. Maximize over possible first slices and rows.
* With all eight active take all eight quotients and start the F0 range at 153. Every slice has an active row. For each slice take the maximum over candidate rows, then choose a slice minimizing that maximum and use any active row in it. This choice uses no realized setup information.

Sum the prices over columns with the same pair of groups, keeping their actual bands, parity class and high flags. [The exact enumeration](price.py) gives the following maxima. The second column is the integrated sum of the earlier upper prices $v_j$, after subtracting $8W_j$. The third includes L times the additive energy allowances.

| Case | Price | Price with fees |
|---|---:|---:|
| $d\ge3$ | 99,403,674,103 | 99,403,678,956 |
| $d\le2$, fewer than eight slices | 145,587,260,024 | 145,656,343,244 |
| $d\le2$, all eight slices | 140,955,543,606 | 141,508,175,395 |

See [the log](price.log) for maximizers in the enlarged set. The common pointwise floor $a_*=-62000000000$ works since the image bin zero is among the candidates at every parity count, the guide is nonnegative, and the sum of the subtracted prices there is $8\sum_i n_i m_i(p_i(0)-1)=61812867840$.

## Reaching the price

Let $f_j$ denote the original price at the actual count in column j and $a_j$ its minimum. Set $E=\sum_j f_j-a_*+L\sum e$ on good prefixes and $E=S-a_*$ on exceptions. Then $E\ge0$ and $\mathbb E_{m,z} Y\le 8V+a_*+E$ for the full prospective mean over the mask set m and its one common opening point z. Integrate the nonnegative pieces $f_j-a_j$ using their own parity comparisons, the nonnegative constant $\sum_j a_j-a_*$ at mass at most one, and the errors using their local second norms. The resulting bound at each fixed passing L0 choice on the good part is $145656343244-a_*$.

For the [first-passing comparison](../../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) sum all earlier L0 failures. The resulting density on a passing value is at most the reciprocal of its **true coefficient pass probability**, which is independent of the setup at L0. Integrating the raw law restricted to passes with that factor therefore gives total mass one with unchanged setup. Since the good-part estimate holds uniformly for each such value, we pay only the L1 factor on it. By [the guard calculation](../guards.md#convex-comparison) this is at most $1/(1-1.7272\cdot10^{-10})\le5000000001/5000000000$. This use of the actual L0 pass probability follows [the low-side selection calculation](../twosides/README.md#original-first-success-measure).

For the exceptions use the full two-level factor $1.000421$ on raw terms. Besides the three L0 choices, pay the old T1 rank charge, [last-row loss](rank.log), [ordinary B0 losses](../slice/README.md) and sparse overflow. Add the existing selected charges for the common opening and 13,888 T1 cells from [the original transfer](../coupled/transfer.py). There is no moment cutoff. The total is at most
$$
 1.000421\left(3\cdot2^{-128}+218\cdot2^{-289}+2^{-244}
        +8\cdot2^{-199}+55\cdot10^{-15}\right)
        +204\cdot10^{-12}+13888(343+451)10^{-18}
 \le 216\cdot10^{-12}.
$$
Thus
$$
 \int E\le \frac{5000000001}{5000000000}(145656343244-a_*)
               +(S-a_*)216\cdot10^{-12}\le207656343410.
$$
With knee $(S-a_*)/8=71750000000$, slope 8 and chord factor $1/2$, [LastWindow.universal](../pool/modules/LastWindow.lean) applies [PooledColumns.integrate](../pool/modules/PooledColumns.lean) to give 11.816314924. With the less precise factor $1.000421$ also on the good part the result is 11.816475244. The [shared experiment](../../leanpool/experiment.py) checks the underlying tables and runs both scripts here. Lean checks the event inequality, error transfer and final numerical implication. The application to the sampler depends on the written physical comparisons.
