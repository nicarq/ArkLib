# Exact one-column distributions do not determine joint failure

This is an obstruction to a particular proof strategy. We construct probability laws on a relaxation of the [last exterior test](README.md#why-the-six-tests-reduce-to-one). We do **not** construct an admitted root, an honest mask draw or a failure of Akita. In particular the non-image energies below need not arise from a common signed convolution, actual partial openings or actual compression products.

## Common data

Let all 300 images be independent arrays of 128 uniform field words. Use their actual balanced packing. Start on the full $2^{32}$ grid of words. The [independent cell histogram](../historymass/columns.py) has mean $\mu=4816$ and variance $104\cdot1513$. Within this grid all 2,400 cells are independent, including the different digit planes of the same image. Conditioning on valid field words gives the field distribution. For $N$ words the removed probability is at most $99N/2^{32}$. Subtract this quantity from a grid lower bound, or divide a grid upper bound by $1-99N/2^{32}$. The field cells themselves need not be independent.

Let $t_j$ count all T2 cells at column $j$. Use the deterministic center
$$
 u^0_j=20334+224{\bf1}_{80\le j<272}
           +4816{\bf1}_{j<240}+4816t_j .
$$
In particular the 24 exceptional opening cells use the ordinary center, avoiding a gratuitous increase of 9,520. Let $I_j$ be a bit of probability $p$ independent of the entire image array, and set
$$
 \bar E_j=u^0_j + g I_j+\sum_{i\ \mathrm{retained\ in}\ j}(X_i-\mu).
$$
For any fixed choice depending only on the images, each column has exactly the same conditional distribution given every image in the two models below. Even its joint law across all possible local image choices is identical. The positive excess in the [family bound](families.md#deterministic-separation) is at most $g I_j$, with fourth moment at most $p g^4$. This conditional moment is bounded at every image array, so its outer second norm obeys the same bound.

* **Together.** Use a single common bit in all 512 columns.
* **Spread.** Write $p=a/b$ and draw a uniform integer $t$ in $[0,b)$. Set $I_j=1$ iff $(t+aj)\bmod b<a$. Each bit has marginal $a/b$. For both parameter choices below at most three bits equal one at once. [Enumeration](coupling.py) checks every $t$ and every column.

## A lower bound for all image choices at once

Use $g=6800$, $p=1/200$. Then $p g^4=10690688000000<12\cdot10^{12}$. In the common high state the margin in the sum of centered energies above $512R$ is 281,856 before adding retained deviations. If $\sum_j\bar E_j>512R$, convexity with weights $6-m_j$ gives
$$
 \sum_j A_j\ \ge\ 2064 F\left(R+
        \frac{6\sum_j(\bar E_j-R)}{2064}\right)>K .
$$
The table has positive slope immediately to the right of $R$. This implication holds for every allowed choice of images.

Let $Z_i$ be the sum of the eight centered cell energies of image $i$ on the reference grid, with variance $v=8\cdot104\cdot1513$. After removing the 90 mandatory images, 210 remain, of which 140 are optional. For *any* choice of 36 more to remove, the magnitude of the retained sum is at most
$$
 \left|\sum_{210} Z_i\right|+\sqrt{36\sum_{140} Z_i^2}.
$$
The second norm is at most $(\sqrt{210}+\sqrt{36\cdot140})\sqrt v<86\sqrt v$ by the triangle inequality. The field correction needs only the 210 images. Thus the probability that **every** choice fails all six in the together model exceeds
$$
 \frac1{200}\left(1-\frac{86^2v}{281856^2}
                      -\frac{210\cdot128\cdot99}{2^{32}}\right)>0.004410 .
$$
This lower bound allows even an observer of all the images to choose the positions.

## A smaller moment for the fixed design

Use $g=6100$, $p=11/2500$. The fourth moment is $6092170040000$, below even the smallest of the [individual ceilings](moments.log). For the [fixed choice](exterior.py), take a supporting affine function to the unrounded $P_m$ at $u^0_j+g$. If the two adjacent knots of the shifted cover have values $B_i,B_{i+1}$, its slope with respect to $\bar E_j$ is $s_j=6(B_{i+1}-B_i)/50$. Rounding up preserves the lower bound.

The summed intercept relative to the centered deviations is greater than $1.065258 K$. The variance of the summed linear term on the grid is $104\cdot1513\sum_j (t_j-m_j)s_j^2$. [Exact arithmetic](obstruction.py) bounds the probability of erasing the intercept margin by 18,563 ppm using Chebyshev. Removing invalid words in 174 images costs at most 514 ppm. Thus the together model gives failure probability greater than **0.004316**. See [the two lower bounds](obstruction.log).

## An upper bound for the same marginals

Condition on the spread model's $t$. Let $d_j,h_j$ be the minimum and maximum numbers of designated cells when we relax the block quotas, and $n_j=t_j-d_j>0$. For a candidate cell outside the mandatory set use
$$
 T_j(x)=\max_{d_j\le m\le h_j}
 P_m\left(u^0_j+gI_j+n_j(x-\mu)_+\right).
$$
Every possible local price is at most the mean of $T_j$ over the $n_j$ candidate cells plus one. Indeed, include all positive deviations, apply Jensen to the unrounded function, and allow one unit for rounding the result. There is no independence assumption about the chosen positions.

On the grid these means are independent across columns because the underlying cells are disjoint. Each has expectation $\mathbb E T_j(X)$ and variance $\operatorname{Var}(T_j(X))/n_j$. Upper-bound each sum by the sum with no raised columns plus three times the largest raised term. [The calculation](coupling.py) uses the exact histogram. For the integer failure test, the extra 512 rounding units must be included before the variance comparison.

The [results](coupling.log) give upper bounds of 26 ppm for $g=6100$ and 32 ppm for $g=6800$. They cover **any** failing choice, with the full field correction. [Lean](ExteriorLaw.lean) checks the two lower arithmetic bounds and the looser 32 ppm comparison. At $g=6800$ one coupling has simultaneous failure above 0.4410% while the other has even existential failure below 0.0032%. Sharpening the complete set of one-column distributions alone cannot distinguish these laws. A successful proof needs some further restriction supplied by the honest experiment.
