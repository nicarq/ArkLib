# Testing dependent bands together

## What is random

Use the [fixed experiment and layout](shared.md#experiment). Write $F=\mathbb F_q$, $q=2^{32}-99$. Keep $r\in[1,8]$ representatives of the globally distinct nonzero compression bands. The digit matrix $D$ has $256r$ columns, with rows indexed by $(s,c,\ell)$ for selected positions $59\le s<128$, chunks $0\le c<8$ and planes $0\le\ell<11$. It reads all eleven balanced digits of each field word, in base eight, low first. The constraint space $C$ of dimension at most $d$ is fixed before drawing the setup. We bound the chance that the columns of $D$ are dependent modulo $C$.

Here is a sufficient law. We may first fix some shared data $Z$. For every such value, the vectors of raw field words across the $r$ bands at $(s,c,u)$ have the form
$$
        T_{s,c,u}=h_{s,c,u}(Z)+A_s X_{s,c,u},\quad 0\le u<256 .
$$
The $X$ vectors are independent uniform vectors over $F$ across all selected triples, conditional on $Z$. The matrices $A_s$ are fixed. The shifts can depend on the same $Z$ at every position. For example, write the selected rows of the root matrix as a sum of linear combinations of shared generator rows and position-specific generator rows, using $A_s$ for the latter. Require the stack of **all** generator rows to be independent over each large CRT field. The image of the stack on an ideal setup is then uniform by surjectivity and equal fiber sizes. Take $Z$ to be the shared images. This test precedes all acceptance conditions. The shift preserving the statistic in [the replacement](shared.md#returning-to-the-real-draw) need not preserve $Z$.

## Which positions count

For a fixed nonzero $\lambda\in F^r$, each row of the current column group applied to $\lambda$ is a combination of digit values. Apply the following test at position $s$.

1. Terms with zero linear part are known translations. Merge exactly identical affine forms locally by summing their weights. Drop terms with zero resulting weight. If nothing remains, skip the position.
2. Project the column space of $A_s$ to the remaining coordinates, taking one representative of each merged form. Require a direction with either one or two nonzero entries in this projection.
3. For a two-coordinate direction, the two varying forms must have different linear parts. If they have opposite linear parts, require opposite constant parts as well. It suffices to find **one** direction satisfying these rules.

Use at least $k$ positions for each $\lambda$. The selection may depend on the line spanned by $\lambda$. It can also depend on $Z$ if the conditions hold for every value, with the same lower bound on $k$. Use positions for which the test works for all chunks and coefficients. Discarding rows is only for bounding each particular event. The matrix itself, the tape shift and the constraint space are the same for the entire argument.

With zero shifts, any one linear relation among $r$ nonzero, pairwise distinct coordinate forms is allowed, and it can change with $s$. Indeed each projection has codimension at most one. A full space contains an axis. A hyperplane contains an axis if a coefficient of its equation vanishes. Otherwise one can cancel two nonzero coefficients with a vector supported on that pair. A one-coordinate projection is full because its form is nonzero. The same reasoning permits arbitrary shifts if no two linear parts are equal or opposite.

**Changing duplicates.** Suppose two forms agree at a position and the seven remaining representatives are independent. A line is lost exactly when its only nonzero weights are opposite on this pair. The forward implication follows by considering the seven independent coordinates after merging. The reverse implication is [onePair](Coupled.lean). Thus when the duplicated pair cycles through all 28 pairs at 69 positions, no line loses more than three positions. [duplicateBudget](Coupled.lean) counts the survivors given this frequency bound. This works even though there is no position at which all eight bands are distinct. The same reasoning applies to a single zero coordinate with seven independent forms, where the exceptional line is the corresponding axis.

## One linear test on one word

Fix a counted position and a word. Hold $Z$ fixed. Write $D_\ell(x)$ for digit $\ell$ of the centered lift and $D(x)$ for the eleven-vector. We need an upper bound $P_w$ for
$$
     \Pr\left[\sum_b \lambda_b D(T_b)\in U\right]
$$
for any affine $w$-dimensional subspace $U$ of $F^{11}$. Write $G=2^{32}/q$ and $p=7/8$. We will show
$$
                         P_w^3\le G^6 p^{30-5w}.                         \tag{1}
$$
When $w\ge6$ the bound is automatic. We only need $0\le w\le5$.

Split the projected space as the direct sum of the chosen direction and a complement. Normalize the first varying coordinate to be $X$, uniform independently of the complement, by translating the uniform direction parameter. All other terms except possibly a second coordinate are fixed by the complement. In the two-coordinate case this second value is $Y=\alpha X+H$ with $\alpha\ne0$. Over the random complement the affine offset $H$ is constant or uniform independently of $X$. We can fix the other complement variables while retaining uniform $H$ whenever its linear part is nonzero. The other terms may then depend on all of $H$.

**Recovering the input.** For one varying coordinate, or when the weights satisfy $\lambda_i+\alpha\lambda_j\ne0$, fix the complement. The weighted sum of all eleven digits with weights $8^\ell$ recovers $X$ in $F$. See [pairRecovery](Coupled.lean). Each digit of the output has at most 64 possible values after fixing the complement. Some $w$ coordinates distinguish all members of $U$ by linear elimination. The probability is at most $\min(1,64^w/q)$.

Suppose the weights cancel. Two equal outputs force the differences of corresponding digits to satisfy $\Delta y_\ell=\alpha\Delta x_\ell$ in $F$ by [relativeDigit](Coupled.lean). If the inputs differ, some digit of $X$ differs. Hence $\alpha$ must be a ratio of nonzero integers with absolute values at most seven. Outside those ratios we have the same injective estimate.

**Counting forced positions.** For the remaining cases project $U$ to the low ten planes. The dimension of its prefix projection increases by at most one at each plane and by at most $w$ in total. At least $10-w$ planes have no increase. At each such plane continued membership prescribes a unique next coordinate from the preceding output coordinates. Fix the set of these planes in advance. A prefix already outside the projection gives zero continuations. Every low string describes a unique residue modulo $8^{10}=2^{30}$ and has at most four centered lifts. Replacing uniform $X$ by a uniform low-digit grid in an upper bound costs $G$.

**Small slope.** Write $\alpha=a/b$ in coprime integers and assume $2\le A=\max(|a|,|b|)\le7$. Exchange the two coordinates if necessary to make $b$ odd. Fix the complement. The centered lifts $x,y$ satisfy $by-ax=\Delta$ where $\Delta\equiv bH\bmod q$. Their ranges give at most $|a|+|b|\le2A-1$ choices of $\Delta$, since the enclosing interval has width at most $(|a|+|b|)(q-1)$. For each candidate, $y$ up to any of the low ten planes is determined by $x$ up to that plane by solving the congruence modulo $8^{\ell+1}$. This extends to every low string because $b$ is odd.

At a forced plane the residual $b y_\ell-a x_\ell$ has a prescribed value in $F$ and therefore in the integers, since its range has width at most 98. Two solutions differ by a multiple of $(b,a)$, up to interchanging the variables as in [slopeProgression](Coupled.lean). The largest coordinate difference along one primitive step has size $A$. There are at most $1+\lfloor7/A\rfloor$ choices for $x_\ell$. Sum over candidate lifts on the full grid. The bound is
$$
            (2A-1)G\left(\frac{1+\lfloor7/A\rfloor}{8}\right)^{10-w}.
$$
We never condition the grid on a successful lift.

**Opposite forms.** With cancellation, $\alpha=\pm1$ and constant $H$, the pair test leaves only $Y=-X$. The [opposite-sign carry recurrence](../strips/sign.md#the-joint-law-of-the-carries) gives at most seven possible low digits of $X$ at each forced plane given the past. This costs $G(7/8)^{10-w}$.

## A random offset with two possible carries

Suppose $\alpha=\varepsilon\in\{-1,1\}$ and $H$ is uniform. Now $X,Y$ are independent and uniform, but the other terms can depend on $H$. Reindex the centered pair by $x$ and the integer $\delta=y-\varepsilon x$. It lies in $[-(q-1),q-1]$. There are at most eight choices of $\delta$ per low ten-digit string and at most four of $x$. Fix the **whole** $\delta$ first. All other terms are then known. For a given low prefix of $x$ and the next digit $x_\ell$, the corresponding digit of $y$ is
$$
    y_\ell=\operatorname{bal}(\varepsilon x_\ell+\delta_\ell+c_\ell),
    \qquad \operatorname{bal}(n)=((n+4)\bmod8)-4.
$$
We can use ordinary digits of $\delta$ in $0,\ldots,7$. For the lower $\ell$ digits put $n=8^\ell$ and $a=-4(n-1)/7$. The balanced representative $x_{<\ell}$ lies in $[a,a+n-1]$. With $\delta_{<\ell}$ the least nonnegative residue, the carry is
$$
      c_\ell=\left\lfloor
          \frac{\varepsilon x_{<\ell}+\delta_{<\ell}-a}{n}\right\rfloor .
$$
Given only the lower digits of $\delta$, this is in a pair of consecutive integers, by [carryWindow](Coupled.lean). The first integer can depend on that lower prefix.

For sign $+1$, the number of $x_\ell$ hitting a specified residual $y_\ell-x_\ell$ is at most $m(h)=\max(h,8-h)$ with $h=(\delta_\ell+c_\ell)\bmod8$. This follows by translating the digit alphabet to $0,\ldots,7$ and separating the two wrap cases. For sign $-1$, set $x'_\ell=-1-x_\ell$. Then $y_\ell+x_\ell=y_\ell-x'_\ell-1$ and the shift in the same jump calculation increases by one. Use the maximum over the two possible carries. Whatever the initial shift, the sum of these maxima over the eight values of $\delta_\ell$ is **52**, by [jumpCount, shiftedTargets, twoCarries and shiftedCap](Coupled.lean).

For each full $\delta$, the number of low strings of $x$ is bounded by multiplying the corresponding maxima at forced planes and eight at other planes, using the prefix tree of $x$. The target can depend on future digits of $\delta$. Crucially, this upper bound itself only uses a product of factors depending on the prefix of $\delta$ through the current digit. Thus we may sum over $\delta$ from the last digit backwards. [prefixProduct](Coupled.lean) proves this finite sum inequality for weights with a prefix dependence and a uniform bound on the sum over the current letter. A forced plane contributes at most 52 pairs instead of 64. Restoring both lift counts gives
$$
      \frac{8\cdot4\cdot8^{20}}{q^2}\left(\frac{52}{64}\right)^{10-w}
          = 2G^2(13/16)^{10-w}.
$$

**Why the offset hypothesis matters.** Take $S=(8^{10}-1)/7$ and fix $Y=-X-S$. Except for the $S$ words whose centered lift wraps, the ten low digits of $y$ are $-1-x_\ell$ since these digits all lie in $[-4,3]$. The ten sums therefore equal $-1$ simultaneously for at least $4{,}141{,}575{,}508$ of $4{,}294{,}967{,}197$ inputs. The last digit can be free, giving an affine line hit with probability above 96%, violating (1) at $w=1$. This is a counterexample to using a uniform estimate on an arbitrary frozen opposite offset. It gives no rejection estimate for an honest history. See [exact counts and small grid checks](digits.log).

## Combining words without assuming independent digits

[Exact rational arithmetic](bounds.py) verifies (1) for each dimension and every slope height, capping each bound at one. Now expose the $256$ groups of $r$ columns in order of the coefficient $u$. At the first dependent group some nonzero $\lambda$ has
$$
          D_u \lambda \in C+\operatorname{span}\{D_v:v<u\},
$$
where the span uses all columns of all previous groups. For this fixed line restrict to $k$ counted positions, with $N=8k$ words. Conditional on $Z$ and the previous groups the right side projects to a fixed space of dimension at most $d+ru$, and the current words are still independent. This is where independence of the residual inputs across coefficients is used.

Project the space onto all but its final word. The dimension of this projection plus the dimension of the kernel is the original dimension. Each nonempty last-word fiber is an affine translate of that kernel, with the same dimension regardless of the preceding words. Apply the one-word bound to this fiber and iterate on the projection. [productBound](Coupled.lean) proves the two-factor cardinality step by summing over the first inputs and injecting each fiber into the second inputs. The dimensions $w_i$ sum to at most $d+ru$. Thus the probability for this line is at most
$$
       G^{2N}p^{10N-(5/3)(d+ru)} .
$$
Choosing positions separately for each line costs no additional union over subsets. The number of lines is $L_r=\sum_{i=0}^{r-1}q^i\le2^{32(r-1)}$. For a bound valid up to eight bands, enlarge $r$ to eight. The geometric ratio going backwards from $u=255$ is $p^{40/3}<1/2$. The probability of any failure is at most
$$
            2L_8\, G^{2N} p^{10N-(5/3)(d+2040)}.                      \tag{2}
$$
The [integer checks](bounds.log) cube both sides before comparing. Taking $k=69,d=272$ gives less than $2^{-96}$. For $k=69,d=4$ it is below $2^{-182}$. At $k=66,d=256$ this estimate alone misses even $2^{-89}$. This is a sufficient rank estimate and imposes no change on the protocol.
