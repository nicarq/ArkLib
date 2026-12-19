# What can still contribute to missing all six tests

Use the [fixed-request experiment](../historymass/README.md#experiment). $R_2$ denotes reaching L2 before the search, with its original subprobability. $R_3$ means reaching L3. Write $B=\Pr[R_3,p_*=0]$ for missing all six sufficient tests there. A history counted by $B$ can still produce a successful proof. Keep the original order of drawing the masks, trying nonces and reusing the setup.

## A necessary distinction

With the zero root, both image products and all prior responses vanish. The [opening operations](../moving/points.hpp#L77) are homogeneous in their inputs. The [assembly](../moving/history.hpp#L74) takes digits of zero to zero, and the [compression suffix](../moving/source.hpp#L16) takes zero products and zero openings to zero bits. Thus every cell in all thirty blocks vanishes on every such reach. The twelve candidate projections have zero rank. For any of the formal joint masks the direct loss $L$ is zero and $Z=1$. The [native check](native.log) also reconstructs this case. No uniform small bound on the unqualified event of lacking randomness and cancellation can hold.

This input fails the activity condition in $G$. It also has $\bar E_j\le5\cdot4816=24080$ for every column, so it passes every one of the six tests. These conclusions use the centered energies of the tests, which may charge 4816 even for a zero image. On the other hand, inside $G$ the [distance test](../lowrankcost/projection.md#what-eligibility-forces) already forces at least one of the twelve candidates active for each low cell. Activity alone does not imply a free word.

## A deterministic alternative before L2 selection

For physical cell $r<1024$ let $v_r$ be the sum over the thirty blocks of the 31 largest absolute entries in that cell in each block. Every raw scalar in the cell has magnitude at most $v_r$, since a mask uses 31 distinct signed rotations. Put
$$
 v^{(0)}=v,\qquad v^{(i+1)}=\lfloor(v^{(i)}+8)/16\rfloor,
 \qquad d_i(v)=\min(8,v^{(i)}).
$$
For a passing response, [responseCaps](BlockCover.lean) gives these bounds on the magnitudes of its low, middle and high digits. Set $r_i=171(j-i)\bmod512$. The [layout](../residue/argument.md#column-layout) gives the response energy bound
$$
 Y_j=224\sum_{i=0}^2\left(d_i(v_{r_i})^2+d_i(v_{r_i+512})^2\right).
$$
Write $x_t$ for the actual packed energy of the T2 cell at position $t$. Positions are zero based. Define
$$
 \widehat E_j=Y_j+14336\,{\bf1}_{j<240}+224\,{\bf1}_{80\le j<272}
 +\sum_{\substack{3312\le t<5712\\t\equiv j\bmod512}}\max(x_t,4816).
$$
The partial opening costs at most $224\cdot8^2$ per occupied column. The 192 binary cells at positions $5712,\ldots,5903$ have energy at most 224 each. There are at most five T2 cells per column. Each costs its actual energy or the designated mean. The maximum works for every legal designation. All quantities on the right are determined before the fresh L2 masks are drawn.

Let $S$ be $\max_j \widehat E_j\le51500$. On $S$ every L2 pass gives $\bar E_j\le51500$ for all $j$, hence $p_*\ge.02$ by the [six-test calculation](../historymass/columns.md#charging-the-designated-cells-under-the-reached-law). With all $v_r\le4$ and $x_t\le4816$, the ceiling is $448\cdot4^2+14336+224+5\cdot4816=45808$, qualifying even at the 60% label. This argument establishes test labels. The previous exception for the actual probability falling short of a label remains in force. No setup distribution is inferred conditional on $S$.

## Applying the two projection estimates

Restrict the [previous price inequality](../lowrankcost/residual.md#consequence) to $G'=G\setminus S$, using the same $c_j$, gap $r$, $N=512$ and $T=809273472$. Keep the signed first-harmonic integral on **this same set**. It need not decrease on removing $S$.

In a [nonconstant product](../lowrankcost/collision.md#full-grid-coefficients) $F_jF_l$, write $a_\tau$ for the absolute coefficient of a term and $Z_\tau$ for the modulus of its expected character under the actual joint masks. The sum of coefficients in modulus is at most $T^2$. Use the following events for a fixed term.

* $H_\tau$ means at least one candidate meets the [48-bit projection test](../lowrankcost/projection.md#local-test).
* $D_\tau$ means some permitted low target satisfies the [fixed-root dimension test](windows.md#an-entropy-count-in-one-window) in some late window, in both fields for $k<4$ and in at least one for $k=4$.
* $W_\tau$ means the [partial projection credits](profile.md#a-joint-bound-with-arbitrary-dependence) sum to at least one.

Define $d_{jl}$ in normalized covariance units by
$$
 d_{jl}=10^{-12}\sum_{\tau:\neg H_\tau,\neg D_\tau,\neg W_\tau}
 a_\tau (Z_\tau-e^{-24})_+ .
$$
For the exact price, only $Z_\tau>e^{-24}$ can contribute. A conservative test can retain all terms with $L_\tau<24$, since $Z_\tau\le e^{-L_\tau}$ with the sum taken over all thirty blocks.

The previous $Q$ charge for $H$ is at most $65818\cdot10^{-12}$. The additional integrated charge for $D$ or $W$ when $H$ fails is at most
$$
 \frac{13}{2}\frac{T^2}{10^{12}}(2^{-2033}+2^{-56})
 < 2^{-2010}+6\cdot10^{-11}.
$$
Indeed $c_jc_l/r\le13/2$ on $G'$. The $D$ exceptions are simultaneous. For $W$ use $\int_{R_2,W_\tau} Z_\tau\,d\Pr<2^{-56}$ for each fixed term, then sum its coefficient and average over ordered pairs with denominator $N^2$. This calculation takes no union over terms. See [chargeFromMass](BlockCover.lean) and the [rational calculation](profile.log).

One possible remaining charge is
$$
 \Xi_{\rm rem}=\int_{R_2,G'}\frac1{N^2}\sum_{j\ne l}\frac{c_jc_l}{r}d_{jl}\,d\Pr .
$$
A [second estimate](pairs.md) caps the cost of a whole unresolved pair even when this absolute sum is large. Denote either this original charge or the smaller charge there by $\Xi$. With $C_V$ the [weighted ordered covariance of the leading squares](../pairmass/README.md#remaining-probability-question), we obtain
$$
 B\le\Pr[R_2,\neg S,\neg G]+\frac{200}{199}\left(.00358+
 \frac{17900}{11063}\left(
 65818\cdot10^{-12}+6\cdot10^{-11}+2^{-2010}+\Xi+
 \int_{R_2,G'}\frac{C_V-.000206}{r}\,d\Pr\right)\right).
$$
The L2 first-pass comparison is applied once to the eligible raw contribution. Other earlier selection costs are already included. In particular, if the outside mass is at most .0004, the signed integral is nonpositive and $\Xi\le1.1599\cdot10^{-6}$, then $B\le.003999983233<.004$. These are open conditions for arbitrary requests. [priceBudget](BlockCover.lean) uses the weaker $2^{-50}$ in place of $2^{-2010}$ for the strict inequality.

## A reduction to the initial coins

Use a single prospective L0 draw and the independent coins needed to form the [early rows](../localspan/proof.md#inputs), before any setup values. $p_\tau$ is the probability of a passing L0 draw with no early $H$ and less than one total credit from the seven early blocks. The relevant rows 4 through 60 depend only on these coins and the fixed request. Discard other restrictions on nonnegative terms, and use [first-passing domination](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) through L1 once. For every fixed term,
$$
 \Pr[R_2,\neg H_\tau,Z_\tau>e^{-24}]
 \le 2^{-2033}+2^{-21}+1.009\,{\bf1}_{\neg D_\tau}p_\tau .
$$
For the more conservative event $L_\tau<24$, one may instead use a [direct loss profile](profile.md#an-independent-bound-on-the-inexpensive-direct-test). Add the chosen line's joint probability bound to $2^{-2033}$ and the mass of $R_2,\neg D_\tau,\neg H_\tau$ missing that profile. The signed moment estimate alone does not bound the event $L_\tau<24$.

Put $a=(N^2T^2)^{-1}\sum_{j\ne l}\sum_{\tau:\neg D_\tau} a_\tau p_\tau$. Since $(Z-e^{-24})_+\le1$,
$$
 \Xi_{\rm rem}\le(13/2)T^2\,10^{-12}\cdot1.009\,a .
$$
Thus $a\le2^{-42}$ suffices by [earlyOnly](BlockCover.lean). This test deliberately ignores later cancellation, eligibility and the deterministic alternative. It can fail even when $\Xi_{\rm rem}$ vanishes. The [pair calculation](pairs.md#seventy-tests-on-the-initial-draw) gives a less stringent sufficient inequality on different events.
