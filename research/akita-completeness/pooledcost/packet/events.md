# Affine bounds for arbitrary events

Let $\mu$ be the original reached subprobability through L1 extended with a prospective raw L2 draw. Put $p=\int W\,d\mu$ for any $0\le W\le1$, L the total low energy and Z the total middle energy. Each line of [events.json](billing/events.json) supplies
$$
 \int WL\,d\mu\le a_Lp+h_L,\qquad
 \int WZ\,d\mu\le a_Mp+h_M .
$$
The eight fields are a reference mass $p_*$, low threshold, middle level, joint threshold and the exact rationals $a_L,h_L,a_M,h_M$ in order. All lines hold at every p. A reference mass is used only for choosing a price. Earlier stops give zero. Weights may include all pass and opening tests. With weights on prefixes only, the same bounds apply to the raw conditional means.

## Disjoint groups before setup

Use the fixed first occupied column and the two chosen columns in J3 and J4 when occupied, as in pooledcost/activation.md and pooledcost/quotient/direct.md. The three cancellation costs together are at most $3/2^{128}$ on the raw law. For a nonzero request choose a response row r below 60 containing one of the first column's nonzero digits. For a zero request all the energies vanish.

Write $B_t=\{28+8t+v\bmod64:0\le v<8\}$ for the eight T1 groups in a live residue t. The 31 interior F0 groups $F=\{3c\bmod64:153\le c\le183\}$ meet the blocks in 6, 3, 3, 3, 2, 4, 5, 5 groups in order. Obtain eight T1 groups and one more group at worst as expensive as B1, using at most five groups of F.

* If r is five modulo eight then r is at most 53. Its early B1 group 22 or 23 is disjoint from $B_5$, which already uses just four groups of F.
* Otherwise if only one residue is live through row 108, at least one of J3 and J4 is free. Use the last T1 row from pooledcost/lastrow/README.md, at d=1. This supplies a second distinct block, of residue five. With two or more live residues there are already two distinct blocks. Of the two choose a block with the smaller overlap, at most five. Choose one further group outside F from the other block. A T1 price can always use the larger B1 error.

The eleven T0 groups of one fixed active root row advance by three modulo 64 and meet the chosen block in at most three positions. After removing the extra group, seven whole groups remain available. After choosing those seven, F has at least $31-5-7=19$ groups left. [aggregate_events.py](billing/aggregate_events.py) checks all row and residue incidences. The group choices here and the choice of mark within each group use only pre-setup information. No subsequent success is imposed on another marginal calculation.

## Marked side prices

For a marked side let $X=L_i-4816$, an integer between −4816 and 9520. Use the conditional moment comparison through order 16 of lowcost/low_charge.md, pooledcost/slots.md and pooledcost/lowmarks/events.md. For an integer polynomial P of degree at most eight an upper on the integral of its square before selection is
$$
 A=\mathbb E_{\rm ref}P(X)^2+
    \sum_{i=0}^{16}|[x^i]P(x)^2|\,e_i .
$$
The reference law is the full independent balanced digit law. For $e_i$ use lowcost/tailsingle.py's error at −1 for T1 and 4 for one T0 slot. Row 109 uses its own local success. At B1 multiply each T1 error by four. A terminal zero increases the density by at most sixteen on the nonnegative square in the L2 mask comparison, hence increases the second norm by at most four at every order. This is the argument of pooledcost/quotient/direct.md applied to each individual nonconstant label. The reference constant stays unchanged.

[mark_prices.py](billing/mark_prices.py) tries rounded orthogonal polynomials and rounded multiples of $\sum_{i=0}^d p_i(v)p_i(X)/\langle p_i,p_i\rangle$ for candidate contact v. These choices affect only which witnesses are tried. For every accepted polynomial it verifies integers $z>0,b\ge0$ satisfying $iz\le b+P(i)^2$ at every integer i above $b/z$ through 9520. The remaining integers satisfy it automatically. There are 438507 nontrivial checks. Applying [JointEnergyTail.square](../pool/modules/JointEnergyTail.lean) gives the side slope $4816+b/z$ and intercept $A/z$. Use the cheapest of the valid offers separately for each kind of mark.

## Interior F0 and selection

[event_prices.py](billing/event_prices.py) prices 23 common thresholds $224t$. Between known thresholds use upper chords for the positive part. For each of the four priors of [signed.md](signed.md) use the fourteen nonnegative rates of [the low mean proof](activity.md). These are new fits for each threshold. The one-slice prior is averaged over the sixteen origins of a whole group. All count inequalities are checked by exact cross multiplication on denominator $64^{12}$ before integration, 771420 tests. Take the largest group price over classes at each common threshold. Also allow the exact cap $C=14336$ with zero excess.

Write $(a_i,h_i)$ for the four kinds T1, B1, T0 and F0 in that order. For $s=0$ or 19 use
$$
 a=16(8a_1+a_2+7a_3+sa_4),\qquad
 h=16\frac{5000000001}{5000000000}(8h_1+h_2+7h_3+sh_4)+1024 C\epsilon ,
$$
$$
 \epsilon=1.000421(3/2^{128}+218/2^{289}+1/2^{244}+3/2^{95}).
$$
This allows the chosen-column losses, the live T1 half projections of pooledcost/twosides/setup.md, last-row and early B1 failures under L0 normalization. These losses refer to events at or before setup, hence can use the full prospective cap on that mass without an L1 factor. On the complement use the actual setup-independent L0 pass normalization, then the L1 inverse lower bound on the nonnegative excesses. The slopes multiply the actual mass p. The same integral method applies on the unselected raw extension.

Either cap the other groups, or use the low mean proof after deleting the chosen whole groups. Every credited saving in that proof is at most 9519 per side on a full-group average. Removing one whole group therefore removes at least $16(C-9519)=16\cdot4817$ from its upper. Keep all the original exceptional charges. The same accounting applies to any deletion on the early cancellation event since its entire mean correction remains. Thus the low upper is the least of
$$
 7130966,\quad (a+16(48-s)C)p+h,\quad
 ap+h+7130966-16(16+s)4817 .
$$
For the middle use $512(224tp+b_t/10^6)$ with any one of the 32 common knots in [knots.log](certificate/knots.log), or the cap $512\cdot28672p$. The knots hold already conditional on S2.

## Tail conversion

For $h_L+h_M>0$ take $u=\lceil a_L+a_M+(h_L+h_M)/p_*\rceil$. Then $\mu(L+Z\ge u)\le p_*$ by [JointEnergyTail.event](../pool/modules/JointEnergyTail.lean). The same holds for L alone and its positive intercept. The middle level alone may equal the cap when the selected intercept vanishes, in which case the direct statement is for strict exceedance only. The joint and low claims include equality. [PacketTariff.low and PacketTariff.joint](../pool/modules/PacketTariff.lean) verify two numerical implications with rounded-up coefficients. No product estimate between low and middle, or between different columns, is used.
