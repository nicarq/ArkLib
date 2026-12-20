# Excluding four and five live products at zero remaining rank

Continue [the joint count](zero.md) on the same raw tape. A missed comparison at $t'=0$ requires **at least six live products**, outside the counted exceptions. The [scan](layouts.py) accounts for the actual cuts, possible nonzero slots and the dimension lost when a row has to vanish in specified positions. It does not sample inputs.

## Restricting the layout

Fix the input and early coins. Which earlier images have nonzero multipliers is fixed before observing the tape. Thus the encoder and decoder both know their slot positions. A layout in the enumeration allows a superset of these images. All missing-slot counts and row widths computed on a superset are upper bounds.

Write $x=r_+$, $y=r_-$, $a=a_+$, $b=a_-$, $(f,u)=(f_+,u_+)$ and $(g,v)=(f_-,u_-)$. As in [the first count](zero.md#which-small-masks-survive-the-count), we can decrease $a,b$ until $a+b=8d-t$. Define
$$
 o=\min(x-a,y-b),\qquad H=4h+o.
$$
On either sign the fixed space $H_s$ must contain every row. Its smaller dimension is at most $H$. By the [projection test](zero.md#one-earlier-image-forces-a-projection), each active image puts at most $o$ slots outside $K$ in any one row. If $f=0$ it puts at most $x$ slots in any interior row, and if $g=0$ at most $y$. Remove images that violate these tests or touch inactive rows. At least $\max(x,y)$ distinct images must remain. Require every live row strictly after absolute row 65 to receive at least one allowed slot. Earlier rows may have fixed data.

## A shorter code on the allowed slots

First choose basis indices as in the earlier count on one sign, say the first. Encode the interior basis, the remaining interiors, the endpoint basis, then the remaining endpoints. At each step use the cheapest known space on **either** sign. Each selected pivot still recovers a complete short entry. This gives the following caps.

* All rows have cap $H$. For interiors further cap at $x$ if $f=0$, and at $y$ if $g=0$. Denote the result by $I$.
* For endpoints cap $H$ at $x+f$ if $u=0$, and at $y+g$ if $v=0$. Denote the result by $J$. All interior values are then known on both signs.
* The $f$ basis interiors cost at most $I$ each. Other interiors cost at most $\min(I,x+f)$. The $u$ basis endpoints cost at most $J$ each. Other endpoints cost at most $\min(J,x+f+u)$. Interchange the signs for a second bound.

Each cap can be reduced to the number of allowed variable slots in the row, since the other slots are fixed. Giving the higher caps to the widest rows maximizes the sum of these minima. Add the possible omitted slots, multiply by three, and require at least $16r$ as before. The [scan](layouts.log) leaves no four-row case. The first count already covers five rows without endpoints.

## Five rows and one endpoint

Three cases survive, with $r=8,14,20$.

* For $r=8$ there are at most four allowed images, all in the endpoint, and at most six missing slots. All four must be active and independent on both signs, since each sign has rank at most four. Their at least 38 slots must project from a space of dimension at most 37. Use the [single-image projection argument](zero.md#one-earlier-image-forces-a-projection) with the four independent images together. In a fixed relation choose a nonzero coefficient, record all other images and ten other slots of its image. This costs less than $2^{-4095}$ in probability.
* For $r=14,20$, the upper bound on missing slots exceeds six, so only windows 27 and 28 occur. Also $o=0$. All active slots lie in $K$ and no active image can cross a row boundary. Each interior receives at least one complete image. On the smaller sign $r_s\le10$ and thus no interior can lie in $L_s$ alone, by the same fixed projection test on eleven slots. Here $f=g=1$. Choose a narrowest interior as basis. Its at most 22 slots cost at most two whole image values, each at most 32 units of 2,048 bits.
* At $r=14$ both endpoint increments vanish. The four remaining rows cost at most eight slots each, and at most ten slots are omitted. The total is at most $64+4\cdot3\cdot8+30<16\cdot14$ units. At $r=20$ the other interiors cost at most eleven slots each. Record all the endpoint's images including any missing part. At most four fit in $36+10$ slots. This costs at most $64+3\cdot3\cdot11+4\cdot32<16\cdot20$ units.

## Five rows and two endpoints

Only $r=22,23,24$ survive, with $f=g=0$, $u=v=2$, $d=2$ and $h=8$. At most ten omitted slots would contradict the first count. Thus both cut images are active and the missing total is 17 in window 27 or 28. In particular every live row has variable slots. Use $l=\lfloor r/2\rfloor$ and $o=\lfloor(r-12)/2\rfloor$ as upper bounds on the smaller sign rank and smaller outside dimension respectively.

For row $i$ let $S_i$ contain the actual active slot positions. Every interior belongs to $L_s\cap X^*$ on both signs. If an active earlier image has a fragment $T$ in **any** interior, the projection of this space to $T$ is onto outside the same projection exception. Consequently restricting a row to $S_i$ loses at least $|T\setminus S_i|$ dimensions, both in the interior space and in $H_s$. Indeed projection on those missing positions is onto, and every difference of two possible rows supported in $S_i$ vanishes there.

Take $b_i$ to be the maximum of this loss over the interior fragments. Use the cap
$$
 \min\{|S_i|,\ o+|S_i\cap K|,\ D_i-b_i\},
 \quad D_i=l\ \text{on interiors},\quad D_i=32+o\ \text{on endpoints}.
$$
The middle bound follows by projecting outside $K$ first. Each minimum may use a different sign, and all spaces here are fixed.

First use all allowed positions for $S_i$. For each interior take the **minimum** loss over its possible fragments, then the maximum over the three interiors, since each of them must have at least one fragment. This relaxes the test. Only four layouts survive, all at $r=22$. The [exhaustive check](layouts.log) tries every subset of the allowed images of size at least $\lceil r/2\rceil$ in those layouts, 72,219 subsets in total. Recomputing the cap on the actual support eliminates all of them.

## Probability charge

For a fixed request the layout scan needs no union over hypothetical active sets. Use at most $6\cdot4\cdot512\cdot2$ choices of window, low band, live mask and encoding sign. Allow $512^2$ pairs of basis masks for the refined codes, plus the previous 512. Their counts determine the sign increments. The cheapest spaces and pivot orders are deterministic after the earlier record. Use two fixed projection tests per row per earlier image plus the joint independent test as needed. [The integer check](layouts.py) bounds the combined new raw exceptions including [the earlier count](zero.md) by $2^{-2013}$. This changes only the error allowance used in [the final estimate](README.md).
