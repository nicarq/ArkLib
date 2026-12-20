# When fixing a low target removes all remaining rank

In the [six T1 windows](../reverse/README.md#tests-before-observing-the-target), a missed comparison with $t'=0$ now needs **at least four live products**. With no live endpoint it needs **at least six**. The new exceptions together cost less than $2^{-2023}$ on the one-proposal law. These are necessary conditions. The [support refinement](layouts.md) excludes four or five live products as well.

Use the [ideal shared tape](../historymass/README.md#experiment) for a fixed admitted root and ordinary query. Fix the setup-independent early coins as in the original comparison. Retain the earlier [activation exclusions](../shifts/argument.md#which-rows-are-active). A row is live if it contains a nonzero fixed entry or touches a nonzero root digit row. On the activation event these are exactly the nonzero rows. The [earlier zero-rank argument](../reverse/zero.md) handles $d=0$, high bands and $d=h$. We consider low bands with $0<d<h$, $w\ge8d$ and $t'=0$.

## Encoding the rows together

Let $n$ count live rows, $e$ live endpoints and $h=2n-e$ retained halves. The target reads a set $K$ of $4h$ big entries within a single low band. Write $Z_K$ for the dual supported there and $X^*$ for the dual on the first 256 big entries. The earlier images $z=T_0[I_b]$ have dual span $L$ and whole rank $r$. Use the [two component fields](../frequency/argument.md#observations-and-ranks). On sign $s$ put
$$
 r_s=\dim L_s,\qquad c_s=\dim(L_s\cap X^*),\qquad
 a_s=\dim(L_s\cap Z_K).
$$
Write $f_s$ for the rank of the interior products modulo $L_s$, $u_s$ for the further increment from the endpoints and $j_s=f_s+u_s$. Thus $t=j_++j_-$ is the rank before exposing the target. The retained scalar dimension divided by 1,024 and rounded down is $d$. We have
$$
 f_++f_-+\max(u_+,u_-)\le d\le t,\quad
 a_++a_-+t=w\ge8d,\quad a_s+j_s\le4h .
$$
Indeed $t'=0$ puts every row of $B(z)$ in
$H_s=(L_s\cap X^*)+Z_K$.
Subtracting its part in $L_s$ represents its class modulo $L_s$ by a vector in $Z_K$. This gives the formula for the intersection rank $w$. In particular $r\ge8d-t>0$. A nonzero root digit row has a [short unit entry](../carry/argument.md#local-linear-observations), so both $r_s\ge1$.

Let $m$ count omitted slots of active T0 images at the two outer cuts. For $e=0,1,2$ respectively we may take $m\le0,10,17$. Each cut image touches the adjacent endpoint. The [layout scan](zero.py) gives at most six missing slots in blocks 23–26.

Outside the new exceptions, **both** signs must satisfy
$$
 16r\le3\left[m+n c_s+j_s(4h-a_s+n-j_s)
                   -(n-e-f_s)u_s\right]. \tag{1}
$$
To prove this choose $f_s$ interior basis rows modulo $L_s$, then extend by $u_s$ endpoints. Record the basis indices separately. A pivot entry on one sign recovers its full short slot by shortness. For a fixed set of basis indices the following numbers of slots suffice.

| Rows | Count | Slots per row | Known space |
|---|---:|---:|---|
| Basis | $j_s$ | $c_s+4h-a_s$ | $H_s$ |
| Other interiors | $n-e-f_s$ | $c_s+f_s$ | Low part of $L_s$ plus the interior basis |
| Other endpoints | $e-u_s$ | $c_s+j_s$ | Low part of $L_s$ plus the whole basis |

Choose coordinate pivots by index from each known space. Decode the basis first. The remaining interiors use only that basis's interior rows. Add the missing $m$ slots. This reconstructs every digit of every active earlier image, hence $z$. The total number of slots is the bracket in (1). Each slot costs at most $3\cdot2048$ bits. For a fixed code, strict violation saves at least 2,048 bits against $32768r$. Since $z$ is uniform on $q^{1024r}>2^{32768r-1}$ values with $q=2^{32}-99$ and $r\le422$, the probability is below $2^{-2047}$.

## One earlier image forces a projection

Consider the slots contributed to one row by one active T0 image. If the row must lie in a fixed space on one sign, the projection of that space onto those slots must be onto, outside a further exception. Otherwise choose a fixed nonzero relation on these slots. Record the other ten slots of the image, leaving out one with nonzero coefficient. The relation determines the omitted projection and shortness recovers the slot. This individual image is uniform because its root digit row has a unit entry. The probability is at most
$$
 8^{20480}/q^{2048}<2^{-4095}.
$$
This uses the marginal of the chosen image. Other images may depend arbitrarily on it.

Apply the test to $H_s$. A single image can supply at most $c_s-a_s$ slots **outside** $K$ in any row, since projecting $H_s$ away from $K$ leaves that dimension. When $f_s=0$, apply the test also to $L_s\cap X^*$ on each interior row. Then a single image can supply at most $c_s$ slots in that row altogether. Both tested spaces are fixed by the input and mask. We bound the event of a relation without conditioning on the ranks that require it.

## Which small masks survive the count?

The [integer enumeration](zero.py) relaxes $c_s$ to $r_s$ in (1). It tries $0\le f_s\le n-e$, $0\le u_s\le e$ and every admissible $d,r$. It suffices to split $8d-t$ between the two $a_s$. Decreasing either actual $a_s$ only relaxes (1) and the capacity bounds. For each split, round (1) up to the required integer lower bound on each $r_s$, also imposing $r_s\ge\max(1,a_s)$. The sum of the two lower bounds must be at most $r$.

No mask with $n\le2$ survives. Neither does any mask with $e=0$ and $n\le5$. At $n=3$ every survivor has $d=1$, $f_+=f_-=0$ and $u_+=u_-=1$. Thus $a_++a_-\ge6$.

**One endpoint.** Here $r=6$, so $c_s=a_s$ on both signs. All active slots lie in $K$. An active image cannot cross a row boundary because columns 255 and 0 lie in distinct bands. A complete image in an interior would need eleven slots, while the smaller $c_s$ is at most three. Thus only the sole endpoint can receive active images. Its $4h=20$ available slots and at most ten missing slots cannot hold three eleven-slot images. At least three are necessary for rank six.

**Two endpoints.** Here $6\le r\le8$ and the count fails if $m\le6$. Only blocks 27 and 28 remain. They have no fixed prefix, so an active earlier image must touch the live interior. On the smaller $c_s$ it supplies at most four slots there. On the sign with smaller $c_s-a_s$ it supplies at most one slot outside $K$ in each row, since the two dimensions sum to at most $8-6=2$.

That image must cross into a live endpoint. In block 27 the only endpoint split has ten interior slots. In block 28 the first split has nine. The last split has one interior slot and ten endpoint slots in columns 0–9. In this case the live rows are 0, 7 and 8 relative to the window. Within the chosen band $K$ occupies offsets 0–3 and 52–63. At least six of columns 0–9 lie outside $K$, a contradiction. The scan checks every interior index and low band directly.

## Exception budget

The six windows, four low bands, $2^9$ masks and two signs give $N=6\cdot4\cdot512\cdot2$ choices. Each has at most $2^9$ basis subsets and two projection tests per row and earlier image. The basis subset determines both increments by counting its interior and endpoint indices. There is no further union over ranks or pivots. The new raw cost is below
$$
 N\left(512\cdot2^{-2047}+2\cdot9\cdot211\cdot2^{-4095}\right)<2^{-2023}.
$$
Use the [earlier selection factor](../reverse/README.md#combining-the-probabilities) $251/250$ for joint reached mass at L2. The earlier activation and zero-rank exceptions retain their own allowances. The argument changes no setup entries, messages or retries.
