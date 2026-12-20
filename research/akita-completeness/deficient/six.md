# Zero remaining rank needs seven live rows and a varying interior

Use the ideal shared setup, the fixed request and the raw early proposal law of `residualrank/zero.md`. All row and direction tests below depend only on the earlier observations z and the fixed inputs. Retain the previous activation and rank exceptions. Use the additional endpoint comparison in `endpoint.md`.

A miss at zero remaining rank in blocks 23 through 28 now requires at least seven live rows. At least one of the seven interior T1 products must vary before fixing the target. The claim is a necessary condition for a miss. It gives no bound on the probability of the cases left. No message, tape, proof size, selection rule or retry count changes.

## Notation and the smaller endpoint space

Let n count the live products, with e endpoints. Put $K$ equal to the active target coordinates, with $|K|=4(2n-e)$. Write $E\subset K$ for the endpoint coordinates, with $|E|=4e$. Use the two component ranks $x,y$ of the observation space L of z. Set $r=x+y$. Let $f,g$ be the two increments of the interior products modulo L and $u,v$ the further increments of the endpoints, all before exposing the target. Write $P_0=L+\operatorname{span} B_{\mathrm{int}}$ and $P=P_0+\operatorname{span} B_{\mathrm{end}}$. The row vectors B are the observed digit multipliers. Dimensions add the two components unless specified.

The earlier exclusions leave only low bands with $0<d<2n-e$, where $d$ is the retained scalar dimension in units of 1,024, rounded down. They give
$$
 P\subset L+Z_K,\quad t=f+g+u+v,\quad
 \dim(P\cap Z_K)\ge 8d,\quad d\ge f+g+\max(u,v).
$$
Here $Z_T$ denotes the dual supported on T. We can now require
$$
 P\subset P_0+Z_E,\qquad \dim(P\cap Z_E)\ge 8\max(u,v).                           \tag{1}
$$
For the first inclusion, fix all interior products before revealing the endpoint multipliers. If an endpoint direction remains after this reveal, apply `endpoint.md`.

For the dimension requirement, fix the interiors but defer the endpoint multipliers. The endpoint halves have conditional scalar rank at least $1024\max(u,v)$ since one varying sign embeds in their retained halves when the other is fixed. Consider a fixed nonzero sparse output functional. Its pullback on $K\setminus E$ is fixed. A failure on the kernel after observing the endpoint values requires the pullback on E to lie in a translate of $P\cap Z_E$. Whole products only enlarge the possible observation space. The digit-list bound of `frequency/argument.md` applies to this translate. In the one-factor case intersect the translate with the paired subspace first. Its direction is the intersection of the two linear spaces and has at most half the dimension by the same shift argument. Thus when the second inequality fails, the sparse union costs at most
$$
 2^{450} 16^{1024(8\max(u,v)-1)} q^{-1024\max(u,v)}<2^{-3645}.
$$
For $u=v=0$ the inequality is automatic. This proves (1) outside paid cases without selecting a test by the observed output.

In particular when $f=g=0$ one can replace K by E throughout the zero-rank count. The interiors lie in L. This also excludes the case of only endpoint variation before the full target reveal.

## Whole-image rank increments

The count uses `residualrank/layouts.md` and one conditional refinement. For any chosen set S of previously encoded rows reveal the complete T0 images meeting S, including portions outside the window. At the next row i let $\Delta$ be the additional whole rank of all newly touched T0 images. Their conditional distribution given the previous images is uniform affine on $q^{1024\Delta}$ points. The rank is fixed by the input matrices and row indices.

Let $W_i$ be a possible space of row i on one sign, determined by the earlier record. Count only the positions of the as yet unknown images in i. If $c_i$ pivot slots suffice for this row and $m_i$ more slots are needed to complete these new images, then
$$
 \Delta\le \left\lfloor\frac{3(c_i+m_i)}{16}\right\rfloor .                  \tag{2}
$$
Indeed encode those slots. One sign projection identifies a short slot. All remaining entries are fixed, so the record recovers the whole row and all newly touched images. A violation saves at least 2,048 bits against $32768\Delta$ and costs below $2^{-2047}$ since $q^{1024\Delta}>2^{32768\Delta-1}$. No conditioning on previous rank successes or on a chosen basis property enters this calculation. Apply the test separately at every previous image value and integrate.

The $\Delta$ values telescope to r along any complete ordering of the live rows. Rounding in (2) takes place *at each row*. A row meeting a previously seen image pays nothing for it. Its image contributed to the earlier row's completion count then.

## The finite search

Run `python3 check.py` with no dependencies besides the standard library. The script forms the T0 layout directly, starting at slot 16,768, with 11 slots per image, 256 slots per T1 row and first absolute row $8b-124$. The output in `check.log` gives the survivors of each relaxation. The following describes the integer search.

Write $k=|K|$, using $k=|E|$ instead if $f=g=0$. Set $d_0=f+g+\max(u,v)$. For the two intersection ranks $a,b$ of L with the relevant coordinate space use $a+b=8d_0-t$, with $a+f+u,b+g+v\le k$. Decreasing the actual intersection ranks to this sum only weakens the upper bounds. With at most $m=0,10,17$ omitted slots for $e=0,1,2$, retain the original joint count
$$
 16r\le3\bigl(nx+m+(f+u)(k-a+n-f-u)-(n-e-f)u\bigr)
$$
and the other sign's analogue. The sum bounds the r loop. Rearranging each inequality bounds the loop on x. The sign pairs are unordered.

Put $o=\min(x-a,y-b)$, $H=k+o$. Each row has cap H. A row with remaining unknown support T has cap $\min(|T|,o+|T\cap K|)$ as well, by projecting outside the target first. Use E in place of K for fixed interiors. Each individual active image contributes at most o positions outside the target in any row by the fixed projection test of `residualrank/zero.md`. If $f=0$ cap every interior at x, and likewise at y when $g=0$. Call the resulting interior cap I. The same projection test limits the length of each interior fragment to I. Remove images violating the tests or touching inactive rows. Require at least $\max(x,y)$ allowed images, with every live row after absolute row 65 receiving at least one. All supports and missing counts may use this superset. Both only increase when images are added.

After all interiors are encoded, cap each endpoint at H, at $x+f$ if $u=0$, and at $y+g$ if $v=0$. By (1) also cap it at
$$
 \min(x+f+4e-A,\ y+g+4e-B),
$$
where $A,B$ count $P_0\cap Z_E$ on the two signs. It suffices to try $A+B=8\max(u,v)-u-v$ with $A\le\min(x+f,4e-u)$ and $B\le\min(y+g,4e-v)$. Use the maximum of this minimum over legal splits. Call the resulting endpoint cap J. In the fixed-interior case H already includes the intersection test.

For a first pass give the f basis interiors cap I and all other interiors cap $\min(I,x+f)$. Give u basis endpoints cap J and all other endpoints cap $\min(J,x+f+u)$. Assign the higher caps to the widest rows. Count three units per slot including omitted slots. Do the same on the other sign. Either strict saving against $16r$ excludes the case.

**Six live rows with varying interiors.** Apply (2) for either sign, first using interior rows then endpoints. At any step with k independent rows already seen modulo L on that sign, a dependent row has the further cap $x+k$. In the script the recursion takes the minimum over the next row, then the maximum over possible increments zero and one respecting the remaining counts. This bounds r for the actual choices since each inequality holds simultaneously. Repeat with unrestricted order using total increment $f+u$ and only the common cap H. Apply the same tests on the second sign.

No cases survive for zero or two live endpoints. The 17 surviving one-endpoint profiles have $r\in\{14,15\}$, $f=g=1$, $u=v=0$, $o=0$, $\min(x,y)\le7$, $J\le8$, at most ten missing slots and no crossing images. All five interiors must receive complete images. By the fixed projection test, no such row lies in the smaller sign's L, whose dimension is below eleven. Choose an interior with at most 33 allowed slots as basis. Its at most three images cost at most six units of rank. Each of the four others costs at most $\lfloor3\cdot8/16\rfloor=1$ and the endpoint costs at most $\lfloor3(8+10)/16\rfloor=3$. Thus $r\le13$, impossible.

**Six to nine live rows with fixed interiors.** Only 60 nine-row candidates remain after the first pass. Each active interior fragment T forces the projection of L on T to be onto on each sign. Thus the cap on a row with allowed support S drops to at most $D-|T\setminus S|$, with $D=\min(x,y)$ in an interior and $D=H$ in an endpoint. This follows by taking differences of admissible rows and projecting to $T\setminus S$. For each allowed image, test its interior fragments in turn against all rows. If a fragment would make the sum of caps plus the omitted slots too small, that image is inactive. Remove such images and repeat. The check leaves no candidate.

## Charges

The extra count tests can be united over six windows, four bands, $2^9$ live masks, two possible target sets, two signs, $2^9$ previous sets, nine next rows and four possible known spaces per row. These spaces are L, L plus the known rows, L plus the target coordinates, and $P_0+Z_E$ when all interiors are known. Restrict each to the low support as appropriate. Previous rows, supports and the candidate space determine the true pivot cost. There is no union over values of z, hypothetical masks of active T0 images, rank labels or orders. Allow also the old full codes with two basis masks and the fixed projection tests on both target choices. All count tests together are fewer than $2^{40}$ and each costs below $2^{-2047}$. The new list bound costs below $2^{-3645}$ per position. The ordinary activation tests retain their existing charges. Use the usual early selection multiplier on raw costs.

For the new endpoint tests the mean absolute bias is bounded by $2^{-128}$ per character for the entire monomial choice, with the preexisting nonmonomial estimates for each of ten half-endpoint choices. Using the previous Fourier norm and summing over physical rows is the same calculation as in `residualrank/README.md`. This estimate is separate from the raw count exceptions.
