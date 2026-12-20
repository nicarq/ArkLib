# One remaining direction cannot move six or more halves at a missed comparison

Keep the fixed input, ideal tape and proposal law in `reverse/README.md`. Use `lateone/nearfull.md` for one direction remaining after z and the target entries, moving at least six retained halves. All sets of projected addresses below use the original K unless coordinates are explicitly deleted.

**Outside the paid comparisons and small exceptional events this case is excluded.** The initial transfer below forces nine live rows. With $a=\max(f,g)$ the larger of the two interior ranks before revealing the target, and m the largest size of a set of interiors on which both spaces $W_s=P_s\cap Z_K$ project onto, the remaining range is
$$
                 2\le f,g\le4,\qquad a\in\{3,4\},\qquad m=a+1.
$$
This uses the extra-projection counts of `singleton.md`, `larger.md` and `edge.md`, and the minimum-projection exclusion of `basis.md`. The remaining range is excluded in `gap.md`. This is a local completeness result at unchanged proof size. It does not give the full honest rejection bound.

## The exterior sign

Use $+$ for the moving sign and $-$ for the frozen sign, with interior ranks $f,g$ and endpoint increments $u,v$. Put $U=\max(u,v)$, $p=\max_s\dim L_s$, and use the **actual frozen** exterior rank $o=\dim(L_-|_{K^c})$. On this sign the whole row space P is contained in $L_-+Z_K$. Thus its exterior rank is exactly o. The unconditional caps $H=8h+4e+o$ and o apply to every chosen T0 basis on either sign. All earlier tests at z, including the endpoint inclusion, sibling test, circuits, coloops and local observations of `projections/groups.md`, are valid at this remaining rank by `lateone/nearfull.md`.

Every true interior basis on either sign projects fully on both. A jointly projected set T maximal by inclusion spans both ranks. Otherwise an interior j free on some sign with T held would force full projection also on $T+j$, by the sibling test at z. In particular $m\ge a$. Full projection on all interiors is already excluded. The modes in `projections/groups.md` give
$$
  R=8m+4c\le\dim W_s,\qquad
  p-o\ge R-g-v,\qquad p\ge R-f-u+1.
$$
Only the frozen inequality can be used to impose a lower bound on a rank with o subtracted. The shared coarse search needs just $p-o\ge R-a-U$.

## Additional projected interiors

Run `transfer.py` with `projections` and `deficient` on PYTHONPATH. For $m>a$, test all eight-row cases and the nine-row cases with $m>\min(5,a+2)$. Use `groups.coarse`, which needs only the inequality with a. Every maximum T contains a true basis on each sign. Requiring such a basis of rank a via `groups.start` leaves 17 eight-row and 65 nine-row choices. Test **all** opposite ranks from 2 to $a-1$, including those below the old floor. No such rank permits a basis in any maximum T. Thus the equal-rank argument of `projections/groups.md` applies to the surviving choices unchanged. Its replay excludes all of them.

At nine rows the same smaller-rank sweep in `transfer.py` covers $(a,m)=(2,3),(2,4),(3,5)$. Both ranks must agree in these cases too. The fixed-row, ordinary, exchange and simultaneous slot arguments of `singleton.md` and `larger.md` then apply. For the exterior support test in `larger.md` use the frozen sign for the dimension o and both one-label projections and conditional T0 tests. Only the frozen sign is needed for the two segment lengths. Its known space off K still contains every row. The endpoint equation of `edge.md` is also computed from T before the target. Its uniform-half test at the smaller observation applies on either sign and the intersected candidate spaces are known after just the labels of T. Thus all three exclusions transfer. Together the scans cover 11,487 coarse choices, 631 admitting a maximum-size extension and 337 trials of smaller rank.

## Minimum projection at eight rows

For $m=a$ use `projections/minimum.md`, choosing a sign of rank a with greater endpoint increment w in case of a rank tie. Then $g+v\le a+w$, including a strict rank difference since increments are at most one. Choose any basis T of that sign. The circuit, endpoint and coloop arguments of that note take place at z. They give exactly its table, now with c from that table. For a set F fixed on both signs, delete its coordinates to obtain V. The fixed terms only translate necessary equations. In particular both signs satisfy
$$
 \dim(P_s\cap Z_V)\ge 8a+4c,\qquad
 \delta=p-o-7a-4c+w\ge0.
$$
For the second inequality use $\dim W_-\le p+g+v-o\le p+a+w-o$.

If $\delta=0$, then $P_-\cap Z_V=W_-$. Its forced vanishing on the addresses of any live j in F incurs the same local half exception as in the original proof. When $o+\delta<8$ use the **frozen** restriction to those eight addresses. Its dimension is at most
$$
 \dim P_--\dim(P_-\cap Z_V)\le o+\delta .
$$
A frozen interior basis of size g can be chosen inside T, which spans both signs. Add v endpoint basis members. The restriction is known from L and at most $2(g+v)\le 2(a+w)$ labels, since each of the restricted rows meets at most two labels on eight consecutive columns. Enumerate the subset of T and endpoint index before imposing the actual rank events. The original fixed-row cap follows with the same numeric parameter $2(a+w)$. This is the only place the basis for a deficient restriction may differ from T. Thus all entries in `minimum.cpp` remain valid. Its replay excludes each eight-row case.

## Minimum projection at nine rows

Use `basis.md` for the three possible patterns of `projections/equal.md`. The last two comparisons at rank four distinguish the frozen exterior from the moving one.

## Last extra projection at nine rows

In `gap.md` the bound $g\ge 8m+4c-U-p+o$ is applied only to the frozen rank. The moving rank can lie below that number. A separate sweep excludes all 197 additional choices. Within the original rank ranges use `successor.md` until the final records. The replay establishes equal **interior** ranks there. For the last two endpoint tests only the frozen **T0** rank is shown to attain p. The three common coloops needed for that argument are certified on both signs by the replay.

## Reproduction

Run `bash check.sh` in this directory. The script checks `transfer.log`, `basis.log`, `basis_control.log` and `gap.log`. The [source projection replays](../projections/README.md) are prerequisites, including `successor.cpp`.

## Price

Use the original tape and choose deterministic bases by index within the specified priorities. The additional frozen restriction can use one of 128 interior subsets and one of three endpoint choices, with another 128 subset choices allowed. Together with the block, band, mask, signs and row this gives fewer than $2^{36}$ local half tests at $2^{-3645}$ each. For one-sign tests use the allowance of `projections/groups.md`, fewer than $2^{54}$ at $2^{-137}$ each. The test on an eight-column restriction uses the subset of T and endpoint choice as the space identifier. The original activation, marginal, fixed-character and offset charges still apply. The deterministic subset lists and numerical ranks incur no further union. The final two rank ranges use the budgets in `basis.md` and `gap.md`.
