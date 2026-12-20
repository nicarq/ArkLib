# One additional projected interior at rank two

At zero remaining rank on nine live rows, $a=2$ implies $m=2$. Use `singleton.md` for the two-extra case. Here we exclude $m=3$.

## A local cap for each endpoint

Use the modes of `projections/groups.md`, and suppose we are in mode zero. Fix **any** fully projected set T of m interiors, where $m-a\le2$. Thus T spans the interiors on both signs, the endpoints have zero rank increment, and on at least one sign $\dim W_s<8m+4$. Both endpoint extensions of T fail on that sign. Its projected W space is known from the T0 labels of T.

For an endpoint j, hold the labels touching $T\cup\{j\}$ and the products of T. As in the local interior test, use the candidate W from T to choose a necessary equation involving j. The retained endpoint half would be uniform if even one sign of the product j were still free. The `deficient/halves.md` test therefore gives, outside its projected-half exception,
$$
               B_j\in L_{T\cup\{j\}}+\operatorname{span}(B_i:i\in T)
$$
on **both** signs. Drop the later rank and basis events before using the uniform half law.

On the sign of rank a, the endpoint is zero or parallel to a member of T modulo L, by the mode-zero split in `groups.md`. Intersect the local space just displayed with L or with L plus this one row, both known once the labels of T have been read. This decreases its dimension bound by at least $a-1$, since the local space maps onto the entire rank-a quotient spanned by T modulo L.

Let $r_T$ bound the two T0 ranks touching T. Write d for the larger T0 rank increment at j after T, and put $x=r_T+|T|-a+1$. The intersection thus has dimension at most $x+d$. The conditional one-sign test gives $11d-b_j(T)\le x+d$, so the new first-touch cap at j after T is
$$
                       x+\left\lfloor\frac{x+b_j(T)}{10}\right\rfloor .
$$
The loss $b_j(T)$ includes the outer cut and any shared boundary not held in T. This test imposes no choice of partner after seeing j. Try each possible member of T or the zero case at the smaller observation.

## Replay

Run `python3 -B edge.py` beside `larger.py`, `singleton.py` and `tails.py` with the earlier `projections` and `deficient` directories on PYTHONPATH. Use the same tests as `larger.md` and additionally impose the new endpoint cap in `edge.join` when T has size m in mode zero. The actual order puts all omitted interiors before the endpoints, which can only remove more shared label costs.

There are 8,628 initial profiles. The 350 permitting a projected set of size three all have both ranks two. The fixed-row and combined-cap pass leaves eight. Enumerating ordinary masks leaves five, each in band 0 or 3 with $o<11$. Of 182 candidate exterior length bounds, 13 permit a basis and a size-three projection. Repeating the same tests with the restricted geometry excludes all 13. This uses neither a new mixed-pivot test nor an improved local monomial estimate.

The local endpoint equation and the intersected known spaces use the same budgets as `singleton.md`. Its 128 space or partner choices suffice, with the known group T and the nine possible next rows already counted. Use the same honest proposal and the original pointwise and marginal comparison prices.
