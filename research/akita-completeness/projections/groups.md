# Larger interior projections after three or more dependencies

Use the zero remaining rank experiment and comparison prices of `deficient/three_short.md`. Count every live interior, including any fixed on both signs. Let $a$ be the larger of the two interior ranks modulo L and $g$ the smaller. Use $W_s=P_s\cap Z_K$ for each sign, with the **original** target K. Let $m$ be the largest cardinality of an interior set on whose addresses both W spaces project onto. At a miss,

* if $n=8$ or $a=1$, then $m=a$,
* if $n=9$, then $m\le\min(5,a+2)$.

This leaves the minimum projection case, and at nine rows some cases with one or two additional projected interiors. Run `python3 -B groups.py` with `projection.py` alongside and the earlier `deficient` directory on PYTHONPATH. The count is for the original shared uniform setup and honest proposal.

## Every basis and every extension

A basis A on **either** interior sign has full projection on both signs by `two_short.md`. Enlarge by inclusion to a projected set T maximal on both signs together. Every such T spans both interior ranks. If a row j were still free on one sign with T held, each missing equation on $T\cup\{j\}$ would have to involve j, and the sibling test of `two_short.md` would cover it. Thus $a\le |T|\le m$, even for a basis on the smaller-rank sign. Also $m<h$ by `interior_projection.md`.

Write $p=\max_s\dim L_s$, $o=\min_s\operatorname{rank}(L_s|_{K^c})$, $H=4(2h+e)+o$. Use four numerical modes as follows, with U the larger endpoint increment after the interiors. The last column gives the cap of an endpoint after a rank-r basis on either sign. A duplicate endpoint has its own cap after its partner.

| Mode | U | c | Endpoint cap |
|---|---:|---:|---:|
| 0 | 0 | 0 | $p+r$ |
| 1 | 0 | 1 | $p+r$ |
| 2 | 1 | 1 | $p+r+5$ with a duplicate |
| 3 | 1 | 2 | $p+r+1$ |

For $U=0$, take mode 1 if $\min_s\dim W_s\ge8m+4$ and mode 0 otherwise. For $U=1$, both endpoints must be live. As in the endpoint increment argument of `three_short.md`, after holding the interiors either the endpoint-only space on both signs has dimension eight, or one endpoint is a local monomial duplicate after the other. In the latter case this space still has dimension at least four on both signs. These spaces are in the kernel of the projection on the m interiors. The reverse endpoint inclusion puts the endpoint rows in the known span of L and the interiors plus the eight endpoint addresses. The intersection with those addresses before adding endpoints has dimension at least $4c-1$ when $U=1$. This gives the table. Thus
$$
      8m+4c-U-g+o\le p,\qquad 11p\le nH+(0,10,17)_e.
$$
The common duplicate cap is $t+1+\lfloor(t+21)/10\rfloor$ with $t=\lfloor(H+20)/11\rfloor$, by `thin.md`. In mode 2 take endpoint 0 last, since the local relation works in either orientation.

In mode 0 with $m-a\le2$, after **all** interiors the endpoints have cap $p+1$. Indeed let G have size m and full projection, and take a basis in G on the sign of rank a. A nonzero endpoint which is not parallel to any member of G uses at least two terms. Split the basis into two groups each omitting a supported term. Give the remaining at most two members of G their own groups. Each group leaves the retained endpoint free, yielding its four additional positions by the one-pivot test, contrary to mode 0. Thus the endpoint lies in L or in L plus one of the known rows.

`Case.known` uses the table with nonbasis interiors and endpoints at the same priority after A. It also uses the separate test with endpoints last and the stronger cap just proved where available. All counts use `thin.pack`, charging the outside bound o on the entire chosen basis on every row. In each priority order use a deterministic T0 extension basis for the rows encountered so far. The layout maximization is a relaxation of that choice.

## A simultaneous cap after a projected set

Let T be maximal by inclusion. The projection of W on the interior addresses is known after just the labels touching T. Indeed T spans the interiors, and the endpoint rows lie in that span enlarged by endpoint addresses, which do not affect this projection. For each $j\notin T$ in the interior there is a missing equation on $T\cup\{j\}$ on one of the signs. Its coefficient on j is nonzero.

Let $L_S$ use only the T0 labels touching the rows of S. Apply the local test of `lateone/rankone.md`. Given the labels meeting $T\cup\{j\}$ and the products of T, if $B_j$ were outside
$$
                       L_{T\cup\{j\}}+\operatorname{span}(B_i:i\in T)
$$
on both signs, the entire product j would be uniform. The projected-half bound of `halves.md` applies to the known missing equation with the other contributions held fixed. Define the candidate projection using T on the earlier observation, dropping any further conditions used to justify it. No affine translate depending on a deleted fixed row is needed.

Let $r_T$ bound both T0 ranks touching T. Let $b_j$ bound the number of slots of newly touched independent labels missing at the two cuts of row j after T. In `last_cost` take the maximum over choices of boundary labels whose outside cost at j fits o. A cut shared with T contributes nothing. For the larger additional rank d on the two T0 signs, `one_sign.md` yields $11d-b_j\le r_T+d+|T|$. Consequently all rows j outside T have the simultaneous conditional cap
$$
         \min\left(H,\ p+|A|,\ r_T+|T|+
                    \left\lfloor\frac{r_T+|T|+b_j}{10}\right\rfloor\right).
$$
Here A is any basis in T on either sign. To bound $r_T$ read A first and $T\setminus A$ second with cap $p+|A|$. Put zero cap at later rows for this partial count. A crossing from T is counted even when the other row is later. For the full count read remaining interiors next and endpoints last. `projected` runs these two tests. Given an ordinary mask below, its members in T may be moved to the first group, and those outside T keep their indicated stage.

## The remaining basis tests

Requiring one basis in a projected set of size m leaves only the following records in the ranges being excluded. Neither permits a smaller opposite rank, by applying the same test to each possible g.

| n | e | a | m | Profiles after the first basis count | With an extension to m |
|---|---|---|---|---:|---:|
| 8 | 1 | 3 | 4 | 354 | 17 |
| 9 | 2 | 4 | 6 | 158 | 65 |

Call ordinary every interior inactive on at least one sign and every interior which can vary alone on a sign fixing all other products. Each has cap $p+1$ known before the T0 values by `two_lifts.md`. Enumerate their set D and write $J=I\setminus D$ for the others. A true basis on either sign belongs to the list R of size-a subsets passing `known` and extending to some passing T with $a\le|T|\le m$. Each member of J occurs in some basis. This union requirement leaves nine and 27 ordinary mask choices respectively.

For each $A\in R$ and $i\in J\setminus A$ require at least one $j\in A$ with $A-j+i\in R$. This follows by expanding i in A. If no passing extension of A contains i, then $A\cup\{i\}$ cannot project fully. The unique circuit argument of `two_short.md` applies to this subset. The circuit contains i, active on both signs, so the only possible failure is a local duplicate pair with some j in A. The exchange above must be possible with this partner. Each of the two rows must admit the duplicate cap after all other interiors, tested in separate orders. Delete failing bases and repeat to stability. This preserves every true basis, by induction. Require the union condition again.

The intersection of the surviving bases consists of rows which are coloops on **both** signs. In mode 0 at most e of these can lie in J, since an endpoint can use at most one coloop on the chosen sign. If such an i occurs, the endpoint using i on that sign must be parallel to i there. If it were free on the opposite sign with i held, use the groups $\{i\}$ and $G\setminus\{i\}$ to obtain four extra positions. If it is zero on the opposite sign, split i into its two siblings and use the other members of G as a third group. Hence the endpoint is parallel on both signs. Holding the others, the pair test of `three_short.md` yields the extra projection or the endpoint duplicate cap after the interiors. Test each endpoint in this last position. These checks eliminate every remaining record.

## Costs

The rank tests use known spaces from earlier rows, specified partners or the local set T, and T0 bases chosen by index. Even allowing six blocks, four bands, 512 live masks, $5^9$ priority assignments, nine rows, four sign pairs, 128 choices of T and 128 space or partner choices gives fewer than $2^{54}$ tests at $2^{-137}$ each. The local projected-half tests cost less than $2^{-3645}$ apiece including the sparse union, with fewer choices. The fixed-character and local offset comparisons are the same families used in `three_short.md`. Choose the comparison at the earlier directions, retaining their original prices. No hypothetical active-label search, new setup tape or success conditioning enters this count.
