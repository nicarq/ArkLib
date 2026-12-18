# Counting only the bands read by a strip

The [main proof](argument.md#variations-and-the-observation-space) uses up to eight ordinary compression coordinates in every row. Some are redundant even when the eight complete bands are different. This can remove the need for helpers at all or permit a strip whose columns add two dimensions over the tail.

## Which equalities suffice

For output row $a$, fix the helpers in use and collect the positions
$$
   I_a=\{\lfloor j/11\rfloor\mid j\in H_a\}\ \cup\
         \{\text{positions of helpers in use for }a\}.
$$
A strip address $j$ reads eight width-256 pieces, all belonging to position $\lfloor j/11\rfloor$, since a position has exactly 88 pieces. A helper uses one complete position. The tail $L$ contributes no ordinary B0 reads.

Group bands $b$ by the ordered rows $(M[128b+s,:])_{s\in I_a}$ and discard the all-zero class. Write $r_a$ for the number left. For every setup the corresponding raw images in one class are identical at each position in $I_a$. Their digit multipliers coincide, including all carries. Therefore every tested variation has the same B0 change in the class and zero in each discarded coordinate. A functional of these changes factors through the representatives by summing its weights within each class. The actual B0 values on the whole tape can differ. This is only a restriction on the linear changes used for the bad pullback test. In particular the nonlinear suffix still uses all eight actual values.

Project the raw and digit directions onto these representatives before counting their dimensions. The selected $k$ distinct nonzero helper weights survive because the helper is in $I_a$. The same proof applies with $D=1024m_a+511r_a+e$. With no helper use $g=h=0$ and omit the helper positions. If the raw direction alone suffices, take $k=1$, $g=h=511$. The opening must still be fixed by the raw-direction shifts. When using more directions choose a projection that passes the word test.

## Scalar budgets

Use $e=448$ and no credit for opening shifts. The [exact arithmetic](local.log) gives the following sufficient tests, each below $2^{-259}$ for one row. The same row budget works with fewer local bands, provided the chosen directions still exist. A zero in the weight column means no helper.

| $m_a$ | Local bands | Required distinct weights | Both factors | One factor |
|---:|---:|---:|---:|---:|
| 12 | 5 | 0 | 15,291 | 7,645 |
| 12 | 6 | 1 | 15,291 | 7,645 |
| 12 | 7 | 3 | 15,290 | 7,709 |
| 12 | 8 | 5 | 15,289 | 7,772 |
| 14 | 1 | 0 | 15,295 | 7,647 |
| 14 | 2 | 1 | 15,295 | 7,647 |
| 14 | 3 | 3 | 15,294 | 7,711 |

The last two columns count field dimensions. The $m_a=14$ lines extend the baseline address test. Keep the anchor and the helper correction requirements from [the main proof](argument.md#address-and-rank-tests). When different rows use different helpers selected before sampling, charging even ten copies of the previous exception gives $10\cdot2^{-118}<2^{-114}$. The block bound still follows since $1.009(2^{-95}+2^{-114})<2^{-94}$. No independence of the helpers is needed.

## A rank-three root with eight different bands

Let $u$ be the all-ones row of length 2,560 and $e_j$ a coordinate row. All entries below are constants. At positions 0, 1 and 2 of band $b$, use $u$ or $-u$ according to the corresponding bit of $b$. At position 3 repeat the three rows $u,u+e_{42},u+e_{43}$ cyclically in $b$. Fill positions 4 through 58 with $u$. Use $v_bu$ at every later position, with $v_b$ cycling through $(-1,1,2)$. Every entry is nonzero and has magnitude at most two. The rank is three. The three early signs make the complete bands distinct.

Pick anchor 50. Its six columns 44 through 49 agree with the tail, as do all columns at helper 59. Only $H_0$ contains 42 and 43, so the budgets are $14,10,10,10,0,0,0,0,0,0$. Only row zero needs a helper. Every address 36 through 43 reads position 3. For $I_0=\{3,59\}$ there are just three classes. The helper has three signed weights and a uniform image since $u$ contains a unit. The bottom line of the table applies, irrespective of the ordinary query.

[The deterministic test](local.py) checks the row and column ranks, positions, nonzero entries, anchor, helper and classes. Changing the position-3 row in band 7 to $-u$ creates a fourth local class. The initial three-weight bound then exceeds one. The [extra 225 shifts](triples.md) recover this case. At row $128\cdot3+88$ the root still has $-u$, so the [opening argument](README.md#why-these-fixtures-work-for-every-fixed-ordinary-query) gives one nonzero opening or D0 identically zero for every ordinary query. Changing the same position in band 6 to $-u$ as well creates a fifth class. Even with zero opening cost the present count is insufficient for that case. This is a limit of the method. These examples have a root-level check only. They are separate from the six archived C++ reconstructions.
