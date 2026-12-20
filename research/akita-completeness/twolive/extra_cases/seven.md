# Full projection onto seven interiors

Keep the original fixed honest experiment of `lateone/rankone.md`. Suppose a tested sign has rank one after K with at least three interior movers. Assume its earlier interior rank a is between two and six. **A joint full projection m of seven interiors is excluded**, independently of the opposite remaining rank. Here a denotes this tested rank, even if the other one is greater. The arithmetic uses no equality between the two ranks of L. Measure T0 labels on a sign of rank $p=\max_s\dim L_s$.

Keep every live row in K. For numerical exterior costs only, permit the two physical endpoints even when absent and use the whole 64 columns of the low band. This only removes equations or adds potential labels. Neither rank nor motion is inferred on an enlarged K.

## Exterior and endpoint caps

Use the modes of `projections/groups.md` on the actual K, with U the larger earlier endpoint gain. At positive gain, either use the endpoint-only eight dimensions, or at least four and the local monomial alternative on one sign. At zero gain, choose mode 1 when both supported intersections have dimension at least 60, mode 0 otherwise. Write $M\subseteq\{1,\ldots,7\}$ for the movers on the tested sign. Put
$$
           Q=p+a+U-56-4c,\qquad \dim(P|_{K^c})\le Q,\qquad
           \dim(L|_{K^c})\le Q-1 .
$$
An endpoint has conditional cap J after the interior labels are held.

| Mode | U | c | J |
|---|---:|---:|---|
| 0 | 0 | 0 | $p+1$ at $a\ge5$, otherwise $p+a$ |
| 1 | 0 | 1 | $p+a$ |
| 2 | 1 | 1 | $p+a+5$ |
| 3 | 1 | 2 | $p+a+1$ |

The endpoint inclusion and the dimension of the endpoint intersection before adding the endpoints give these bounds as in `projections/groups.md`. In mode 0 at $a\ge5$ any live endpoint must lie in L or in one direction of a known interior on this sign. Otherwise a basis of the seven interiors splits into two groups, each omitting a used term. Give the at most two remaining interiors their own groups. Each group allows the free endpoint half on this sign, contradicting the dimension deficiency on adjoining the half.

In mode 0 let r bound both T0 ranks touching the seven interiors. The missing equation for a live endpoint after these interiors involves the endpoint. The projection is known after their labels since both endpoint gains vanish. Use the local half test of `projections/edge.md` and `projections/successor.md`. The endpoint row belongs on both signs to the local L of the interiors and this endpoint plus the span of the interiors. For the larger extra T0 rank d from the endpoint the space has dimension at most $r+d+7$. At $a\ge5$ intersect on the tested sign with L plus the indicated partner. The intersection loses at least $a-1$ dimensions since the first space surjects onto the interior span modulo L. Hence use
$$
  x=\begin{cases}r+8-a&a\ge5,\\r+7&a\le4,\end{cases}\qquad
  \min\big(J,x+\lfloor(x+b_j)/10\rfloor\big)
$$
as endpoint cap after the interiors. Here $b_j$ is the number of missing slots at the outward cut of that endpoint. This uses $11d-b_j\le x+d$. An absent endpoint has no new active labels, so the positive cap is a relaxation.

## Every moving pair

For each pair S in M give all labels meeting it first priority on the T0 rank sign. Apply `twolive/projective.md` to the exterior of the full band with budget Q, since the two moving rows are parallel there modulo the restriction of L. Use that bound for the whole rank touching S. The relation has both coefficients nonzero even if its images vanish on further restriction.

Afterwards count only labels avoiding S. Their exterior charge is at most Q per row since one held row and L span the true exterior restriction of P there. Every interior outside M has exterior allowance $Q-1$. These estimates apply on the same deterministic T0 extension basis by `deficient/one_sign.md`. All bounds use spaces specified at their earlier observations, dropping subsequent conditions before the probability estimate.

Choose any genuine basis A of size a on the tested sign. After the starting pair take A, then the remaining interiors, and finally both endpoints. A nonbasis interior has cap $p+a$ on slots of labels first touched in its group. Charge the full exterior cost on each row even for later fragments of earlier crossings. In mode 0 compute r by first forbidding any label touched only at the endpoint stage. This bounds the rank of every label meeting an interior on either T0 sign. Minimize over starting pairs, then recompute the full count with the improved endpoint caps.

## Replay

Run with assertions enabled and `twolive/cohort_geometry.hpp` one directory above `limits.hpp`. The primary transfer computes optimal counts at a cut using two states. The independent control in `cross.hpp` and `seven_control.cpp` reconstructs the physical slots, computes the weighted path costs from intervals and tries every subset of boundary labels avoiding the held rows.

~~~sh
c++ -std=c++17 -O3 seven.cpp -o seven
c++ -std=c++17 -O3 seven_control.cpp -o seven_control
./seven > seven.new
./seven_control > seven_control.new
cmp seven.new seven.log
sort seven.new > seven.sorted
sort seven_control.new > seven_control.sorted
cmp seven.sorted seven_control.sorted
~~~

All six blocks, four low bands, $1\le Q$, $p\le211$ and $|M|\ge3$ are tried. The first pass uses J and Q only after each pair. The second imposes the stationary exterior charges. The basis pass then requires that the union of passing A contain every mover, since any mover extends to a genuine basis and every genuine basis spans the post sign.

| Tested | First pass | Stationary pass | Basis pass |
|---:|---:|---:|---:|
| 7,389,360 | 632 | 163 | 10 |

One tail has mode 2. The local monomial relation on one sign bounds the rank t of both endpoint labels on the T0 sign of larger pair rank. The local L on the relation sign has dimension at most t. The endpoint distance is two, so the homogeneous pair walk of [the circuit estimate](../../lateone/circuits.md), equations (1) and (2), gives $2(t-1)-2\le t+1$ and $t\le5$. Give both endpoints priority immediately after the moving pair and add at most five to its rank. The remaining count fails.

The other nine tails have mode 0, $a=6$ and three movers. Every surviving basis contains **all four stationary interiors**, so they are all coloops on the tested sign. Each endpoint uses at most one of them by the mode-zero argument. At least two stationary interiors therefore admit a lift moving no companion. If active on the opposite sign, use `deficient/two_lifts.md` for the unconditional cap $p+1$. Otherwise cap p holds immediately. Try every pair of these four rows with the larger $p+1$ cap, and repeat the prefix and full tests for each surviving basis with that cap. These rows are in A and do not belong to the starting pair, so their first-touch cap suffices. None of the 108 tests passes.

## Prices

The pair equations have the allowance of `twolive/projective.md`. For the remaining tests allow six blocks, four bands, 512 masks, four sign pairs, 36 starting pairs, 128 interior bases, nine rows and 256 space or partner choices. This is below $2^{43}$ one-sign tests at $2^{-137}$ each and fewer local half tests at $2^{-3645}$ each. The two low-cap choices change no order. All rows, including stationary rows, are priced in their own earlier spaces. Use the same activation, comparison, offset and selection factors as in the cited proofs.
