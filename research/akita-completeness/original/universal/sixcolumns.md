# Two late products retaining two observations at every distinct phase

Use the original setup marginal and passing root fixed before setup as in [dualpair](dualpair.md). The two products there can retain up to two further fixed big equations per sign, with one list specified per pair before setup. The domination is by the original law of the retained observations times two independent uniform products. It holds for all five distinct phase distances. The common exceptional mass over eligible pairs is below 2^−168.

Include the extra equations in the fixed space W of the pair argument. On the relation B−λA∈W for some nonzero λ, the scanned stack has rank at most n+3. The same outward scan gives rank at most r+3 on the initial overlap. A fresh packet still gives rank at least six, impossible for r≤2. Thus it suffices to treat the proportional readings x,y=Cx with x uniform on the big ring and C a fixed unit. On that case r=1, so the full stack restricted to the first six columns has rank at most four. The sign used for this test is fixed. The two raw arrays retain their original setup distribution for the probability bounds.

## A two-dimensional kernel

Take any two independent kernel vectors on these six columns. At each column put their two entries into a pair. Ignore zero pairs, and partition the others by their projective directions. There are at least two directions. For each direction a nonzero linear combination of the vectors kills exactly that direction among the nonzero pairs. The complement of its class in the active positions is therefore the exact support of a column dependence.

Exclude a singleton support. It would force the corresponding A slot to vanish on the sign and hence as a short array. Each slot includes at least seven lower 256-word planes. Thus a union over the six slots costs at most 6η^2048 2^−5376 for η=2^32/q.

For any remaining support H, any t in H and either target row, delete that row. Column t is a combination of the others in H in the smaller matrix. Choose any such expression using only that smaller matrix, abstaining if none exists. On the relation the expression also works in the target row, since a discrepancy would give a forbidden unit axis in the stack. This predicts the entire target slot by short injectivity. No kernel entries or values of λ enter the predictor. The procedure may depend on a labelled partition fixed in advance. Take a union over those partitions, so the choice of kernel vectors on successful samples requires no independence assumption.

## Comparing two predictions

Choose one prediction on A and another on B, allowing different supports from the same partition. For each prediction the needed slots are all slots of both rows on its support except the target slot. Use the rank comparison of [dualpair](dualpair.md). To spell out the accounting, for a target on side i in group r, label a required chunk in group g on side j by

    ((1−2i)(g−r) mod 8) + 8·1{j≠i}.

Equal labels in the two predictions correspond under the reflected exchange of that comparison. Count three bits per required chunk in arrays v,w indexed by these labels. Let p,h be the numbers of predicted bits per scalar in the chosen groups, counting each lower digit as three and the top as two. Guess everything at label zero in each prediction. At every other label guess in the prediction with the smaller weighted cost and expose the raw group in the other if needed. Thus the exposed sets satisfy the disjointness condition of dualpair. The two remaining scalar ranks sum to at least c=256. The larger saving is at least c times

    (ph − h v₀ − p w₀ − Σ_{j=1}^{15} min(h vⱼ,p wⱼ))/(p+h).

The checker [sixcolumns.py](sixcolumns.py) enumerates the 642 partitions without singleton supports, using order of first appearance to list the classes. The minimum over partitions of the best factor is as follows.

| Phase distance | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|
| Factor | 12/5 | 45/13 | 12/5 | 17/14 | 12/5 |

For each partition the better of the two selected tests is specified by the fixed ranks alone. After summing its guesses the cost is below 2^−255 since η^256<2. This comparison uses neither a multiplication of prediction probabilities nor a conditioning on correct guesses.

## Returning to the pair

Use the same order of integration as dualpair, retaining the specified equations throughout. The span dimension on either sign is at most 2H₀+4≤4H₀ for the larger combined complete rank H₀≥2, counting the two added equations. The other row on its own marginal also has that bound with its own rank sum. Each membership price is below 2^−16382. After the first product is integrated, retain only the good indicator needed for the second product. Drop that last indicator to recover the original joint marginal of the two extra observations.

Run the checker after the prerequisites of dualpair. Its final sum allows 946 pairs, two signs, 256 scan predictions per sign, six zero slots per sign and all 642 labelled partitions per sign. No separate fixed-space exclusion is needed in the two-dimensional kernel argument.
