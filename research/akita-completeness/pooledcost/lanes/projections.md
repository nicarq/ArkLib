# Projecting onto retained positions

Use the [whole-label comparison](labels.md) on one response block, target and nonzero character. Work on the extended unselected law of [the translation proof](../residues/translation.md#keeping-a-total-function-of-the-tape), after the indicated B0 substitution when required. Fix the early data, the masks and a first-list fiber. All eight classes r use that same first list. Use $a,d$ for its [two observation costs](../residues/translation.md#linear-measurements-from-the-suffix). Write J for the number of complete positions and L for their set. The parameters below depend on how many of the two components of the character are active.

| Components | Dimension per position p | Cap l | Full loss f | Kernel per complete group $\kappa$ |
|---|---:|---:|---:|---:|
| Both | 256 | 224 | $2112+16\delta$ | 32 |
| One | 128 | 112 | $1024+8\delta$ | 20 |

Here $\delta$ is the sum of the row deficits on the 128 labels in this block. Set $g=pJ-f-a$. Use $0\le\delta\le8$ and positive g in the estimates below. A relation among any subset of rows extends by zero to all rows, so $\delta\le\Delta$.

## Averaging a dimension over the eight classes

Use the character map $K(v)$ and translations v of [the one-class argument](../residues/translation.md#translating-one-source-class), now preserving $T_D$ on all 128 labels. Keep the triple condition $(\gamma_j,16\gamma_j,256\gamma_j)$ for **all** complete positions, zero on the others. Let $\Gamma_r$ denote the space of possible lists of $\gamma_j$ for class r. For $I\subseteq L$, let $b_r(I)$ be the dimension of the projection of $\Gamma_r$ onto I. We claim
$$
 \frac18\sum_{r=0}^7 b_r(I) \ \ge\ g-l\,|L\setminus I|.       \tag{1}
$$
The choice of class in the final correlation will be made only after summing dimensions over the 44 rows.

First omit the two lists of extra observations. Write $E_r=V_r\cap W_r$ in the [dual spaces of the shift argument](../residues/shifts.md#observations-on-a-single-class). On restricting v to preserve $T_D$, the additional linear equations on $K(v)$ in class r are exactly those given by $E_r$. In detail, a linear functional on the unconstrained image of $K(v)$ on that class pulls back injectively to $W_r$. It vanishes on the restricted image exactly when that pullback is in $V_r$. Pull these equations back again to the triple space. The codimension of the projection onto I there is the dimension of the resulting equations supported on I. Indeed a functional on I vanishes on the projection exactly when its extension by zero is in the equation space.

Each such equation comes from an element of $E_r$ whose three big-address multipliers on each $j\in L\setminus I$ satisfy
$$
 u_{3j}+16u_{3j+1}+256u_{3j+2}=0,                           \tag{2}
$$
where the addresses are numbered by their planes before subtracting the common block offset. To check this, each big address consists of sixteen small multipliers written in the same reversed chunk order. Evaluating on an arbitrary free $\gamma_j$ gives precisely the functional of the displayed combination. In the one-component case $\gamma_j$ ranges only over the free half completed by its fixed ratio. This is still the entire unconstrained image on a single plane. The combination is itself a pullback on that plane, so it vanishes as a tape functional if its value on this image is zero. Thus (2) holds in both cases.

Let B be the subspace of the target addresses given by (2), and put $t=64-|L\setminus I|$. This space has dimension $2048t$ and is invariant under simultaneous big shifts. Dropping one address in each equation identifies B with t independent big addresses, commuting with all the shifts used below. We have bounded the codimension on I by $\dim(E_r\cap B)$ before adding the lists.

Use $z'=\dim(V_0\cap B)$. The same shifted intersections as in [the original dimension count](../residues/shifts.md#observations-on-a-single-class) give $8z'\le2048t+1024\delta$. Indeed $V_r=X^{-r}V_0$ and the kernel of addition of the eight intersections has dimension at most the full native deficiency. For both components apply the [eight polynomial filters](../residues/shifts.md#the-actual-big-shifts) to the eight $E_r\cap B$. Their sum lands in $V_0\cap B$, since each filter is $X^r$ times a polynomial in $X^8$. The kernel costs at most $8t$ dimensions by the same determinant bound on the retained t addresses. Hence
$$
 \frac18\sum_r\dim(E_r\cap B)\le\frac{z'+8t}{8}
   \le33t+16\delta\le f-32|L\setminus I|.
$$
For one component the [doubled filter](../residues/shifts.md#using-both-halves-for-a-single-component) on the retained addresses is injective. Both copies land in $V_0\cap B$, so the mean is at most $z'/16\le16t+8\delta=f-16|L\setminus I|$. Restoring the two lists costs at most a further a dimensions per class since they impose at most a equations on translations. Subtract from $p|I|$ to prove (1).

## From projections to a list of weights

For each contributing S1 row s, let $I_s$ contain the complete slots supplied there by labels that were neither frozen nor marked in [the common choice](labels.md). These sets do not depend on r. For a slot i let $n_i$ count how many of the 44 sets contain it. Order the slots by decreasing $n_i$. There are weights $0\le u_i\le l$ summing to g with
$$
 \frac18\sum_r\sum_s b_r(I_s)\ \ge\ \sum_i n_i u_i .         \tag{3}
$$
In fact put weight l at the end of the order until g is filled, using a partial weight as necessary. We have $g\le lJ$ in the applications.

For each r take the increments in the dimension of projection onto successive initial segments of this order. Any subset of slots has projected dimension at least the sum of the corresponding increments. A projection dimension is the span dimension of its coordinate functionals, and each increment can only grow on omitting preceding slots. Average the increments over r. By (1) their sums on initial segments of size i are at least $\max(0,g-l(J-i))$, exactly the initial sums of the u list. Since the $n_i$ decrease and are nonnegative, multiplying the initial sums by the successive drops in $n_i$ and adding proves (3), with a final drop to zero.

## The cost of deleted intervals

There are at most $8\delta$ whole labels removed. Pad with other labels to that count if necessary. We only do this within the 128 labels and can always drop more factors in the bound by one. A label contributes eleven successive slots in a single row of this window, clipped at the ends of L. In local numbering from zero, the nonempty intersections are
$$
 [s,s+10]\cap[0,J-1],\qquad -10\le s<J,
$$
each with multiplicity four. Empty intersections are allowed. For length n the number of native groups lying wholly in the complete slots of that label is $h(n)=\lfloor8n/11\rfloor$, since the surviving positions form a prefix, a suffix or the entire eleven-slot interval. The [layout check](intervals.py) enumerates the group and label counts from native addresses.

Let $M_*$ sum the $u_i$ across removed intervals with multiplicity. Then the right side of (3) is $44g-M_*$. Put $e=2\delta$ and $g=lq_0+v$ with $0\le v<l$. Define
$$
 C(x,y)=\sum_{j=0}^{\min(x,y)-1}\min(11,x+y-1-2j),\qquad
 M=4\left((l-v)C(q_0,e)+v C(q_0+1,e)\right).
$$
We have $M_*\le M$. For fixed weights the largest sum for $4e$ intervals is at most four times that for the top e distinct starts. Count pairs of x distinct slots and y distinct starts with difference in $[0,10]$. Order the slots increasingly and the starts decreasingly. In the resulting rectangle the difference increases strictly both down and to the right. Take the first row followed by the last column without its first entry, then repeat on the remaining rectangle. These chains have the lengths in C, so at most C pairs qualify. The list u consists of $q_0$ entries of weight l and at most one further entry of weight v. Write it as weight $l-v$ on the first set and v on the enlarged set. Applying the pair count to both gives the claim.

## Counting independent phase factors

Before the extra $2d$ word deletions, the rank after the S1 mask transpose in row s on $I_s$ is $b_r(I_s)$. Multiplication by a nonzero mask is invertible in each slot and preserves the class. Use the [adjacent digit differences](../residues/translation.md#counting-independent-adjacent-differences) on every remaining group of every unmarked and unfrozen label. In the kernel all partial groups vanish and each complete group costs at most $\kappa$ dimensions. In the one-component proof the projection onto whole slots retains the pair ratio **before** applying the mask transpose. This gives disjointness from the shift by 64, as in the cited argument. The invertible mask transpose commutes with this shift and preserves that disjointness. Erasing a further $2d$ words costs at most $20d$ differences over all rows.

Originally there were $h=32J-40$ complete groups. For each deleted interval of length n we have $h(n)\ge n-3$ and $h(n)\ge(8n-10)/11$. The sum of all n is at least $M_*/l$. Therefore the loss of rank in the 44 rows is at most
$$
 \kappa h +20d -\kappa\max\left(0,\ M_*/l-24\delta,\
                        (8M_*/l-80\delta)/11\right).
$$
Subtract this from $44g-M_*$. The result decreases with $M_*$ since $\kappa\le l$, so using M gives a lower bound R on the average sum of ranks. Choose a class with at least that sum. Its sum is an integer, hence at least $\lceil R\rceil$. All the choices can precede the translation and use only the first-list fiber and fixed information.

Use [the same 44th-moment estimate](../residues/translation.md#counting-independent-adjacent-differences). The resulting character bias on the extended comparison is at most $2^{-b}$ with
$$
 b=\left\lfloor 7\max(0,\lceil R\rceil)/352\right\rfloor.
$$
No independence of different rows or output images enters. For block 6 at local deficit four and both components, $g=2944$, $l=224$, $M=71168$, $\lceil R\rceil=4299$ and $b=85$. [The numerical ledger](intervals.log) records the other cases.


## A second estimate for a small intersection

If the fixed target has $z=\dim(V_0\cap Z)\le z_0$ as in the [rank calculation](../residues/shifts.md), the proof works also with $l=p$ and
$$
 f=\lfloor(z_0+512)/8\rfloor\quad\text{or}\quad
 f=\lfloor z_0/16\rfloor
$$
for both or one active components respectively, with the following rounding convention. For the full list choose **one** class with intersection at most f by the undoubled or doubled filter bound. This gives projection dimension at least $g=pJ-f-a$ on the full list for that class. Deleting each slot loses at most p dimensions. Thus (1) holds for that class alone with $l=p$ in place of the average. Use this same class in (3) and the remainder of the calculation, without averaging. The common whole-label bound holds on it.

The ten target intersections have total dimension at most 32,768 because their supports are disjoint. Order them by decreasing z before the draws. After the first m positions all have $z\le\lfloor32768/(m+1)\rfloor$. Both estimates hold for each fixed character, so the order can be used for all the prices on this block.
