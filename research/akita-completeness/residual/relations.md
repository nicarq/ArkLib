# Cancelling compression and ordinary openings together

## Setup

Use the [same experiment and observation order](../fifteen/argument.md#exposing-just-the-data-needed-by-this-block) as in the [aligned calculation](aligned.md). All choices of addresses and linear combinations below are fixed by the root before any draws. Work in the base field $F=\mathbb F_q$ with $q=2^{32}-99$. Here $M$ is scalar, meaning that its individual polynomials are constant. In particular the ordinary root quotient vanishes. The tests concern block 15. They are alternatives to the rank test. Choose one sufficient argument in advance.

As in the [earlier strip argument](../strips/within.md), divide the big setup tape into width-256 pieces. A piece $p$ belongs to address $\lfloor p/8\rfloor$. Define $I_i=\{11i,\ldots,11i+10\}$ for $0\le i<1024$. Every piece used in this section must be at least 256 and its address must avoid all active root columns and [possible supports](../planes/projection.md#experiment-and-notation) of the five early response rows. This removes the binary products and the whole observations from the projected equality.

Within a putative bad pullback equality, sum the equations at pieces $I_i$ with coefficients $8^\ell$ for $0\le\ell<11$. Every equation concerns a common width-256 test vector. Each B0 product recombines to the raw chunk with offset $i\bmod8$ of the image indexed by $128b+\lfloor i/8\rfloor$. D0 recombines to the raw opening of row $i$. This step follows the stored base-eight digits even when they have carries.

For a signed field combination $v=(v_i)$ of such chunks, require the two identities
$$
 \sum_{i\equiv c\bmod8}v_i M[128b+\lfloor i/8\rfloor,*]=0
 \quad(0\le b,c<8),\qquad
 \sum_i v_i\sum_{\ell=0}^4 128^\ell M[i,5p+\ell]=0
 \quad(0\le p<512).
$$
The first identity kills all eight raw image contributions for every common tape. The second sums **across** offsets. For the [ordinary scalar opening](../moving/points.hpp#L77), the five columns of a word share the same extension-field weight, with factors $128^\ell$. The four coordinates of each weight are stored at the same four positions in each row. The second identity therefore cancels D0 for every fixed ordinary point. It would be unnecessarily restrictive to cancel each of the five digits separately. See [jointReadout and digitPages](Joint.lean).

Only T2 contributions survive. The effect at a piece is multiplication of its two packed small polynomials against the functional of the output row that reads this piece. The same linear packing acts on every piece. Integer carries need not commute with any field combination.

## Counting the remaining functionals

Take $Y=T_1[0]$ with an active root column $k$ satisfying $6k+5<256$. On a passing L0 proposal it has a unit multiplier except for [joint mass at most $2^{-128}$](../fifteen/argument.md#root-conditions-that-suffice). When helpers from other images are used, require that the six anchor positions avoid the possible supports of $S_1[1],\ldots,S_1[4]$. Then $Y$ is uniform conditional on just $T_1[1],\ldots,T_1[4]$ by varying that unit position. With outside helpers alone its marginal law suffices. These laws apply before the full observation sequence.

The ten output rows use pieces $512a$ through $512a+511$. In a relation for row $a$, take one target $I_i$ with coefficient one, wholly within offsets 224 through 287. All other chunks must either be outside the ten rows, starting at or above 5,120, or lie entirely in offsets 288 through 511 of permitted rows. The first kind contributes zero on the output side. The second reads only the four images fixed above. No helper can cross an output boundary.

Suppose a set of $g$ functionals can be enumerated, with all remaining contributions determined by those choices and the four fixed images. Select a nonzero target from the set, preferring a member with both small factors active if one exists. Otherwise every enumerated functional has at most one active factor, including the zero option. Given this choice, a relation prescribes the target value up to a fixed translation. For $m$ disjoint complete targets **on that same output row**, the [packed digit estimate](../defect/head.md#atom-bounds-for-the-recombined-small-polynomials) gives a per-target-row charge
$$
 P(g,m)=\left(\frac{2^{32}}q\right)^{2048}
 \left(q^{128g}A^{256m}+(2q^{64})^g A^{128m}\right),\qquad A=5\cdot 2^{-33}.
$$
For both factors the multiplier is invertible. For one factor there are 128 disjoint pairs per chunk and fixing one member of a pair leaves at most the same atom $A$. The independent digit grid is used only for $Y$. We never assume independence across output rows. The factor outside parentheses pays for all 2,048 centered raw words. The [exact checks](bounds.py) give $P(1,1)<2^{-1877}$ and $P(8,5)<2^{-3241}$. Paying for all ten functionals with only five targets, or eight with four targets, gives a bound greater than one.

The [first search](joint.py) only uses helpers of the same residue as the target. With outside helpers only, use one target per output and take a union over ten rows. Otherwise use the group $G=\{1,2,3,4,6,7,8,9\}$ and permit helpers in $G$ or outside the outputs. Require five targets on each member of $G$. If some functional in $G$ is active, the charge is at most $8P(8,5)$. If all are zero, the helpers in $G$ contribute nothing. For rows 0 and 5 use one target each and charge $2P(1,1)$. These are cases of one hypothetical bad pullback. No conditioning on a case is involved.

The [twelve-pattern input](joint.log) previously failed all [56 five-row starts](../strips/groups.log). Here the late helpers have rank five and the joint rank rises to 17 in every residue. The test passes all ten rows. In a different dense-on-support example with ten active columns, 80 raw coordinates and six reconstructed pages suffice. The [replay](history.log) verifies cancellation even though all 3,696 individual B0 digit differences are nonzero on the 42 relations in each of these two cases.

## Two extra equations for rows zero and five

For the eleven-column fixture the same-residue test fails. Allow helpers in **every** output row as well as outside the outputs. Keep the same piece eligibility. Cancel the raw terms separately by residue. Then use combinations of the remaining relations across residues to cancel all opening pages. This is possible here because the opening uses no chunk offset. In the [second search](bridge.py) each residue reaches raw rank 88. The surplus is 32, and seven independent page constraints leave 25 relations made entirely of helpers. In addition, all 40 target relations for $G$ pass.

Use two helper-only relations to determine the two remaining output functionals, in rows 0 and 5. Represent a functional on the small ring by its multipliers in the two fields using nondegenerate pairings. On one factor use the first width-128 half of each relation. This gives two scalar equations in the ten multipliers over that field. Let $B$ be the two-by-two coefficient matrix in the columns of rows 0 and 5. Its entries are linear combinations of packed source polynomials. Terms involving the eight other multipliers belong on the right hand side.

Require a second active anchor in $S_1[1]$ whose six positions avoid all other four early rows, as well as the first anchor condition. The fixture uses columns 38 and 61. Their six positions are 228 through 233 in row 0 and 110 through 115 in row 1. Both responses have unit digits except with combined joint cost $2\cdot2^{-128}$. Varying the two disjoint tape entries shows that $Y$ and $T_1[1]$ are independent and uniform given $T_1[2],T_1[3],T_1[4]$ on fixed proposed coins off those exceptions.

For a relative piece $h$ in offsets 288 through 351, let $x$ be the field projection of its first packed small polynomial in $T_1[1]$. Fix the other logical digits of this image on the balanced digit grid. The *same* $x$ occurs in all rows. For a relation $v$ its coefficient in column $a$ is
$$
 8^{(512a+h)\bmod11}\,v_{\lfloor(512a+h)/11\rfloor}.
$$
Thus $B=B_0+xB_1$ with $B_0$ fixed on this grid fiber. The [checked choice](bridge.log) is $h=319$. The matrix $B_1$ has rows $(1850263372,1393331260)$ and $(2396761717,2359648329)$, with determinant $2288215064\bmod q$. This nonzero scalar remains nonzero on both factors. At $h=288$ this check fails.

The determinant of $B$ therefore vanishes at at most two field values. One projected packed small polynomial encodes all 128 logical digits injectively on the grid by the [short-pair argument](../frequency/argument.md#how-many-patterns-can-cause-a-loss-of-output-rank). See [twoBadValues and packedFailures](Joint.lean). The probability of singularity on either factor is bounded by
$$
 \left(\frac{2^{32}}q\right)^{2048}\frac4{16^{128}}<2^{-509}.
$$
This grid comparison is only for the helper image. It does not charge an extra density factor on $Y$.

For fixed helper images with nonsingular matrices, every choice on $G$ determines at most one pair of remaining functionals. See [uniquePair and countCompletions](Joint.lean). A nonzero tuple necessarily has an active member of $G$. The two solved functionals may have both factors active even when every member of $G$ has at most one. Their contributions are known translations after the enumeration, so $8P(8,5)$ still applies. The [archived replay](history.log) also checks both determinants on both factors for the sample, all 42 opening relations, and 336 raw cancellations.

## All columns occupied

A separate certificate uses whole addresses instead of chunks. Choose $Y=T_1[1]$ with an active anchor wholly inside row 1. For each output $a$ use scalar weights $w_j$ supported on its eight addresses $64a+36$ through $64a+43$ and on addresses at least 640. At least one weight on the target eight must be nonzero. Require the following.

* The weighted sum of columns of $M$ is zero.
* For every $b<8$, group positions $j<1408$ by the pair $(j\bmod11,M[128b+\lfloor j/11\rfloor,*])$. The weights sum to zero within each class.
* For each $p<5$ and $j<256$, write $256p+j=6k+d$. Group by $(d,M[:,k])$. For each nonzero column class the weights sum to zero.

The first rule cancels the entire root map. The second matches actual B0 digit arrays since each key gives an identical image and the same eight piece positions. The third matches response digits for every set of masks, including all carries. Zero columns give zero digits. See [byLabel](Joint.lean). No binary product reaches these addresses. D0 remains a single fixed ordinary product with at most 511 scalar parameters.

One weighted target group is enough. Before the earlier observations, condition on the other seven raw groups of the uniform $Y$. The remaining group has mass $q^{-256}$ per possible input and the fixed nonzero weight is invertible. The [one-group list](../planes/paired.md#why-a-difference-removes-all-eight-b0-products) with translation costs
$$
 q^{-256}\big(q^{128}16^{511}+2q^{64}256^{511}\big)<2^{-2051}.
$$
Use a union over ten targets and one anchor exception. This step does not require $Y$ to be independent of the other early images.

The [dense example](occupied.py) uses anchor 50. Start at $j=36+64a$ and $k=j+6$. On addresses $j,k,j+704,k+704,j+1408,k+1408$ use weights $(1,-1,-1,1,-1,1)$. The constructor has nonzero scalar entries in every cell. A column is either all ones or all ones plus the indicator of a label. The 504 labels present have disjoint nonempty supports and miss some rows. The all-ones column raises their rank to 505. On the tail the same count gives 17. The [replay](history.log) checks 1,280 equal compression pieces, 20 response matches of which 13 are nonzero, and the placement of 20 packed groups. Changing a required root, compression or response identity is [rejected separately](occupied.log).

## Returning to the selected draws

For each route add its anchor and other exceptions to the computed rank failure, then use the [same moment and transfer](aligned.md#counting-on-the-shared-tape). The [rational checks](bounds.log) give the same joint bounds of $2^{-94}$ for block 15 at 427,000 and $2^{-89}$ for the 136 images at 5,958,000. None of the tests require the honest prover to transmit a relation or compute a determinant.
