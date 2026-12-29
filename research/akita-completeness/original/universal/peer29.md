# An intrinsic last-row increment without a root lift

Use [strip29.md](strip29.md), [initial.md](initial.md) and [Stock.foldParts](../StockFold.lean). For **any single active native block supported in at most three big slots**, with arbitrary locations and arbitrary ordinary query, on reaching X₂ its row 29 is independent modulo rows 0 through 28 on both small signs except on mass below **2⁻²¹⁰**. This uses the shared setup even if all native support is in its very first positions. The same conclusion holds on paths meeting the local tests below with the indicated slice condition. This is intrinsic rank only. Run [peer29.py](peer29.py).

## The prior observations and two small ranks

At fixed input, query and returned root proposal first observe T=T₀. Use Y as in strip29.md for the root upper quotient A₀ and all formal B₀,D₀ readings. Write d for its scalar rank at T, so it is uniform on an affine image of size qᵈ. We will also keep P=U[0,32) in big positions and the thirteen T₁ peers of indices

    5,13,21,29,37,45,53,61,69,77,85,93,101.

Their multipliers are known already at T. Indeed rows below 65 are determined by the input and root masks. The remaining five are wholly raw T₀ digits. These peers are just the sources on columns [64,192) of X₂ rows 16 through 28. There row 15 sees opening data, and row 29 sees all 128 cells of T₁[109]. The earlier opening and response rows are fixed given T,Y,P and the L1 masks and point. No setup constraint for those earlier rows is needed in addition.

Work on big setup positions [32,2560). On each big sign let V be the span of the native rows and the thirteen peer multipliers on this interval, padding the latter by zero. Let J=[128,195), B=[153,184). Define

    D = {v∈V supported on J},  r=dim D,  b=dim restriction of D to B.

The sufficient local tests, with a=256 for one active block or for identical repeated blocks, are on **each** sign

    a b ≤ 7500,      6144(r−b)+a b ≤ 42000.

For a completely arbitrary native matrix one may instead take a=2048. The ranks use only T and prior data. The tests allow dependencies among all thirteen peers.

For a single active block with at most three nonzero big native columns the native rank is one. Its response in X₁ uses at most three six-slot intervals, each meeting at most one of rows 5,13,…,53. The opening contributes at most one peer, index 61. The single eleven-slot T₀ packet meets at most one of the five later peer rows. Thus r≤6, proving both tests. These are deterministic bounds before proposal selection.

## Excluding pure containment

Let s be the X₁ row-109 multiplier restricted to [32,2560), padded by zeros. It is fixed outside J at T. Its entries on J determine all Y, as in strip29.md. Work first at T before observing Y. For each sign, if s belongs to V its possible projected values on B lie in an affine subspace of dimension b. At most b determining positions are needed. Each such position is entirely binary data from the eight reduced B₀ outputs, with at most 2ᵃ choices. For one active block only one reduced slice can be nonzero. For a repeated block the eight slices equal each other. Each position meets each of the 2048 word indices once, so either case needs just 256 bits. In general 2048 bits suffice. Projection of a small-coefficient big slot to either big sign is injective.

These 31 big positions include 31 bits of every reduced word. On the good T marginal of initial.md the designated slice is uniform on all 256 field words. Each prescribed array on B thus costs at most (2/q)²⁵⁶ regardless of any other readings. The joint pure-containment exception is at most

    2⁻¹¹³⁶ + 2·2⁷⁵⁰⁰(2/q)²⁵⁶.

## Incidences modulo the peer rows

On each sign choose b determining positions of D on B and r−b more on J to determine D. The possible original short values there cost at most 2⁴²⁰⁰⁰. Denote the quotient of the big multiplier space by V on this sign by π. Knowing πs together with those short values determines s on that sign, since two possible s agree outside J. Hence it determines all short slots on both signs, and Y. This holds even when P has yet to be specified.

Take setup directions preserving P,T and the thirteen peers, before imposing Y. Identify each sign functional by the field trace pairing. On these directions the target pullback of a pair λ of sign functionals of T₁[109] is precisely the pair λπs in the two quotient spaces. The dual span L of the Y equations restricted to these directions has at most qᵈ elements, and is fixed at T. If a nonzero λ annihilates the remaining target through Y, then λπs lies in L. Outside pure containment the latter element is nonzero.

For each nonzero element of L choose one sign where it is nonzero. On this sign record the indicated determining slots. It remains to recover the one scalar λ on the chosen sign. To do so, work in the affine space of candidate s equal to the known value outside J and to the recorded values on the determining slots. The map π is injective on this space. Its inverse on the image is affine. The equation πs=t·v for the known nonzero component v, with t the reciprocal of that scalar, either determines t uniquely or gives an affine line of possible s. On a line at least one original slot varies injectively with t, hence shortness permits at most 8²⁰⁴⁸ choices. Each choice of s now recovers Y and also the other scalar of λ since the other πs is nonzero. Thus there are at most

    qᵈ·2⁴²⁰⁰⁰·8²⁰⁴⁸

possible pairs of Y and nonzero annihilator λ for some P outside the pure-containment cases. This argument prices possible pairs on the prior T marginal. It does not assume Y is uniform after exposure of the peers or P.

A defect at least 1512 for the full target product at any such P gives at least q¹⁵¹²−1 pairs for that Y. Divide by this number and by qᵈ. Off the resulting exception the T₁[109] rank is at least 537 on the actual affine leaves preserving T,Y,P and peers. X₁ is then fixed, so L1 masks, admission and point may all be retained. On [64,192) the span of earlier X₂ rows on one small sign allows at most 2^(512·29) packed arrays by determining cells and short injectivity. Each determines the target product and costs at most q⁻⁵³⁷. Summing the three exceptions proves the claim.
