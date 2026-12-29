# The fixed line on all seven columns

Use the original, unrestricted setup marginal of [spacedtriple](spacedtriple.md). Set c=256, D=8c, q=2³²−99 and η=2³²/q. Let X be uniform on the big ring, and Y,Z fixed unit multiples of X. Write A,B,C for their digit rows at slots j, j+2, j+4 on columns j=0,…,6. On either fixed comparison sign let w be any fixed vector of length seven, including zero. Then

    Pr[ aA + bB + fC ∈ span(w) for some a,b,f with abf ≠ 0 ] < 2⁻¹⁷⁴.     (1)

This removes the last local hypothesis of spacedtriple. The proof only uses the original marginal before any later passage event. It works for every choice of the two units, including equal units. [linecomplete.py](linecomplete.py) checks the finite cases and prices. It uses [sixcolumns](sixcolumns.md) and [tiledcopy](tiledcopy.md).

## Predictions on the original marginal

For a raw group set G let h(G) be the scalar rank of its coordinate functionals. Groups are numbered from zero and subscripts on X,Y,Z denote consecutive groups of c words, written for example X₀₁₂. All simultaneous index shifts are modulo eight. On the raw law h is invariant under a simultaneous shift, since the words crossing the boundary change sign. Moreover for either ε=±1,

    h(G ∪ (G+ε)) − h(G) ≥ min(c, D−h(G))                            (2)

whenever G is nonempty. Indeed enlarge the observed functionals by their successive one-word shifts in that direction. The first step giving no increase makes the accumulated span invariant. It must then have full rank, since the shifts of any one observed coordinate run through an entire packet and that packet is uniform. All the first c shifts belong to G ∪ (G+ε). In particular, a chain adjoining the missing groups with gains totaling u<c proves h(G)≥D−u, even for sets containing more than eight groups.

A prediction on H of size three or four uses a target slot (i,j) and the columns K=H∖{j}. Require either w zero on H, or four columns with w nonzero somewhere on K. On the event in (1) the two other digit rows, together with w, predict the target from the other slots on H outside a small exception. For a nonzero w restriction require the two rows and w independent on K. When the restriction vanishes use just two independent rows there.

Here are the tests for this independence. If w is nonzero, first discard either row belonging to its line by a single-packet test. If the independence fails, each row together with w now spans the same plane. Take the support of a column dependence on K. If w vanishes use a dependence on two columns of the two dependent rows instead. A zero slot is a single-packet exception. On any nonsingleton support one can predict any participating slot of either row from the other row and w and its own remaining slots there, by solving for the column expression on the other row and w. The column expression holds on both rows. The function ready checks that every support of size at least two has [sixcolumns](sixcolumns.md) factor at least 4/5, using the absolute slot indices of the earlier of the two packets. There are at most four such supports on K. The price of the preliminary tests is at most

    6·2⁻⁴⁷⁰⁰ + 4 ηᶜ 2⁻⌊⁴ᶜ⁄⁵⌋.

With independence, solve for the coefficients expressing the target row in the fixed and other rows using K, and predict its slot at j. Short injectivity on a sign is as in [dualpair](dualpair.md). All these tests are chosen on fixed inputs before sampling.

Choose a group y occurring in the target slot. Expose any raw groups excluding (i,y), and guess the missing chunks of the other slots on H. Charge 3c bits per lower chunk and 595 bits per top chunk, since 5ᶜ<2⁵⁹⁵. Write g for the total charge. Count p bits per scalar word of (i,y) from all its chunks on H, three per lower digit and two per top, including those guessed outside the target slot. With conditional rank increase R, success costs at most ηᶜ 2^(g−pR) beyond the preliminary tests. Indeed fix the guesses and the exposure. On R independent uniform words all these digits are prescribed when the guesses and prediction are correct. The grid of ten free lower digits and four equiprobable top choices given the lower digits gives the bound, followed by the union over guesses. Thus we can use

    R ≤ ⌊(g+178)/p⌋                                                  (3)

or else conclude (1) by the failed bound alone.

In the checker, predictions puts the target group at relative index zero by subtracting y from every group index. For the desired new group (i,k), gain subtracts k from the current exposure before comparing costs. This uses only raw rank invariance. For every candidate (3) it checks the marker support and the preceding independence criterion. The function rank_floor takes any ordering of the missing groups in (2), with (3) applied at each step, and uses the largest lower bound obtained. The three seed sets of size seven in route already give eight cases with rank strictly above 7c, an impossibility.

## The ranks needed by the two-copy tests

Take

    F = X₀₁₂, Z₃₄₅,          G = F ∪ Y₁₂₃₄.

Write h for the computed lower bound on h(G), d=h−6c. The gain of Y₄ over G∖Y₄ has upper bound t. Thus the four Y groups have rank at least d over F, even if the groups in F are dependent.

For the left test use H=0123 and hold F fixed. The X slots are fixed, and the C slots need only the top digit of Z₂ besides F. The B slots cover the suffix from digit five of Y₁, both full groups Y₂,Y₃, and the first four low digits of Y₄. In order Y₂,Y₃,Y₁,Y₄, giving all these digits saves at least

    L = 32d − 15c − 20t                                              (4)

on a uniform kernel shift, before the η factor. Indeed the prices on the four successive independent sets are 32,32,17,12 per word, with the last two ranks at most c,t.

If w is nonzero on 012 and L≥117c/4, use the four-column [tiledcopy](tiledcopy.md) estimate. If w vanishes on 012 and L≥27c, use its three-column estimate. In either case (1) follows.

For example, a rightward chain from G adjoins X₃, Z₆ and Y₅. If w meets each of the pivot triples 345, 234 and 012, predictions on 3456, 2345 and 0123 at targets (0,6), (2,5), (1,3), with index shifts −2,−1,+1 respectively, give gains at most 59,19,14. Thus h≥1956. At the same first window predict (1,6) guessing the low digit of X₅. This gives t≤52. Consequently L≥8560. Other marker patterns can use other chains.

## Three columns at the other end

For the remaining marker patterns w vanishes on 345. Hold F+2 fixed, namely X₂₃₄,Z₅₆₇. On 345 this fixes A,C. Require B,C independent on 34 by the preliminary test. Take two independent samples conditional on this exposure. Equivalently use an unrestricted first sample and an independent uniform shift in the kernel of the exposure. Write U for the difference of the B rows. Two successes imply U lies in the span of the first B,C rows.

If U=0 the covered groups are Y₃ at 11 bits, Y₄ at 32, Y₅ at 27. Their rank is at least d−t over the exposure by subtracting two from the group indices. They save at least 27(d−t)−16c, required to be at least 4000. A nonzero multiple of either row uses the single-row test of tiledcopy with one pivot and two prescribed slots. To give U at fixed shifts use at most 5,11,10 bits per position on the three groups for wraps and carries, within the 34c allowance. The price is at most 6(5η/4)ᴰ 2³⁴ᶜ / 8¹⁴ᶜ.

Otherwise predict the last B or C slot from the other row and U. For Y₅ predict digits one through eight, given Y₃₄,Z₅₆. Guess its digit zero and count it too, give a wrap and eight outgoing carries to recover U on this group, and guess the first three Z₇ digits. This saves 27a−21c. For Z₇ predict its first three digits given Y₃₄₅,Z₅₆, saving 9b. Reflection at 5+7 gives a+b≥c. One test saves at least 3c/2. With the preceding prices the joint probability is below 2⁻³⁵⁶.

## Total

Every decision above uses fixed data and scalar ranks. There are 8 direct, 102 left four-column, 12 left three-column and 6 right three-column supports. A selected chain uses three tests, the endpoint bound uses one, and the last comparison includes its own preliminary test. Allow ten preliminary tests, ten prices ηᶜ 2⁻¹⁷⁹ and a copy price 2⁻¹⁷⁸. The checker verifies their sum below 2⁻¹⁷⁴, proving (1).
