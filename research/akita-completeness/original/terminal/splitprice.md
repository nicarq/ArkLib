# A split L4 bound integrating the other 236 T₂ readings

The half-coverage condition below can be replaced on a common uniform affine fiber by the [two-copy criterion](hblcheck.md), with one slope per whole tile. [Shear.affine_comparison](../Shear.lean) proves the required inequality. Either route still needs its stated hypotheses through the prior observations.

Use the split of onerow.md on an original reached history. Require its admission and comparison premises, including freedom of the 64 products at indices [234,298) through their complement, plus U+Δ+229712 B≤1166000 on the event being bounded. Use the separate binary comparison of tileprice.md. Keep the two-row opening convention of onerow.md. These are tests in a proof, with no changes to the prover.

Apply the fractional cover in tileprice.md to any designated products among the remaining 236, with at least half inclusion, retaining X₂, its response, opening and any frozen products as there. **No particular rank is asserted here.** In particular conditional rank under the actual X₂ observation is required for a rank-based use. Marginal laws that drop X₂, or assertions on grade frequencies alone, do not imply this. The 64 products alone do not imply this comparison. Laws on common earlier event restrictions must be used as upper comparisons on unnormalized integrals.

Use the matrix G of tileprice.md including the 64 split products and all designated readings at means. Require its displayed residual and plane conditions with a≤615 and λ≤23.5. Denote by Qⱼ the coordinate projection to physical mask row j. In addition require

| j | tr Qⱼ H at most | ‖Qⱼ P‖² at most |
|---:|---:|---:|
| 10 | .6 | .137 |
| 11 | 2 | .045 |

Then the joint mass of reaching X₄ under the tests with E₄≥25,033,103 is **below exp(−92.19)** apart from external comparison errors. This is an alternative direct calculation using the scalar proof of onerow.md. It does not establish a single earlier moment at every tilt of its table. Run splitprice.py beside the dependencies of onerow.py, tileprice.py, fewangle.py and plainprice.py. Floating rates are diagnostics only.

## Mask prices for integration of the designated readings

With the split, the maximal sets of remaining T₂ rows at a column are {7,8,9,10}, {7,8,9,11} and {6,7,8,9}. For each quartet take the sums μ over its four signed squared evaluations as in signed4.md. The 64 descending partial sums are bounded by

    2660, 5000, 5500, 6000, 6450, 6900, 7300, 7700, 7936,

with the last repeated, outside total prospective mass exp(−100). For the first term use the angular calculation of tileprice.md with a₀=.09, four independent masks and 192 choices. For k=2,…,8 apply the orthogonal sine and cosine argument of signed4.md at y=cap/33.6 and z=4k, costing 3 binom(64,k) exp(z−y)(y/z)^z. The total is 7936 by Parseval.

This gives ‖MMᵀ‖≤D=10640 for the raw digit map of a column. For its trace square first include a whole quartet by PSD monotonicity. Put W=diag(w), A=∑ CᵣCᵣᵀ for its four signed convolutions and N=√W A √W. Write S=∑ √W Cᵣ L Cᵣᵀ √W with L the packing covariance before convolution, i.e. the diagonal of ones and twos in e4.md. Since S≤2N, tr S²≤2tr(SN). Each Cᵣᵀ W A W Cᵣ has four-periodic diagonal by rotation. On every residue mod four the average diagonal of L is 7/4. Thus tr(SN)=(7/4)tr N². The signed lag bound of signed4.md gives

    tr S² ≤ (7/2)·416 ∑ μ² /64.

Partial-sum majorization bounds ∑ μ² by the sum of squares of the listed increments. This uses the true signed autocorrelations. Across 512 columns it follows that ∑ tr((MMᵀ)²) ≤7025·1888·12152 even when some quartets are incomplete. The first trace sum is ≤1888·12152.

Thus for t in millions from each class in onerow.md, put h=85/(4·10⁶), b=4thD and y=t/(1−b) rounded up to five decimals. The tile comparison gives the translation cost

    −1090t + t·1888·12152 h (1+(7025/D)(−log(1−b)/b−1))
    + log Eₓ 1_class 1_clip exp(y xᵀGx).

Indeed use the first trace explicitly and bound successive powers of the covariance from order two by D times the preceding power. All designated columns are paid at twice the tilt and half the log price exactly as in tileprice.md. The clip is ‖Pᵀx‖²≤51, costing exp(−108) in total by fewangle.md. Remove the frequency cutoff only after using it.

## The two mask rows at grade 8

Take these steps in descending order of grade 8 through 1:

    94, 74, 72, 70, 70, 66, 62, 56.

Use the same partition as onerow.md except for the grade-8 grid tests. In the opening argument allocate exactly 64 protected columns to row 11, namely [0,64), even when its opening uses the deterministic bound. Allocate a disjoint 64 to row 10 in [64,512) containing its protected face. If an axis below six is Boolean, complete the restricted face in its own block. Thus row 10 always has 384 ordinary and 64 protected columns while row 11 only has 64 protected ones. Put u=94 and w=4u/3 in millionths. The fee before the .9 multiplier is

    (3/4) price(u,1,36.5) + (3/32)(price(w,1,36.5)+price(w,1,31)).

For row 10 require only the combined price of both steps with those weights. There is one exceptional event of mass at most exp(−36.5). Indeed in the threshold proof of signgrid.md, multiply the excess sums and deterministic charges for the two inputs by their respective weights and add them **before** applying Markov. The bounds on their expectations add whether or not the two sums are dependent. The row 11 price costs a single exp(−31) event. The thresholds use only the respective masks and fixed counts and steps. This price bounds the product after the face Hölder split. It does not assert that both individual estimates hold. At grade 8 drop the class restriction after these uses and apply the fewangle.md integral at y.

## Marking a single mask row for grades 7 through 1

Grade 7 requires at least one of the two just-defined exceptional events, with all signed distances at least seven. At each grade d≤6 at least one of these two masks has distance at most d, with per-row probability bounded conservatively by exp(−grade(d,2)) from onerow.py. Use the corresponding low and rounding bounds before dropping the other restrictions. Sum the two marked integrals as an upper bound. At one marked integral keep only an event E on row j of mass ≤exp(−r) with the just-specified r.

For each scalar rate (p,z) of plainprice.md, Hölder on this one row alone gives

    E 1_E exp(⟨v,x⟩) ≤ exp(−γr + z + (p/2) vᵀ(I+ηQⱼ)v),
    η=γ/(1−γ).

Indeed apply Hölder with moment power 1/(1−γ) on the marked row, keeping the original power everywhere else. The rate proof is a product of identical linear bounds with nonnegative normalization z/12 per row. At grade 7 take γ=.58 and .76 respectively on rows 10 and 11. At grades 6,…,1 take .62,.65,.66,.68,.72,.75.

Set β=.2625, x₀=2βy, f=3.05, R=I−2pyH, α and hⱼ the marked plane and trace bounds. After linearizing yH in the displayed inequality the extra determinant over the unmarked calculation is that for

    U=2pyη Qⱼ H R⁻¹ Qⱼ,     v₀=1−η x₀ hⱼ/(2(1−x₀ f)).

Its trace is at most 2(1−v₀) and norm at most 1−v₀ by pairing under the simultaneous signed shift by four. Thus −log det(I−U)/2≤−log v₀ by the scalar chord. The base determinant is bounded as in plainprice.md by x₀ tr H/2 + b_f tr H². For a linear field b in the leading plane, the Gaussian translation exponent divided by p/2 is

    ‖b‖² + η ⟨Qⱼb,(I−U)⁻¹ Qⱼb⟩ ≤ (1+ηα/v₀) ‖b‖².

This follows by completing the Gaussian square, using Hb=0 and the geometric series of the marked correction. Hence in the leading radial integral of plainprice.md use the same z and rate p(1+ηα/v₀), with the common clip 51. The shortened field beyond the clip transition still lies in the leading plane. Pay −γr only once.

## Assembly

The code uses scalar() from onerow.py at each chosen step, cancels its old grade interpolation term exactly, and applies the new fee and mask costs at that step's actual raw tilt. The eight negative logs are at least

    92.73, 93.14, 98, 101, 104, 107, 111, 114.

The scalar already includes the first-passing factor 40 and the density allocation for all comparisons. Add 40(exp(−100)+exp(−108)) and the common endpoint exceptions of onerow.md only once. These are costs on bounded events. No law here is conditioned on selection. An excess version replaces each term at fixed exterior by its price times exp(y(a−615)+51y(λ−23.5)₊), keeping the shape hypotheses. Integrate this version with the same original earlier subprobability.
