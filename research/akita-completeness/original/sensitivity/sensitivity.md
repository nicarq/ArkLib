# Physical words and adapted coordinates in the stock witness

All statements use the direct fp32 30-variable schedule, the independent uniform field tape at distinct addresses, identical reads at repeated addresses, fresh independent ideal coins, the original masks, 4,096 first-passing attempts and the six radix-eight L₀ response slots. Fix the admitted table and ordinary query before setup. Use the coefficient experiment of `carry/argument.md` and `historymass/README.md` in the supplied Akita research tree. References to research files below use that root. The four PaperLib references use `PaperLib/Probability/Concentration` at a83cc06. These are written proofs and exact Python checks, with no claim that Lean has checked the application.

For a nonnegative quantity on a reached prefix set it to zero on previous coefficient exhaustion. The positive upper bounds can drop any additional earlier abort by using this enlarged experiment. The sensitivity lower bounds concern this precise product-space realization. They require no other stop, or independent fresh proof-of-work and challenge coins with the indicated small loss budget. They make no assertion about differentiating a fixed seed or resampling an entire random oracle.

## Findings

* There is a fixed table, working for every ordinary query, on which **each** of the 512 actual L₃ column energies has expected positive Efron–Stein variance sum above 300,000,000. This includes the responses, partial openings and actual compression cells. For the total energy of the 300 T₂ images the lower bound exceeds 6,250,000,000,000. Here the independent coordinates are individual setup field words, with fresh randomness supplied separately. The bound applies even if one handles the first-passing search exactly.
* At error .004 the raw-word product variance plus Chebyshev estimate is vacuous at every threshold up to the physical cap, for either observable. The BBLM moment bound with Markov and the Warnke theorem cannot achieve that error even for deviations up to 127,000 and 69,000 respectively per column. The corresponding aggregate limits are 18,000,000 and 8,800,000. The BKZ theorem with Markov also fails for every centered decomposition on this product at the cap. This does not lower-bound any honest failure probability.
* In contrast, for **every** fixed admitted table and query, on the existing separately certified local image laws, adapted BBLM coordinates and the supplied Fourier comparisons give reached mass below .003849 for energy at least 9,016,873 on the designated 208 T₂ images. Exact tenth moments improve the threshold to 8,634,694 at mass below .003850. Consequently the entire 300-image sum reaches 19,185,990 with mass below .003850. This last ceiling charges 92 images at their deterministic maximum. It is far too coarse to prove equation (154) for L₃. These statements use the cited existing image theorems as inputs. The negative results do not need those comparisons.
* The 45,000 single-column level in `reference/README.md` is a useful sufficient scale when its hypotheses hold on all columns. It is not a verifier energy threshold. An aggregate sum bound does not imply that level, or control the nonlinear charge in `pooledcost/switching/README.md`.

Run `python3 -B verify.py` in this directory with assertions enabled. All decisions use exact integers or rationals. The displayed floats are informational. The program checks the deterministic address counts, arithmetic, moment recurrences, and final inequalities. The correspondence to the protocol and the existing local comparisons is mathematical.

## The finite product and the four methods

Use the product with one coordinate per setup word and separate independent draws for successive fresh choices indexed by stage and attempt. A point drawn only on a selected branch can be reserved before the branch, independently of that branch. This is the sequential ideal experiment. The resampling calculation fixes all other coordinates, including any such draws. For probability bounds omitting unrelated earlier restrictions, the density bound through L₁ for selected values and fresh continuation is 1.000421 by `pooledcost/guards.md`. Indeed at fixed prefix with success probability a, summing any nonnegative function on successful values over the possible first index costs at most the geometric sum 1/a. Keep the actual conditional power for any later exhaustion before this transfer. The density comparison is not used to deduce a sensitivity lower bound.

Write Xⁱ for replacing coordinate i by an independent copy, Pᵢ for averaging that coordinate, and V₊ for `ProbabilityTheory.efronSteinVPlus` in `MomentEfronStein.lean` (654–673). Exchangeability gives

    J(F) = E V₊(F) = ½ Σᵢ E(F(X)−F(Xⁱ))² = Σᵢ E(F−PᵢF)².

The sum over a subset of coordinates is a lower bound. Let t be the desired positive deviation from the mean, C a deterministic range length and δ = 1/250.

1. `PaperLib.Probability.Concentration.finVar_le_sum_asymmetric` in `ProductEfronStein.lean` (270) permits arbitrary comparison functions independent of their respective coordinate. The optimal price is exactly J by least squares. The uniform alphabet in that finite theorem can encode distinct finite alphabets by zero extension. The direct Chebyshev estimate at error δ therefore requires J ≤ δt².
2. `ProbabilityTheory.moment_efronStein_posPart_pi` in `MomentEfronStein.lean` (1266) bounds the p-norm of the upper centered part by √(2κp) times the p-norm of √V₊ for real p≥2. All functions here are finite and bounded. The latter norm is at least √J. The constant κ=1/(2(1−exp(−1/2))) lies between 1 and 1.271. Markov at error δ requires t² ≥ 2κp J δ^(−2/p) ≥ 4κe log(250) J > 54 J, by minimizing over p, using e>2.7 and log(250)>5.
3. `ProbabilityTheory.HasTypicalBoundedDifferences.measureReal_sub_integral_ge_le` in `TypicalBoundedDifferences.lean` (633) uses effective radii bᵢ=cᵢ+γᵢ(dᵢ−cᵢ) and adds Pr(Γᶜ)Σγᵢ⁻¹. Its predicate (88) covers every neighbor of a good starting point, even outside Γ. With Γ nonempty, cᵢ≥0. For γᵢ≤1 the expected squared update is at most cᵢ²+C²Pr(Γᶜ). For γᵢ>1, bᵢ≥dᵢ already bounds every update. If Γ is empty and the additive term fits, all γᵢ>1. Thus a putative estimate ≤δ requires

       Σ bᵢ² ≥ 2J(F)−δ C²,     t² ≥ 2 log(250) (2J(F)−δ C²).

   The same reasoning uses only the tested subset of updates and the full range C. No tuning of the exceptional set or γ avoids this inequality.
4. `ProbabilityTheory.moment_sum_condMeanZero_boundedDiff_of_topBound` in `ConditionalMomentBound.lean` (608) and its specializations (924,952) require F−EF=Σ gᵢ with Pᵢgᵢ=0 and every j≠i update of gᵢ bounded by β. Even ignoring their top term, each costs 32κp nβ ceil(log₂(max(n,2))). Write R for the L² distance of F from constants and sums of one-coordinate functions. Put aᵢ=E[gᵢ|Xᵢ]=E[F−EF|Xᵢ] and hᵢ=gᵢ−aᵢ. On each slice Xᵢ fixed, the product variance bound gives E hᵢ²≤(n−1)β²/4 since each cross-coordinate conditional variance is ≤β²/4 by its range. For i≠j,

       E hᵢhⱼ = E [(I−Pⱼ)hᵢ][(I−Pᵢ)hⱼ] ≤ β²/4.

   This follows by commuting orthogonal projections, Pᵢhᵢ=Pⱼhⱼ=0 and Cauchy. Consequently R²≤n(n−1)β²/2, so nβ≥R. This applies to every admissible decomposition, including a Doob decomposition with any reveal order. The direct BKZ plus Markov estimate requires t≥32κ ceil(log₂ n) R p δ^(−1/p), where p δ^(−1/p)≥ e log(250)>10.

These obstructions are to the displayed direct uses on the indicated functions and raw coordinates. A different observable, regrouping coordinates, smoothing, conditioning and changing basis, bounding increment covariances, or using an exact distribution may have different costs.

## One table with six untouched bands

Let q=2³²−99 and Q=q⁴. Write U for the tape of 2,560 polynomials of length 2,048. Define the 1,024 by 2,560 native digit matrix M as follows.

* In row 0, in every column outside [256,640), put the degree-below-2048 polynomial whose every coefficient is one. In [256,640) put zero.
* Put the constant polynomial one at column zero in each of rows 64, 512 and 704. Everything else is zero.

The five digits recompose each original coefficient to at most Σ_{k=0}⁴ 128ᵏ < q/2, hence give an admitted full-field table by `refs/akita.txt` lines 2102–2112. The query is arbitrary. The original L₀ response passes for every mask, since scalar magnitude is at most 51+6. Outside column zero and [256,640) its coefficients are all odd, as each is a signed sum of 31 ones and 10 twos. Therefore their low radix-eight digit is nonzero and their last three digits vanish. Use `reference/model.py` for the corrected radix, `moving/history.hpp` for addresses, `moving/points.hpp` for openings, and `law/prefix.hpp` for packing.

Let H denote the independent setup entries [256,640), consisting of six bands a=4,…,9 of 1,024 small ring elements of length 128. Freeze all other setup entries and the independent coins. The entire S₂, the earlier response selections through L₂ and the L₂ response and opening are unchanged on varying H.

* T₀ and A₀ do not read H with a nonzero multiplier. The corresponding response columns vanish. B₀ on active label i reads the 11 big addresses starting at 11(i mod 128). D₀ reads width-256 chunks 11i through 11i+10 on that label. The program verifies disjointness for each active label. Inactive labels have zero products and partial openings. Binary chains read below address 32.
* T₁ and A₁ use the first 256 big entries. B₁ uses at most 28 rows, each of 64 width-256 chunks, so stays below 224. D₁ uses 110·16 width-256 chunks, hence below 220. This is also the address accounting in `reference/argument.md` sections 3–4. L₁ and L₂ nonce decisions are coefficient-only and use the fixed sources and masks. Thus the indices of the first passes are actually unchanged. By `carry/argument.md` the union of the two exhaustions costs ≤2·2⁻²⁸⁶⁷². The calculation works also with an independent additional-stop budget that keeps all displayed small losses valid.
* S₃ contains the selected response, the opening, T₂, and 192 binary cells. Only T₂ and possibly the binary contribution can vary. The latter costs at most 224 per column, with at most one binary cell there. The magnitude cap 16 for packed entries and energy cap 14,336 follow from 32 singleton digits and 48 pairs (a+b,b−a) for balanced digits from −8 to 7. Thus packing energy weights in logical order are w=(1,2,2,2) repeated, with Σw=224 and Σw²=416.

Earlier masks and points here are still averaged with their true law. Any marginal lower bound below is obtained before restricting by later stops, subtracting their probability at the cap of the quantity used. The L₁ opening point is reserved independently. There is no conditioning on a successful candidate with an assumed unchanged distribution.

## Dense S₂ cells under the actual law

A uniform field word is embedded into the full grid of 2³² digit strings at density ρ=2³²/q. Its representative interval is [R−q+1,R] for R=7(2³²−1)/15. The full grid starts 99 words lower. A uniform digit on the grid has square mean 43/2 and variance 1513/4. Removing fraction η=99/2³² from an interval-valued law of width B reduces its variance by at most ηB². Indeed evaluate the old quadratic cost at the new mean. Thus each single digit square on the field has variance at least v₁=1513/4−η64²>378. The sum h of the eight squares has variance at least v₈=8·1513/4−η512²>3025.

S₁ rows 0–5 and 15–59 contain a complete six-slot record as above, beginning at slot 6k with k≠0. These 51 rows are fixed given L₀ and nonzero. Each corresponding T₁ row is marginally uniform by a unit multiplier. A nonzero short polynomial is a unit since each factor is given by X^(n/2)=±i with i²=−1, and a vanishing pair would have sum of two integer squares zero modulo q, impossible at these sizes. See `carry/argument.md` on the factor degrees and local observations.

Additionally S₁ rows 68,87,95 consist solely of eleven slots from native labels 64,512,704 respectively, starting in columns 64,128,192. Each such T₀ is U₀. Given U₀ one of the remaining independent setup cells supplies an invertible T₁ multiplier unless this native image is zero, costing at most q⁻²⁰⁴⁸. We allow 3·2⁻⁴⁰⁰⁰. No independence among these T₁ images is needed.

The T₁ images begin at S₂ cell 15,808, each occupying 128 cells of 128 logical digits. Each 64-cell half encodes exactly 1,024 different field words. On the full grid a cell has expected packed support

    32·15/16 + 48·(2−15/256−16/256) = 120.1875.

The two zero counts are for a+b and b−a. With 128 underlying words the expected support loses at most 128(ρ¹²⁸−1) by truncation, using the nonnegative missing count. The number of such cells by block for b=15,…,29 is

    576,192,704,1024,1024,1024,1024,960,64,64,0,128,128,0,0.

For a selected 64-cell half the support mean including stops is >7,679. For all 12 nonempty blocks mark one complete such half. In every marked half require at least one singleton equal to 1 and at least one pair with |a+b|≥9. The failure per half costs at most

    ρ¹⁰²⁴ ((15/16)^(32·64) + (228/256)^(48·64)) < 2⁻¹⁸⁹

besides the native-zero and stop costs. At least 28 of 256 ordered pairs give the required magnitude. We may also require at least two nonzero small cells. A specified cell vanishes at cost ≤ρ¹²⁸·16⁻¹²⁸, so the first two suffice. The program allows 16 times the first bound for the 12 half tests, covering these extra events as well.

Block 12 supplies a second kind of support. Its first four S₁ rows give 128 small cells by E₁ partial opening. At every time in each row the multilinear polynomial is nonconstant, since a Boolean choice of slot and lane selects a nonzero low digit and another selects zero. Fix an axis with nonzero slope polynomial. This polynomial vanishes on the other coordinates with probability at most 11/Q. Otherwise the value is uniform in the extension field, hence every base component is uniform. A particular plane digit is nonzero with probability ≥1−ρ/16−11/Q. In each packing orbit a single such nonzero digit guarantees a nonzero output somewhere. The integrated support is therefore ≥128·80·(1−ρ/16−11/Q) less the stop loss, exceeding 9,599. With probability ≥1−24/Q two chosen E₁ rows are nonzero by testing one time polynomial per row. This uses no joint uniformity of the words or of the opening polynomials.

## Exact update identity

Given the fixed exterior, the a-th T₂ target for S₂ block b is

    Y = Σ_{k=0}^{1023} xₖ U_{a,k}     in F_q[X]/(X¹²⁸+1).

Here x is the packed source. If nonzero, Y is uniform by the same unit argument. At a replaced scalar U_{a,k,t}, the increment D=new−old is uniform and independent of the old tape. Each output coordinate r receives a multiple of D with coefficient ±xₖ[r−t] in negacyclic notation. For a nonzero multiplier the old and new scalar outputs are independent uniform. For distinct output indices r,s the centered changes of a single-word function have zero cross moment. Indeed given D the old words are independent uniform, and both conditional means of the changes are zero. Hence for any real-valued word function g and subset K of small input cells,

    ½ Σ_{k∈K,t<128} E_H (Δ_{k,t} Σᵣ wᵣ g(Yᵣ))²
       = 416 Var(g(uniform word)) Σ_{k∈K} |supp xₖ|.          (1)

Summing over t uses every coefficient once for each output position. A zero source gives both sides zero. This is an equality on actual coordinates, not a bound obtained by independent replacement of multiple outputs.

### All physical columns

At column j the T₂ image indices u satisfy (3312+8u+(j mod 8)) mod 512 = j. They have distinct targets a=u mod 10 since common target and column would require a difference divisible by 320. The script verifies that every column has an image in a high target with one of the two support estimates above. It selects a T₁ source whenever possible, and block 12 on 32 remaining columns. Fix these deterministic choices.

For each chosen band use just the setup words of a certified T₁ half (m=64 cells) or the four E₁ rows (m=128). All other T₂ cells in that column are unchanged. The response and opening are fixed as well. Let Fⱼ be the actual column energy. With support means s above, applying (1) to the appropriate digit square and using the reverse triangle inequality in the sum of the update L² spaces gives

    J(Fⱼ) ≥ ½ (√(2·416 v₁ s) − 224√(128m))² > 300,000,000.

The difference inside parentheses is positive. The subtraction pays for arbitrary dependence of the compressed binary cell. No choice of a source uses the setup values.

For BKZ project onto the chosen target plane centered at its field mean, set to zero unless the search reaches L₃ and at least two small cells of the chosen source are nonzero. Call this function G. It has zero mean conditional on the exterior and on any single additional setup coordinate because a further nonzero small multiplier remains. Thus G is orthogonal to every additive function of individual coordinates. Its norm is at least √(416v₁(1−2⁻¹¹⁵))>396. Every other T₂ plane in the column uses a different band. After subtracting 112 from the possible binary term, Cauchy yields

    E[Fⱼ G] ≥ ‖G‖² − 112‖G‖,     R(Fⱼ) > 284.

For the actual product n≥8192. The calculations with C=12·14336 give the column obstructions stated above.

### The entire T₂ energy

Let F be the sum of the energies of all 2,400 physical T₂ planes. Use h, the sum of eight squares on one field word, in (1). To see why summing the selected terms is valid despite possible cancellation, first verify

    Cov(h(Y),h(−Y)) ≥ 0                                      (2)

for a uniform word. On the field representative interval described above, only integers x<−R wrap on negation. This set is invariant under modular negation and is contained in the first two most-significant-digit bins of the full grid. Off it a change of a digit square from negation requires an incoming carry, and its magnitude is at most 15. On the full grid in low-to-high order the carry probabilities begin at zero and obey u↦(1+u)/16, hence are ≤1/15. By Cauchy, the contribution of this branch to E(h(Y)−h(−Y))² is at most ρ·8·7·225/15. On the wrapped branch subtract 172 from each h. The sum of two squared deviations times two bounds the squared difference. By invariance, this costs at most

    4ρ (2/16) (7·1513/4 + (64−43/2)²).

The combined mean is below 2v₈. The two h variables have identical marginal variance, proving (2).

On the marked-half success event, take any scalar form from a marked block and any other scalar output form in the same high band. Both are linear in the uniform high words. If independent as linear forms they are jointly uniform, so both their covariance and their update cross moment vanish, including conditional centering of updates given D. A zero form also contributes zero. If proportional, a coefficient of magnitude one shows that the ratio is represented by an integer of magnitude ≤16. A coefficient of magnitude ≥9 and the same cap 16 for the second form force this ratio to be ±1. No reduction of an integer of magnitude ≤256 can create an exception. The covariance is nonnegative by (2) or equality. The update cross moment is zero if the form does not change, and otherwise twice this covariance, by freshness of the changed word. This proves nonnegativity for every cross term involving a marked block. All unmarked terms may be taken together as a single square.

Discard failures of the simultaneous test at the deterministic support cap. The 54 contributing T₁ images give 6,912 small cells and an integrated sum of supports exceeding 830,000. Applying (1) on each of the six bands, using these cells alone for the diagonal terms, gives

    J(F) ≥ 6·416 v₈ E[retained support sum] > 6.25·10¹².

The cap C is 300·8·14336=34,406,400. Even the product variance proxy at the cap exceeds δ C². The BBLM and Warnke bounds give the stated limits. On the retained simultaneous event each marked source has at least two nonzero cells. Take G to be the sum of the centered energies on the 12 marked blocks in all six high bands with this event retained. As before it is orthogonal to every additive function. By the covariance argument E[FG]≥‖G‖² and ‖G‖²≥6·12·416v₈ times the retained mass, so R(F)>9,400. The number of independent coordinates is at least 6·1024·128. This proves the BKZ obstruction. The retained energies also give EF>2.7·10⁶. Thus the direct BBLM estimate cannot reach even the coarse all-image threshold 19,185,990 proved below by adapted coordinates and local comparisons.

## Positive application on the original law

### Physical versus adapted martingales

On a linear fiber as in (1), the exact conditional variance of a nonzero image plane is 416 times its scalar variance. The raw update proxy is larger by the entire support sum. In the Doob martingale revealing one input word at a time, the conditional expectation of an individual centered scalar contribution is zero until its last nonzero input is revealed. At that step the full centered contribution appears. The terminal scalar outputs are independent, so the expected sum of squared martingale increments is exactly the true image variance. A deterministic bound on every increment can still pay for a large batch at a last reveal.

Instead, choose a nonzero small multiplier as pivot and replace its 128 input coordinates by the 128 output words, keeping all other inputs. This is an affine bijection on the uniform fiber. It provides independent output coordinates. On the more general local fibers in `carry/argument.md` and `halfrows/README.md`, use the same argument with a linear section of the surjective output map and residual kernel coordinates. For one physical column the different targets use disjoint hidden bands under the exposure of `reference/argument.md` section 3. Thus this pivot change is simultaneous for that column. A different column, block, or input can need a different exposure. No joint independence of the resulting observables is assumed.

All these applications bound the nonnegative test on its own enlarged measure. For instance, a linear fiber with a fixed opening or response source must be exposed before imposing a later stop depending on the hidden variables. If the comparison concerns selected early mask values, remove the earlier selections with the positive transfer stated at the start. A rule selecting a pivot from a currently revealed source does not justify conditioning other comparisons on that source.

### The four methods on the digit grid

For m full plane energies obtained from independent field words on such a fiber, compare their joint nonnegative test with the full independent digit grid, paying ρ once per distinct underlying field word. In the table m=1,2,3,5 denotes planes of different images within one column, with density ρ^(128m). For m=80 use all eight planes of ten independent images and density ρ¹²⁸⁰, also allowing the earlier factor 1.000421. The grid mean is 4816m. The following deviations above that mean suffice for an upper-tail bound .004 on the indicated measure. Comparison exceptions are additional.

    m        Product ES     Moment ES      BKZ       Typical BD
    1          6273           3549        17830         4342
    2          8870           4967        25216         6140
    3         10864           6062        30883         7520
    5         14025           7803        39869         9708
    80        56112          31057       159481        38829

For product ES use the exact conditional coordinate mean, giving variance 157352m. For BKZ take each centered weighted square as its own function with bound 85, β=0 and n=128m. For Warnke take the whole grid as Γ, with cᵢ=dᵢ=64wᵢ. For moment ES the exact one-coordinate positive proxy is

    v(a)= (1/16) Σ_{b=−8}^7 ((a²−b²)₊)².

The full proxy is a sum of independent wᵢ²v(aᵢ). At p=2l the BBLM moment ceiling is (2κp)^l E V₊^l. The program uses κ≤1.271 and convolves moments using the binomial identity for a sum of independent variables, checking all even p through 40. Markov and the indicated density give the table. At one plane, for example, an exterior plus binary allowance of at most 36,635 leaves 8,365 for a live plane, enough for the 3,549 deviation. This is one column only. It is not a .004 bound for a union over 512 columns.

### Every admitted input, without an exposure assumption on the request

The nine uniform ten-image comparisons for b=12,13,16,…,22 in `exterior/argument.md` apply on each own nonzero good fiber. For the first two the fixed opening rows are determined independently of setup, and for the remaining seven the T₁ readouts are linear observations of fixed rows. The supplied local comparison gives a structural zero or uniform T₂ block outside the charged rank losses. At p=12 the m=80 calculation and Jensen over the nine nonnegative excesses give reached probability below .004 that their sum reaches 3,747,042. The program uses 9(385280+31058) and includes the 2⁻⁷⁶ exception budget. No independence across comparisons is needed.

To cover 208 images use the assignments and local comparison hypotheses of `halfrows/README.md`, `pooledcost/eightrows/{geometry,excess}.md`, and `pooledcost/bridge/comparison.md`. The assignments may use the choices allowed there, and the function being bounded is their actual energy. There are 23 whole groups, eight extra images uniform by halves, and 68 more individual images handled via Fourier estimates. For a split or individual image bound the convex test by its average on the two doubled half energies, each using 16 single-weight and 48 double-weight positions per plane multiplied by two. Each doubled half of an image involves 64 field words and eight planes. Write μ=8·4816 per image.

For group g containing m images, let A_g upper-bound the grid tenth root of the tenth moment used to test the excess above mμ. For the 132 whole and eight split images use the BBLM bound above for the positive part, or directly the tenth central moment. For the 68 individual images use the full even moment on each doubled half, a polynomial. Integer upper bounds are

    groups   m   treatment              BBLM route    direct moments
       9    10   whole                     17894             7040
       6     4   whole                     11322             4453
       2     3   whole                      9807             3856
       6     2   whole                      8011             3149
       8     1   doubled half               8045             3149
      68     1   doubled half polynomial    3149             3149

Here and below a structural zero contributes zero to the positive excess, even if the larger even polynomial at zero would be expensive. Apply the polynomial comparison on the nonzero-source measure, as in the cited comparisons.

Let D=Σ A_g, λ_g=A_g/D and t=ceil((1.001·260)^(1/10)D). If the sum of actual energies reaches 208μ+t, convexity shows that the sum of the tests

    λ_g ((energy_g−mμ)₊/(λ_g t))¹⁰

is at least one. For the last 76 use the doubled-half averages, and for the last 68 enlarge the positive part to an even power on live sources. Clip the combined test at one when discarding exceptions. Each grid contribution receives density and selection multiplier at most 1.000421ρ¹²⁸⁰<1.001. Their total is at most 1/260.

The following is the extra Fourier accounting. All tests for the 68 individuals have degree 10 and each monomial sees at most ten field words. The supplied bound on the absolute Fourier coefficient sum of a single centered digit square is 660 in `frequencies/spectrum.log` and `pooledcost/centered/pricing.md`. Thus by submultiplicativity the normalized test has absolute mass ≤N=λ_g(224·8·660/(λ_g t))¹⁰. The mass on nonconstant one-component characters is zero, because a frequency supported in a single half cannot have nonzero paired coordinates at distance 64. This remains true after averaging the two tests by linearity. For the 32 response images the additional cost is at most 32·1.000421·2⁻⁹⁷ N by `pooledcost/eightrows/geometry.md`. For the 36 window images invoke the capped comparison of `pooledcost/bridge/comparison.md`, which needs only the support count, nonnegativity, grid mean, full and restricted Fourier masses. Its original weights are all above .003 by `pooledcost/centered/{reference,tariffs}.py`. Thus the scale and the combined error allowance are

    a = max(1, 10·1.000421·36N / 30537415881180805870269, N/(2⁷⁵·.003)),
    error ≤ (140/10⁹)(1+a) + 2⁻⁷⁶.

The final term covers the existing whole and split exceptions. This uses the comparison after clipping, without extending a conditional law past its own observations. The exact script gives the two thresholds and probabilities at the top. Adding 92·8·14336 to the stronger threshold gives 19,185,990. This covers the reached T₂ energy before L₂ mask sampling, and therefore the joint event with reaching L₃. The latter implication drops a later restriction on a nonnegative indicator.

## What remains

The contribution of the missing 92 images is still charged at its cap. Aggregate energy also loses which columns receive the large values. Neither the selected total nor a favorable score on the assigned images proves the upper tail of the per-column score or of the original conditional retry power. The raw sensitivity obstruction shows why simply feeding the entire setup into the four product theorems is uneconomical. It leaves open adapted conditional comparisons for the remaining images and response digits, and methods acting on the conditional rejection probability itself.
