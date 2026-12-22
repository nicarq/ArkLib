# Counting at the physical input

Use the notation of [README.md](README.md). At fixed S2 write G = M − E_m L(p), the mean saving at one side using one unselected L2 mask set. All claims through the first two sections are pointwise in this prefix.

## Disjoint sites and hinges

A marked set of physical sites either supplies a residue outside {0,8} or contains both 0 and 8. If a logical digit is outside {0,−8}, its physical orbit is marked. For a pair with outputs a + b and b − a, two equal hard outputs (both zero or both eight) would require 2a and 2b zero modulo 16. Disjoint marked sets in the following bounds are in a single cell. Choose one nonbinary site or one zero-eight pair from each, never reusing a physical position.

Put u in {0,1,4,9,16,25,36,49}, A = 64 − u. Bound the hinge at threshold 224u by the sum over output positions of weights w_i times (d(z_i)^2−u)_+. This is Jensen with w_i/224. Work in units of normalized scalar saving

$$
  64-\frac{64}{A}(d(z_i)^2-u)_+ .
$$

Fix an arbitrary offset and integrate any j selected nonbinary signs. After absorption of multiples of eight into the offset and sign reversals, their amplitudes are 1,2,3,4. For 0 ≤ j ≤ 12 enumerate all multisets and offsets using the histogram of the signed sum on the 16-cycle. Reflection permits offsets 0 through 8. Call the minimum expected saving g_j. At u=0 the first entries are 0,14,14,20,20,24,24,27,27. A single amplitude 4 gives at least 32 by averaging two values eight apart. Thirteen nonbinary signs also give at least 32 by enumeration at u=0. For larger u the normalized saving only increases. We use 32 for all j≥13 by retaining 13 signs.

Enumerate the colex layers (n,k) by taking the greatest n with C(n,k) no larger than the remaining support count and forcing n in all subsequent layers. Begin at k=31 and remaining count B=2^98. Each layer has k free shifts chosen uniformly in the first n positions. We use n≥100 and charge zero saving on the rest.

At a given scalar and layer, suppose x ordinary nonbinary sites, y amplitude-four sites and v zero-eight pairs are wholly free. Treat incomplete pairs as omitted. Whenever exactly one site of a complete pair is selected, exchanging it with the other gives a fair offset difference of eight. This yields at least 32. Also use 32 whenever any special amplitude four is selected. In all other cases the lower bound is g_j for j selected ordinary sites. Thus the unnormalized layer saving, in units S=2^31, is at least

$$
 Z(x,y,v)=32S{n\choose k}-
 S\sum_{j=0}^{12}\sum_{a=0}^{v}(32-g_j)
 {x\choose j}{v\choose a}{n-x-y-2v\choose k-j-2a}.
$$

The summation counts supports avoiding the special sites and taking either both or neither in each complete pair. The sums are over legal binomial indices only. All unused signs and offsets are arbitrary. Negacyclic signs have no effect on these arguments.

For total counts d,p,m put z=Z(d,p,m). Calculate nonnegative slopes c,e,f in this order by finite maxima so

$$
 Z(x,y,v)\ge z-c(d-x)-e(p-y)-f(m-v).
$$

Use all max(0,d−128+n)≤x≤d, first y=p and v=m, then all y with v=m, then all y and v. For each coordinate take the largest nonnegative missing quotient after paying the previous slopes, as implemented in [counts.py](counts.py). Each site is omitted for 128−n consecutive cyclic output rotations, of total weight at most H = 2(128−n)−floor((128−n)/4). A pair costs at most 2H. Sum the nonnegative part of 224z−H(cd+ep+2fm) over the layers, divide by BS and take the floor. Call the result F(d,p,m). For t disjoint marked sets use the minimum over m of F(t−m,0,m). At threshold zero this is F(t,0,0) for every 0≤t≤32. Write the resulting numbers as G_t. The full list appears in [counts.log](counts.log). For nonzero thresholds the upper hinge is the ceiling of (M minus this normalized saving) times A/64. This is [hinges.py](hinges.py) with output hinges.json.

## The minimum number of sites different from eight

One cell with both zero and eight gives G≥3367, even with no other information. For the first scalar harmonic integrate signs to obtain the support average of a product of cosines cos(πy/8). At the vertices of the cube of free cosine values, with t negative signs, the unnormalized sum is

$$
 K_{n,k}(t)=\sum_j(-1)^j{t\choose j}{n-t\choose k-j}.
$$

If the mixed pair is free there are two forced opposite signs and 1≤t<n. By multilinearity the maximum absolute value on this face is at a vertex. All forced factors outside the layer's free positions have modulus at most one. Multiply C(n,k)−max |K_{n,k}| by max(0,224−4(128−n)) and sum over the retained layers. The two omitted positions can each cost two weight units per rotation. Other block factors have modulus at most one. Use d(x)^2 ≤ 32(1−cos(πx/8)) on the sixteen entries, which follows by the outward check in [counts.py](counts.py). The resulting lower gain is 32 times the sum divided by B.

If any cell has at least eight nonbinary sites, G≥G_8=3220. Otherwise suppose every cell has at least eight sites different from eight and there is no mixed pair. Each cell then has at most seven nonzero residues. On the first layer the same vertex argument uses K_{126,31}(t)≥0 through t=7. The other layers have combined mass below 1/8. Hence each block factor is in [−1/8,1] and so is the product, by independence of the row masks given the prefix. The cosine inequality yields mean scalar cost at most 36.

If the minimum s over all cells of the number of sites different from eight is below eight, a minimizing cell has some eights. It either contains zero or supplies s nonbinary entries. The script checks G_s≥s G_8/8. In all cases

$$
 G\ge3220\min(1,s/8).
$$

Without information on inputs the cap can be attained for arbitrary packed arrays. One cell can have all physical residues eight by taking singleton logical digits −8 and exactly one −8 in each pair, with the remaining entries zero. All other cells can be zero. Every weight-31 support then gives energy M. No probability under the honest law is asserted for this array.

## Four active singleton lanes at L1

Fix S1 and the setup. At an L1 low source column c, the logical cell at 48c+k uses times 8k through 8k+7 and all sixteen lanes. The four lanes indexed 0,4,8,12 supply 32 disjoint physical singletons. Call a lane active if its coefficients across all 110 rows and all 128 times include a nonzero. If one low source has all four lanes active, the expected G over the L1 masks is at least **2310**. The other S2 blocks may depend on these masks.

For a lane count N coefficients outside {0,−4}. When N>0 let D be the number of the eight L1 responses nonzero modulo eight. Pay that lane G_{4D}. When N=0 give 3367 if the eight residues are neither all zero nor all eight, and zero otherwise. In the paying case choose either a nonbinary amplitude four or a mixed pair. At a fixed mask realization the sum of payments is at most 4G. Indeed if p lanes give amplitude four and r give mixed pairs, use one of those pairs when r>0. For the other w=4−p−r lanes put d_i=D or zero. The exact check in [counts.py](counts.py) gives

$$
  \sum_i G_{4d_i}+(p+r)3367
 \le4\max(3367\,1_{r>0},F(\textstyle\sum_i d_i,p,1_{r>0})).
$$

For N=0 use the rank-seven argument of [pooledcost/twosides/local.md](../twosides/local.md), section An L1 low source. Choosing one nonzero row and fixing the other masks, the lane multiplier divides eight modulo 16. The eight-output map contains the entire subgroup killed by two. Projecting its kernel to support parity has codimension eight by MaskParity.kernel_projection. Permitting the two constant output targets costs at most one binary dimension. The exact pivot count of SevenSupport.count bounds the probability by sum of C(121,j), j=24 through 31, divided by B, below .31375. Thus the expected payment exceeds 2310.

For N>0 choose a row with an entry indivisible by four. Its multiplier divides four modulo eight. Indeed the same π=1+Y argument of local.md gives a unit times π^ν times at most one extracted factor two, with ν<128 and π^128 associated to two. The eight-response map modulo eight contains every tuple of zeroes and fours. Therefore D=0 imposes eight independent parity constraints on the support. Deletion of eight pivots is injective, giving probability at most the sum of C(120,j), j=23 through 31, divided by B, below .235. See EightLane.pivot_rate.

For N=1 the eight residues are nonzero modulo four precisely at the hits of one cyclic eight-shift window. Unselected readings may still be nonzero modulo eight. Count hits in the true colex layers including forced shifts. At a layer with c window sites free and f forced, multiplicity C(c,j)C(n−c,k−j) pays at least G_{4(f+j)}. The least mean over the 128 possible window starts exceeds 2448.

For N≥2 retain n=min(N,5) of these coefficients. At time u let z_u count their shifts in [0,126). Summed over the eight times this is at least 6n. Put λ=C(126,31)/B and q'=31/126. The chance any is selected is at least λ(1−(1−q')^{z_u}). For one row use sampling without replacement on the first layer. Merge rows using (1−λ+λa)(1−λ+λb)≤1−λ+λab for a,b in [0,1]. A chord in z_u then gives a sum over u of at least 6λ(1−(1−q')^n).

Given any hit, reversing just that sign changes the residue modulo eight, so count a success with probability at least one half. For N≤4 add another half on exactly one hit. All other summands are multiples of four there. For each designated shift lying in the first 126 positions, require its row to be in the first layer and select that shift. Any one competing shift is then selected with conditional probability at most .246, by the first-layer ratio or the checked marginal for a different row. The union bound gives

$$
 \mathbb E D\ge 3\lambda[1-(1-q')^n]
       +1_{N\le4}\,3n\lambda q'[1-.246(n-1)]\ge1.999 .
$$

For d=1 through 8, G_{4d}≥1608+551d. The expected payment exceeds 2331 by EightLane.lane. The four payments combine by EightLane.four. This argument works with some lanes inactive by giving them zero.

## All other ordinary cases

Assume no pre-setup live T1 source at the side below row 109. Those inputs are then zero. If the active test fails, each of four low cells has eight singleton zeros. The four middle and four high L1 cells have an aggregate C equal to the sum of their fractions of singleton entries equal to −8. At fixed S1 the original signed sums satisfy E C≤.296001. Use the proof in [pooledcost/twosides/local.md](../twosides/local.md) or the independent check [midatom.py](midatom.py). For the latter, a middle hit requires the raw integer modulo 256 in [120,135]. Conditional on the supports the variance proxy V lies in [0,54560]. Use the signed exponential bound at 120 below V=2100. Above that, expand this indicator on the 256-cycle. Multiples of 16 vanish. Odd frequencies below 16 have nonpositive coefficient and nonnegative characteristic factor. Keep at frequency one the upper contribution −.12 times .99969^V. This follows by bounding each factor cos(πa/128) below by .99969^{a²} for amplitudes a=1,…,4. For other terms weighted arithmetic-geometric mean with common weights n_a a²/V bounds the absolute characteristic by the corresponding average of |cos(πka/128)|^{V/a²}. Sum over frequencies before maximizing over a. Within each variance bin use the lower endpoint for positive terms, upper for the negative term. From 16000 onward drop the negative term. This gives .074 per middle coordinate. A high hit implies magnitude at least 1912, with signed exponential probability below 10^−12.

Each E1 scalar over K is multilinear in twelve fresh coordinates with S1 as Boolean evaluations, per [moving/points.hpp](../../moving/points.hpp). If nonconstant, the slope along a suitable axis vanishes with probability at most 11/q^4. Else that axis gives a uniform field element. Thus the chance a basis component digit equals −8 is below e=.062501 and that of a nonbinary digit is at least 1−2e. A constant has a Boolean value of magnitude at most four and cannot produce −8. When at least eight singleton times of an E1 cell vary, the mark inequality G_t≥tG_8/8 gives expected gain at least 3220(1−2e). Otherwise every E1 cell has at least 25 safe singletons.

If the remaining suffix is zero or binary, use G≥3220(1−C) to obtain **2266**. For Q1 first fix the L1 masks. In this branch there is a low source column and a lane identically zero in all rows and times. Evaluating the E1 polynomials at that Boolean vertex makes the whole consistency expression zero. Every constant Q1 polynomial is thus zero. The expected extra bad fraction of Q1 is at most e by the same slope test, even when its classification depends on the masks. This gives **2065** from 3220(1−.296001−e). See EightLane.ordinary and consistency. A suffix outside these cases retains the pointwise count test or the cap until separately paid in [reached.md](reached.md).

## Optional bound from the count of eights alone

An alternative direct certificate at any fixed S2 uses r equal to the largest number of eights modulo 16 in a single physical packed cell. For example, r≤64 gives conditional mean at most **9359**, r≤96 gives **11219**, r≤112 gives **12660**. This test can be useful when many positions are zero yet few disjoint sets are marked. The computation in [corner.py](corner.py) gives bounds for every r. It does not require the unmarked low cells to satisfy a sparsity assumption.

For the first harmonic each block factor is a support average of products of cosines. A cosine at an eight is −1. Every other cosine is in [−.924,1]. Relax each of the latter to the full interval. The first three colex layers contribute a multiaffine polynomial whose minimum occurs at vertices. For values a_i at shifts i let P(t) be the product of 1+a_i t over i<121. The sum on the three layers is the coefficient of degree 31 in
$$
 P(t)\left[\prod_{121\le i<126}(1+a_i t)
   +a_{126}t(1+a_{121}t)+a_{126}a_{122}t^2\right].
$$
This retains all forced positions in the first three layers. Ignore the remaining layers by lower bounding each product by −1. Enumerate the counts of the three vertex values on the first 121 sites and all relevant arrangements on the remaining six sites. [corner.py](corner.py) multiplies by 1000 before coefficient arithmetic and uses the logarithmic derivative identity for the three repeated linear factors. It checks the recurrence against direct multiplication on the boundary and a grid of interior inputs.

If −K(r) is the resulting lower bound, every block factor is in [−K(r),1]. Their product belongs to that interval. Thus the mean is at most 7168(1+K(r)) by the cosine inequality. A reached bound using an extra r cutoff must pay for its failure, for example by adding the missing saving times the joint reached failure mass. The unrestricted aggregate calculation above uses the separate paid branches in [reached.md](reached.md) and needs no such estimate.
