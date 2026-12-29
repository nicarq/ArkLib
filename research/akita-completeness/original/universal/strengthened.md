# Larger native deficiencies in the partial T₁ comparison

This strengthens extraction.md in the same experiment with the same retained data and restrictions. The three lines of its table now allow δ≤6, δ≤10 and δ≤15, respectively. The cost remains <2^−179 in total variation per preassigned j. There is no native tail, query, or prefix test. The comparison still omits the later S₂ suffix except consistency where indicated. This proof uses extraction.md, local.md for the aligned layout, and the integer checks in weight.py, strengthened.py. The improvement comes from four independent estimates detailed here.

## 1. Exterior rank using the two sign deficiencies

Let P be the sum, on the two signs, of dimensions of the projection of ker M to the first 256 big slots. The rank of M restricted to the remaining big slots, summed on both signs, is 2048−δ−(512−P) by rank-nullity. Directions supported on [256,1408) preserving M therefore have dimensions summing to at least 768+δ−P. Use the exterior proof of extraction.md with the following omissions.

For each CRT sign let the dual equations defining the T₀ image be the rows of a matrix over its field, of rank δ_sign. Greedily select a common set I of columns independent for both matrices until it is maximal. Omit the entire T₀ products indexed by I. The remaining dual equations on either sign are the linear combinations vanishing at I. Their supports are disjoint between signs. Indeed a coordinate where both residual systems have a nonzero entry would extend the common independent set. Select pivot columns for each residual system, and omit only the first 1024 scalar coefficients of each such product. Then all retained scalar words are independent uniform. To check this, a scalar dual relation on retained words extends by zeros to the full product list. On the omitted whole rows both its sign components vanish, so each belongs to its residual system. Each further pivot sees only one sign. Vanishing on the first half forces that component to vanish by the sign relation between coefficient halves. All pivots vanish and the relation is zero.

A whole omitted product uses eleven big addresses in the B₀ map. A half uses 44 small slots in six big addresses, starting at an aligned product boundary. Suppress the corresponding big directions on both signs. At most 11|I|+6(δ−2|I|)≤6δ addresses are needed. Hence in the exterior proof the stacked rank is ≥ct−2558 with

    c=3072−4P−44δ.

Throughout δ≤15 and P≤512 this is ≥364. In particular 256c−2558 suffices for the full-rank Hankel count. Use the same poor threshold s<144r+80 and failure <2^−181 as before. The largest poor rank is at most n=floor(2637/(c−144)). If an aggregate dimension bound T is needed, take the maximum over 1≤x≤n of

    floor((2558−(144x+79)(x−1))/(c−144x−79)),

or zero for n=0. We use this formula only with positive denominators. This follows from the same greedy span proof as in extraction.md. For P≤241,δ≤15 or P≤425,δ≤6 the resulting T is at most two.

## 2. Large P gives the actual affine comparison

Use this part for P≥242 in the two interior comparisons. When comparing both endpoints too, use it only for P≥426. Test the same Y intervals successively as in local.md, with interior first, then 65,109 if requested. Fix T₀, the first 32 setup slots, D₀, the root quotient, B₀, and the fixed f T₁ intervals. The entire S₁ is then fixed. Thus surjectivity on this leaf even gives the exact comparison without a L₁ proposal price, except on rank failure.

For a tested interior row t, let A contain every width-256 group of T₀ field words touching its 256 raw big cells, including partial groups. At most 188 groups suffice. The preceding Y rows never touch A, since their row indices differ by at least four. For the rank probability calculation expose all T₀ words except A. The conditional law of A is an affine section of codimension at most 1024δ. In particular all but at most 1024δ scalar words can be chosen as independent uniform pivots. The directions of ker M with first 32 setup slots zero project to the 256 slots with scalar rank ≥1024(P−64). Impose D₀, the root quotient, F and all preceding Y constraints, not yet B₀. The loss is at most 2558+128·27 and the subspace is determined without the words of A.

If a nonzero dual λ at t vanishes after B₀ is imposed, an added dual ν of B₀ makes the sum vanish before it is imposed. This follows by extension on the B₀ image. Since the exterior directions used in section 1 preserve all the prefix slots, ν is an annihilator on those exterior directions. Outside the common exceptional event it is zero or poor, hence of Hankel rank at most n. No conditioning on this good event is used in counting candidates.

The transposed equations on all the digits of A have rank ≥1024(P−64)−2558−128·27 before adding ν, as the interval functional acts invertibly on each big slot. The B₀ transpose can reduce this by at most 11·188n, a rank bound on each contributing small slot. Require the transpose coefficients on the digits of all nonpivot words of A to vanish, at a further loss ≤11·1024δ. These restrictions depend on λ,ν and the linear geometry, without using any A values. This leaves equations on independent uniform words. Terms from all other T₀ products are fixed. Charge two bits per scalar pivot as before. There are <2^7 q^(9n) possible ν, including zero, by the Hankel count with n<30. The net price before field-grid density is at least

    2(1024(P−64)−2558−128·27−11·188n−11·1024δ)−32(128+9n)−7 >500.

For t=65 or 109 also require the opposite setup half to vanish on the directions, leaving projection ≥1024(P−320). Use the 93 complete internal groups of the raw half and charge ≤5·256 further directions for uncovered digit slots. The test at 109 thus has no dependence on the suffix multiplier, and the preceding 65 is fixed on this half. Replace 27 by 28 and 188 by 93. For δ≤6 and P≥426 the price remains >500. This proves the large P comparisons, by a union after density <2, plus the common exterior exception. The affine leaves used for the conclusion condition on all T₀ words. The rank estimates only condition on the other words.

## 3. Weighted digit collisions for small P

Use the affine sections and notation of extraction.md. The new collision inequality is

    Col(h₀,v) ≤ 2^(0.683s−38.277(k−d_A)).

Indeed take four independent samples on the A section. Collision requires the double difference of their digit vectors to lie in the kernel of the linear map to h₀ and to recombine to zero modulo q on every word. Project this kernel intersection to the k−d_A free scalar words of A. Its dimension is still at most s. The four lists on the free words are independent uniform field words. We bound the probability that their digit double difference belongs to the projected subspace, dropping further restrictions.

Expose the free words in order. On a feasible prefix the next double difference must lie in a translate of a fixed subspace of dimension b, with b summing to at most s along the successive projections. The translate probability is maximal at zero. In fact project first differences to the quotient by that subspace, then the difference of two independent copies has atom at most its atom at zero by Cauchy. The subspace lies in the kernel of recombination, so b≤10. The following scalar calculation bounds the mass of any such subspace by 2^(0.683b−38.277).

Write ζ for one double difference. Each lower coordinate lies in [−14,14]. Every coordinate has absolute value ≤14. The integer recombination is one of 0,q,−q since each true representative lies in an interval of length q. Preserve that fact, then upper-bound atoms using four full centered 32-bit grids with density ρ^4. Each low digit ranges over [−4,3]. For n=8 or 4 let C_n(i) count quadruples from an interval of length n with signed sum x−y−z+w=i. This is the autocorrelation of n−|i| on its support. Set Z=C_8(0)^10 C_4(0). By the scalar check of extraction.py, ρ^4 Z/2^128 <2^−38.277.

For each lift and fixed lower ζ₀,…,ζ₈ the low multiplicity is the product of the corresponding C₈ values. To bound the last two coordinates together enumerate x,y,z,w in [−4,3] with x−y−z+w=ζ₉. The grid top is uniform on [−2,1] translated by the indicator that the representative of the lower ten digits is negative. This indicator equals 1 for x<0, equals 0 for x>0, and either is allowed for x=0. Indeed the lower nine digits have magnitude less than 8^9. For the four digits the possible signed shifts thus lie between

    [x<0]−[y≤0]−[z≤0]+[w<0]
    [x≤0]−[y<0]−[z<0]+[w≤0].

Use the maximum C₄ at ζ₁₀ minus a shift in this interval. This gives top(i,u) of weight.py after summing over the quadruples.

At a given lift, process coordinates from least significant upwards. The remaining recombination fixes the residue of each next ζ digit modulo eight. At a free coordinate sum the multiplicity times the remaining bound over eligible values. At a dependent coordinate use a maximum, since the preceding coordinates determine the value. The lift then fixes the last coordinate. For an affine space of dimension b at most b of the first ten can be free, with the positions fixed by echelon projection. Extra free positions can be allowed. The exact recursion is envelope in weight.py. The negative lift has the positive lift bound by negating the signed differences (exchange x with y and z with w).

For b=1 through 5 the real span of the feasible vectors has dimension at most b. Each order b+1 minor vanishes modulo q and is smaller than q in absolute value by Hadamard, since 6^6·14^12<q². Either all integer recombinations vanish or each lift is contained in an affine subspace of dimension ≤b−1. Thus take the maximum of the zero-lift bound with b free positions and the three-lift sum with b−1 free positions. For b≥6 use all three lifts with b positions. For b=0 use the zero vector. The integer power checks show mass before normalization at most Z·2^(.683b) in every case. This proves the scalar estimate and hence the weighted collision claim. In particular there is no need to suppose the dependent A words are independent of the free ones.

## 4. Actual Z₁ digit characters and final cost

Replace the residue expansions of extraction.md by expanding characters on the *actual* 16-valued Z₁ digits. For a digit having n=1,16,256 lower residue choices, its character of frequency h mod 16 is constant on translated intervals of n consecutive integers, cyclic modulo 16n, with successive phases differing by exp(2πih/16). Its Fourier expansion has absolute coefficient sum 1 at h=0, otherwise

    B(n,h)=Σ_{r=0}^{n−1} sin(πh/16)/(n sin(π(r+h/16)/n)).

This is the geometric-series formula. Translation for balanced representatives does not affect it. Apply the triangle inequality to each character expansion in the L² estimate of extraction.md, preserving the separation of each integer phase. Then sum squares over actual digit characters in the joint Parseval step. The mean squared absolute sums over h are 1 for n=1, ≤4.74 for n=16, ≤11.61 for n=256. The check uses the alternating sine series at angles reduced by reflection into [0,π/2] and Machin's formula with alternating arctangents for π. The upper series is evaluated at the upper angle even when that slightly exceeds π/2. For this detail, its degree-nine polynomial is increasing through the checked endpoint: the derivative is the degree-eight cosine truncation, decreasing there since its derivative is minus the positive degree-seven sine truncation. At the upper endpoint the cosine truncation is strictly positive. The lower angle is ≤π/2. Hence the half-log count of Z₁ frequencies decreases by at least 3180, since (4.74·11.61)^512 <2^(6144−3180). This is an RMS estimate followed by squaring and summing, not a bound on the mean absolute bias.

For the per-pair E₁ comparison, order interior pivots outside the touched E₁ rows first, then the others, preferring more complete groups within each category. For the other comparisons the same order works. Endpoints come last when included. In a summand with pivot t, m is the count of remaining Y rows including t, a is the number of retained E₁ intervals at t and g is the actual number of internal width-256 groups. With k=256g and d=3194+128f the margin becomes

    (6.277(k−d−1024δ)−.683(k+d+11gT))/4
       −256T−12288−2048(m+a)+3180.

The order matters because all preceding frequencies are zero. strengthened.py checks minima >290 over the 512 choices for δ=15,10,6 at P=241,241,425 respectively, with the relevant retained data. Smaller δ and P only improve these bounds. After the sum over pivots and twice the exterior exception this suffices for the claimed 2^−179.
