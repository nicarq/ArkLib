# A simpler alternative when remote columns can absorb the native observations

Use the same fixed-input law and paths as theorem.md. Choose t distinct nonzero row templates V₁,…,V_t and label each of the 1,024 rows by a template or zero. Unlike theorem.md, no specialized point rank test or eight-slot condition will be used for the first result. Use support test 1 of theorem.md and generalize test 3 by replacing s_i by the t-dimensional coordinate vector of its template, or the zero vector. This gives signatures of length 9t. The span condition on k=59,…,127 applies to each of the eight cases a separately. We make two assertions.

* Under the all-mask remote criterion below, Pr[H₃] ≤ .002330118, or .002016190 when some column before 213 is active. For 1≤t≤7 all but a fraction <2^(-(6372−769t)) of all t-tuples of full-field templates satisfy that criterion, even fixing their first 282 native length-2048 polynomials arbitrarily. This fraction counts templates only, with no distributional assumption on the admitted request.
* For one arbitrary short nonzero common polynomial V and arbitrary scalar coefficients c_j, use an admitted repeated row whose digit entries are c_j V in [0,640) and zero elsewhere. In addition to the same slot placement and signature tests require test 2 of theorem.md with five slots. Then Pr[H₃] ≤ .002330823. This second statement needs no remote criterion.

For t=1, the placement, five-slot and signature tests together fail on <.001664 of the 2^1024 binary patterns and on <2^-30 of the 2^768 supersets of any fixed residue modulo 4. For t=2 they fail on <.000069 of the 3^1024 ternary patterns counting zero and the two row types. None of these percentages averages over the prover's decisions.

## All-mask remote test

Let C_i be the aggregate of the masks of labels with template i. All possible tuples are included in the following larger test. Take each C_i supported at the 64 multiples of 32 with coefficients in [−2048,2048]. Each is zero or a unit by shortness. Let P_j be the ordinary representative of ∑ C_i V_{ij} modulo G=X^2048+1. Using only j≥1410, require the map

    (U_j) ↦ ( (∑ V_{ij} U_j mod G)_{i≤t}, high(∑ P_j U_j) )

to be onto. The high component consists of degrees 2048 through 4094, omitted when all C_i=0. This is a finite, potentially very large, static criterion.

Test 3 cancels B₀,D₀ by the same width-256 copy procedure as theorem.md, with the multiplier for each nonzero row type now canceling on its own. Given any variation on the first 640 entries, perform these copies, then cancel the t native variations and the high coefficients of the ordinary response product by remote surjectivity. The entire ordinary product change is zero by reduction modulo G. The remote entries never enter B₀,D₀. This proves the joint free projection of pooledcost/freeprefix/README.md on every pass.

For a concrete, much smaller sufficient criterion at t=1, for every nonzero C require gcd(P_j : j≥1410)=1 and at least one P_j of degree 2047. Then every desired ordinary polynomial of degree ≤4094 can be realized. Modulo a full-degree pivot the other P_j generate the unit ideal. Reduce all their multipliers modulo the pivot, then fill the remaining quotient using the pivot itself. Reduction simultaneously realizes the native component because C is a unit. When C=0 a nonzero remote slot suffices. An explicit example uses, for each n=0,…,63, two reserved positions with entries X^(2047−32n) and its shift by X reduced modulo G. Some coefficient C_n is nonzero, giving a pivot P with leading coefficient C_n. Its partner XP−C_n G is coprime to it since P is a unit modulo G. One can use the two lowest digit positions in each of 64 native polynomials with higher digits zero, leaving all other native polynomials arbitrary.

## Counting the remote failures

Fix a tuple C. A nonzero functional on the displayed range has t native components and, if present, a scalar functional on the high coefficients. Write L_i for the 2048-square matrix pairing the i-th native functional with a reduced product and H for the Hankel matrix pairing the high functional with an ordinary product, zero on degrees below 2048. If M_i is multiplication by C_i on R, its pullback to a remote variable U_j is

    ∑ (L_i + H M_i) V_{ij}.

Use column vectors with the U_j coordinates on the left of the scalar pairing. Let d be the rank of the horizontal concatenation of these t matrices. A nonzero L_i has rank at least 1024 since R has two field factors of dimension 1024 each. If C_i is nonzero, right multiplication of the corresponding block by M_i^-1 gives L'_i+H, an ordinary Hankel matrix. Indeed L'_i is the reduced-product pairing with the native functional composed with multiplication by C_i^-1. The lower 2048 anti-diagonals determine L'_i and then the remaining ones determine H. Hence d≥1 for a nonzero functional.

If d<512 fix an index with C_i nonzero, which must exist in this case. The normalized block has rank at most d. There are at most 2 q^(2d) such Hankels by the argument of pooledcost/strips/repair.md with 2048 replacing 256. In detail, for the functional on polynomials through degree 4094 the ranks of complementary-degree pairings are symmetric. Once a left kernel appears its dimension grows by at least one on each increment by multiplying by X as well as retaining the old kernel, so the ranks are nonincreasing thereafter. Thus the rank at degree d is at most d when the middle rank is ≤d. Choose a nonzero annihilating polynomial of degree ≤d up to scaling. Its independent shifts leave at most d scalar degrees of freedom for the functional. This gives the stated count. The other native components are unique if they exist, since with H fixed their differences have ranks at most 2d<1024.

For d≥512 bound the number of functionals by q^(2048(t+1)). At each of the 920 lower digit columns in the last 230 native polynomials, the indicated vanishing costs at most 128^-d on the independent lower-digit grid by choosing d scalar pivots. The actual full-field counting law on these lower digits has total density factor <2 relative to that grid. The lower four balanced radix-128 digits specify a residue modulo 2^28, with at most 16 lifts among the q centered words. Thus the factor is at most (2^32/q)^(230·2048·t)<2 for t≤7. This argument counts the remote columns while fixing every other native polynomial, regardless of its values.

There are at most 4097^(64t)<2^(769t) aggregate tuples. Union bound for small d costs at most

    2^(769t) · 4 ∑_{d≥1} 2^(-(6440−64)d) < 2^(-(6373−769t)).

The remaining cost is ≤2^(769t+1+32·2048(t+1)−6440·512), smaller than that same ceiling. Adding gives the claimed fraction. Remote rank already implies the templates are distinct and nonzero.

## Supports

For each c there are 44 distinct candidate labels. There are at least 11,22 candidates for a complete label in each endpoint, interior row respectively. Each top-free requirement has at least 112 candidates, and each five-slot requirement has at least 48. The exact sets appear in check.py. Count patterns using independent uniform choices from t+1 labels. Use the binomial tail through seven active out of 44, and a union bound over each other candidate set being entirely zero.

For the signature test, rank 9t over the binary field implies rank 9t over F for t=1,2. The minor has odd determinant and its absolute value is at most 3^(9t)<q by the column norm bound. Fix a binary relation at a given a with at least one nonzero coefficient on the first eight groups. Use only k not congruent to a modulo 8, at least 60 indices. None of their first-eight labels coincides with any final-group label 8k'+a. Given the latter, the equations are independent and each has probability ≤t/(t+1) by exposing a single nonconstant block last. With only final coefficients there are 69 independent trials. The union cost is

    8 ((2^(8t)−1) 2^t (t/(t+1))^60 + (2^t−1)(t/(t+1))^69).

If one residue modulo four is mandatory at t=1, all three placement checks including five-slot hold already. In the first case discard k belonging to that residue too, leaving ≥42. In the second case the final labels are all mandatory or all fair. The union cost is at most 8(510·2^-42+2^-69)<2^-30.

## Prices

On the joint free projection, use pooledcost/freeprefix/{prefix,opening,fees}.md. The inactivity restriction is used for the image calculation only to find a live label in each of four response strips and a live native slot for block 29. The latter follows immediately. For b=6,…,9 take any column c with 32≤3c−64b≤62. Its eight active slots include at least one before row 109 since each row has only one position at c. All other structural-zero and positive-rank alternatives in that image argument remain unchanged. The earlier price from pooledcost/activity/scaled.md is 1+ceil(ℓ·3789565) billionths. Use (1000ℓ,Y in billionths)=(445,614555), or (382,540939) without omission when an early column is active.

In the second result, for any variation obeying ∑ c_j ΔU_j=0 the copied lift preserving B₀,D₀ automatically preserves T₀ and the ordinary response product since the template vanishes beyond the first 640 and every P_j is a scalar multiple of the same representative. Apply pooledcost/oneequation/{products,opening}.md. The five-slot condition gives the twelve lists. An active complete label occurs in every required product and opening row interval, and for each final target at least one r=66,…,108 has both 2r,2r+1 outside its thirteen forbidden addresses. Thus all places where 47 missing labels was used there are covered by the static tests. Add the previous 701 billionths for those image exclusions and use the omission line.

The conversion in all cases is 2307 billionths plus 200/199 times (1/65536 plus the two fees). Run python3 -B check.py for counts and exact prices.
