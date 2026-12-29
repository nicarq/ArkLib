# Joint response bands with zeros and coincident packets

Use [resample](resample.md), [rich](rich.md) and [sevenbands](sevenbands.md) on any row r in {0,…,5,10,11}. Throughout, fix the input, query and returned root proposal in the [stock experiment](../Challenge.lean).

**Which hypothesis is removed?** Sevenbands needs 190,464 independent scalar readings in that row. One may delete any zero packets, identify arbitrary coincidences at the same packet offset, and allow an additional scalar rank defect of 26. This gives **six simultaneous bands**, increased to **seven** with any surviving complete-column contribution. No exterior lift or global native surjectivity is needed. Some dependencies still fail the new test. In particular this is not a proof of the ordinary tail in [open8](open8.md).

## Local test

Use C, the 22 consecutive source columns of X₁ for r, and F, the 20 or 21 columns with all three planes present. Number C locally from 0 to 21. A packet g is the full 2048-word native product of native row g. Its eleven big slots start at u=16768+11g in X₁. Every packet hitting C does so in just one raw row t. Put i=u−256t−min C in the original column numbering. The packet supplies local columns i,…,i+10 intersected with [0,21]. For each i from −10 to 21 there are four possible occurrences. Slot j of a packet uses chunks 8j,…,8j+7 among its 88. Chunk k uses digit k mod 11 of word group ⌊k/11⌋, containing 256 words.

Delete identically zero packets. Within an offset identify copies whose readings agree as linear maps on the words used in C. Read those words once per class. The test is that the number of scalar words read minus their joint rank on the entire setup is at most 26.

Fix the prospective L1 masks before averaging the setup. Add the masks for the t of each class, dropping that class if its integer sum is zero. This preserves the **integer** response on C. The fixed shifts from outside the strip are unchanged. No independence of these mask sums is required. The rank defect δ cannot increase on dropping observations. Let xᵢ count surviving classes of offset i. Each class now has one nonzero mask with coefficients of absolute value at most four. Use all the surviving words in C as T. Both T and band selection may depend on the prospective masks. There are no findings from observing the setup in this selection.

Write dᵢ for 256 times the number of groups touched at offset i, plus 64 if fewer than eight are touched. By the shift argument of resample the enlarged dimension is at most

    D′ = ∑ᵢ xᵢ dᵢ ≤ 195072.

Indeed the groups in each packet are consecutive. Choose seven bands by successive minimum drop as in resample. At each step the list of multipliers with a rank failure has size at most 2^K where K=cost(⌊D′/4⌋) in [rich.py](rich.py), allowing zero separately if necessary. For positive drop size the list from rich already includes zero. For zero drop a nonzero row still needs to be a unit on both small signs in some cell. Each nonzero cell has this property by shortness as in [grouped](grouped.md). A zero row always gives zero products.

## An atom on complete columns

On L1 passage each packed multiplier specifies all integer responses on F by undoing packing and recomposing. To upper bound such an atom, replace the law of T by the independent centered grid at cost at most

    q^δ (2³²/q)^190464 ≤ 2^(32δ+1).

Indeed a uniform linear image has density q^δ relative to the product of the fields, and extension to the centered grid contributes the second factor. The nonzero surviving mask at a class acts by an integer matrix invertible over the rationals on each big slot. This follows on each stride from irreducibility of X¹²⁸+1. Therefore its transpose preserves the uniform torus measure. The integer atom is bounded by the integral of the absolute characteristic function on the product of 2048-dimensional tori indexed by F.

Let m_c be the number of classes covering c in F and m their maximum. A class is a product of factors for independent field words. Each word touches at most three adjacent columns. Given an even p≥2 define

    h_b(p) = −log₂(max_j [xʲ](1+…+x^(b−1))^p / b^p) / p.

Use h_b(1)=h_b(2). For odd p≥3 interpolate linearly between the neighboring values of p h_b(p) and divide by p. These are lower bounds on minus the log of the Lᵖ norm of the uniform b-letter characteristic by orthogonality and Cauchy–Schwarz.

The integral is at most 2^−H with H the sum over **digit occurrences in F** of h_b(p), using b=4 on a top digit and b=8 elsewhere. For a given scalar word use the largest m_c over all columns of F it touches as p for all its occurrences.

To see this, integrate one column at a time by Hölder on its m_c class factors. Ignore empty columns. Each class is then in a mixed norm on its columns, with exponent m_c for each. Make the independent changes of torus variables given by its masks. This is valid in a mixed norm because each transformation acts on just one column. Each resulting frequency component belongs to one scalar word alone. The mixed norm therefore factors over scalar words. Increase each exponent for that word to p by monotonicity on probability spaces. At even p use the collision count of sevenbands on this word. All selected lowers are independent, and conditional on all lowers the top letter of each copy has four consecutive choices translated by a fixed amount. Taking a maximal coefficient bounds its cost irrespective of the translation. The odd exponents follow by the same interpolation applied to the entire word. This proves the bound even when a word crosses columns with different numbers of active classes.

## All occupancy patterns

[frame7.py](frame7.py) verifies

    H − 1 − K > 171 + 32·26

whenever m≥1, using the one-column improvement below for m=1. No numerical logarithm enters the checks.

* For m≤5 let n be the sum of m_c. Then m≤n≤m|F|. At most eight classes miss F entirely, each of cost 320. Each remaining class costs at most 576 times its number of complete-column slots, including groups that also meet an endpoint. Thus D′≤576n+8·320. At m=5 we have n≥6, since at most four classes can meet a given anchor without meeting a second member of F. A slot has at least seven lower chunks. Use p=m everywhere. At m=1 the one nonzero mask at each occupied column is injective, so use the direct grid probability at most 2^(−23·256n) instead. Multiple selected digits of one word cost their full lower or top alphabet as above.
* For m from 6 through 27 use p=m and compute the contribution to H−D′ of each packet. Take all negative contributions and, at a column attaining m, add the m smallest positive parts among incident packets, counting zeros. This bounds H−D′ below by 3,638.
* For m≥28 use the affine bounds on h_b(p) below and the cut calculation. This gives H−D′≥2,810.

In the last two cases use K≤D′+1,777 as checked on all possible arguments.

For the cut take a column c₀ with m_{c₀}≥28. For 1≤p≤44 we have

    10000 h₈(p) ≥ 1194 + 23(44−p),
    10000 h₄(p) ≥ 959 + 18(44−p).

Fix a word in a packet at offset i and let V be the nonempty set of columns in F where it occurs. The missing count 44−p is at least the sum of 4−xⱼ over j with V⊆[j,j+10]. These missing packets are absent at **every** column of V. Use these bounds for each chunk of 256 equal contributions. Subtract D′ and add the nonpositive term 400(28−m_{c₀}). The result is a constant plus linear terms in xᵢ and terms w xᵢ(4−xⱼ) for w≥0. By separate concavity its minimum on [0,4]³² occurs at a vertex. Each offset with xᵢ=4 belongs on the source side of a directed cut. The quadratic terms for distinct indices cost 16w across a cut edge i→j and terms with equal indices vanish there. The linear terms are capacities to the sink, or from the source with a constant correction for a negative coefficient. After scaling by 10000 the checker certifies a lower bound on each cut by integral flow augmentation.

## Only partial columns

When m=0 each surviving packet is used for one big slot in a partial column, touching just one 256-word group.

For r=1,4,10, if any right-hand packet survives, the right column gives the low and middle digits. Fix every other packet on the independent grid. The surviving slot is determined by its masked product modulo 256 even for a sum of masks. On a stride, in ℤ[X]/(X¹²⁸+1), a nonzero mask sum and a nonzero slot difference have coefficients bounded by four and seven respectively. Strip out their scalar powers of two, at most two each. The remaining factors are nonzero modulo two, so have (1+X)-orders below 128. Their product cannot be divisible by four. Indeed (1+X)¹²⁸ is twice a unit modulo 256 by the binomial expansion and reduction modulo (2,1+X), and each factor with order j modulo two is (1+X)ʲ times a unit modulo 256. The product therefore cannot vanish modulo 256 even after restoring the scalar powers. This gives 23·256 bits before the density charge against K≤cost(8·320/4).

Otherwise there are k≤4 classes. For r=0,3, if k=4 then the last column supplies the low digit and the four occurrences have separate masks. Each such mask is a unit modulo 16 by its odd weight. Use the same single-slot bound.

For k≤4 take at least 10−k free bands directly. A vector in the scalar row space of T is a combination of k adjoint native rows with coefficients of degree at most 255 after absorbing group shifts into the rows. On the first big sign choose p setup positions detecting its row span, p the rank over the degree-1024 field. For scalar vectors vanishing on these positions, the coefficients project into a space of dimension at most k−p. Their projections on the second sign also span a space of dimension at most k−p. Indeed a minor of these coefficient vectors has degree at most 4·255<1024, so vanishing on one sign implies polynomial vanishing. Select at most k−p further setup positions detecting the remaining second-sign span. No nonzero vector of the scalar row space can be supported on the union of bands avoiding the selected positions. Thus their setup entries are jointly uniform at fixed T, also if some selected positions were exterior. A nonzero multiplier gives uniform products by the small-sign unit argument. This handles k=0 as well.

## Cost on the fresh law

Union over seven steps on each of eight rows at cost at most 56·2⁻¹⁷¹. On the surviving setups condition on T to integrate the selected products as in resample. The multiplier is fixed there and on passage it has the counted integer responses. When its rank tests pass, the products are jointly uniform on the unrestricted fiber, so the passage indicator may be dropped in nonnegative tests. Use zeros for the identically zero multiplier at fixed T. The selection is constant on each such fiber. A fresh estimate does not need a first-pass factor. For the corresponding reached comparison use the factor in resample. There is no comparison asserting independence between rows.
