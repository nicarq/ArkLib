# Variable T₁ coverage in the phase-integrated L4 estimate

Use phasegrid.md with its original M and B. The following changes weaken its early T₁ condition and retain the same exception ledger. They do not supply the T₁ mean tilt of centerphase.md. Run coverage.py after phasegrid.py. Everything concerns the original comparison before L2 selection.

## Statement

Use labels j=0,…,63 for k∈[16j,16j+16). Take the three original phases j mod 3. In each phase either use all its labels or split as below. Use the same strong or weak lift of lowgrid.md. The source row rules are as follows.

* Count all four pure low Z₁ rows in the phase. In the weak case omit row 6 whenever it is one of those four.
* Always count row 29 on labels j<12. Its other entries need not be uniform or zero.
* Choose rows from 16 through 23 for this phase or split branch. On the labels in that branch require the joint T₁ **field words actually used there** below product 65 to be uniform or structurally zero. More precisely the joint projection on all used words in the nonzero products must be onto on the early homogeneous prefix. A simpler sufficient sign condition for this is given below. Count a row at a label when its product is nonzero. The products at indices 65 through 68 are already provided by the late grid. Even if row 23 is not chosen for the early test, it may always be counted on j≥36, using just the late grid.
* A more general option permits an early row to be counted at some labels only if the nonzero field words counted remain jointly uniform conditional on all uncounted words used in the chosen rows and branch. Do not drop arbitrary correlated phases on such a row. No assumptions are made on genuinely unused rows.

Let nⱼ be the resulting total at j. In the split option keep all labels 4…59 in the phase and keep **one** of the two sets 0…3 and 60…63, chosen with equal probability before reading any values. Those boundary labels are counted only in their own branch. If row choices vary by branch take the average of the two prices for each interior label. For that last rule use Hölder between the two branches as explained below.

Use the following log costs.

    n       usual       split boundary
    3      20.963           21.321
    4      15.712           16.309
    5      11.386           12.228
    6       8.149            9.169
    7       5.911            7.025
    8       4.411            5.568
    9       3.407            4.583
    10      2.729            3.914
    11      2.265            3.455
    12      1.945            3.137
    13      1.723            2.917

Take K=3.132 plus the mean cost of the 64 labels, using the second column for all labels except 0…3 and 60…63 in a split phase. The sufficient conditions of phasegrid.md with this K are unchanged. For instance on the variant.md pattern, products 4 through 59 nonzero and 60 through 64 zero with all rows selected, the ordinary K is 5.217 on the strong lift and 5.3495 on the weak lift. With the split these become 5.365875 and 5.49815625. The required earlier rank tests or their failures remain external. These numerical examples do not assume that an arbitrary request has this pattern.

## The one-sign option

A label j in row r uses 16 consecutive cells of product t=floor((1024r+16j−15808)/128), corresponding to one chunk of 256 field words in that product. Its chunk index is (64r+j−988) modulo 8. Split labels never use a pair of word indices separated by 1024 in the same product. Within one row such labels would differ by 4, hence could not share a phase. At a row boundary the difference would instead be 60, which is exactly the conflict avoided by the split. This is checked for all three phases and both branches. There are also no duplicated word indices.

Under the split, full rank on **either** CRT sign of the nonzero product list suffices. At fixed projection on the other sign, varying this sign freely gives every increment on any list using at most one word from each pair i,i+1024 per product. Indeed the coefficients of one sign in the basis 1,…,X^1023 are respectively the combinations yᵢ±ιyᵢ₊₁₀₂₄ where ι²=−1. The signs are independent under uniform prefix inputs. More generally suppose that the two sign annihilators have disjoint coordinate supports on the products. For each product at least one sign coordinate occurs in no annihilator and thus varies freely with every other coordinate held fixed. These directions can be used simultaneously by linearity. This proves the same sufficient condition. In all cases direct scalar rank on only the selected chunks works, even if neither sign test applies.

## Calculation

Use the nonnegative sign bound of phasegrid.md. Row 29 can be included because the last 192 cells of T₁ occupy exactly its first 192 positions. The independent late grid of complete.md varies those entries while holding all suffix phases fixed. Expand the nonnegative product of cosine factors in this row first and integrate these early positions of the row. In taking absolute values the remaining phases cost at most one. The grid words used here are disjoint from the other rows, including the five donors. The same argument applies to a partially used row 23 on its late grid, when no earlier labels of this row are counted. Otherwise keep row 23 for the joint raw grid estimate after lowgrid.md. In the conditional option take absolute values only after integrating the counted raw words at fixed uncounted translations. These facts permit the same row price F(Tᵣ) as in phasegrid.md.

Use Hölder with the label fractions between phases and, where needed, half weights between the two split branches. In a split branch double the coefficient on the retained boundary labels. The phase average is exactly the mean of the two expressions because each boundary pair has equal size. All shared nonnegative indicators and the mask tilt can be put in every factor with the same powers. Thus the costs combine on the log scale. In particular, for a phase of size N=336 or 352 columns, the coefficient on each cosine in the phase is 40/N in ordinary positions and 80/N in retained boundary positions. The corresponding weights wₖ=1/N and 2/N sum to one. No Jensen subsampling to 336 is needed here.

Keep the individual rows of the attenuation product. Introduce independent auxiliary variables Jᵣ with probability generating polynomial ((1−a₀)y+a₀z)^31 from phasegrid.md, in the formal variable a^T. Then the product of row prices equals the conditional expectation of

    ∏ₖ a^(eₖ Σ_{r counted at k} Jᵣ).

Sum the multiplicities and orientations independently at each k as in phasegrid.md. This gives E ∏ₖ P(40wₖ,vₖ) with vₖ=a^(Σ_{r counted at k}Jᵣ) and

    P(u,v)=1+uv+u²(1+v⁴)/4+u³v/6+exp(u)−1−u−u²/2−u³/6.

Apply Hölder to this last expectation with weights wₖ. Its log is bounded by the weighted sum of log price(nⱼ,40,1/wₖ) of phasegrid.py. Indeed summing the indicated independent Jᵣ gives exactly the polynomial with power 31nⱼ. This does not require independence across k. The checker uses the larger of the two rates at N=336 and 352 in the usual column, and at 168 and 176 on split boundaries. Restoring the phase and split weights gives the same total weight 1/64 to every label. All other costs are as in phasegrid.md, with 3.132 covering the fixed part.
