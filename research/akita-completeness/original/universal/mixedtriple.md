# Eliminating mixed native ranks through one earlier equation

On a seven-column interval J of [globaltriple](globaltriple.md) suppose the three raw packet readings X,Y,Z have native rank one on one sign and rank two with every pair independent on the other. Write A,B,C for their projected digit rows, using slots j,j+2,j+4 at column j=0,…,6. Fix either comparison sign and any subspace W of dimension at most two on J, before setup. Then

    A + b B + f C ∈ W    for some b f ≠ 0                       (1)

has probability below 2⁻³³⁹. This holds on the original setup law at the fixed request, ordinary query and passing root proposal. It removes the mixed case entirely from the residual conditions of globaltriple, including with its retained earlier equation. Indeed on the rank-one sign globaltriple already reduces to dim W[J]≤2. The local estimate here is smaller than its existing rank-chain allowance.

## Predicting the two coefficients

For each success choose one label (b,f) in (1) by a fixed rule. Draw two independent copies given **the whole X**. Denote the changes of the two raw packets Y,Z by δ,ε and the changes in their projected digit rows by U,V. Before conditioning on X, the changes δ,ε are jointly independent of the entire base sample. This follows by taking an independent uniform shift in the kernel of the X observation on the linear support of the joint raw law.

Suppose both copies succeed with distinct labels. Subtraction gives

    d B + e C ∈ span(W,U,V),      (d,e) ≠ (0,0),

since the A row is unchanged. If d≠0, restrict to columns 0 through 5. The B row is in the span of W,U,V,C of dimension at most five. Thus some column is spanned by the others there. We can choose one among 0 through 4 unless the only column dependence is supported on column 5, forcing B₅=0. If d=0, restrict instead to columns 1 through 6. The C row belongs to the span of W,U,V of dimension at most four. There is a spanned column among 1 through 5. In either case predict the corresponding B or C slot by choosing a column expression using only the spanning rows. Take a union over the five possible target columns in each case.

Here the probability calculation no longer conditions on X. Fix δ,ε and the entire nontarget raw packet among Y,Z. The target packet still has its full free rank-two sign because Y,Z are independent on that sign. Its other sign is fixed. With c=256, each raw group of c words is uniform independently of all other groups except its partner four indices away. Indeed the first 1024 words are uniform and the last 1024 are fixed translates of their nonzero scalar multiples.

For B on 0 through 5 the used groups are 1 through 5. For C on 1 through 6 they are 3 through 7. In each possible target slot there are at least two lower digit chunks from one group whose partner is absent from the restriction. The [checker](mixedtriple.py) verifies this. Hide two such chunks. Give all other needed base digits, including the other digits of that group. To give its differences, charge one bit per scalar word for the field wrap on adding the raw shift and one bit for the outgoing carry of each hidden digit. Once the wrap is specified, the integer addend is fixed. In ordinary octal addition after the common centering translation, the difference at a place follows from the addend and the incoming and outgoing carries. Unhidden places have their outgoing carries determined and the top needs no outgoing carry. Thus this gives the entire difference row on the restriction. The nontarget differences are known already.

The column prediction now recovers the hidden digits by short injectivity. With η=2³²/q enlarge the chosen group to ten uniform lower digits and five independent top choices per word at density (5η/4)ᶜ. Each prediction costs at most

    [(5η/4) 2³ / 8²]ᶜ.

The separate B₅=0 event costs at most (η/8⁸)ᶜ since this slot uses eight lower chunks from one group. In total, two successes with different labels cost below 2⁻⁶⁸⁰.

For each X use a most frequent successful label as prediction. If pᵢ are conditional successful masses by label and p their sum, then two different successful labels have mass p²−Σpᵢ²≥(p−max pᵢ)². Averaging and Cauchy bound the original mass of successes where the label prediction errs by 2⁻³⁴⁰.

## Using the free sign after fixing X

Now fix X and its predicted label. On the rank-one sign both Y,Z are fixed. On the rank-two sign Y is uniform and Z is an affine function of Y with nonzero multiplier, by pairwise independence there. In the first four groups each, the direction matrix between the raw words of Y and Z is therefore multiplication by a unit in the field with relation x¹⁰²⁴=λ for λ equal to one of ±ι. Indeed projection onto the free sign scales the varying first half by two in both packets. A raw group index may be reduced modulo four since knowing either group determines the partner.

The reflected rank inequality of [dualpair](dualpair.md) works here with four groups. For completeness take the eight groups, four per packet, and write h(F) for the rank in scalar words given X. For target groups Yᵣ,Zₛ let τ exchange packets and reflect group indices by r+s−j modulo four. Then

    h(F) = c|F| − 4c + h(τ(Fᶜ)).

Indeed for group sets P of Y and Q of Z the rank is c|P| plus the rank of the multiplication submatrix on rows Q and columns Pᶜ. The reflected, interchanged sets give its transpose up to nonzero row and column scalings. To see this, extend the multiplier coefficients mᵤ by mᵤ₊₁₀₂₄=λ⁻¹mᵤ so the entry at scalar indices a,b equals mₐ₋ᵦ. Reflecting and interchanging with K=c(r+s+1)−1 preserves the difference, while reducing K−b and K−a modulo 1024 contributes only the stated scalings. This proves the identity. Subtracting it for F and F∪{Yᵣ} gives

    R(Yᵣ | F) + R(Zₛ | G) ≥ c

when F excludes Yᵣ and τ(G) is disjoint from F∪{Yᵣ}. Here R is the conditional rank increase. Replacing a reduced target group by its actual partner preserves this rank and the selected independent scalar pivots remain uniform.

Take a fixed nonzero column dependence of W on 0,1,5. If column 1 participates use H=015 and t=1. Otherwise take H=05 and t=0 if column 0 participates, and H=5 and t=5 in the last case. Given the predicted label, (1) determines either target slot in B,C at t from all the other B,C slots on H and X. This follows by applying the dependence and using the nonzero slopes. Extra slots having zero coefficient may still be supplied.

Use the following two directional tests. Each predicts the indicated target group in its slot. Number the two rows B,C by 0,1.

| H | t | B group | C group | saving factor |
|---|---:|---:|---:|---:|
| 015 | 1 | 2 | 4 | 2 |
| 05 | 0 | 2 | 3 | 4/3 |
| 5 | 5 | 5 | 7 | 45/11 |

For the B test let p count three bits per lower target chunk and two per top from its target group r. Charge each required nontarget chunk at three bits per scalar. Place the costs for group j at index j−r modulo four in array v, adding four to the index on the opposite row. For the C test use h for predicted bits and w for costs, with indices s−j modulo four and again add four on the opposite row. These normalized indices match under τ. Guess both index-zero entries. For each other index guess the cheaper weighted cost and reveal the corresponding raw group only on the other test. This ensures the disjointness for the rank inequality. If the guessed costs are a and a′, the two bounds are ηᶜ times

    2^(ca−p R(Yᵣ | F))    and    2^(ca′−h R(Zₛ | G)).

They follow by summing over guesses and counting the predicted digits of independent pivot words, using the original raw law given X. Weighting the savings by h and p, the better bound saves before density at least c times

    [ph − h v₀ − p w₀ − Σⱼ₌₁,…,₇ min(h vⱼ,p wⱼ)] / (p+h).

The checker verifies the table. The bound is uniform in X and the predicted label. Since ηᶜ<2 the price is below 2⁻³⁴⁰. Adding the label error proves the claim. The two-copy estimate used no conditional independence after selecting successful samples.
