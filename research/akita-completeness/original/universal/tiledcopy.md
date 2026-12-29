# Two shifted observations of one native direction

Take the seven columns 0 through 6 of [spacedtriple](spacedtriple.md), with X uniform, Y and Z its fixed unit multiples, and digit rows A,B,C starting at slots 0,2,4. Use either comparison sign. Fix a vector w on these columns and consider the event

    a A + b B + f C ∈ span(w),     abf ≠ 0.                     (1)

Write c=256, D=8c, q=2³²−99 and η=2³²/q. Take the linear observation F of X groups 0,1,2 and Z groups 3,4,5. Starting with F add both groups Y₂,Y₃, then Y₁, then Y₄. Write r,s,t for the respective rank increases in scalar words. Define

    S = 32r + 17s + 12t.

If w is nonzero on columns 0,1,2, require S≥117c/4. Otherwise require S≥27c. Under this test (1) costs below 2⁻¹⁷⁸. The calculation applies to arbitrary fixed multipliers subject to the rank test. All groups are numbered from zero in the original unshifted packets.

## The shift distribution

We first treat w nonzero on the restriction to 0,1,2. Let E be the successes in (1) where w,B,C are independent on those three columns. First discard either of B,C lying in the line of w on these columns, at a single-packet price each. A failure of the desired independence now makes both w,B and w,C bases of the same plane. Take the support of a nonzero column dependence of that plane. On a nonsingleton support each of B,C is predicted at any one participating column using w, the opposite row and the other slots of the target row on the support. Indeed any expression valid on the two basis rows is valid in the plane. A singleton forces zero slots. The four supports at offsets 2 through 4 have [sixcolumns](sixcolumns.md) factors at least two. A fixed single-row constraint or zero slot has price below 2⁻⁴⁷⁰⁰ by [dualpair](dualpair.md). The total removed price is below 2⁻⁴⁹⁰.

Partition the raw shifts in the kernel of F. For each scalar word of the Z₂ shift record its bucket in eight successive intervals of sizes differing by at most one on the field circle. Take a largest part T, fixed before drawing X. Its density in the kernel is at least 2⁻³ᶜ.

Draw an independent unrestricted base x and two independent uniform elements u,v of T. On the samples x+u,x+v require both E and agreement of the top digits of Z₂. The probability of this joint event is at least

    Pr(E)² / (13/8)ᶜ.                                              (2)

In fact, at fixed x, let N(x) count the possible top labels on translating by T. Sum squares of the successful masses per label and apply Cauchy at fixed x and again after averaging. The result is at least Pr(E)² divided by the mean of N. For each scalar coordinate of Z₂ the translations lie in a cyclic interval of length at most ⌊(q−1)/8⌋ edges. The top digit on the circle changes at most five times. The number of values possible in this coordinate is bounded by one plus the number of changes in the translated interval, of mean at most 1+5/8. The product of these coordinate bounds also bounds N, and its mean factors since the base Z₂ words are independent. This proves (2).

Equivalently the first sample is a uniform base independent of the shift δ=v−u. At fixed u the law of δ is bounded by 2³ᶜ times the uniform kernel law. On the event counted in (2), both A,C are identical across copies on columns 0 through 3. Indeed the only missing chunk for C there was the top of Z₂.

## The difference on the target row

Write U for the difference of the B rows restricted to 0 through 3. Both successes imply U belongs to the span of w,B,C there. If U belongs to the line of w, give the new B slot on any nonzero pivot of w, at cost at most 8ᴰ possibilities. At fixed first sample this determines all of U.

The resulting U specifies the entire new B row by short injectivity. This fixes Y₂,Y₃ completely, the six-digit suffix of Y₁ and the four low digits of Y₄. On a uniform kernel shift the independent raw pivots thus cost at most ηᴰ2^(−S), where the exponent S is as above. The suffix leaves at most 8⁵ choices on the centered grid and the low four digits leave 2²⁰. Sum over pivots and pay the density of the shift once.

Otherwise if U belongs to span(w,B) or span(w,C), the corresponding base row belongs to span(w,U). Two pivot columns suffice to prescribe two other slots. At fixed shift give U at cost 34c bits. In Y₁ its changes on digits 5 through 10 require a field wrap, an incoming carry and five outgoing carries. The full Y₂,Y₃ digits each require a wrap and ten outgoing carries. Y₄ needs one field wrap and four outgoing carries. Give also all base digits except the lower chunks in the two unprescribed slots of the relevant packet. These slots are recovered by short injectivity. There are at least 14c hidden lower digits. Enlarging this packet to ten free low digits and five top choices per word, the price per pivot choice is at most

    (5η/4)ᴰ 2³⁴ᶜ / 8¹⁴ᶜ.

These tests use the unrestricted first base given δ. There are at most twelve choices of row and pivots.

In the remaining case w,B,U and w,C,U both span the same three-dimensional space as w,B,C. They are bases already on columns 0,1,2 by the definition of E. Thus column 3 of B or C is predicted by using the other row, w and U to learn the column expression on 0,1,2. Apply the two directional ranks of dualpair to the unrestricted base given δ.

Put G=Y₁₂₃,Z₂₃₄. Let b be the rank increase of Z₅ over G, and a the increase of Y₄ over G together with Z₅.

* Predict the four low digits of Y₄ given G and Z₅. To recover the differences in U at these digits, guess one field wrap and four outgoing carries per Y₄ word. The saving before density is 12a−5c.
* Predict digits one through eight of Z₅ given G. Guess digit zero of Z₅, the four low digits of Y₄ and one wrap bit per Y₄ word. The guessed base digits and wrap determine the changes at the low digits by radix addition with the fixed shift. First count the correctness of the nine Z₅ digits on b independent positions given G. Then condition on the entire Z₅ group and count the four guessed low digits of Y₄ on a independent positions. At fixed guesses the Z₅ prediction uses only G and the guesses, so this order is valid. No factor for the wrap's correctness is claimed. The saving is 27b+12a−16c.

The reflected conditioning sets meet the disjointness test with reflection 4+5−j modulo eight. Thus a+b≥c. The better saving is at least 19c/9, by minimizing the maximum of 12a−5c and 11c−15a. Both tests use the unrestricted base at fixed shifts. Each price requires at most ηᴰ for the independent field positions.

## When the fixed row vanishes on the first three columns

Here use just columns 0,1,2 and require A,B independent already on 0,1, at loss below 2⁻²⁹⁰ by sixcolumns with factor 15/13 plus the zero slots. Use the same construction with 128 buckets for Z₂. The density relative to a uniform kernel shift is at most 2⁷ᶜ and the mean number of top labels is at most (133/128)ᶜ.

On two successes U belongs to the span of A,B. If U=0 the unchanged slots determine Y₂, the first seven low digits of Y₃ and the suffix of Y₁. The saved bits on the kernel before density are at least 21r+17s≥(21/32)(S−12c)>9c. If U is a nonzero multiple of either row use the preceding pivot count with just one pivot and two prescribed slots. Giving U now takes at most 7+11+8 bits per scalar position, still within 34.

Otherwise A,U and B,U are both bases on 0,1. Predict A or B on column 2. For A target X₂, of which two low chunks occur, given X₀,X₁ and Y₁,Y₂,Y₃. For B target Y₃, of which seven low chunks occur, given X₀,X₁ and Y₁,Y₂. Guess the two low chunks of X₂ and the changes to the seven low chunks of Y₃ by a field wrap and seven carry bits. The resulting savings are 6R and 21R′−14c. Reflection 2+3−j modulo eight gives R+R′≥c, hence a saving of at least 14c/9.

The [checker](tiledcopy.py) verifies the two bounds after the label counts. They are below 2⁻³⁵⁸ for the square of the retained success probability, proving the claim. This is a prior comparison before any subsequent passage.
