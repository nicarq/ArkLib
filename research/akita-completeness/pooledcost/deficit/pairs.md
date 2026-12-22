# Keeping one component of an omitted row

Write $F=\mathbb F_q$, $q=2^{32}-99$ and $\sigma=983270775$ in F, so $\sigma^2=-1$. Use the [same native radix-eight digits](../residues/translation.md#eliminating-the-affine-conditions) with centered word and eleven digits. The two field projections of a native product are at $X^{1024}=\pm\sigma$.

## The choice of bases

Fix the root matrix M. Choose a basis of its rows over each large field so that the number k of labels missed by both bases is as large as possible. Let $\Delta$ be the sum of both deficits from 1,024. Call the labels present in both bases good. There are $S=\Delta-2k$ labels present in just one.

If label i occurs in just one basis, express its row in the other sign using that sign's basis. Every coefficient on a label present only in the latter basis vanishes. Otherwise exchange that label for i, increasing the number of simultaneous omissions. Thus the expression uses only good rows.

The setup projects to independent uniforms in the two native fields. Consequently the good products are independent uniform big ring elements. After fixing them, the missing components of the S products are fixed, and the other components remain independent uniform field elements. In each of these products the two words at locations $i,i+1024$ have law
$$
 X,\qquad Y=b\pm\sigma X,
$$
with X uniform in F. The 1,024 pairs are independent and so are the products, conditional on the good products. We will remove the influence of labels missed twice before using this conclusion. No conditioning on their values is allowed.

## An affine test on 22 digits

Let $d(X),d(Y)$ be the two digit vectors of such a pair. For any affine system of rank t over F on the 22 scalar digits, set $P=(63/100)2^{22}$. Then
$$
 \Pr[\text{all equations hold}]\le P4^{-t}.                    \tag{1}
$$
For $t\le10$ this follows from one. For $t\ge13$, select $22-t$ coordinates determining all others on the solution space, ignoring inconsistent systems. Each has at most eight choices. Recomposition determines X so the probability is at most $8^{22-t}/q$. We check the two intermediate ranks next. Write $W=8^{10}$. In the first ten digits add four to each digit to get the ordinary digits of
$$
 \big(\operatorname{center}(X)+4(W-1)/7\big)\bmod W.
$$
The top digit is the corresponding floor quotient. It belongs to $[-2,2]$ and has at most four possible values given all lower digits, since $q<4W$.

**Rank twelve.** The solution space has dimension ten. If either projection to a word has dimension at most nine, use $8^9/q$, since each word is uniform. Otherwise each projection has a nonzero affine equation. If an equation involves any lower digit, fix the other nine lower digits. With zero coefficient on the top digit the remaining lower digit is determined, with at most four possible top digits. With nonzero top coefficient each top value determines the remaining lower digit. This gives at most $5\cdot8^9/q$ in either case. If both equations fix only the top, each centered word belongs to an interval of at most W consecutive integers. Enlarge the interval for X to W integers. Among every four consecutive X the Y values have pairwise circular distance greater than $W/2$, by the six residues $\pm j\sigma$ for $1\le j\le3$. At most two can lie in the Y interval. The probability is at most $W/(2q)$.

**Rank eleven.** If the first projection has dimension at most ten use $8^{10}/q$. Otherwise $d(Y)$ is an affine function of $d(X)$ on the solution space. For hit probability p, the chance of hits at both X and $X+1$ is at least $2p-1$ by uniform translation. Outside at most $\lceil q/8\rceil+1$ inputs, incrementing X changes its digit vector by the first unit vector. The exceptions allow a low digit of three and the centered wrap. On the remaining double hits the change in the second digit vector is therefore fixed in F. Each digit change lies in $[-7,7]$, so all changes are fixed as integers.

The changes determine by recomposition a **single** integer step h of the second centered word, among $\pm\sigma,\pm(q-\sigma)$. The four cases need only a maximum. This also fixes the ten carries when adding h modulo W to the shifted lower digits of the second word. Indeed the digit change in position j is $h_j+c_j-8c_{j+1}$, where $h_j$ is the ordinary digit of $h\bmod W$ and $c_0=0$. For fixed incoming carry $c_j$ there are $8-h_j-c_j$ choices of the old digit giving outgoing carry zero and $h_j+c_j$ giving one. Keep the maximum product of counts ending at each outgoing carry. [The recurrence](pairs.py) gives at most 100,842,000 lower strings over the four possible steps. Each has at most four lifts, giving
$$
 2p-1\le(\lceil q/8\rceil+1+4\cdot100842000)/q.
$$
The [exact checks](pairs.log) yield upper bounds .609459 and .156251 at ranks eleven and twelve respectively and verify (1) for every t. The script also compares the sorted positive carry counts against the sorted multiplicities of every difference pattern on three digits in bases three through five.

## One common evaluation in block 29

Take the [variations for the B0 comparison](../box/comparison.md#replacing-b0-after-the-two-applications-of-cauchy). Keep the first 32 big addresses and the two target addresses fixed. In this case remove also the eleven addresses of each residue modulo 128 containing a label missed twice, at most $11k$ addresses. This kills the pullback on those labels regardless of their values. Preserve $T_0$ using the tail. The sum of the two tail rank losses is at most the sum of the two global ranks, $2048-\Delta$. The [projected dimensions](../strips/repair.md#dimensions-available-for-b0) therefore sum to at least
$$
 s=2(1408-34-11k)-(2048-\Delta)=700+\Delta-22k.
$$
Keep A0 and D0 too, costing $d=2558$ scalar constraints. Denote the resulting fixed space of variations by K.

Consider nonzero dual tuples for which every active band uses evaluation at the same $\theta\in F\cup\{\infty\}$. The formal rank of their digit pullback to K is exactly the rank $R_\theta$ of the [chunk map](../openings/projection.md#the-linear-space-before-the-ordinary-measurements) on K. A single active band suffices to supply one formal variable per chunk and other bands use that same map. Thus $R_\theta\ge4s-d$. The joint rank at any two distinct points is at least $8s-d>800$ for $\Delta\le3$. At most one point has rank below 400, and this designation precedes the draw. At each point the eight band coefficients are projective, giving $(q^8-1)/(q-1)$ choices.

Fix a tuple, let r be the dimension supplied by the S singly omitted products and project out their entire image. The system on the good digit variables then has rank $R_\theta-r$. The [ordered pivot bound](../strips/repair.md#counting-actual-digit-solutions) gives probability at most $2\cdot4^{-(R_\theta-r)}$. The factor two is for the full word grid on all good labels together.

After fixing these products, in every single label choose the same offset in each of the eight groups of 256 words. Use offset zero at finite evaluation, 255 at infinity. Freeze all other offsets of those products. The chosen digits still supply all r dimensions. Within a chunk the formal columns for that layer differ only by the evaluation weights and the chosen weight is nonzero. This is [the ordinary evaluation identity](../openings/projection.md#substitution-on-the-original-law). The remaining words form four independent pairs per such label. Partition the columns into the $4S$ pairs in fixed order. Before exposing one pair, project out the span of the later columns. Its rank increment t is the dimension newly supplied modulo that span. The projected equations necessary at this step have rank t with a right side fixed by earlier words. The increments sum to r. Applying (1) conditionally gives $P^{4S}4^{-r}$, also when some increments vanish. Multiplying and summing gives failure at most
$$
 2\,\frac{q^8-1}{q-1}\,P^{4S}
 \left(4^{2558-4s}+(q+1)4^{-400}\right)
 < \tfrac9{10}2^{-21}.
$$
The [log](pairs.log) checks all possible $(\Delta,k)$ with $\Delta\le3$. Each tuple need only be nonzero on some allowed variation. The more restrictive space excluding all missed residues for the other tuples in [the rest of the comparison](comparison.md) is contained in the space permitting variations outside the protected addresses. All of these tests therefore certify a single surjection there.
