# A joint price for the 15 other frequency groups

Use the positive-part Full comparison of shiftcert.md, with δ=1.5 on the first six rows and zero elsewhere, and plane4.md. Take the ordinary opening test U+C₃≤705000 or its earlier-donor version C₃≤0. The ordinary bound uses 705000 because rate() is evaluated at that reference with no allowance for excess here. In both versions require just one earlier X₂ donor as in finish3.md, with density at most 2 against the independent radix-16 grid on that whole row given the other X₂ cells. Preserve the prospective L2 table. The separate first L2 selection density ≤1.01 and all earlier comparison exceptions are applied as in those proofs. This argument additionally requires the strong-row spectral hypotheses below. It does not prove them on general inputs.

## Quantities retained

Take roots exp(πin/128) for n=1,3,…,127 as representatives up to conjugacy. Group roots by n modulo 64 up to sign, with representatives 1,3,…,31 for the groups. Multiplication by the output weights of period four connects only frequencies in the same group. Use the complex decomposition on one sign, and its conjugate on the other. Norms refer to unnormalized polynomial evaluations for a single data cell, as obtained from the unitary negacyclic transform of the mask and the response.

The designated leading plane is now the top conjugate pair of **group one** of G′. Keep the following tests on the frozen exterior.

* Its eigenvalue is at most 24. The residual within group one has operator norm at most 10.
* For H remaining after subtracting this plane, the Frobenius norm over all groups is at most 47.
* At each of the 60 representatives outside group one apply the single scalar test v+.88o≤3.16 defined below.

For such a representative let Y be the 512 by 6 complex matrix of evaluated X₃ entries at rows 0 through 5 and columns j=0 through 511, divided by 1000. Let V be the same matrix with the low digits replaced by packed logical means −1/2 whenever j<510. Precisely, replace the entry in row r if (512r+j) mod 3 is zero and j<510. Put v=‖V‖² in operator norm. For o sum the squared evaluations over **all** 512 columns of rows 6 through 11 of the Full comparison array, divided by 10⁶. This includes the 240 openings, the 2400 packed means and the frozen comparison bits. No distribution is imposed on o inside the new step.

Under these conditions the joint estimate of plane4.md remains below exp(−92). The restrictions apply by intersection. In particular the remaining scalar tests retain middle and high contributions with their actual dependencies. There is no claim that V is independent of the low digits.

## A quantitative operator bound

If the positive part at some other group exceeds f>0 in operator norm, some representative in that group must have

    ‖Y‖² > b(1−2o/f),   b=(f+1.5)/2.

Indeed the output weights are at most two. In the unweighted norm the roots separate. For one root, by Cauchy with input costs f+1.5 on the first six rows and f elsewhere, twice the output norm squared is bounded by the input cost times 2‖Y‖²/(f+1.5)+2o/f. Thus failure of the displayed strict inequality at all roots makes the shifted matrix at most fI, and the same follows for the positive part.

We show for any fixed representative, on the intersection v+.88o≤3.16, the upper prices in the table. They precede the density 2.02 for the earlier comparison and selection.

    f       t       upper probability
    10     45       exp(−8)
    11     43       exp(−30)
    14     61       exp(−108)

Fix a complex unit vector x in six dimensions. Partition the columns into three groups j≡c mod 3. For a column in group c the two low entries occur on rows c,c+3. Let a_c=|x_c|²+|x_{c+3}|². Their sum over c is one. For each group separately, conditional on the earlier comparison with a fixed prospective L2 mask, its 340 varying low entries use distinct X₂ positions k=floor((512r+j)/3). None of these positions occurs in the fixed contributions of V in **that group**. Indeed neighboring r can collide only across the wrap, where j=510 or 511 is paired with j=0 or 1. Holding the last two columns fixed eliminates exactly four low occurrences. The checker enumerates the layout. On nonpassing proposals use the two balanced digits and integer last quotient. This preserves the dependence on the individual k.

Use the low-vector proof of column4.md on one whole donor. Each centered logical low vector has linear subgaussian proxy 22. The real and imaginary evaluation rows after packing are orthogonal with squared lengths 112. To see this, PPᵀ for packing P is diagonal with the singleton positions weighted one and the others two. This pattern repeats after 64, whereas the exponential at double the frequency changes sign. The two squared lengths therefore split the total 224 equally. Multiplication by a complex coefficient gives a rotation and scaling. Hence at fixed V on this group, the centered varying entries of (Y−V)x over its 170 varying positions have real vector proxy a_c·2464/10⁶ times identity. The individual vectors use disjoint donor positions. No independence between groups is needed.

Write d=1−4928t/10⁶. On group c, denoted by subscripts, the expectation of

    exp((t/a_c)(‖Y_c x‖²−‖V_c x‖²/d))

is at most d^(−170). This is the ordinary Gaussian linearization in 340 real dimensions. The fixed endpoint columns give a factor at most one. If a_c=0 the original difference is nonpositive and may be dropped. Hölder with weights a_c, after taking out the conditional expectations separately, yields

    E exp(t(‖Yx‖²−‖Vx‖²/d)) ≤ d^(−170).

For a uniformly random independent x the squared absolute projection on any fixed complex unit direction exceeds 1−u with probability u⁵, by normalizing six independent complex Gaussian coordinates and integrating the first exponential against the other five. On the displayed operator event choose the largest right singular direction. For u=5/(tb), the expectation over x of the last exponential is at least

    u⁵ exp(t[(1−u)b−3.16/d]),

since d(1−u)2b/f≤.88 and v+.88o≤3.16. This implication first removes o entirely. Thus neither its openings nor the suffix must be held fixed under the donor variation. Interchange expectation and integrate on the comparison law to obtain the three prices. More precisely, the event implies an inequality solely in Y,V. Apply selection and the donor comparison on that bounded event before taking its exponential bound. No law conditional on the scalar test was used.

## Summation

For the designated plane the only properties needed in plane4.md are the leading eigenvalue bound, positive residual and Hb=0 for the lattice direction b. It need not be globally leading. For each of f=10,11,14 use the same proof with D=1454+2f as follows from the J estimate of shiftcert.md. Restrict the steps in the lattice minimum to 40,50,… up to 100,90,70 respectively. This ensures the gradient absorption in plane4.md. The three main log upper bounds are −92.68, −91.30 and −73.84, using the original comparison densities and selection.

On f≤10 use the first estimate. When 10 or 11 is exceeded multiply the next estimate by its corresponding marginal price summed over the 60 representatives. Beyond 14 use the trivial bound 41. The common exception is charged only once. In total the bound is

    exp(−92.68)+exp(−94)
      +60·2.02 [exp(−99.30)+exp(−103.84)+41 exp(−108)] < exp(−92).

Run python3 -B colorproof.py after plane4.py. All acceptance calculations use rational bounds. This is a written implication, separate from estimating the retained scalar and matrix tests.
