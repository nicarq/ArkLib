# An opening projection through the actual D₀ from small matrix pencils

Use the weak lift of [suffix.md](suffix.md) or [damaged.md](damaged.md). Keep all of X₂ and the previous measurements, the first 256 big setup positions, every low T₂ product and every T₂ product in bands other than 4 and 5. Make the input tests below on the native table, ordinary query and returned root proposal. If they hold, the two products of X₂ row 12 in bands 4 and 5 are jointly uniform on good affine leaves, with joint exception **below 2⁻²³⁰**. This uses no rank condition on D₀ and no postselection assumption. The other products on bands 4 and 5 are not retained. The same method applies to row 13 with rows 32 through 63 of X₁ in place of its first 32. The prices here are for row 12. See [pencil12.py](pencil12.py).

The tests are sufficient. An active X₁ row alone does not prove them. In particular a Boolean point coordinate can remove the entire source. Variants below give a separate endpoint treatment and a simpler but weaker price.

## Building a matrix before the L1 point

Use [Stock.openingEarly](../StockSource.lean), [Stock.foldParts](../StockFold.lean) and the fields of [opening15.md](opening15.md). Let E have size Q=q⁴ and let K be one degree-64 sign of the ordinary ring. Fix an embedding E into K, and write β₀,…,β₃ for the images of the four Stock.basis vectors. Thus K has dimension 16 over E. Use the 12 L1 point axes, four low and eight high, as variables p over E. For s=0,…,31 define a K-valued multilinear polynomial M_s(p). Its vertex at 16c+h is the sign projection of the packed 128 coefficients

    X₁[s,c][16i+h],     i=0,…,127.

Here c is the big slot within row s. These rows are fixed by the input and root proposal. The polynomial is their multilinear interpolation over E, using the chosen embedding.

For one band b and this sign choose 32 arbitrary elements u_s in K. At ordinary position

    1024b + 32s + 16 floor(t/2) + 2a + (t mod 2)

put the pure-sign setup change 16ᵃ β_t u_s, with the other sign zero, for 0≤a<8 and 0≤t<4. These are all positions of this band, with no conflicts. The change in the indicated sign of the target is exactly

    Σ_s M_s(p) u_s.

Indeed the 16ᵃ recompose the eight balanced planes of one group of 256 words. Stock.pack is linear in those words. The four β_t then recompose the extension opening under the embedding. This is linear over E even though the individual digits before recombination are nonlinear. The other sign of the product is unchanged.

On these changes impose the whole formal D₀ output. Its multipliers are known from the input and ordinary query. Every ordinary setup polynomial is divisible by the opposite degree-64 factor. The same is true of each width-256 chunk formed from two cells. Thus all possible formal changes lie among degree-below-511 polynomials divisible by that factor, a space of dimension 447 over the prime field. One may also quotient by changes attainable on [640,1408) if desired, lifting through the exterior correction of damaged.md after cancelling D₀. The rank upper bound 447 still holds.

Take the largest E-linear subspace H of the kernel of these scalar equations. This loses **at most 447 E dimensions**. Indeed each prime-field equation has the form Tr over E to the prime field of an E-linear functional, by nondegeneracy of the trace pairing. Vanishing for every E multiple is equivalent to vanishing of that functional. There are initially 32·16=512 E variables, so dim H≥65. Both the equations and H are determined before the L1 point. One may use a different embedding or basis in each test.

On a fixed E basis of H form the 16 by dim H matrix L(p) over E for the target change. Its entries are multilinear in the twelve variables. A nonzero maximal minor at the realized point implies surjectivity onto the whole sign. Apply independently on both signs of both bands. Every change preserving D₀ lifts to preserve T₀, A₀ and B₀ outside the first 640 big positions by the cited root comparison, at joint cost below 2⁻⁷³⁷. The first 256 remain fixed, so all earlier readings and all products off the two bands remain fixed. The four increments add on these actual leaves.

## Twelve pencil witnesses per matrix

Require that the maximal minors have no common nonconstant factor. There is an efficient sufficient test with no multivariate expansion. For each axis separately choose values of the other eleven axes. Write the specialized matrix as L₀+xL₁. Require full row rank over the algebraic closure at every projective value, including L₁ at infinity. The choices may be different for each axis. To verify this, start with a 16-column minor nonzero at infinity and check rank modulo every irreducible factor of its univariate determinant over E. Equivalently use the gcd of the specialized maximal minors and the rank at infinity.

Indeed a common factor of positive degree in x would divide all the specialized minors. If that factor specialized to zero or lost degree, the minor with leading coefficient nonzero at degree 16 could not retain degree 16, since its other factor has x-degree at most 16 minus the original degree of the common factor. If it retained degree, a finite common zero would remain. This proves the sufficient test. One may use any smaller certified upper bound on the x-degrees of all minors instead of 16, requiring one specialized minor attain that bound, plus no common finite zero. This includes an axis unused by the entire matrix.

## Probability

Fix one nonzero maximal minor f. All minors have total degree ≤d=192. A single linear combination g over E of the minors can be taken coprime to f. For each of at most d distinct irreducible factors of f, combinations divisible by it form a proper linear subspace and d<Q. A nonzero constant minor needs no estimate. For positive degrees choose a linear coordinate direction on which both highest homogeneous parts are nonzero, possible by the polynomial zero bound. Then leading terms in the last variable are constant nonzero. The Sylvester resultant in the other eleven variables is nonzero by coprimality and has degree at most 2d² from its determinant expansion. At a common zero it vanishes, and for each assignment of the other axes there are at most d last coordinates solving f=0. The uniform law is invariant under the coordinate change. Thus rank failure costs at most 2d³/Q². Four such prices and the root correction give the claimed bound. The matrices are fixed before the independent point. No L1 selection indicator is used in pricing their failures.

## Endpoints and alternatives

If just one witness point of full rank is known per matrix, the corresponding nonzero minor gives d/Q instead, for a total below 2⁻¹¹⁸. This weaker bound alone need not meet the desired assembly price.

One can also exclude specified coordinate faces x=0 or 1. Divide all minors by their common powers of those factors. If the remaining gcd is constant the same 2d³/Q² per matrix applies **outside** those faces. A simple special case is a common factor of all the entries, which can be removed before the pencil tests. The price of any omitted face itself is 1/Q, and two distinct compatible fixed axes cost 1/Q². A separate donor is needed there if that price matters. In particular if every X₁ source in these 32 rows is supported on only one side of a point axis, the other Boolean value gives a zero row identically. Indeed the entire opening is then zero by its interpolation formula, and so are all its packed digits.

Finally, when the D₀ multipliers vanish on the band, or when every increment there can be corrected outside all ten bands, the ordinary cells can be varied directly. One nonzero packed digit cell is a unit on both signs by shortness. In this case the row is nonzero if any raw opening coordinate is nonzero. Apply the two-polynomial edge test of [edge15.md](edge15.md) directly to the vector of all 32·128 extension outputs. It suffices on each axis to have one Boolean edge whose endpoint vectors are independent over E. A pair of coordinates giving a nonzero two-by-two determinant can vary with the axis. The nonzero derivative argument then gives at most (12·22+4096)/Q² by fixing one nonzero output polynomial for the all-derivatives-zero case. More simply one nonzero source at a vertex gives a nonzero coordinate polynomial and bound 12/Q. Neither alternative requires an extrapolation from one measured point.
