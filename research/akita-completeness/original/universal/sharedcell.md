# Counting with a shared cell and a small projection

Use the six rows of [endpair.md](endpair.md) with three bands. This note gives two tools for the cases with few active packets. See [sharedcell.py](sharedcell.py).

## A parity count outside a heavy support

After the heavy-support conditioning of endpair.md, suppose the probability of a bad passing event over n specified outside masks is at least 2⁻²⁴. Use [parity.md](parity.md), splitting into the two active signs together or just one, and also into small or large low projection as specified below. One of these four classes has probability at least 2⁻²⁶. Counting either one-sign choice in the grid bound costs one bit. In this section let w=4 or 8 and e=128 or 64 for the respective types, and d bound the pullback dimension for that type. Put

    G=bit_length(binom(d+e−2,e−1))+1{e=64},     K₀=w(d+e−1)+G.

Take n+1 affine witnesses. After the first draw use fresh masks in the small-projection case, or fresh signs on the first supports in the large-projection case. In the first case the low observations suffice as in lowmask.md, using a 1/8 quantile for at most four pivots. In the second require the initial bad draw to have conditional mass at least 2⁻²⁷ over signs, at cost at most 27 bits. After dividing differences by two, apply the successive determinant argument of bothends.md. Each new diagonal entry has binary atom 2⁻³¹, and 4·127+128+384≤1024. Thus at most 30 bits per witness suffice. For the disjoint active-column test on two masks use just two witnesses, changing both supports in the first case, or both sign lists in the second. In the latter case the two nonzero divided differences already each have order below 128. Set n=1 in the counts for this test.

Without any shared-cell assumption take p as the low projection rank of parity.md on the low cells needed for the recovery. Below or at a chosen threshold P list at most w(P+e−1)+G bits per witness. Above P use K₀ bits on the first and save (P+1)w/4 bits on each later witness.

In the shared-cell version, the array is known to be nonzero somewhere outside the columns affected by the resampled masks. The witnesses share the values there, so specify one such cell and its logical value once for 10+512 bits. One can pick the cell from the fixed setup and other masks before repeating. Define p now as the low projection rank **on the kernel of this cell** in the pullback space. Class counts and thresholds may depend on the chosen location. The following two bounds apply.

* At p≤P use the same low-only bound as above plus 522 bits once. Indeed with this cell fixed and nonzero, normalize an inverse coordinate to one. The inverse has at most e−1 parameters. At each inverse the pullback at the common cell is fixed, so the low outputs have at most p further dimensions by definition. This bounds the dimension of their image closure. More explicitly, on charts solving the equations of the common cell by pivot columns one has a rational particular solution, plus the kernel. Only its p-dimensional low projection matters. In the grid slicing proof of rich.md each proper slice by a nonconstant low output decreases the dimension of the low image closure by at least one, since the new closure lies in that hyperplane section. The degree sums on the original sliced cone still give the degree bound used in G.
* At p>P list the first array normally, with 10 extra bits for the location. On each later array save 512+(P+1)w/4 bits from K₀. The common cell reduces the dimension to at most d−1 as in otherend.md. With its value and all low outputs fixed, the dimension is at most d−1−p. Indeed instead normalize the pullback direction. Its projection to the common cell determines the inverse completely since the prescribed cell is a unit. Before normalization the pullback at the low outputs is thus fixed once its common cell is given. The remaining rank reduction is at least p. Now use the parity slices of parity.md.

The checker takes the largest P from the low inequality and verifies the high inequality too. It charges 322 bits for conditioning and target probability, uses strict inequalities for the grid bit, and allows the four choices in the exceptional-mass union. The values n=3,4 refer to independent packets of length one. The ordinary n=2 tests are for lengths two and two, or two and one. The disjoint n=1 test is for two opposite length-one packets.

## A choice at visible rank six

At each step at least eight bands remain. Use V for the visible complete dual on each big sign and the four invisible polynomial multipliers of degree at most 319 as in endpair.md. If there is no supported projection on some sign on a band, use the detector there. Otherwise work with M remaining bands, 8≤M≤10. Let r₀≤6 be the larger visible rank before any band deletions. We may always use a band clear on both signs with supported enlarged dimension ≤320(r₀−3), except possibly when M=8 and r₀=6.

Indeed on each sign let l be the rank of the four invisible rows modulo V. The full rank is at most r₀+l. Among the plus-clear bands the chosen projections of supported vectors have rank at least M−r₀ modulo V. If none is minus-clear, the corresponding invisible multiplier rows have minus rank at most

    (r₀+l−M)+(4−l)=r₀+4−M,

where l is taken on minus. The first summand bounds the quotient rank, since each independent extra projection adds to the M supported vectors chosen using visible ones where possible. The second is the kernel. Take up to three independent plus rows and transfer independence to minus by 3·319<1024. This proves the claim outside the possible equality case, with the dimension bound as in endpair.md.

In the equality case assume there is no doubly clear band. Consider **all** enlarged supported vectors on all plus-clear bands, with all representations by the four invisible multipliers. The same minus rank bound of two applies to their coefficient rows. To see this take visible minus vectors on those bands and complete to eight disjointly supported vectors on minus. Any additional independent quotient projections from these bands add to those eight, since they are supported entirely on the indicated bands. Consequently the plus rank of the coefficient rows is at most two by the same minors. The plus images in the quotient have rank at least two, hence exactly two and there is no kernel on this span. Together with V the supported projections there and the visible vectors on the other bands now lie in dimension at most eight. Each plus-clear band therefore has all its projections in a single big-field line. Its invisible coefficients are fixed by one coordinate in that line's lift, since the quotient is injective on their span. This bounds the scalar dimension of the plus projection there by 320. At least three bands are plus-clear, since with just two the other six visible vectors span V and every projected visible native row vanishes on those two bands. It would vanish there on minus as well by slot shortness. Interchanging the signs gives at least six distinct bands in total with the 320 bound on one sign.

For a dual active on both small signs, a big projection of dimension 320 suffices to count whole arrays in at most 3956 bits. Indeed combining the two halves of each big position by ±ι commutes with the repeated small inverse and packing. Each logical digit pair is recovered by shortness, with 256 possibilities per scalar. Apply rich.md with dimensions 320 and 128. This suffices directly for the conditional three-packet test.

Consequently if D′<8·1102 and r₀≤6 one can select a band with these bounds at every step.

* For both small signs use either that 3956-bit count or d≤1045 in the shared-cell count.
* For one small sign use d≤565.

Otherwise every one of the six special bands would have supported enlarged dimension at least 1132 by the shift bound of resample.md. Each of the other two would need dimension at least 1046. The sum exceeds D′. These bounds give K≤5317 for the unrestricted count by the script. At r₀≤5 the earlier clear-band assertion alone suffices with a≤640, or a≤320 at r₀≤4.
