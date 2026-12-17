# A simultaneous minor for compression and all the images

[Claim](argument.md) · [Construction](prefix.hpp) · [CRT arithmetic](field.hpp) · [Chosen columns](rank.log) · [Rank test](rank.hpp)

## One earlier tape

Work in the [pinned layout](../reachability/forward.py) using $q=4294967197$, $R_d=\mathbb F_q[X]/(X^d+1)$ and $R=R_{128}$. A big slot means 2,048 field words, or 16 small $R$ slots. All addresses use the same flat tape as in equation (35). Products in this note are negacyclic unless called formal. The latter retain both halves of the unreduced polynomial. All positions start at zero.

Use the [56-entry placement](../placement/argument.md#honest-inputs). For $r=4,\ldots,59$, take $b=(327,492,703,891,1010,359)_{(r-4)\bmod 6}$. At coefficient zero of position $\lfloor43r/5\rfloor$ in block $b$ put $128^{43r\bmod5}$, with the rest of the root zero. This gives a single digit at each big slot $43r$. Use the zero ordinary point and the [direct zero selectors](../reachability/prefix.md#source-of-the-prescribed-tape) through E2. These choices require support of the ideal tapes and give the nonzero tensor factor as there. E0 and E1 are zero. E2 selects the physical first position of each S2 row by [equation (66)](../refs/akita.pdf#page=42). Do not set the subsequent L3 position point to zero.

Choose rank-zero supports with positive signs at L0, namely 31 ones followed by ten twos at stride 32. L1 uses 31 ones at stride 16. The distinct case negates the sign at support position 8 in L1 row 12. The repeated case leaves it positive. L2 uses rank-zero supports with signs determined by the low bits of the successive MT19937-64 words with seed 6815047, one meaning negative. These are fixed choices in the support of the unfiltered laws, not probability estimates for those coins.

1. Prescribe six T0 raw vectors using the reproducible choices in [material](prefix.hpp). The first native group of 256 coefficients in each is the constant one. Place each at the **last** of that block's $43r$ slots. These indices exceed 1,408. All other active slots are zero. The eight B0 formal products read active intervals starting at $11(b\bmod128)\ge640$ and ending before 1,408, on which the setup is zero. A0 has zero formal discrepancy since each active source is a constant unit. All earlier compression and opening quotients vanish.
2. Z0 occupies S1 rows $4,\ldots,59$ at columns $2r$ since $6\cdot43r=256r+2r$. Each T0 segment starts at $16768+11b$ and uses eleven big slots. The first big slot contains the first **eight** planes of one 256-coefficient group. It is the unit. The later occupied rows and pivot columns in solving order are $(79,141),(80,237),(86,164),(95,181),(103,201),(108,230)$. The final row overlaps column 237, which has already been assigned.
3. Set deterministic target T1 values in these active rows and zero the indicated native groups below. Invert the early unit to set slots $2r$, and use the six unit pivots for the other rows. With T1 fixed, solve the four degree-256 reduced B1 equations using the first native tap in each of big slots $33,37,41,43$. The four slice boundaries are $0,27,55,82,110$. The 1,024 scalar equations solve exactly. Every reduced B1 product is zero. Their formal high halves generally survive. Both F1 and H1 have zero input.
4. Assemble S2 from the three Z1 planes, zero E1, T1 at small index 15,808, zero consistency quotient, the A1 high difference at $29\cdot1024+224$ and the four B1 high halves starting at $29\cdot1024+352$. For A1 use the high half of $\sum C_1 T_1-\sum U Z_1$ as in the [relation kernel](../independent/sources/akita-cpu-backend/src/opaque/witness_build/relation_quotient.rs#L365). Other terms vanish. Use the [asymmetric centering threshold](../witness/input/decomposition.rs#L19) at full width, followed by [packing](../independent/sources/akita-types/src/field_reduction.rs#L362). For eight base-16 digits the upper lift is $7(2^{32}-1)/15$. Recompute the first L2 response. All earlier responses fit their scheduled digits. The [second implementation](verify.py) redoes these products with integer multiplication and 96-bit coefficient spacing.

## The random affine portion

The following low big slots are arranged by A3 output row $r$. They are actual tape positions, shared with all earlier matrices.

| $r$ | Big slots |
|---:|---|
| 0 | 4, 17, 21, 25, 29 |
| 1 | 35, 49, 53, 57, 61 |
| 2 | 67, 81, 85, 89, 93 |
| 3 | 99, 113, 117, 121, 125 |
| 4 | 130, 152, 154, 156, 158 |
| 5 | 162, 163, 177, 178, 179, 180 |
| 6 | 195, 213, 216, 218, 221 |
| 7 | 227, 248, 250, 252, 254 |

They avoid the four-slot compression prefix, $\{43r\}$, all S1 columns and hence all Z1 taps, and the active B0 windows. In the construction, for each listed $h$ and each B1 slice starting at $a$, set native group $h\bmod8$ of T1 row $a+\lfloor h/8\rfloor$ to zero if it lies in that slice. A native group has eight digit planes of width 256. This makes the coefficient of the entire setup slot zero in the **formal** B1 product. The reduced product alone would not suffice. E1 and the earlier compression inputs vanish. Thus any changes on these slots preserve S2 and E2.

Randomize the low slots uniformly subject to preserving all lower A2 and D2 products. An equivalent smaller experiment imposes those constraints separately for each $r$. The rank proof uses only these separate directions, so it holds also on the larger affine fiber. The original choices witness consistency. The eight local ranks below sum to 147 in each component, leaving at least $(41\cdot16-147)128=65152$ free low scalars. The 313 unrestricted high slots supply a further 641,024 free scalars. On a direction supported on row $r$, let $j\in[0,512)$ index a retained small column. Earlier constraints over $R$ have coefficients
$$
 S_2[b,512(r\bmod2)+j]\quad(0\le b<30),\qquad
 \mathbf1_{\lfloor(512r+j)/240\rfloor=d}\,E_2[(512r+j)\bmod240]\quad(d=0,1),
$$
where E2 here denotes the logical digit vector. The five lower A2 rows are fixed, with row four zero. Independently randomize big slots $320\le h<640$ except active $43r$ slots. All other setup positions remain as prescribed. These higher addresses avoid B2 and all earlier nonzero reads except A2. The two sets of constraints are on disjoint addresses.

In each high A2 row use the same 228 local columns, every fourth small slot excluding any column that would hit an active $43r$ in any of the five rows. The [rank log](rank.log) gives 25 independent active S2 blocks in the distinct case. In the repeated case blocks 1 and 4 are equal and removing block 4 leaves 24 independent blocks. The other five blocks are identically zero. The checks are over both fields $K_\pm=\mathbb F_q[X]/(X^{64}\mp i)$ with $i=983270775$, $i^2=-1$. Each factor is irreducible since the order of $q$ modulo 256 is 64 and the roots of $X^{128}+1$ are primitive 256th roots. CRT therefore gives independent uniform $R$ outputs for these 25 or 24 blocks in each high row, with exact copies in the repeated case. No independence is assigned to the copies.

## Rank after the compression observations

Now fix the high images T2. On low directions the two B2 products are linear with coefficients given by the **unpacked** T2 digits. At fixed B2 the physical S3 is fixed. For the chosen columns the A3 coefficients do not depend on B2 at all, since $j<80$ or $j\ge272$ avoids the whole row-11 binary suffix. All eight A3 rows have disjoint directions. Test six fixed Z2 rows followed by six moving rows in every group. In addition test the first B2 functional in group 0 and the second in group 5. The opposite B2 functional vanishes on those respective groups.

In either field take a basis of the earlier constraints in the preceding display. Appending the six Z2 rows increases rank by six in every group. The earlier ranks in order are $18,20,17,20,18,18,16,20$. Keep the pivot columns, then choose a separate unused column for each remaining row. Each log triple means row, column and raw T2 image. Label 12 denotes the extra B2 functional. The logical plane address of a physical coefficient in moving row $b$ is $512b+j-3312$ when it lies in $[0,2400)$. The B2 address is $512r+j-2400\mathbf1_{r=5}$. The checker enforces distinct raw images, each high and active, no participation of repeated blocks, and **one occurrence of each chosen plane in the entire local moving matrix**. The last check includes the uncompressed B2 coefficients.

For a local test with $k=6$ or $7$ moving rows, the determinant on these columns and the pivots is multiaffine in the chosen $k$ entries. Its full monomial coefficient is the nonzero fixed pivot determinant up to sign. Replace just the $k$ raw polynomials by independent logical digits, at cost $(2^{32}/q)^{128k}<1.001$ by the injective expansion of a scalar. Fix every other digit. Each chosen logical vector of 128 digits gives $16^{128}=2^{512}$ distinct values in either CRT field even after packing. Indeed a difference projecting to zero gives $a\pm ib=0$ coefficientwise with $|a|,|b|\le30$, so $a^2+b^2=0\bmod q$ forces both to vanish. Packing is injective and the same reasoning covers the raw B2 vector.

A nonzero linear polynomial has at most one zero. Induct on $k$, charging the event that its slope polynomial vanishes and otherwise at most $2^{-512}$ for the last variable. [Two counting lemmas](Transfer.lean) check the finite step. Union over both fields and all groups costs
$$
  1.001(12\cdot6+4\cdot7)2^{-512}<2^{-505}.
$$
On success any dual relation first vanishes in groups 0 and 5, eliminating both B2 multipliers. Each other group then kills its twelve A3 multipliers. This proves surjectivity onto all 98 outputs for each fixed value of the suffix, even though the suffix depends on the B2 observations. To count the joint law, for each possible pair $y$ insert that constant in S3 and count the simultaneous linear equations $B_2=y$ and $A_3 S_3(y)^\top=t$. Their number of solutions is independent of $y,t$. This order avoids conditioning away the randomness needed by the proof.

The full rank test works for other prefix distributions if they supply the same conditional image law, earlier kernel directions, fixed pivot increments and isolated entries. For typical prefixes the formal B1 constraints will cost additional dimensions. The current construction does not bound that cost.
