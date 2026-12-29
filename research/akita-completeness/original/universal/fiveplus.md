# Seven unconditional intrinsic increments for every repeated block

Fix any nonzero native block repeated identically at all 1024 indices, with arbitrary packets and arbitrary ordinary query. On reaching X₂ the seven rows 23 through 29 are jointly independent modulo rows 0 through 22 on both small signs except on joint mass below **2⁻¹⁵⁶**. No rank, support or setup lift test on this input is required. This is intrinsic rank of the X₂ matrix. It does not assert that all its products can be released on a restricted setup kernel. Use [aperture.md](aperture.md), [sixlate.md](sixlate.md), [relaxed.md](relaxed.md), [peer29plus.md](peer29plus.md) and [fiveplus.py](fiveplus.py).

## Five dimensions from a quadratic in the aggregate mask

For rows 24 through 28 use only [0,48), exactly as in aperture.md. If the native row has no support beyond position 1407, the five required dimensions of the period-eleven sums V are already available there. Otherwise T₀ can be restored in the exterior. On either big sign field K the loss of V dimension on the prefix [32,256) equals the dimension of the intersection of the span of the eight rows

    F[4], F[12], F[20], F[28], F[36], F[44], F[52], F[60]

with the period-eleven subspace P. Here F denotes the multiplier row of the indicated T₁ reading. These depend only on the request and the returned root mask. We show the intersection has dimension at most six on both signs outside a small common exception.

Restrict attention to the three rows with indices t=4,28,52. Their six-plane boundaries align because 24·256 is a multiple of six. Let D be their matrix on [32,256) over K. If the intersection above has dimension at least seven, the row span of D intersects P in at least two dimensions, since the five omitted rows can add at most five. In particular the image of D modulo P has dimension at most one.

For each column offset c for which the six slots c,…,c+5 are wholly inside [32,256) and 256·4+c is divisible by six, recombine these slots with weights 1,8,…,8⁵. Call this linear column map R. There are at least eleven successive such starts, advancing by six and therefore visiting every residue modulo eleven. R is injective on P. In fact the eleven recombinations are the cyclic transform with polynomial

    1 + 8x + 8²x² + 8³x³ + 8⁴x⁴ + 8⁵x⁵.

At any eleventh root x, vanishing would force (8x)⁶=1 and therefore 8⁶⁶=1 in the base field, which the checker excludes.

Let M be the fixed three-row matrix of native polynomials in positions (256t+c)/6 at these starts, projected onto K. Let m be the aggregate mask of aperture.md evaluated at X³² on this sign. By admission the recombinations are exact, so

    R(D) = m M.

Consequently a necessary condition for the rank loss is rank M≥2, since a subspace of dimension two in P must survive R. If so fix a nonzero two-by-two minor of M before drawing m.

There is also a linear map L from the interval vectors to P which repeats just the entries at the first eleven starts c by their residues modulo eleven. This map is a retraction onto P. In particular D−L(D) has rank at most one on the event in question. Every entry used by L is the **lowest** balanced digit of a response coefficient. Thus L(D) is determined by the aggregate mask coefficients modulo eight, on admission. For any fixed such residue vector put N=R(L(D)). We have

    rank(m M − N) ≤ 1.

Taking the prescribed minor gives a quadratic in the field element m with nonzero leading coefficient. It has at most two roots. Furthermore the 64 integer coefficients of the aggregate mask, each of magnitude at most 2048, are determined by m on even one sign. Equality would give pairs of differences a,b of magnitude ≤4096 satisfying a²+b²=0 modulo q, hence both zero.

For each sign there are thus at most 2·8⁶⁴ possible aggregate masks on the bad event. Bound their individual probabilities by the maximum atom modulo 256 proved in aperture.md. Summing over both signs and all 4096 prospective root tuples costs less than 2⁻¹⁵⁶, with strict slack verified by the checker. This is a prior probability bound on the necessary consequence of admission.

## Applying the five dimensions

Use [relaxed.md](relaxed.md) for the setup observations omitting the root high product. The five rows 24 through 28 use 768 coefficient words starting at offset 1024 in the five products of indices 68,76,84,92,100. All earlier rows on the indicated columns are fixed by the eight F readings and the earlier observations for a prospective L1 mask. With five dimensions the Vandermonde proof of sixlate.md applies to these five shifts. The separate row 23 test is unchanged from aperture.md. The determinant costs are bounded together by 12·(5·8⁹/q)²⁵⁶. On good fibers the digit-grid candidate count for rows 23 through 28 costs at most 4096·24·2^(−512(48−28)) across masks and signs. Finally add the last row by peer29plus.md on its own earlier marginal. These rank statements combine by transitivity on the actual matrix. No independence of the separate marginal experiments is required.
