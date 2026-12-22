# The consistency cells

For every nonzero root on the raw pre-setup law of proof.md each Q1 side in groups 12 and 13 has mean at most 8294, saving 6042. There is also a separate upper-tail payment of .000061+.126+U(δ) for reaching 14336−δ, with U from tail.md. Both hold at a fixed pre-setup L0 pass. The zero root has zero charge and zero low energy.

Take one nonzero root row i. Its eleven T0 slots start at 16768+11i. Write r,c for the row and column of its first slot in S1. The first eight balanced radix-eight planes on its first 256 field words fill that slot. The T0 image is uniform by pooledcost/twosides/setup.md, Ordinary T1, T0-fed lows and E1. By pooledcost/slots.md the 2048 entries in this slot alone are dominated for nonnegative functions by an independent uniform grid of digits in [−4,3] at density ρ'=(2^32/q)^256. This is a marginal comparison on one slot. All other setup observations, including other T0 images, can depend on the same field words.

Consider the K-valued consistency polynomial at time h∈[0,127], before basis extraction. By moving/points.hpp::nextPartials and moving/history.hpp::consistency its Boolean evaluation at column c and lane ℓ is

    Σ_a Σ_{t=h+1,...,127} m_a[t] S1[a,c,16(128+h−t)+ℓ].

Here m_a is the unshifted length-128 L1 mask of row a. A constant polynomial must have these sixteen evaluations equal. Their differences have integer magnitude at most 2·110·31·4<q. Thus they must be exactly equal as integers, in particular equal modulo eight.

Fix all masks except that of r and fix S1. The 15 equalities to the first lane prescribe a target for a linear function modulo eight of the signed record of row r at its final n=127−h positions. The target can depend on the chosen grid. The mass of one such record is at most

    b_n = min(1, max_d C(128−n,31−d)/(2^d B)),

with 0≤d≤min(n,31) and B=2^98, using all possible completions as an upper bound. Let p be the probability of this target over the one mask. Its square is at most b_n p plus the probability of a collision between distinct signed records, ignoring the target in the latter term. The second term depends only on the first T0 slot, so apply its grid comparison. For a fixed unequal pair one differing position has difference ±1 or ±2. Fix every entry except the 15 compared lanes there. Each equation has probability at most 1/4 and they use independent entries on the grid. The averaged cost is at most ρ'·4^−15. Thus the setup-averaged probability of a constant time is at most b_n+e with e an upper bound on the square root of this cost. PooledCost.VaryingDigit.offDiagonal proves this implication using a nonnegative collision cost. There is no conditioning on the target being independent of this slot.

Use one representative of each physical orbit, the 64 logical positions in [0,64) and the 16 remaining singleton positions. They read the same times in each basis component and each plane. A nonconstant polynomial gives a nonbinary logical digit except on probability at most 2(2^28/q+11/q^4) by the fresh-point argument of proof.md. The classification can depend on the L1 mask, since that point has yet to be drawn. The expected number of hard representatives is at most 10.844. If t of the 80 representatives are nonbinary, the fixed-source gain is at least 6990 t/80. consistency.py checks this line as in proof.md through ten mixed marks and uses the eleven-mixed subset for larger numbers. VaryingDigit.consistency proves the 6042 transfer. This argument uses the actual point law and does not multiply probabilities at different times.

## A separate bound for the upper tail

Look at the 16 entries at time 127 of the first T0 slot. They are all equal with mass at most ρ'·8^−15. Otherwise fix two differing lanes. For all 32 times h divisible by four to be constant requires equality of these two Boolean evaluations at each such time. Work over the field. In decreasing order of h the equations determine the entries of mask r at the 32 positions h+1 after all its other entries and the other masks have been fixed. The diagonal coefficient is the nonzero difference at time 127. All variables of larger index are already known. Hence the signed projection bound P_32 of tail.md applies, and the total exceptional mass is below .000061.

On the complement choose a nonconstant singleton time before the point. Its logical value at any fixed basis component and fixed radix-16 plane is binary with probability below .126. Otherwise the fixed-S2 bound U(δ) on the L2 proposal applies. This separate branch avoids applying a carry estimate conditional on a classification depending on the L1 masks.
