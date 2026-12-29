# A response band at every rank with four active packets

Fix a row r in {0,…,5,10,11}. Use the original request and law of [resample.md](resample.md). One band of this row has the uniform comparison there, with the common 2⁻¹⁶¹ price for all eight rows, if **either** of the following holds.

* At least four different contributing raw rows each contain an active complete packet as defined in [rich.md](rich.md).
* The partial observation T has scalar rank D≥36910.

In particular **every** input with all native rows nonzero has this comparison for each of the eight rows, independently of any rank losses or location of the setup support. Each F has 40 or 44 complete packets distributed one per contributing raw row. The comparisons are separate, at fixed band choices made by the input alone. The proof does not yet cover all patterns with only partial or sparse support at low D. Run [middle.py](middle.py) after rich.py and resample.py.

## Two increments for each packet

Take C,F from resample.md. A touched native packet has t big slots in C and l of these in F. Its visible slots in F form either a prefix, a suffix or an entire packet. The number of 256-word groups of field words needed in T, measured in words, and the following lower bound for the available bits on the grid are

    N(t)=256⌈8t/11⌉,     h(l)=256(24l−⌈8l/11⌉).

Indeed at most ⌈8l/11⌉ of the 8l visible 256-letter planes are top planes. The formula allows a partial group at the outer edge.

Process packets in order of decreasing l. For each packet i write dᵢ for the scalar rank gained by its T reading over previous T readings. Write wᵢ for the sum of big sign ranks gained by its **complete** native reading over previous complete readings. This second count uses the full products, even for a single visible slot. Hence wᵢ is 0,1 or 2, and on every initial segment

    Σ dᵢ ≤ 1024 Σ wᵢ.

There exist scalar pivots in packet i over all previous T readings yielding a grid weight of at least

    gᵢ=max(h(l)−32(N(t)−dᵢ), u(l,wᵢ)),
    u(l,0)=0,   u(l,1)=min(h(l),32768),   u(l,2)=h(l).

For the first bound charge 32 bits at every omitted word. For the second, when one big sign is fresh even through the previous full packets, any consecutive 1024 words project freely on those directions by the big sign relation. For l≤5 the visible letters come from at most four consecutive groups. For l≥6 there are at least four entire consecutive groups. For both signs fresh the entire packet is free. Choose the better bound packet by packet. All chosen pivots are independent since each set adds rank above all earlier T readings. In particular, writing Gⱼ for the sum of gᵢ on raw row j, any set J of these rows has atom exponent H≥Σ_{j∈J} Gⱼ−1 by the grid count of resample.md.

## Budget if the sufficient tests fail

At a given upper bound on D take K from rich.py for one band, k=K+171. Put eⱼ=max(0,Gⱼ−k). Taking all positive rows in the test of resample.md proves the claim unless

    Σ eⱼ ≤ v,     v=6144|F|+171.

When the four prescribed rows exist and D<38000, first set aside one of their complete active packets. Count both increments of every other packet relative also to that full packet. The prefix inequality still holds. This reserved reading supplies 65536 bits before the common one-bit density charge and costs 2048 scalar dimensions. Sum the Gⱼ only over remaining packets. Apply rich.md on the union of the prescribed four rows with the positive rows. Each of the four individually has exponent at least 65535, sufficient at the tested values of K. Thus the second budget, if this test fails, is

    Σ eⱼ ≤ v,     v=5k+171−65536.

In the second calculation one can keep the reserved packet in the optimization with both increments zero. Its gᵢ then vanishes. The actual choices of ranks and rows in both tests depend only on the input.

## Bounding D by the budgets

Use any a≥10 and nondecreasing 0≤b₀≤⋯≤b₁₁≤10. By the prefix inequality and summation by parts,

    320 Σ dᵢ ≤ av + Σⱼ [ Σᵢ∈ⱼ ((10−bₗ)32dᵢ+32768bₗwᵢ) − aeⱼ ].

Maximize each bracket separately, enumerating the at most three wᵢ in this raw row. For each such choice one may replace 32dᵢ by 32N(t)−h(l)+gᵢ, with u(l,wᵢ)≤gᵢ≤h(l). The value increases or stays equal under the replacement. Starting at the lower endpoints, distribute further g up to total k in increasing l, since the coefficients 10−bₗ are nonnegative and nonincreasing. Beyond k no increase can help as the penalty slope is a. This gives exactly options() and value() in the checker with b padded by tens.

The staircase starts at D≤86382 since higher values already work by resample.md. Under failure the inequality bounds D by a smaller integer using the current k, valid throughout the range. Repeat to obtain D≤36909. With the prescribed packets use the second budget and add the reserved 2048 dimensions, reaching D≤24491 where rich.md applies directly. No new probabilistic exceptions are summed over the arithmetic steps. They show that some fixed test works on this input.
