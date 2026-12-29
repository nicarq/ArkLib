# Ten phases after fixing the native readings

For each of the rows 24 through 28 the entire row of X₂ has an independent signed digit upper comparison. This holds even for one arbitrary nonzero native block repeated at every index, with an arbitrary query. There is no constraint on the first 256 setup positions. The comparison is marginal for each row. The five rows can be strongly correlated.

More generally let the 1,024 native blocks repeat with period P in {1,2,4,8,16}, with the P defining blocks of full row rank on each big sign over **the entire tape**. Fix the input before setup. For P=1 the rank follows from the small coefficient argument of [repeated.md](repeated.md). The proof uses the phases in [cycles.md](cycles.md) with a different observation. Fix just the P native readings T₀. No matching-slot or lift condition is imposed. The readings before fixing are independent uniform elements of R=F_q[X]/(X²⁰⁴⁸+1), q=2³²−99.

## A minor for every omission

Put L=11P and let d be the L big slots of the T₀ digit stream over one period. On rows b=66,…,108 the T₁ readings are copies of

    Yₐ=Σ_{j<L} d_{(a+j) mod L} Vⱼ,   a=(256b−16768) mod L,
    Vⱼ=Σ_{c<256, c≡j mod L} U_c.

The phases are exactly the multiples of P modulo L. Work on either big sign. Before fixing T₀ the map to V is onto since L≤256. After fixing T₀ the annihilator W of the remaining V directions has dimension ≤P. It depends on the input but is independent of the realized T₀ values. Partition the coordinate dual into the P spaces Eₛ spanned by indices j≡s mod P. Since their sum is direct, some Eₛ satisfies dim(W∩Eₛ)≤1. Choose a pivot j₀ where a generator of this intersection is nonzero, or any j₀ in that class for zero intersection. The remaining ten coordinate axes in Eₛ are independent modulo W.

Omit any phase a*. Set h=(a*+j₀) mod L. The coefficient of dₕ in the other ten rows is exactly those ten axes in some order. Take fixed linear coordinates on the quotient by W sending these axes to the coordinate basis. The resulting minor is a polynomial of degree ten in dₕ with leading coefficient ±1. Given all other letters there are at most ten values on this sign where it vanishes.

Take one of the first four 256-word chunks in dₕ whose index in the stream is not 10 modulo 11. It is a nontop plane of 256 distinct words of T₀. Hold every other digit fixed. Possible assignments in the chunk give distinct values of dₕ on the sign since the powers below 1024 form a basis there. For each of the 256 words the other digits have at most 5·8⁹ assignments. Indeed [Stock.representative and digit](../StockSource.lean) select centered representatives with top digit from −2 to 2. Count assignments and divide by q²⁵⁶. This avoids assuming uniform digits conditional on the top. Across two signs and eleven omissions the bad native mass is bounded by

    2·11·10·(5·8⁹/q)²⁵⁶ < 2⁻⁶⁷⁷.

On every other native fiber, **each ten** distinct phase readings are jointly uniform on R¹⁰. This follows by linear surjectivity on both signs and uniformity on the affine setup fiber. It makes no assertion about the conditional law of the eleventh reading given ten.

## Application at X₂

By [Stock.foldParts](../StockFold.lean) the 1,024 cells of any one of the five stated rows r come from t=floor((1024r+k−15808)/128), 0≤k<1024, hence nine consecutive interior readings with different phases. On the good fibers the 9·2048 words are jointly uniform. Before packing, their eight radix-16 digits can be replaced in a nonnegative upper bound by independent uniforms on −8,…,7 at cost (2³²/q)^(9·2048)<1.01. Restrict to the indicated cells, including the two partial ends. [phase10.py](phase10.py) checks the layout, minor coefficient pattern and constants.

The row formula uses neither preceding passage nor the selected masks. To discard a bad event on that row, intersect with actual reach and then drop the reach indicator. This does not give a row law conditional on reaching, X₁, other X₂ data or later rank tests. [The opening comparison](../terminal/pairpoint.md) uses precisely such marginal tests. Full joint variation of the 43 interior readings is impossible in this family.
