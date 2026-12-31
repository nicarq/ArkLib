# The same L3 source can give both extremes of L4 admission

Let F be the probability that a fresh 172-word L4 pool fills eight
rows under the [published filter](../../StockSampler.lean). Two legal
histories in the [coefficient experiment](../../Challenge.lean) have
the same request, points, reached X₃ and L3 proposal table. On both,
**every L3 proposal passes**. On one, L4 admission is zero. On the
other, L4 admission is F. These are the exact endpoints possible
with this pool. They hold for every choice of the L3 proposal table.

Thus the chance of continuing past L4 in 4096 attempts can be zero
or 1 − (1 − F)⁴⁰⁹⁶. The second value is at least 1 − 2⁻³²³⁵⁸⁴ by
[Stock.pool_runout](../../PoolPrices.lean) at h = 4. The difference
comes from the shared setup. Even the full X₃ and response law cannot
give a positive pointwise guarantee on every admitted history.

This gives no estimate of L3 exhaustion on general requests. Both
examples have p₃ = 1, so [the cap at 40](../../RetainedBudget.lean)
discards no mass here. In particular, this leaves open a credit bound
restricted to histories that leak. On the specific family below,
averaging over the 96 setup entries lowers the L4 exhaustion bound
to 2⁻²⁹⁸⁶. This gives no credit for L5 or L6.

## The two histories

Use the [sparse prefix](../../../reachability/prefix.md) through L2,
with the same fixed coefficients, zero query and zero points through
the L3 opening. Keep its rank-zero first proposals and sign choices
at levels 0, 1 and 2. Its X₃ has a single unit polynomial v in each
of twelve blocks, each at a different nonzero position j. The
[checker](c.py) replays this prefix and checks the inverses. Each
L3 output coordinate is a sum of at most 31 terms from a single
polynomial. Its absolute value is at most 31 times the largest
physical entry, which the checker verifies is sufficient for the
range [−528,495].

Change only the 96 setup polynomials at addresses 512r + j, for
0 ≤ r < 8. The [Rust replay](../../../independent/model.rs) records
the earlier active image and outer-product addresses. They are
disjoint from these 96 slots. The checker also replays each entire
setup and compares X₃ byte for byte. The zero selector leaves the
opening zero. By [Stock.images](../../StockSource.lean) a desired
image t for block b and row r uses the single setup entry v⁻¹t.
Both setups are fixed before the draws. Each prescribed finite
choice has positive mass, which can be extremely small.

In [Stock.l4_layout](../../StockFold.lean), the response occupies
1024 cells, the opening 84 and the images 672. The 192 remaining
cells encode binary spans. The response can touch only cells 2j and
2j + 1. Their residues modulo 256 give 16 physical L4 columns, with
at most two cells per column. None of the later pieces depends on
the L3 mask. Both setups have zero outer product B and zero opening
product D, so all four binary spans vanish by Stock.compressed.

### All full pools pass

Set all 96 image entries to zero. Only the 24 possible response
cells remain. Their base-32 digits have magnitude at most 16.
[Stock.pack](../../StockSource.lean) gives at most 32 per entry and
224 · 16² energy per cell. Each L4 coefficient has magnitude at most
2 · 31 · 32 = 1984, inside [−2080,2015].

Each accepted row has weight 31 and satisfies the rounded predicate
by [Stock.stock_accepts](../../PoolMasks.lean). For such a row,
[Stock.rounded_outer](../../StockRounded.lean) bounds the magnitude
at every odd root by 13. The normalized odd-root transform is
unitary, so multiplication increases squared norm by at most 13².
Cauchy on at most two terms per physical column bounds total energy by

    2 · 13² · 24 · 224 · 16² = 465174528 < 776026197.

This proves admission F with both tests and the actual pool order.

### No pool passes

Use the six lower base-32 planes and a zero top plane in each of the
96 images. Number the 672 image cells from zero. Omit a cell i when
its physical column (84 + i) mod 256 can carry a response or either
setup slot i or 672 + i was occupied in the original tape. The two
new tapes only change values inside originally occupied slots. These
omissions force B to vanish term by term in both rows. Unused cells
are zero.

For each physical column, group it with columns having the same
available subset of L4 rows 4, 5 and 6. Within each group, take pairs
of columns if one or two rows are available, and quadruples if all
three are available. Drop incomplete groups at the end. This places
502 nonzero cells. The construction uses the length-16 complementary
pair A,B from [golay](../../../witness/prefix.py). For two columns use
the first one or two rows of

    A           B
    −reverse(B) reverse(A)

For four columns repeat these two rows twice, then use A,B,−A,−B
in the third row. For each length-16 word w, the physical cell is the
concatenation of 15sw for s in (1,2,2,−2,1,0,0,0). Its inverse packing
has only digits ±15. The six planes fit the centered field range.
The checker compares all packed entries after the actual forward folds.

Let Lᵢ map a mask to the 256 negacyclic products in row i after
omitting the 16 response columns. The [integer Gram calculation](../../../witness/history.py)
checks every lag of every pair. It finds LᵢᵀLⱼ = 0 for distinct
rows and LᵢᵀLᵢ = Eᵢ I, where the three Eᵢ are 6451200, 9374400 and
9475200. Indeed the columns of Lᵢ are simultaneous signed rotations,
so the first row of each block determines the whole block. This
direct check needs no claim about the general complementary pair
construction.

For any full pool, each selected mask has squared norm 31. The energy
on the retained columns alone is therefore

    31 · (6451200 + 9374400 + 9475200) = 784324800 > 776026197.

Projection drops whole output columns before taking the norm. No L3
response, range test, choice of filtered rows or missing pool entry
can cause a pass. In particular the L4 bill is one for every choice
of the retained predicate here.

## Averaging over exactly those 96 entries

Fix everything through L2 as above except the 96 setup polynomials.
The earlier active addresses exclude them. The earlier folds read
only those active addresses against nonzero inputs, so X₃ is unchanged
for every value of the 96 polynomials. This follows inductively through
the folds, including the zero opening and compression inputs. A fresh
draw of those entries thus gives the original conditional law. Each
image multiplies a separate uniform polynomial by a fixed unit. The
12,288 field coefficients of the images are independent uniform words.

Use the [sparse image calculation](../../../reachability/sparse.md)
with t = 10017/10000. For j = 1,2 write Bⱼ for the mean of t^(jx²)
on integers x from −16 to 15. Each tuple of six lower digits determines
one residue mod 32⁶, with at most four preimages among the q words.
Its density relative to six independent uniform digits is at most
2³²/q. The top digit has magnitude at most two since q/2 plus the
maximum magnitude of the lower contribution is below 3 · 32⁶.

Group the scalars in fours with packing weights 1,2,2,2. There are
3072 groups and the top planes cost at most 12288 · 7. For total
packed image energy above 13600000, the lower planes must contribute
more than 3072 · 4399. Markov applied to t raised to this energy gives

    Pr[excess] ≤ ((2³²/q)⁴ B₁⁶ B₂¹⁸ / t⁴³⁹⁹)³⁰⁷² < .508³⁰⁷².

Off that event the source energy is at most
E = 13600000 + 24 · 57344 + 192 · 224. This pays for all possible
response cells and all binary spans, which may now be nonzero.
The opening remains zero. Since 31E ≤ 776026197, the reached source
qualifies for [Stock.fourth_range_cut](../../PoolFourth.lean).
[Stock.centered_mean](../../PoolEnergy.lean) and Markov on the inner
tuple, followed by [Stock.inner_transfer](../../PoolTransfer.lean)
at level 4, give

    p₄ ≥ .9927 (1 − .000213 − 31E / 776026197) > .3968.

Hence averaging the actual L4 exhaustion over these entries gives
at most .508³⁰⁷² + .6032⁴⁰⁹⁶ < 2⁻²⁹⁸⁶. The checker verifies the
rational comparisons. This relies on the disjoint addresses and
units of this specific history. There is no general fresh-setup
assumption.

## Reproduce

Run `RUSTUP_TOOLCHAIN=1.99.1 python3 -I -B c.py` in this directory
with Python 3.12 and the installed Rust toolchain. The proof uses
the existing sparse replay and exact integer checks. It is written
mathematics, without a new Lean theorem.

The [conditional event bounds abstract](https://arxiv.org/abs/2008.03588)
prompted testing what is lost when conditioning only on X₃. The local
IACR results concerned other rejection rules. No paper estimate enters
the calculation.
