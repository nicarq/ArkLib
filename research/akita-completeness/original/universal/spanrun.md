# Charging a low band by the attainable directions

Use [innovate.md](innovate.md) on any one row 23 through 28. Take a single low band B of width 64 and let O=P∖B. Write G₀ for the packets met anywhere on O and G for all the packets of this row. This page proves the uniform upper comparison of that band on the following test at T=T₀[G], with a common exclusion across the 24 comparisons below **2⁻¹⁶¹**. Run [spanrun.py](spanrun.py), which compiles [spanrun.cpp](spanrun.cpp), with [shiftcalc.md](shiftcalc.md) and its prerequisites.

Work on each big sign s. Write Qₛ,Q₀ₛ for the native ranks on G,G₀ respectively. Use Sₛ formed by stacking all the native equations on the entire setup indexed by G and the nine product rows R padded outside P. Let tₛ be the dimension of the attainable directions Lₛ of the nine products through T, so rank Sₛ=Qₛ+tₛ. Let dₛ be the rank lost on deleting the B columns from Sₛ. All these quantities are known at T before the Y values.

The test is that on **each** sign

* Lₛ contains no coordinate axis,
* the rank of Sₛ after deleting B is at least Q₀ₛ.

In particular the second condition holds outside the stated charge whenever fixing B and T fixes the nine products. Indeed on O the products then vanish on setup directions through T with B frozen. By [slotcollision.md](slotcollision.md), the native annihilator on O has rank at least Q₀ₛ. The native rows restricted to the whole complement of B include these equations in their span. No condition of this kind is needed on the nine products before fixing B.

## Packet starts between nonpivots

The main inequality also works when either test fails. Put k=maxₛ(Qₛ−Q₀ₛ). On sign s define

    ηₛ(I) = dim(Lₛ ∩ {vectors supported on I})

for subsets of the nine product indices. Start with all Sₛ columns outside B, then scan B in either direction, marking the columns that add rank. There are dₛ marks. Partition this scan into runs of marked columns, each followed by its first unmarked column c. Include empty runs and a final run with sentinel c=64. A packet absent from G₀ occurs in just one row, in a contiguous interval of length eleven or an edge truncation. Count a packet at its first position in the scan.

In a run including its terminator, let f be the number of packets starting there and ending strictly before c. Let I consist of the rows of the remaining starts in the run, whose packets meet c. For the sentinel I is empty. Then

    k ≤ Σ_runs (f + ηₛ(I)).

To prove this, take a basis A of the product rows modulo the native equations on sign s. The minimum of |A∩I| over bases equals ηₛ(I), by first taking a maximal independent set outside I. At a genuine terminator c, condition only on G₀, all packets that started earlier and ended before c, and the packets meeting c of rows in A. The entries through c in the rows of A are now known, as are all their entries outside B. In the matrix of native rows and A, express column c in terms of the preceding columns, including those outside B. Choose the expression deterministically from what was observed. Such an expression exists at an unmarked c. It holds on all product rows because A is a basis.

In particular each remaining packet meeting c in an omitted row satisfies a nontrivial linear equation on its slots. The coefficient at c is one. All other preceding entries of that row outside this same packet are known. By shiftcalc.md this cannot occur if the packet adds native rank on either sign over the conditioned list, outside common cost below 2⁻¹⁶². Indeed enumerate the 48 scans, two tested signs, at most 512 sets A, 64 actual terminators and nine rows. The list at each such test is fixed before T. Abstain if column c has no expression on the subsystem. This reasoning uses no conditioning on the success of a basis test.

With all packets from earlier runs already charged, the new rank on either native sign is therefore at most f plus |A∩I|, since among packets meeting c only those in A can add rank and earlier starts cost nothing new. Minimize over A separately at each terminator. Summation gives the claim. This proof uses a common event for all actual pivot choices.

## Numerical bounds

On the two tests we have dₛ≤tₛ+k. By slotcollision.md take 1≤tₛ≤8 outside the structural and single-edge cases, using the absence of axes for the upper bound. Let E={0,8} be the endpoints and e=minₛ ηₛ(E), either zero or one. The visible Y segments have scalar rank at least 1024h where h=t₊+t₋−e by [fourbands.md](fourbands.md).

The checker uses a fixed basis A of size tₛ for upper bounding ηₛ(I) by |A∩I|. For nonempty I also use |I|−1 by absence of axes. When e=1 the middle rows have rank tₛ−1 and a nonzero attainable vector supported on E has both endpoint coordinates nonzero. Take a basis of middle rows extended by row zero. Replacing that endpoint by row eight gives another basis. Take the better bound per run.

For each possible A the table indexed by scanned length and number of marks stores the maximum accumulated bound over partitions ending in a terminator. Append all possible next runs, also using a sentinel that contributes no mark. The checker maximizes over bases and takes the better scan direction for each geometry. It obtains the following upper bounds for dₛ using dₛ≤tₛ+k.

| tₛ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|
| e=0 | 7 | 13 | 19 | 25 | 34 | 42 | 47 | 51 |
| e=1 | 3 | 13 | 19 | 25 | 33 | 41 | 47 | 51 |

For e=0 these give d₊+d₋<8h. For e=1 the same holds except possibly t₊=t₋=2, using that both signs bound the same k. Whenever the strict inequality holds, apply the affine count of [everyraw.md](everyraw.md) conditional on T, at cost below 2⁻²⁰⁰⁰.

## The two-dimensional case

Suppose e=1, t₊=t₋=2 and d₊+d₋≥24. Then k≥10 and each dₛ≤13. On each sign let H be the nonempty set of active middle rows of Lₛ. Their joint rank is one. The following bounds can be used together:

    ηₛ(I) ≤ max(0, |I∩(E∪H)|−1),
    ηₛ(I) ≤ 1[E⊆I] + 1[H⊆I].

The first follows from absence of axes on this support. For the second project first to the middle rows and take the kernel on the endpoints. The checker runs the same partition table for every H. Since k≥10 it finds **H={4} on each sign**.

Only the keys C of rows 0,4,8 now see varying digits. These are the offsets [0,4), [28,36), [60,64) in B. At fixed T the other product values are determined. In testing affine failure at fixed output functional, the coefficient array on B outside C is fixed. Its possible completions lie in a translate of the equations of S supported on C, of sign ranks dₛ(C) equal to the rank losses on deleting just C. Thus everyraw.md still applies with d₊(C)+d₋(C) in place of the full loss. Indeed the projection and counting arguments use only dimensions of differences, with an affine translate allowing the same pivot counts. The entire varying array is recovered on C.

If d₊(C)+d₋(C)≥24 each sign has at most two marks outside C. This follows since determining columns of the equations supported on B must include at least dₛ(C) in C. Scan backwards for band zero and forwards otherwise. All starts are distinct, with any partial packet at the final boundary and from an endpoint row. Every eleven consecutive columns contain at least three positions outside C. Thus no full packet can be a finished packet in the run bound. The possible partial finished packet starts at a marked position in an active row. The open term costs at most the number of active starts on marks, by the first bound on ηₛ and at most one start on the terminator. But at most six active starts are in C, so k≤6+2, impossible.

Use [smallrank.md](smallrank.md) in the single-edge case and retain structural zeros. Adding the earlier exclusions, the 24 affine tests including the restricted option, and the packet tests gives the stated charge. This compares separate bands on the specified T branches before the later stopping indicators. The complement of the test remains to be treated.
