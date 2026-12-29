# Recorded L3 inputs and exact retry accounting

This replay checks bounds at fixed physical witnesses. It proves no upper bound on the mass of any witness class for an arbitrary request. The new pointwise rotation check removes the angular exceptional-set assumption **for the records it certifies**. It does not establish that this check passes on a randomly reached witness. The unconditional direct table remains valid on all legal inputs.

## Results

The scan found 176 physical inputs of 755,712 bytes, with 138 distinct SHA-256 digests. Among 167 records with ordinary first-passing behavior, there are 130 distinct digests. Every recorded profile has **zero** large columns in [TwoTailLaw](../TwoTailLaw.lean). The largest column, including the binary allowance, is 53,329. Thus these records discriminate among the quantitative upper bounds but do not separate the predicates by a failed test.

The table gives simultaneous maxima across the distinct records. Each rejection numerator is divided by 512,000,000,000. A bit count b gives an upper bound 2⁻ᵇ on the probability that 4096 independent fresh L3 proposals all fail at this fixed witness. Weights are rounded up. The last column includes the universal prefix transfer through L0–L2.

| Price at L3 | Rejection numerator | Bits | L3 first-pass weight | Through L3 |
|---|---:|---:|---:|---:|
| Direct, physical binary energy | 74,591,469,461 | 11,383 | 1.170530441 | 1.179950711 |
| Direct, binary allowance | 75,132,297,361 | 11,340 | 1.171979519 | 1.181411451 |
| Certified rotation, physical binary energy | 53,586,540,194 | 13,337 | 1.116895652 | 1.125884276 |
| Certified rotation, binary allowance | 53,975,354,742 | 13,294 | 1.117843779 | 1.126840033 |
| TwoTail.upper on these records | 479,895,984,880 | 382 | 15.948160942 | 16.076509566 |
| TwoTail.two_bound with up to two large columns | 498,871,378,112 | 153 | 38.998761970 | 39.312618688 |
| Uniform floor p₃≥1/40 | 499,200,000,000 | 149 | 40 | 40.321914546 |
| No admission floor | 512,000,000,000 | 0 | 4096 | 4128.964049452 |

The last three lines are comparison limits. The first four maxima all occur at paired-check/runs/iid19-fresh, a paired simulation. Among the 39 records reporting verification the largest physical direct and rotation numerators are 73,980,712,299 and 53,121,396,555 at s11/seed2. A direct retry test can admit integer numerators through 501,028,895,788 for 128 bits, 500,351,060,254 for 136 bits and 499,251,532,823 for 149 bits. The checker proves the adjacent integer fails each comparison. These are one-witness thresholds for the displayed exponents before a prefix weight.

### Structured records

| Record | Evidence | Columns with empty selector | Maximum with allowance | Physical rotation numerator | Bits |
|---|---|---:|---:|---:|---:|
| paired/runs/zero-native | Reported verified | 512 | 224 | 0 | Exact zero failure |
| w6/dump_single_one | Packed input only | 480 | 29,385 | 748,748,873 | 38,573 |
| native-1/runs/sparse | Reported verified | 240 | 42,107 | 6,468,181,630 | 25,831 |
| w6/dump_reach_v4_k32_per2 | Packed input only | 0 | 50,400 | 16,376,482,141 | 20,342 |
| paired/runs/random-native | Reported verified | 0 | 50,613 | 51,568,388,865 | 13,564 |
| paired/runs/dig64-native | Reported verified | 0 | 52,987 | 52,698,351,431 | 13,436 |
| paired/runs/random-1-0 | Paired simulation | 0 | 50,982 | 52,639,384,715 | 13,442 |

The reach and random-native inputs have similar maxima but substantially different price sums. All seven have the same TwoTail.upper total. In the last simulation the first two responses attained 515 and 502, above the limit 495. The third passed with range [−449,458]. This observed retry is consistent with a first-pass multiplier bounded by 1.114592726, which bounds the expectation over fresh proposals at the witness.

## Which law is being priced

Write u for a one-attempt rejection upper bound clipped to one, and p for the actual fresh admission probability. At a reached witness, the conditional exhaustion probability equals (1−p)⁴⁰⁹⁶ ≤ u⁴⁰⁹⁶. The expected number of attempts, stopping at the first success or 4096 attempts, is

    W(1−p) ≤ W(u),     W(t)=Σ_{i=0}^{4095} tⁱ.

For u<1 compute W(u)=(1−u⁴⁰⁹⁶)/(1−u), and W(1)=4096. These formulas use exact integer powers. The table prices are upper bounds, so the replay does not recover p itself.

By [Stock.first_paid](../OutputLaw.lean), for any nonnegative function F of a successful proposal at this witness, charging zero on exhaustion, its reached expectation equals W(1−p) times the *unnormalized* expectation of F on one fresh passing proposal. That is the origin of the downstream weight. A constant F=1 gives the success probability W(1−p)p, not W(1−p) alone.

Let S indicate three fresh passes through L2. By [Stock.early_score](../EarlyStock.lean), the preceding first-pass factors have product at most

    B = 1 / ((1−.003279282600)(1−.000000001500)(1−.0047198061))
      < 1.008047864.

For any pointwise certificate u(X₃), L3 exhaustion on the reached law is bounded by B E_fresh[1_S u(X₃)⁴⁰⁹⁶]. For a downstream nonnegative quantity after L3 the corresponding upper bound uses B E_fresh[1_S 1_pass3 W(u(X₃)) F]. Both use the actual shared setup. No dividing by a success probability or conditioning the earlier law on a later pass is needed. This replay does not estimate either fresh expectation from a sample average.

## Pointwise prices

Use [the direct tables](../l3/rotation.md) at the energy of cells in each residue class modulo 512. Round up to a multiple of 50, with 512·10⁹ past the table. Use direct12.txt at j<80 and direct11.txt otherwise. The physical score counts all 5904 cells. Its version with the binary allowance counts the first 5712 cells plus 224 at 80≤j<272. These are valid alternatives because the corresponding final cell is binary or zero at every j≥80.

Use the selector 160+((⌊j/8⌋+2) mod 64) and empty-tile rule of [TwoTail.column and TwoTail.chosen_tile](../TwoTailLaw.lean). On a nonempty selection, the rotation score takes the smaller of the direct and single.txt prices if the following deterministic certificate passes, and the direct price otherwise. This proves the angular input used in [rotationgain](rotationgain.md) directly. All nonempty selected columns pass except eight in a single constructed profile. There even the direct prices are zero.

For the coarser TwoTail score, use its original cutoffs and upper prices. Check each upper price dominates the certified rotation price with the binary allowance. When scanning a new input the script raises any insufficient price to that certified value and reports the repair count. There are no repairs on the archived profiles.

### A deterministic certificate for single.txt

For a designated packed plane with entries a, require energy ≤10941, Σ|a|≤780 and

    |Σ cos(2πja/1024)| ≤ 51 for 48≤j<480,
    |Σ cos(2πja/1024)| ≤ 64 for 40≤j<48 or 480≤j<495.

Each sum is over all 128 entries of that plane. These are tests on a fixed array. To prove sufficiency use the optional factors Bₐ in [rotationgain](rotationgain.md) with p=.246, r=p/(1−p), H=(.957¹⁶+.957⁻¹⁶)/2, D=H/(1+p(H−1)). For q in the table, put tₐ=|gₐ|/hₐ. Then tₐ≤tanh(|a| log(1/.957))≤.044|a|, since exp(.044)>1/.957. Write cₐ=cos(2πja/1024), sₐ=sin(2πja/1024). The exact squared-factor identity there implies

    Bₐ² ≤ 1 − .328 (1 − cₐ cos φ − tₐ |sₐ sin φ|).

Indeed the bracket is nonnegative by Cauchy and tₐ≤1. The coefficient 2r hₐ/(1+r hₐ)² is at least 2r/(1+rH)²>.328. This inequality also handles sign changes and all rotations.

For n optional sites, the norm of the vector (Σ cₐ, Σ tₐ |sₐ|) over those sites is at most R+128−n, using the triangle inequality and the bound one on the norm of each missing summand. For the full plane take R=63 or 74 according to the respective cosine test, since the second component is at most .044·780. Thus AM–GM on the n squared factors bounds their product of moduli by

    (1 − .328 (1−min(1,(R+128−n)/n)))^⌊n/2⌋.

In each colex cylinder with k optional selections among n sites, multiply by 1.183^(31−k) for the forced sites and divide by binom(n,k) pᵏ(1−p)^(n−k) for coefficient extraction. Here D<1.183. For n<100 use 1.183³¹ directly. The weighted sum with cylinder masses binom(n,k)/2⁹⁸ is at most .000454401117 for R=63 and .003430173206 for R=74. The checker compares these exact rational bounds with every relevant angular.txt entry. At j≥495 that file uses the unconditional bound one. All remaining low-frequency and price steps are exactly those of [rotationgain](rotationgain.md). The estimates use no random-plane comparison.

## Replay and evidence

Run `python3 -B l3retry.py` in this directory. The script uses only Python's standard library, the four existing tables direct11.txt, direct12.txt, single.txt and angular.txt, and the files below. The original table-generation arguments and arithmetic remain prerequisites. The replay checks their application to the profiles.

* l3retry.traces.csv lists the relative source name, evidence role, digest and observed L3 ranges by nonce. There are 128 paired simulations, 39 records reporting verification, one forced-retry control, six packed-only records and two copies of a constructed sparse history.
* l3retry.profiles.xz contains one derived profile per distinct digest. Each record contains 32 digest bytes, 5904 unsigned little-endian 16-bit cell energies, and 512 consecutive 17-byte histograms of absolute values for cells 4592 through 5103. This is sufficient for all numerical scores. The compact archive does not reproduce the original signed arrays.
* l3retry.scores.csv gives the five price sums and retry bounds for every digest. Columns ending in weight_nano and through3_nano are rounded up in billionths. A bits value of zero spelled out as `zero` denotes exactly zero failure. A numeric 0 means the trivial probability bound one.

With the original trace roots available, run

    python3 -B l3retry.py --ext "$EXT" --s11 "$S11" --w6 "$W6"

Here EXT contains paired, paired-check, native-1, native-2, source-audit, gram-audit and results. S11 is the s11-dumps directory and W6 the akita-w6 runs directory. Add `--write DIRECTORY` to regenerate the archive and both CSVs in a separate directory. Use `--witness FILE` for a single signed 755,712-byte physical L3 input. A logical pre-packing array is a different object.

Raw replay inverts Stock.pack and verifies the radix-16 and binary digit ranges. In all 25 cases with separate logical traces the two saved logical copies agree with the inversion. In each case with stored proposals it checks 12 masks of 31 signed positions, each with colex rank below 2⁹⁸, then recomputes every response by integer negacyclic multiplication at X=65536 modulo X¹²⁸+1. This check is exact. Both computed and stored coefficients have magnitude at most 12·31·16=5952, so a difference cannot have absolute evaluation large enough to be a nonzero multiple of X¹²⁸+1. If the evaluation is zero, reducing successively modulo X gives equality coefficient by coefficient.

In 167 records the first pass occurred at attempt one in 158 cases, attempt two in six, and attempt three in three. In s11/retry the log forces a rejection at L1 and two at L3. All three of its L3 responses pass the numerical range test, so it contributes only a control. The six w6 packed arrays and the two copies of the constructed history have no corresponding L3 proposals in this scan. Raw replay does not independently verify a complete proof or the randomness of recorded masks. Repeated arrays and paired coins prevent interpreting the file counts as independent trials.
