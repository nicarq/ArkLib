# How much changes when one setup coefficient is resampled?

For one fixed 30-variable random evaluation table, 20 of 24 honest paired simulations kept the same first-passing nonce at all seven stages. Yet every pair changed over 75% of S3 input digits and over 96% of terminal input digits. This makes tiny typical per-word bounds a doubtful starting point for the direct setup-coordinate calculation.

Each pair sampled a fresh 5,242,880-word setup, a uniform index and an independent replacement. All other setup bytes matched. Each simulation followed the stock prover’s admission and first-passing logic. The transcript fixture held each site's randomness fixed within the pair. This is an experiment with the pinned arithmetic and schedule, not a verified stock opening under the simulated coins.

| Energy | Fixed tape hits / 12 | Fixed RMS change | Fresh slot seeds hits / 12 | Fresh RMS change |
|---|---:|---:|---:|---:|
| S3 | 6 | 29,927 | 8 | 32,451 |
| S4 | 12 | 67,965 | 12 | 63,432 |
| S5 | 11 | 164,814 | 12 | 168,269 |
| T | 11 | 210,842 | 12 | 131,365 |

A hit means an absolute change of at least 10,000 in the sum of squared physical input digits. Three fixed-tape pairs and one fresh-seed pair switched the accepted L3 nonce. No other stage switched. Every pair changed more than 99.66% of selected response entries on each of L3, L4, L5 and T. The root response never changed under paired coins.

All 48 simulated runs passed the setup checks and individual slot controls. Across 23,904 ordinary draws and 340 fold previews, the paired ordinary draws and all 168 shared preview messages matched byte-for-byte. Four extra attempts appeared on only one side, each checked against its original slot state. Peak resident memory across all tests was 8,597,127,168 bytes.

The predeclared fixed-tape binomial test rejected p ≤ 0.1 at every stage at familywise level 0.002164927288 under the sampling assumptions in diagnostic.md. The implied lower threshold on the square root of the ordinary resampling proxy is 5,120,000 for this fixed tape. This lower bound on an upper-bound method says nothing by itself about the actual probability of abort. Fresh slot-seed results are descriptive.

The stock seed is deterministic. A pristine opening verified and matched the instrumented native opening byte-for-byte. Changing word zero on the random table under native Fiat–Shamir changed all 498 field records and seven selected masks. Under fixed coins it moved the L3 nonce from 0 to 2. On the zero table, every measured energy stayed zero. On the structured dig64 table the same fixed-coin setup change increased S5 energy by 262,455 without moving a nonce.

Quick replay uses python3 -B replay.py beside summary.csv. See README.md for the complete experiment and raw checks.

## Replication

A second run with fresh setup samples used the same code and request. It kept all seven indices in 21 of 24 pairs. Fixed-tape hits out of twelve were 11, 12, 10 and 12. The exploratory cohort had 11, 10, 9 and 12. Run `python3 -B replay.py replication.csv`. The formal diagnostic above refers only to the initial run. The [late-stage checks](../quadratic/refined.md) include both runs.
