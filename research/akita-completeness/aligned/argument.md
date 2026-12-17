# Aligned digits at the existing proof size

**Historical calculations.** The earlier model encoded the root response with radix 128. The schedule uses radix 8. See the [correction and revised scope](../reference/README.md#correction-to-the-root-response) and [seven recomputed cases](../reference/recheck.tsv). Other affected numerical examples in this archive require separate verification.

[Derivation](projection.md) · [Lean](Aligned.lean) · [Checks and limits](review.md)

The [original aligned root](../moving/controls/aligned.root) now passes a conditional two-fold test. For histories meeting the conditions below in the direct ideal experiment, the probability of jointly obtaining the two compression outputs and **88 live image outputs at full rank** and succeeding at both L3 and L4 nonce searches is at least **99.9878%**. The probability is over the remaining random setup coordinates and later coins. It is conditional on the indicated observations, with no lower bound on their frequency.

The calculation uses the [fp32 dense 30-variable profile](../refs/schedule-catalog.tsv#L94) at **73,231 bytes**. The rank test, energy bounds and observations are proof devices. They change no encoding, setup, challenge, transmitted field, retry budget or prover decision.

## Why the earlier proof stopped

Blocks 800–805 use positions 0–8 in common and the first two also use 9. The 56 positive digits form 12 nonzero root coefficients. The earlier test held all low setup images fixed and kept just 77 independent high images. It also required every incoming row at L3 to give independent output. Row 9 is identically zero here. No choice of later coins can give its images full rank.

Two changes resolve this example.

1. Account for the zero row directly. All eight of its images and its partial opening have zero energy. The original slots remain in the proof. The rank test now asks for independence of the other 88 images.
2. Keep each earlier product fixed while varying the setup entries that produce it. This recovers 62 images from the first four rows of the A2 matrix, 17 from the fifth row and eight further images from the two rows that overlap the original compression. Together with the original 77 that gives 164. These supply fresh digits to 496 of 512 response positions. Charge all 16 other positions their maximum possible low-plane energy. This works even if their scores are perfectly correlated.

## What the five checks show

The first case uses the original failed input byte for byte. Four further cases keep the same root and vary setup, opening points and first challenges. The [first three records](first.jsonl) and [last two records](last.jsonl) contain all results. Numbers below are lower bounds computed separately for each qualifying observation class.

| Case | Independent images | Positions without fresh digits | Raw mean upper bound | Joint lower bound |
|---|---:|---:|---:|---:|
| Original | 164 | 16 | 779,580,095 | 99.9888% |
| 1 | 164 | 16 | 779,566,641 | 99.9888% |
| 2 | 164 | 16 | 779,210,699 | 99.9887% |
| 3 | 164 | 16 | 782,642,151 | 99.9886% |
| 4 | 164 | 16 | 777,828,595 | 99.9887% |

The common bound uses rounded assumptions on the mean, variance and rejection probability. These limits were chosen after examining the cases. Five passing examples give no statistical guarantee for a random prefix.

## What remains

The [paper's equation (340)](../refs/akita.txt#L10571) asks for a per-response admission premise at every reachable prior transcript. This calculation averages inside classes of early observations, before the entire setup is fixed. It covers the specified aligned root and two nonce searches. It gives no per-prefix guarantee, no frequency bound for failing the rank or moment tests and no end-to-end completeness theorem. The remaining work includes arbitrary roots, dependence on a public setup, other levels and the terminal payload.

A next test is to vary the aligned root signs and offsets while proving which image rows must vanish by address alone. Keeping partially dependent nonzero rows requires bounding their actual contribution. The zero-row step here cannot simply be repeated for them.
