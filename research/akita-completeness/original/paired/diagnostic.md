# Conditional diagnostic, fixed before any fresh-setup measurements

At 11:10 UTC on 27 December 2026 the 24 setup tables had been drawn, but the instrumented build was still compiling and no fresh-setup pair had run. The threshold and fixed cohort test were sent to the parent before runs began.

Use the random evaluation table, input seed 1 and fixed challenge-slot tape 1. For each of S3, S4, S5, T count the number out of samples 00–11 with |ΔS| ≥ 10,000. Count a run without the stage as a non-hit, never discard or redraw. The four tests use a critical count of 6. For a hit rate p ≤ 0.1 the exact upper tail is at most

    sum_{k=6}^{12} binom(12,k) 9^(12−k) / 10^12 = 0.000541231822.

Bonferroni across the four stages gives familywise error ≤ 0.002164927288, conditional on the fixed tape, input, implementation and the model of independent uniform setup sampling and independent uniformly chosen index and replacement. The tests concern conditional setup sensitivity. They do not test prover failure probabilities or generalize to other fixed tapes.

For any completion of the measured statistic on aborted branches, p > 0.1 implies the resampling proxy (1/2) sum_i E[(S(A)−S(A^(i)))²] exceeds 5,242,880 × 0.1 × 10,000² / 2 = 26,214,400,000,000. This is a lower bound on an upper-bound proxy. It does not imply any lower bound on Var(S), nor does it imply any concrete probability of abort.

Samples 12–23 repeat the protocol with a fresh independent 32-byte seed per grinding slot per pair. Their results will be reported separately as exploratory, without reusing the above confidence statement.

## Interpretation

For a uniformly chosen independent setup position I and replacement, (A,A^(I)) is exchangeable under any fixed tape. Write D for the signed energy change. The proxy above equals m E[(D_+)²] for m=5,242,880 because the roles of the two sides can be exchanged. Jensen gives the same lower threshold for the L^r norm of the corresponding nonnegative setup contribution whenever r≥1. The statistic has to be defined on exceptional branches to invoke this comparison.

If a deterministic good set Γ carries one-coordinate bounds c_i, then |D|≥t implies c_I≥t or a bad endpoint. Thus p≤#{i:c_i≥t}/m+2 Pr(Γᶜ) if both endpoints need to be good, or with one copy of Pr(Γᶜ) when only the original endpoint needs to be good. A high rate is evidence against simultaneously choosing tiny coordinate bounds on almost all positions and a very rare bad set. This inference concerns this coordinate representation only. It does not test bounds on a different representation, a different conditioning, or a martingale of conditional expectations.

The binomial model treats each computation as a deterministic function of the setup and the frozen transcript tape. Identical slot checks, reproducibility controls, and the program structure support that operational assumption. All observed runs reached the measured stages. A reported count concerns the entire prechosen group of twelve pairs, including any nonce changes. Sampling uncertainty and model assumptions remain.
