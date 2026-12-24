Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

ISSUES

A tight adaptive bound is proved only for adversaries that fix the request before querying inside that request's own root phases. Outside that class nothing useful is proved. `report.md` was NOT written: the Write tool refused a report file in this harness, so the full report is below. Files that do exist, in `/Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/swarm/s10-adaptive-requests/`: `numbers.py`, `numbers.log`.

Base commit efbd142fd. Akita revision 999b59f0 (not built, not read; I used only code facts that completeness-final.md already lists as K or L). Paper text `refs/akita.txt`.

## Issues, one line each

1. **soundness.md F3 is wrong for F′ [proved].** It prices adaptivity as "H_off query count times the probability of guessing a challenge". Under soundness-final.md E0 the digest absorbs no challenge value, E_0 digests only the preamble and statement, and P_256 is deterministic, so a chooser computes every key, offset and challenge of a candidate request with no guess. No theorem of completeness-final.md uses F3.
2. **The adaptive loss is a factor (Q + 1) on the whole ε, and a linear loss is unavoidable [proved].** Theorem A gives the upper bound; the grinding attack gives growth linear in the number of requests tried.
3. **No useful bound when the chooser can change the polynomial after seeing its challenges [proved limit of the method].** The fold-0 challenges are keyed by a prefix that fixes the commitment and point, not the polynomial. The only general bound I have is by rewinding, (Q + 1)·ε(0) + ε_dig(Q) + Q·√Adv_bind, which exceeds 1 at Q = 2^64 for a 169.07-bit instance (2^+12.0; 2^-24.0 at Q = 2^40) [exact].
4. **Theorem A depends on a V2 quantifier I did not re-derive [read].** It needs Pr[R_n | 𝒢] ≤ B "for every 𝒢-history" (completeness-v2.md lines 124, 152, 280, 287), where 𝒢 holds the E_0 offsets. If a row of B used E_0 uniformity, V2 would be wrong as written and the root must move to the E_0 key (Remark 3).
5. **The paper does not address adaptive completeness [read].** Definition 3.6 (line 1670) and Theorem 10.9 (lines 4526 to 4540) quantify over fixed requests; Corollary 10.51 (line 6503) assumes independence of the setup; Proposition 10.3 is adaptive search on the soundness side only. The unedited protocol has the same open question.

## Not checked

- The row proofs of V2 and HR for hidden use of E_0 uniformity (issue 4).
- That Y_0 has a fixed message count and that its prefix fixes the root commitment and point (used only by Proposition B).
- The proof-of-work target g = 12, inferred from the cited U7 figure 2^19; it affects only the attack estimate.
- Whether the root commitment is one of the published instances at 169.07 bits or more.
- No Lean, no code run, no build. Theorem A is a paper proof no one else has read.
- A sharper per-query count closing the roughly 2^34.6 gap between attack and bound.

## 1. The adaptive game

**Game AdC(A, Q).**
1. Sample the five oracles of model M (completeness-final.md 1.1), without the clause "the request is chosen without oracle access".
2. A, with its own coins, makes at most Q queries in total to H_FS, H_setup, H_o, H_dig, H_off (one H_off query returns one input's whole stream). Queries are q_1..q_Q; V_i is A's coins plus the answers to q_1..q_{i−1}, so V_i determines q_i.
3. A outputs an admitted request x* at C1 (polynomial f with honest root commitment and witness, point r, value).
4. P_256 runs on x* with the same oracles. A wins if P_256 aborts or the verifier rejects.

By Theorem 3.10 (every oracle table, every admitted request) A wins exactly when P_256 aborts [read]. Acceptance needs no change.

**Positions.** σ(x) is the sequence of messages P_256 absorbs on x up to Σ_0 (end of Y_0). A 32-byte δ *encodes* prefix π at a given time if the queries so far chain to it: the answer at T_DIG encodes the empty prefix; if δ′ encodes π′ and δ answers T_DIG ‖ δ′ ‖ LE64(|m|) ‖ m, δ encodes π′ ‖ m. A query is *at prefix* π if it is an H_FS query whose key carries π, an H_dig query whose chaining field encodes π⁻ with π = π⁻ ‖ m, or an H_off query whose key encodes π. A query *touches* x if it is at a prefix strictly extending σ(x). idx is the index of A's first query touching x*, or ∞. Every root-phase query of P_256 is at a prefix strictly extending σ(x) (the phase starts by absorbing the L0 nonce; E_h for h ≥ 1, F_h, T_{h+1} follow it; L12, E1) [read].

**Committing adversary.** There is g with x* = g(i, V_i) whenever idx = i < ∞. For any g, Eq_g is the event idx = i < ∞ and x* ≠ g(i, V_i). Committing adversaries include every simulate-and-keep-a-bad-one search, and every chooser that never touches its own request (requests depending on H_setup, on E_0 offsets, or on an outer protocol's challenges under other prefixes).

## 2. Where non-adaptivity is used

- Theorem 3.10, Lemmas 3.1 to 3.9, Lemma 1.2: not used.
- V2 Lemma 4.2 (𝒢 contains the request; the oracle on D_n is independent of 𝒢): fails if A queried D_n before fixing the request.
- The rows of B, Lemma 5.3′ hypothesis (i), Sections 6.1 and 6.4 (each attempt's answers, codec candidates and proof-of-work checks are fresh): fail for the same reason. "No input queried before the attempts has such a prefix" speaks only of the prover's own queries.
- Lemma 1.1: Coll counts only P_256's digest queries; A's must be added.

The request sits in 𝒢 next to every oracle value outside the root phases, so Theorem 8.1's proof already covers requests depending on those values. Model M's clause is stricter than needed.

**Offsets before the witness?** [proved from E0/E1 as read] E_0 needs only the statement bytes (C, r), not f. Later keys digest prover messages, which a chooser knowing f computes by running the prover. So offsets are known "before fixing the witness" exactly when the chooser can still vary f at a fixed σ, which needs two admitted polynomials with the same commitment and Y_0 messages. Knowing them for a fixed request only lets the chooser test whether that request fails.

## 3. Theorem A [proved, given Theorem 8.1's premises and issue 4]

ε_dig(Q) := 3·(Q + N_d)²/2^257, N_d = 50,721,536.

**Theorem A.** Model M without the non-adaptivity clause; premises L, K (with K5), C; F′, P_256, C1 as in Theorem 8.1. For every A with at most Q queries and every function g,

Pr[A wins AdC] ≤ (Q + 1)·ε(0) + ε_dig(Q) + Pr[Eq_g].

A committing adversary wins with probability at most ε_ad(Q) := (Q + 1)·ε(0) + ε_dig(Q); one that never touches its own request, at most ε(0) + ε_dig(Q).

*Proof.*
- **Step 0.** Dig: some H_dig query of A or P_256 at a new input gets an answer equal to (a) an earlier H_dig answer at another input, or (b) the chaining field of an earlier H_dig or H_off query of A. With N := Q + N_d new answers, Pr[Dig] ≤ (N(N−1)/2 + N·Q)/2^256 ≤ 3N²/2^257.
- **Step 1.** Claim: off Dig, if q_j has chaining field d(π) for a prefix π that P_256 processes on x*, then d(π) encodes π at time j. Induction on |π|: by (a) the only input answering d(π) is I_π; by (b) it was queried before q_j, hence by A as some q_k, k < j; for empty π its answer encodes the empty prefix, otherwise q_k's field d(π⁻) encodes π⁻ by induction. Consequence: off Dig, a root-phase query of P_256 whose input equals some q_j makes q_j a touch (immediate for H_FS). So if idx = i, no root-phase input is among q_1..q_{i−1}, and two phase queries at different prefix keys have different inputs.
- **Step 2.** Fix i ≤ Q, x_i := g(i, V_i). Experiment G_i: run P_256 on x_i, Y_0 queries answered by the real oracles, root-phase queries answered from a table keyed by P_256's own (oracle, prefix, site, index), each new key taking the real answer if the real input is neither among q_1..q_{i−1} nor an earlier input of this run under another key, else a fresh uniform answer. Every phase answer of G_i is uniform and independent of V_i, of Y_0's answers and of earlier phase answers. So G_i is P_256 in model M_1 on the phases, conditional on a history 𝒢. For every 𝒢-history: Pr[Pow | 𝒢] ≤ ε_pow (every search is in a phase, Section 6.4); Pr[Pre | 𝒢] = 0 (K5, Section 6.3); Pr[⋂R_n | 𝒢] ≤ B^256 in M* (V2 Lemma 4.2, Corollary 4.3, Section 7); M_1 to M* on phase offsets costs at most ε_samp (Lemma 1.1 step 2). Hence Pr[G_i aborts] ≤ B^256 + ε_pow + ε_samp ≤ ε(0). For i = ∞ use V_{Q+1} and x*.
- **Step 3.** On W_i := {win, idx = i, x* = x_i, not Dig}, the real run is the run on x_i and by Step 1 G_i reads the real answers throughout, so G_i aborts. Pr[W_i] ≤ ε(0) for i ≤ Q and i = ∞.
- **Step 4.** {win} ⊆ Dig ∪ Eq_g ∪ W_∞ ∪ ⋃_{i≤Q} W_i. Union bound. □

**Remarks.**
1. With at most R ≤ Q distinct roots touched, the bound is (R + 1)·ε(0) + ε_dig(Q) + Pr[Eq_g].
2. Same shape and same hypothesis as the paper's Proposition 10.3 (bad set "fixed before either output of the pair is first queried", lines 4357 to 4368).
3. If issue 4 fails: root at the E_0 key; the committing condition becomes "the request is fixed before A derives its E_0 offsets".
4. Without K5 (M_0 > 0): root at the first H_FS key of Y_0 gives (Q + 1)·ε(M_0) [argued, not written out].
5. Unedited protocol: the same steps apply to a bound uniform over honest histories (the paper's Definition 10.8), not to the averaged premise (154) alone [argued].

## 4. Grinding attack

- **Attack [proved in form].** Fix f; for new points r_j simulate P_256 on (f, r_j); output the first request whose simulation aborts. It is committing. T candidates succeed with probability about T·p, p the true abort probability (only bounded above by ε(0)). So no bound independent of Q exists.
- **Cheapest version [argued, g = 12 from U7].** Settle only the first proof-of-work search: about 2^12 H_FS queries, exhaustion probability 2^-184.69 [exact]. About Q·2^-196.7: 2^-132.7 at Q = 2^64, 2^-116.7 at 2^80.
- **Gap to Theorem A** is about 2^34.6: the union over 6,419,200 searches per root times 2^12 queries per candidate.

## 5. Outside the committing class

**Proposition B [proved].** Assume Y_0 absorbs a fixed number of messages and σ(x) fixes the root commitment and point [read, not re-checked]. With Adv_bind the best probability of two distinct admitted polynomials with one root commitment for an algorithm running A twice: Pr[A wins] ≤ (Q + 1)·ε(0) + ε_dig(Q) + Q·√Adv_bind.

*Proof.* p_i := Pr[win, idx = i, not Dig]. Rerun A from query i with the same V_i and H_setup table, fresh answers elsewhere. Both runs satisfy the event with probability at least p_i² (Jensen). Then q_i sits at one prefix extending both σ(x) and σ(x′), so the commitments and points agree. x ≠ x′ is a collision (probability c_i). For x = x′, with a_x := Pr[win, idx = i, x* = x, not Dig | V_i, H_setup] ≤ ε(0) by Steps 2 and 3 with constant g, Σ a_x² ≤ ε(0)·Σ a_x. So p_i² ≤ c_i + ε(0)·p_i, Σc_i ≤ Q·Adv_bind, and by Cauchy-Schwarz p ≤ Q·ε(0) + Q·√Adv_bind. Add W_∞ and Dig. □

I have no feasible attack outside the committing class (it needs many colliding polynomials for one root) and no tight proof. For an unbounded chooser the commitment is compressing, so an aligned colliding polynomial plausibly exists [guess]; adaptive completeness cannot be statistical by this route.

## 6. Numbers [exact, `numbers.py`, exit 0]

ε(0) = 2^-162.050939.

| Q | (Q+1)·ε(0) | ε_dig(Q) | ε_ad(Q) |
|---|---|---|---|
| 0 | 2^-162.05094 | 2^-204.22 | 2^-162.05094 |
| 2^40 | 2^-122.05094 | 2^-175.42 | 2^-122.05094 |
| 2^64 | 2^-98.05094 | 2^-127.42 | 2^-98.05094 |
| 2^80 | 2^-82.05094 | 2^-95.42 | 2^-82.05080 |

ε_ad(Q) ≤ 2^-64 for Q ≤ 2^95.57 and ≤ 2^-40 for Q ≤ 2^107.71. Committing adversaries only.

## 7. Proposed text for completeness-final.md

- **(a) Verdict, after the two M_0 bullets.** "**Adaptive requests.** If the request is chosen by an adversary with Q oracle queries that fixes it before first querying inside that request's own root phases (a committing adversary, Section 8.2), the error is at most (Q + 1)·ε(0) + 3(Q + N_d)²/2^257: below 2^-98.05 at Q = 2^64 and below 2^-82.05 at Q = 2^80. For an adversary that can change the polynomial after seeing its challenges, the only bound proved adds Q·√Adv_bind, which is vacuous at Q = 2^64. The paper's completeness statements are for fixed requests and do not address this."
- **(b) Section 1.1, M, "Request", last sentence.** "It and any prover coins are independent of the oracles. The proof of Theorem 8.1 uses less: the request may depend on every oracle value outside its own root phases (V2 Lemma 4.2 puts those values in 𝒢). Section 8.2 treats requests chosen with oracle access."
- **(c) New Section 8.2 "Adaptive requests".** Sections 1 and 3 above (game, positions, committing condition, Theorem A, proof, Remarks 1 to 5), then Proposition B with proof and the "no attack, no tight proof" paragraph, then the table of Section 6.
- **(d) Section 9, "Not established".** Replace "Completeness for adaptively chosen requests (F3)." with: "Completeness against an adversary that can change the polynomial after querying its own request's challenges. Theorem A covers committing adversaries with error (Q + 1)·ε(0) + ε_dig(Q). Outside that class only Proposition B holds, and it is vacuous at Q = 2^64. soundness.md F3's estimate (a guessing term) is not used and is wrong for F′."
- **(e) Section 9, "Assumed", first bullet.** Replace "a request chosen without oracle access (F3)" with "a request chosen without oracle access (Theorem 8.1) or by a committing adversary (Theorem A)".
- **(f) soundness-final.md line 826.** Point at Section 8.2 instead of F3.

## 8. Commands (run in the swarm directory above)

- `python3 -I numbers.py > numbers.log`, first version: exit 1. My own threshold constant was wrong (1000/1036 is below 2^-0.05); fixed to 9659/10000.
- Same, second version: exit 144, killed by me. It formed (1 − 2^-12)^(2^19) as an exact fraction and did not finish in 120 s.
- Same, final version (decimal logarithm for that one figure): exit 0, "all checks passed".
