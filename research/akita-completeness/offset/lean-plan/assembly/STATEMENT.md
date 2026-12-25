# The abort bound of the edited Akita protocol: what Lean accepted

This file is written by `assembly/statement.py` after `assembly/check.sh` exits with code 0. Every
Lean block is copied by the script from the sources that were compiled (`assembly/build/*.lean`),
and the axiom lines are copied from Lean's output. The declarations are in the namespaces
`AkitaOffset` and `AkitaOffset.C1`. Lean 4.36.0, Mathlib as pinned by ArkLib.

## The theorem

```lean
/-- **Theorem 8.1 at C1 with `M_0 = 0`, for the exact filter.** For every wire layout `W` and
every request, P_256 with all offsets derived aborts with probability at most
`B^256 + ε_pow + ε_samp + ε_coll`. -/
theorem theorem81_final (W : WireR) : AbortBound (C1DerivedR W) :=
  theorem81 W row3_table row5inSExact_range

/-- The same with `Bexact` in place of the `B` of `Target.lean`. -/
theorem theorem81_final_exact (W : WireR) (x : (C1DerivedR W).Request) :
    uPr ((C1DerivedR W).Pre × (C1DerivedR W).Derive × (Fin 256 → (C1DerivedR W).Phase))
        (fun ω => (C1DerivedR W).runDerived x ω.1 ω.2.1 ω.2.2 = none)
      ≤ Bexact ^ 256 + epsPow + epsSamp + epsColl :=
  theorem81_exact W row3_table row5inSExact_range x

/-- **`ε(0) ≤ 2^-162.05` at `Bexact`.** -/
theorem epsExact_le_rpow :
    Bexact ^ 256 + epsPow + epsSamp + epsColl ≤ (2 : ℝ) ^ (-(16205 : ℝ) / 100) :=
  epsExact_le.trans const_le_rpow
```

Lean printed:

```
'AkitaOffset.C1.theorem81_final' depends on axioms: [propext, Classical.choice, Quot.sound]
'AkitaOffset.C1.theorem81_final_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'AkitaOffset.epsExact_le_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
```

In words: for every wire layout `W` and every request `x`, draw every oracle answer uniformly and
independently. The prover P_256 of the model, run on `x` with all offsets derived through the side
digest, returns no proof with probability at most `B^256 + epsPow + epsSamp + epsColl`. The second
theorem gives the same with the smaller per-chain constant `Bexact`. `epsExact_le_rpow` bounds that
right-hand side by `2^(-162.05)`.

The theorem has no hypothesis other than `W : WireR`. The fields of `WireR` are listed below. Lean
also accepted `WireR.nonempty`, so a layout exists.

## What `AbortBound` says

```lean
/-- **Target of scope S1, Theorem 8.1 at C1 with `M_0 = 0`.** -/
def AbortBound (M : DerivedChainModel) : Prop :=
  ∀ x : M.Request,
    ∀ [DecidablePred fun ω : M.Pre × M.Derive × (Fin 256 → M.Phase) =>
      M.runDerived x ω.1 ω.2.1 ω.2.2 = none],
    uniformPr (M.Pre × M.Derive × (Fin 256 → M.Phase))
      (fun ω => M.runDerived x ω.1 ω.2.1 ω.2.2 = none) ≤ B ^ 256 + epsPow + epsSamp + epsColl
```

`uniformPr` is the uniform probability on a finite type, and `uPr` is the same with the classical
decidability instance:

```lean
/-- The probability of `A` under the uniform law on a finite nonempty type. -/
def uniformPr (Ω : Type*) [Fintype Ω] (A : Ω → Prop) [DecidablePred A] : ℝ :=
  (#(univ.filter A) : ℝ) / Fintype.card Ω

/-- `uniformPr` with the classical decidability instance. Every statement below uses `uPr`, so
that no statement depends on a choice of instance. -/
def uPr (α : Type) [Fintype α] (A : α → Prop) : ℝ := uniformPr α A
```

## The constants

```lean
/-- The per-chain bound of `completeness-final.md` Section 7. -/
def B : ℝ := 0.451487605665

/-- The per-chain bound for the exact filter: the sum of the twelve rows at the values proved
for `outerFilter` (`C1.chain_le`). -/
def Bexact : ℝ := 0.395613374350

/-- The proof-of-work term of Section 6.4. -/
def epsPow : ℝ := 6419200 * Real.exp (-128)

/-- The capped-sampler term of Lemma 1.1. -/
def epsSamp : ℝ := 91652480 * (99 / 2 ^ 32) ^ 8

/-- The digest-collision term of Lemma 1.1 at the count of Lemma 1.2(c). -/
def epsColl : ℝ := 4465382391808 ^ 2 / 2 ^ 257
```

## The model the theorem is about

`DerivedChainModel` and its parent `FoldChainModel` only name the parts of a model:

```lean
/-- PLACEHOLDER (slice M1). The abstract model of the F′ fold chain at C1 under policy P_256 in
the ideal-offset model M\* of `completeness-final.md` Section 1.1. -/
structure FoldChainModel where
  /-- Admitted requests: a legal root witness with the data that `𝒢` fixes. -/
  Request : Type
  /-- The oracle answers outside every root phase. -/
  Pre : Type
  /-- The oracle answers of one root phase: mask words, proof-of-work words, pool candidates,
  offsets and the fallback table, indexed by stage, attempt, site and coordinate. -/
  Phase : Type
  /-- The proof string. -/
  Proof : Type
  [fintypePre : Fintype Pre]
  [fintypePhase : Fintype Phase]
  /-- P_256 as a function of the request and of all answers; `none` is abort. -/
  run : Request → Pre → (Fin 256 → Phase) → Option Proof

/-- PLACEHOLDER (slice M2). The same chain with the concrete offset derivation of model M: the
side digest oracle, the offset stream oracle keyed by digests, and the capped sampler. -/
structure DerivedChainModel extends FoldChainModel where
  /-- The answers of the side digest oracle and of the offset oracle that the run reads. -/
  Derive : Type
  [fintypeDerive : Fintype Derive]
  /-- P_256 with offsets derived through the side digest. -/
  runDerived : Request → Pre → Derive → (Fin 256 → Phase) → Option Proof
```

`C1DerivedR W` is the model the theorem is stated for. Its ideal part is `C1Ideal`:

```lean
/-- **Model M at C1 with every offset derived.** The ideal part is `C1Ideal`. The derived run
reads the side digest table and the offset table, computes every `Z_q` offset and the response
offset of every attempt preview of L2 to L5 (`WireR.zoff_spec`, `WireR.woff_spec`), and runs
P_256 on these offsets and on the other answers. The offset coordinates of `Pre` and of the
phases, and the response offsets inside the attempt answers, are not read. -/
def C1DerivedR (W : WireR) : DerivedChainModel where
  toFoldChainModel := C1Ideal
  Derive := (Option (Dg × W.Msg) → Dg) × (Dg × OffLab → Chunk 4096)
  runDerived x g D ω :=
    C1Ideal.run x
      (W.runOn (W.streams x D.1 D.2 (splitE (g, ω))) (splitE (g, ω)).1).1
      (W.runOn (W.streams x D.1 D.2 (splitE (g, ω))) (splitE (g, ω)).1).2

/-- **The model**: P_256 with 256 root phases on the uniform law of
`Pre × (Fin 256 → Phase)`. -/
def C1Ideal : FoldChainModel where
  Request := Request
  Pre := Pre
  Phase := C1Spec.Phase
  Proof := St 7
  run x g ω := C1Spec.run x g 256 ω
```

`C1Spec`, `splitE`, `WireR.runOn` and `WireR.streams` are defined in `ModelExact.lean` and
`ResponseDerivation.lean`. They are several thousand lines and are not copied here. A reader who
does not read them takes on trust that they describe the edited protocol.

## The wire layout `WireR`, every field

`WireR` extends `WireR0`, which extends `Wire0`. The theorem holds for every value of these fields.

```lean
/-- What the specification leaves open or fixes only through the code. Every field is
quantified over in the theorems below.
* `Msg`: the absorbed form of one non-empty `absorb` call (E0, digest unit).
* `nonce`: the absorbed form of a fold attempt nonce. It is one `absorb` call (K4), and distinct
  nonces have distinct absorbed forms.
* `perm`: the linear coordinate order inside each inner-offset site, which is open
  (`soundness-final.md` 2.1): any rearrangement of the canonical order of `adr`.
* `head`: the absorbs before key `E_0` (creation absorbs, tags, schedule digest, statement).
* `y0`: the absorbs of `Y_0` after key `E_0` (`v_pub^(0)`). They may read the offsets of `E_0`.
* `body n r`: in root phase `n`, the absorbs after the key of rank `r − 1` (for `r = 1`, after
  the fold-0 nonce) up to the key of rank `r`. They may read the earlier offsets of the
  transcript. -/
structure Wire0 where
  Msg : Type
  [fMsg : Fintype Msg]
  [dMsg : DecidableEq Msg]
  nonce : Fin 4096 → Msg
  nonce_inj : Function.Injective nonce
  perm : (l : Fin 6) → (o : Fin 8) → Equiv.Perm (Fin (slen l o))
  head : Request → NonOff → List Msg
  y0 : Request → NonOff → (OffIx → Zq) → List Msg
  body : Fin 256 → ℕ → Request → NonOff → (OffIx → Zq) → List Msg

/-- What the specification leaves open or fixes only through the code, for the transcript with
previews. The fields of `Wire0` keep their meaning, with one change: for `r = 2h + 1`,
`body n r` is the part of the absorbs between the keys of ranks `2h` and `2h + 1` that follows
`pub n h` (the kept attempt nonce and its accepted proof-of-work nonce).
* `wperm`: the linear order of the response coefficients inside `o^(h)` (R3: the order of π),
  any bijection.
* `pub n h`: in root phase `n`, the absorbs on the live channel after the key `E_h` and before
  the attempt nonce of level `h` (`v_pub^(h)`, ϑ). Every attempt preview of the level starts
  from this live state (E6).
* `ctr n h k`: the absorbed form of the accepted proof-of-work nonce of attempt `k` of level
  `h` (one `absorb` call, K4).
Each of the functions receives the answers with the response offsets of the past only
(`aM`, `past`): that is enforced below, not assumed. -/
structure WireR0 extends Wire0 where
  wperm : (h : ℕ) → Fin (wP h) × Fin 128 ≃ Fin (wP h * 128)
  pub : Fin 256 → ℕ → Request → NonOff → (OffIx → Zq) → List Msg
  ctr : Fin 256 → ℕ → Fin 4096 → Request → NonOff → (OffIx → Zq) → Msg

/-- The layout data with the one count that is read from the code, as `Wire.len_le`
(`completeness-final.md` Lemma 1.2, steps 1 to 4): the live channel of one root phase makes at
most 75,245 `absorb` calls with non-empty input. -/
structure WireR extends WireR0 where
  len_le : ∀ n x a b v, (toWireR0.fullX n x a b v).length ≤ 75245
```

`len_le` is the absorb-count hypothesis: the live channel of one root phase makes at most 75,245
non-empty absorbs. The number is read from the code and is not derived in Lean.

## The filter

The request has no filter field. Every request uses `outerFilter`:

```lean
/-- The value of a candidate mask at odd 256th root of unity number `k`. -/
def evalOdd (c : Fin 128 → ℤ) (k : Fin 128) : ℂ :=
  ∑ j : Fin 128, (c j : ℂ) * Complex.exp (Real.pi * Complex.I * ((2 * k.val + 1) * j.val : ℕ) / 128)

/-- The outer level set `O = {ρ(c) ≤ 13}`. -/
def Outer (c : Fin 128 → ℤ) : Prop := ∀ k, ‖evalOdd c k‖ ≤ 13

/-- The operator-norm filter of L4, L5 and T: any acceptance set between the two level sets.
The code's integer filter is one such set (trust boundary, PLAN.md Section 1.3). -/
structure Filter where
  acc : (Fin 128 → ℤ) → Prop
  inner : ∀ c, Inner c → acc c
  outer : ∀ c, acc c → Outer c

/-- The exact filter of the edited protocol: a mask is accepted iff it lies in the outer level
set `O = {ρ ≤ 13}`. -/
def outerFilter : Filter where
  acc := Outer
  inner c h k := (h k).le.trans (by norm_num)
  outer _ h := h

/-- The filter of the edited protocol is exact: a mask is accepted iff it lies in `Outer`. -/
def Request.filter (_ : Request) : Filter := outerFilter
```

## What the theorem does not cover

- **The hash functions are idealised.** The oracles are independent, uniformly random functions:
  the probability space is a uniform product with one coordinate per answer. The reduction from
  one Keccak permutation to independent random oracles is not in Lean.
- **Message contents are abstract.** `Msg`, `nonce`, `perm`, `head`, `y0`, `body`, `wperm`, `pub`
  and `ctr` are quantified over. Lean does not check that any particular value of them is the byte
  layout of the code. `len_le` is a hypothesis carried by `W`.
- **Model against code.** That `C1Spec` and `C1DerivedR` describe the edited protocol at Akita
  999b59f0 rests on reading the code and on run-based audits (the layout facts L1 to L17 and K1
  to K5 of `completeness-final.md`), not on Lean. No code implements the full edit.
- **The filter is not the code's filter.** `outerFilter` accepts a mask exactly when
  `ρ(c) ≤ 13`. The code at Akita 999b59f0 uses an integer operator-norm test, which is a
  different acceptance set. The theorem is about a protocol whose filter is the exact one.
- **The request is non-adaptive.** `x` is fixed before the answers are drawn. A request chosen
  after oracle queries is not covered.
- **Acceptance is not covered.** The theorem bounds the probability that the prover aborts. That
  the verifier accepts the proof the prover returns is a separate paper proof
  (`completeness-final.md` Theorem 3.10) and is not in Lean.
- **One configuration.** The model is configuration C1 with `M_0 = 0` under policy P_256.
- **The Fiat-Shamir oracle is idealised by construction.** Challenge, proof-of-work and
  field-pool answers are independent uniform coordinates indexed by phase, stage, attempt, site
  and counter, not an oracle keyed by the absorbed prefix. That distinct transcripts give
  independent answers is built into the types and is not proved. `H_side` and `H_off` are
  genuine function tables.
- **Stand-ins inside the model.** The zero-tensor event is "one of the 94 challenge elements is
  zero", not the real factor formula (same probability bound). The setup scalars are a
  placeholder that no statement reads. `riceBits` assumes the usual zigzag map. `build1` and
  `build2` are arbitrary request maps, so Lean says nothing about how the first two stages are
  built. `WireR.nonempty` is shown by a toy value, not by the protocol's layout.
