/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
module

public import ArkLib.Commitments.Functional.Akita.TraceUniqueness

/-!
# One successor source per folding child

Below one child, each leaf supplies its own opening of a common successor
commitment. The leaf check uses the table decoded from that opening. Comparing
each projection with the first one either locates a disagreement or gives the
single table required by `Plan.Certified`. Different children need not agree.

* `SuccessorTree.certified` transfers the combined input relation along
  equality of source projections. The decoder reads the recomposed grid.
* `Descendants.backward_binding` distinguishes a successor disagreement
  from a conflict in the parent fold. On success it gives a valid weak opening.

For the evaluation points and binary batching paths of one uncompressed
group and claim, this proves the common-source condition of Definition 10.30.
It covers one step of the backward induction in Theorem 10.40. The successor
certificates and combined inputs are hypotheses. The proof does not derive
them from accepting transcripts, verify a particular decoder or analyze the
distribution of the matrices. The comparison uses centered residues. A radius
at or above half the modulus can make a shortness condition vacuous.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M.,
  Liu, F., Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based
  Polynomial Commitment Scheme*][DBKVBGLZT26], Corollary 10.25,
  Definition 10.30 and Theorems 10.31 and 10.40.

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

namespace Akita.TraceFold

open ArkLib.Lattices Rewinding RingSwitching.Lift.Batching VanishingCheck.DigitRange
open VanishingCheck.DigitRange.Fusion

variable {q k r s : ℕ} [Fact (Nat.Prime q)] {p n : Shape} {E : Type} {ηA ηB : ℕ}

/-- A fixed interpretation of the recomposed successor grid as a parent table.
It has no access to factors, opening data, the evaluation point or the path. -/
abbrev Decoder (q : ℕ) [Fact (Nat.Prime q)] (n : Shape) (k : ℕ) :=
  (Fin n.blocks.val → Fin n.positions.val → Native q n.a) → Cube k → ZMod q

/-- Apply the source gadget before decoding, in the commitment's block order. -/
def WeakOpening.tableOf (u : WeakOpening q n r) (decode : Decoder q n k) : Cube k → ZMod q :=
  decode (fun i ↦ matVecMul (sourceMap n q) (u.source i))

/-- The comparison ignores all data outside the source projection. -/
theorem WeakOpening.firstDifference_eq_none {r' : ℕ}
    {u : WeakOpening q n r} {v : WeakOpening q n r'} :
    u.firstDifference v = none ↔ u.projection = v.projection := by
  unfold firstDifference projection
  split
  next h =>
    obtain ⟨i, hi⟩ := h
    simp [show innerDigits n u.table ≠ innerDigits n v.table from
      fun he ↦ hi (congrFun he i)]
  next h =>
    have ht : innerDigits n u.table = innerDigits n v.table :=
      funext fun i ↦ not_ne_iff.mp fun ne ↦ h ⟨i, ne⟩
    split
    next g =>
      obtain ⟨i, hi⟩ := g
      simp [show u.source ≠ v.source from fun he ↦ hi (congrFun he i)]
    next g =>
      have hs : u.source = v.source := funext fun i ↦ not_ne_iff.mp fun ne ↦ g ⟨i, ne⟩
      simp [ht, hs]

/-- Keep the index of the first reported difference in a finite family. -/
def SuccessorTree.firstIndexed {m : ℕ} {α : Type} (f : Fin m → Option α) : Option (Fin m × α) :=
  (List.finRange m).findSome? fun i ↦ (f i).map (i, ·)

private theorem firstIndexed_eq_none {m : ℕ} {α : Type} {f : Fin m → Option α} :
    SuccessorTree.firstIndexed f = none ↔ ∀ i, f i = none := by
  simp [SuccessorTree.firstIndexed, List.findSome?_eq_none_iff]

private theorem of_firstIndexed_eq_some {m : ℕ} {α : Type} {f : Fin m → Option α}
    {i : Fin m} {a : α} (h : SuccessorTree.firstIndexed f = some (i, a)) : f i = some a := by
  obtain ⟨_, j, _, _, hj, _⟩ := List.findSome?_eq_some_iff.mp h
  obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.mp hj
  cases he
  exact hb

/-- The data below one child of the parent fold of shape `p`. The successor
has shape `n` and tables of size `2^r`. Each of the `2d_A` distinct points
has its own tree of batching challenges. -/
structure SuccessorTree (q : ℕ) [Fact (Nat.Prime q)] (p n : Shape) (E : Type) (r s : ℕ) where
  /-- Public commitment fixed before the row challenges. -/
  commitment : SourceCommitment q n
  /-- Evaluation points used for quotient-lift interpolation. -/
  point : Fin (2 * 2 ^ p.a) ↪ E
  /-- Binary batching trees, indexed by evaluation point. -/
  tree : Fin (2 * 2 ^ p.a) → VecTree (fun _ : Fin s ↦ E) (fun _ ↦ 2)
  /-- An independently supplied successor opening at each batching leaf. -/
  leaf : Fin (2 * 2 ^ p.a) → Cube s → WeakOpening q n r

namespace SuccessorTree

variable (T : SuccessorTree q p n E r s)

/-- The first point and the all-zero path give a reference without a choice
of elements from a set. -/
def reference : WeakOpening q n r := T.leaf 0 0

/-- A point, the binary index of a batching path and the slice or block
selected by the pairwise comparison. -/
abbrev Mismatch (p n : Shape) (s : ℕ) :=
  Fin (2 * 2 ^ p.a) × Fin (2 ^ s) × (Fin n.slices ⊕ Fin n.blocks.val)

/-- Compare only within this child in point and path order. The slice check
still applies if two representations decode to the same table. -/
def mismatch : Option (Mismatch p n s) :=
  firstIndexed fun i ↦ firstIndexed fun j : Fin (2 ^ s) ↦
    T.reference.firstDifference (T.leaf i (finFunctionFinEquiv.symm j))

/-- Agreement concerns the entire source, even when the decoder identifies
different grids. -/
theorem mismatch_eq_none :
    T.mismatch = none ↔ ∀ i path, T.reference.projection = (T.leaf i path).projection := by
  simp only [mismatch, firstIndexed_eq_none, WeakOpening.firstDifference_eq_none]
  exact ⟨fun h i path ↦ by simpa using h i (finFunctionFinEquiv path),
    fun h i j ↦ h i _⟩

/-- Source certificates at the common commitment, with radii that cover
every reference pair. The two profiles can have different certified bounds. -/
def Covered (ηA ηB : ℕ) : Prop :=
  ∀ i path, ∃ d d' κ κ' β β',
    T.reference.Certified T.commitment d κ β ∧
    (T.leaf i path).Certified T.commitment d' κ' β' ∧
    κ' * β + κ * β' ≤ ηA ∧ d.size / 2 + d'.size / 2 - 1 ≤ ηB

/-- Check the indicated slice or block using this child's public commitment. -/
def Conflict (ηA ηB : ℕ) (m : Mismatch p n s) : Prop :=
  T.reference.SourceConflict (T.leaf m.1 (finFunctionFinEquiv.symm m.2.1))
    T.commitment ηA ηB m.2.2

/-- A reported disagreement satisfies the matrix check of Corollary 10.25.
This step needs no assumption about parent rows or sibling challenges. -/
theorem conflict_of_mismatch (hc : T.Covered ηA ηB) {m : Mismatch p n s}
    (h : T.mismatch = some m) : T.Conflict ηA ηB m := by
  rcases m with ⟨i, j, loc⟩
  obtain ⟨_, _, _, _, _, _, hu, hv, ha, hb⟩ := hc i (finFunctionFinEquiv.symm j)
  have he := of_firstIndexed_eq_some (of_firstIndexed_eq_some h)
  have hs := hu.compare hv ha hb
  rw [he] at hs
  exact hs

variable [Field E] {b : Base} {φ : ZMod q →+* E}

/-- Each leaf satisfies the combined input relation on its own decoded table.
The batching siblings must be distinct at every prefix. -/
structure Checks (P : Plan q p E k s) (φ : ZMod q →+* E) (b : Base)
    (decode : Decoder q n k) : Prop where
  /-- Distinct siblings permit interpolation at each evaluation point. -/
  distinct : ∀ i, (T.tree i).IsStructured (fun _ ch ↦ Function.Injective ch)
  /-- The combined relation uses the actual row and path at this leaf. -/
  input : ∀ i path,
    let z := batch (P.rows φ (T.point i)) ((T.tree i).leaf path)
    ((), φ ∘ (T.leaf i path).tableOf decode) ∈ combinedInput z.weight ∅ z.target b

/-- Recover the fixed-table premise of the one-fold theorem. Neither the
decoder nor the source gadget needs to be injective. -/
theorem certified {P : Plan q p E k s} {decode : Decoder q n k}
    (h : T.Checks P φ b decode) (hm : T.mismatch = none) :
    P.Certified φ b (T.reference.tableOf decode) := by
  classical
  refine ⟨Finset.univ.image T.point, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ T.point.injective, Finset.card_univ, Fintype.card_fin]
  intro a ha
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  refine ⟨T.tree i, h.distinct i, fun path ↦ ?_⟩
  have hs : T.reference.source = (T.leaf i path).source :=
    congrArg Prod.fst (T.mismatch_eq_none.mp hm i path)
  have hw : T.reference.tableOf decode = (T.leaf i path).tableOf decode := by
    unfold WeakOpening.tableOf
    rw [hs]
  rw [hw]
  exact h.input i path

end SuccessorTree

/-- Sibling choices and the data under each folding challenge. The parent
tables are computed from the successor openings. -/
structure Descendants (q : ℕ) [Fact (Nat.Prime q)] (p n : Shape) (E : Type) (r s : ℕ) where
  /-- Challenge vectors after the child given by the public instance. -/
  rest : Fin p.blocks.val → Fin p.blocks.val → Native q p.a
  /-- Index of the child subtracted for this block. -/
  left : Fin p.blocks.val → Fin (p.blocks.val + 1)
  /-- Index of the other child in the sibling pair. -/
  right : Fin p.blocks.val → Fin (p.blocks.val + 1)
  /-- Each child has its own successor commitment, points and batching trees. -/
  branch : Fin (p.blocks.val + 1) → SuccessorTree q p n E r s

namespace Descendants

open PathMatrix

variable (D : Descendants q p n E r s)

/-- Choose one reference per child. The decoder is fixed across the fold. -/
def fork (decode : Decoder q n k) : Fork q p k where
  rest := D.rest
  left := D.left
  right := D.right
  table t := (D.branch t).reference.tableOf decode

/-- Locate the child, point, path and source coordinate of the first mismatch. -/
def mismatch : Option (Fin (p.blocks.val + 1) × SuccessorTree.Mismatch p n s) :=
  SuccessorTree.firstIndexed fun t ↦ (D.branch t).mismatch

/-- Each branch compares with its own reference. No equality is required
between leaves under different folding challenges. -/
theorem mismatch_eq_none :
    D.mismatch = none ↔ ∀ t, (D.branch t).mismatch = none :=
  firstIndexed_eq_none

/-- The successor checks precede the parent extraction. The left error names
a successor disagreement and the right error a carried path in the parent. -/
def backward (decode : Decoder q n k) (x : Instance q p) :
    Except ((Fin (p.blocks.val + 1) × SuccessorTree.Mismatch p n s) ⊕ Fork.Path p)
      (WeakOpening q p k) :=
  match D.mismatch with
  | some m => .error (.inl m)
  | none =>
    match (D.fork decode).backward x with
    | .error loc => .error (.inr loc)
    | .ok u => .ok u

variable [Field E] {b : Base} {φ : ZMod q →+* E} {κ : ℕ}

/-- The consistency step of Theorem 10.40 followed by the one-fold step of
Theorem 10.31. Source certificates justify a successor conflict. Otherwise,
the leaf relations give one certified table per child for parent extraction. -/
theorem backward_binding (P : Plan q p E k s) (decode : Decoder q n k)
    (hs : (D.fork decode).Siblings P.inst κ)
    (hc : ∀ t, (D.branch t).Covered ηA ηB)
    (hv : ∀ t, (D.branch t).Checks ((D.fork decode).childPlan P t) φ b decode) :
    match D.backward decode P.inst with
    | .ok u => u.Valid P.inst P.opening φ b κ
    | .error (.inl (t, m)) => (D.branch t).Conflict ηA ηB m
    | .error (.inr loc) => ModuleSIS.relation _ (short p (fun _ ↦ b.size - 1) loc.tag)
        (matrix P.inst loc.tag) ((D.fork decode).difference loc) = true := by
  unfold backward
  cases hm : D.mismatch with
  | some m =>
    obtain ⟨t, loc⟩ := m
    exact (D.branch t).conflict_of_mismatch (hc t) (of_firstIndexed_eq_some hm)
  | none =>
    have h := (D.fork decode).backward_binding_of_trees P hs fun t ↦
      (D.branch t).certified (hv t) (D.mismatch_eq_none.mp hm t)
    cases he : (D.fork decode).backward P.inst <;> rw [he] at h <;> exact h

end Descendants

end Akita.TraceFold
