/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
module

public import ArkLib.Commitments.Functional.Akita.TraceDigits
public import ArkLib.Data.Lattices.CyclotomicRing.Inverse

/-!
# Backward extraction from exact evaluation-trace branches

The fork supplies one pair of children for each source block. They agree away from
that block and differ there by a unit. The pairs need not have a common child.
The first child fixes the instance, and every child has its own successor table.

* `Fork.extract_valid` proves the weak opening equations when the raw inputs agree.
  Subtracting the sibling equations cancels all other blocks. Multiplying the
  extracted block by its unit recovers the response difference, so (78) gives
  the coefficient bound of Definition 10.22.
* `Fork.backward_spec` also handles disagreement. Two different inputs to one
  outer slice or the opening matrix have the same public image. The statement
  stops at this binding alternative, before any reduction to a hardness assumption.

This is the exact-branch step of Corollary 10.32 for one group and one claim.
One alphabet covers the entire table, including the quotients. The bounds use
centered residues. Identifying these with unreduced integer values needs separate
bounds against wraparound. Authentication, the recursive extractor and uniqueness
across two invocations of Theorem 10.31 remain separate obligations.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M.,
  Liu, F., Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based
  Polynomial Commitment Scheme*][DBKVBGLZT26], §10, Definition 10.22 and Corollary 10.32.

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

namespace Akita.TraceFold

open ArkLib.Lattices ArkLib.Lattices.CyclotomicModulus
open VanishingCheck.DigitRange
open VanishingCheck.DigitRange.Fusion (Cube)

variable {q : ℕ} [Fact (Nat.Prime q)] {k : ℕ} {p : Shape} {E : Type} [Field E]

/-- The sibling indices can vary with the block. The distinguished child at zero
supplies the carried digits, but need not occur in every pair. -/
structure Fork (q : ℕ) [Fact (Nat.Prime q)] (p : Shape) (k : ℕ) where
  /-- The first challenge vector belongs to the given instance. These are the others. -/
  rest : Fin p.blocks.val → Fin p.blocks.val → Native q p.a
  /-- One fixed digit table per child. -/
  table : Fin (p.blocks.val + 1) → Cube k → ZMod q
  /-- Child subtracted at each coordinate. -/
  left : Fin p.blocks.val → Fin (p.blocks.val + 1)
  /-- Child from which to subtract. -/
  right : Fin p.blocks.val → Fin (p.blocks.val + 1)

/-- A candidate weak opening. Only the inner-image and partial digits of `table`
are used. Its response and quotient entries do not constrain this opening. -/
structure WeakOpening (q : ℕ) [Fact (Nat.Prime q)] (p : Shape) (k : ℕ) where
  /-- Source block before applying the source gadget. -/
  source : Fin p.blocks.val → Fin p.mA → Native q p.a
  /-- Unit that scales the source in the shortness certificate. -/
  factor : Fin p.blocks.val → Native q p.a
  /-- A table carrying the opening and inner digits in the original layout. -/
  table : Cube k → ZMod q

/-- The coefficient-bound specialization of Definition 10.22. The input instance
provides the matrices, payloads and position weights. No challenge vector or
bound on the unscaled source occurs in this predicate. -/
structure WeakOpening.Valid (u : WeakOpening q p k) (x : Instance q p) (o : Opening q p E)
    (φ : ZMod q →+* E) (b : Base) (κ : ℕ) : Prop where
  /-- Each scaling factor is invertible in the full ring. -/
  unit : ∀ i, IsUnit (u.factor i)
  /-- The schedule's challenge-difference bound. -/
  small : ∀ i, Rq.l1Norm (powTwoCyclotomic p.a) (u.factor i) ≤ κ
  /-- The certified bound applies to the scaled source, block by block. -/
  short : ∀ i, vecLInftyNorm (powTwoCyclotomic p.a)
    (scalarVecMul (u.factor i) (u.source i)) ≤ differenceBound b p.response
  /-- Inner consistency for the recovered source. -/
  inner : ∀ i r, matVecMul x.A (u.source i) r = read (innerRead p r i) u.table
  /-- Every outer slice opens its public payload. -/
  outer : ∀ s, matVecMul x.B (innerDigits p u.table s) = x.outer s
  /-- The partials open the shared payload. -/
  opening : matVecMul x.D (partialDigits p u.table) = x.opening
  /-- Evaluation at each source position yields the corresponding partial. -/
  evaluation : ∀ i, dot x.position (matVecMul (sourceMap p q) (u.source i)) =
    read (partialRead p i) u.table
  /-- The scalar row uses the same partials. -/
  scalar : o.Holds φ u.table
  /-- The common range check covers all inner digits. -/
  innerRange : ∀ s, InAlphabet b (innerDigits p u.table s)
  /-- The common range check covers all partial digits. -/
  partialRange : InAlphabet b (partialDigits p u.table)

namespace Fork

variable (f : Fork q p k) (x : Instance q p)

/-- Vary only the folding challenges. All other public data are shared. -/
def child (t : Fin (p.blocks.val + 1)) : Instance q p :=
  { x with challenge :=
      Fin.cons (α := fun _ ↦ Fin p.blocks.val → Native q p.a) x.challenge f.rest t }

/-- The coordinate that changes determines the scaling factor. -/
def factor (i : Fin p.blocks.val) : Native q p.a :=
  (f.child x (f.right i)).challenge i - (f.child x (f.left i)).challenge i

/-- The coordinate-wise part of Definition 10.30, with the schedule's unit and
norm conditions stated on the actual differences. -/
structure Siblings (κ : ℕ) : Prop where
  /-- Other coordinates agree within the selected pair. -/
  agree : ∀ i j, j ≠ i →
    (f.child x (f.right i)).challenge j = (f.child x (f.left i)).challenge j
  /-- Nonzero alone does not suffice in a cyclotomic quotient. -/
  unit : ∀ i, IsUnit (f.factor x i)
  /-- Centered coefficient mass of the difference. -/
  small : ∀ i, Rq.l1Norm (powTwoCyclotomic p.a) (f.factor x i) ≤ κ

/-- Exact ring and scalar equations and the common digit check for each child.
Corollary 10.32 asks for the full relation at every child. Once paths agree,
the scalar equation of the first child suffices to assemble the opening. -/
structure Exact (o : Opening q p E) (φ : ZMod q →+* E) (b : Base) : Prop where
  /-- All four native ring families hold. -/
  rows : ∀ t, (f.child x t).Holds (f.table t)
  /-- Every child satisfies the scalar opening. -/
  scalar : ∀ t, o.Holds φ (f.table t)
  /-- All table entries satisfy the common range check. -/
  digits : ∀ t a, Balanced b (f.table t a)

/-- Equality concerns the inputs to B and D. The response and quotient segments
of different children can be unrelated. -/
structure Agree : Prop where
  /-- Raw inputs to each slice of the outer commitment. -/
  outer : ∀ t, innerDigits p (f.table t) = innerDigits p (f.table 0)
  /-- Raw input to the shared opening commitment. -/
  opening : ∀ t, partialDigits p (f.table t) = partialDigits p (f.table 0)

/-- Right response minus left response, in the full ring. -/
def delta (i : Fin p.blocks.val) : Fin p.mA → Native q p.a :=
  response p (f.table (f.right i)) - response p (f.table (f.left i))

/-- Compute the candidate using the cyclotomic extended Euclidean algorithm.
Correctness requires the sibling differences to be units. -/
def extract : WeakOpening q p k where
  table := f.table 0
  factor := f.factor x
  source i := scalarVecMul (Rq.inv (powTwoCyclotomic p.a) (f.factor x i)) (f.delta i)

variable {f x} {κ : ℕ} {o : Opening q p E} {φ : ZMod q →+* E} {b : Base}

/-- Only the unit field of the sibling certificate is needed to cancel the inverse.
The three cancellation lemmas take the same certificates as `extract_valid`. -/
theorem scaled_source (hs : f.Siblings x κ) (i : Fin p.blocks.val) :
    scalarVecMul (f.factor x i) ((f.extract x).source i) = f.delta i := by
  funext j
  simp only [extract, scalarVecMul_apply, ← mul_assoc, Rq.mul_inv_cancel _ (hs.unit i), one_mul]

private theorem dot_difference {R : Type} [CommRing R] {n : ℕ}
    (a b y : Fin n → R) (i : Fin n) (h : ∀ j, j ≠ i → a j = b j) :
    dot a y - dot b y = (a i - b i) * y i := by
  rw [dot_eq_sum, dot_eq_sum, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ _), sub_mul]
  exact fun j _ hj ↦ by rw [h j hj, sub_self]

/-- Subtracting the two inner equations cancels all other blocks. -/
theorem inner_delta (hs : f.Siblings x κ) (he : f.Exact x o φ b) (ha : f.Agree)
    (i : Fin p.blocks.val) (r : Fin p.nA.val) :
    matVecMul x.A (f.delta i) r = f.factor x i * read (innerRead p r i) (f.table 0) := by
  have row (t) : matVecMul x.A (response p (f.table t)) r =
      dot (f.child x t).challenge (fun j ↦ read (innerRead p r j) (f.table 0)) := by
    have h := (he.rows t).inner r
    simp only [fun j ↦ inner_eq (ha.outer t) r j] at h
    exact h.symm
  rw [delta, matVecMul_sub, Pi.sub_apply, row, row]
  exact dot_difference _ _ _ i (hs.agree i)

/-- The evaluation equation uses the same factor as the inner rows. -/
theorem evaluation_delta (hs : f.Siblings x κ) (he : f.Exact x o φ b) (ha : f.Agree)
    (i : Fin p.blocks.val) :
    dot x.position (matVecMul (sourceMap p q) (f.delta i)) =
      f.factor x i * read (partialRead p i) (f.table 0) := by
  have row (t) : dot x.position (matVecMul (sourceMap p q) (response p (f.table t))) =
      dot (f.child x t).challenge (fun j ↦ read (partialRead p j) (f.table 0)) := by
    have h := (he.rows t).evaluation
    simp only [fun j ↦ partial_eq (ha.opening t) j] at h
    exact h.symm
  rw [delta, matVecMul_sub, dot_sub, row, row]
  exact dot_difference _ _ _ i (hs.agree i)

/-- Exact siblings with common opening paths give a weak opening of the incoming
instance. The response bound follows from the alphabet in each of the two children. -/
theorem extract_valid (hs : f.Siblings x κ) (he : f.Exact x o φ b) (ha : f.Agree) :
    (f.extract x).Valid x o φ b κ := by
  refine ⟨hs.unit, hs.small, ?_, ?_, (he.rows 0).outer, (he.rows 0).opening,
    ?_, he.scalar 0, innerDigits_mem p (he.digits 0), partialDigits_mem p (he.digits 0)⟩
  · intro i
    rw [show (f.extract x).factor = f.factor x from rfl, scaled_source hs]
    exact response_sub_le p (he.digits _) (he.digits _)
  · intro i r
    apply (hs.unit i).mul_right_inj.mp
    have h := inner_delta hs he ha i r
    rw [← scaled_source hs, matVecMul_scalarVecMul, scalarVecMul_apply] at h
    exact h
  · intro i
    apply (hs.unit i).mul_right_inj.mp
    have h := evaluation_delta hs he ha i
    rw [← scaled_source hs, matVecMul_scalarVecMul, dot_scalarVecMul] at h
    exact h

end Fork

/-- Two distinct, alphabet-certified inputs open the same public payload. The
distance bound is for the raw digits in the matrix's own ring dimension. -/
structure PathConflict {e n m : ℕ} (b : Base) (M : PolyMatrix (Native q e) n m)
    (y : Fin n → Native q e) (u v : Fin m → Native q e) : Prop where
  /-- The two inputs differ before digit recomposition. -/
  different : u ≠ v
  /-- The first input opens the payload. -/
  first : matVecMul M u = y
  /-- The second input opens the same payload. -/
  second : matVecMul M v = y
  /-- All coefficients of the first input are digits. -/
  firstRange : InAlphabet b u
  /-- All coefficients of the second input are digits. -/
  secondRange : InAlphabet b v

/-- The two openings differ by at most one alphabet width minus one. -/
theorem PathConflict.distance_le {e n m : ℕ} {b : Base} {M : PolyMatrix (Native q e) n m}
    {y : Fin n → Native q e} {u v : Fin m → Native q e} (h : PathConflict b M y u v) :
    vecLInftyNorm (powTwoCyclotomic e) (u - v) ≤ b.size - 1 :=
  h.firstRange.sub_le h.secondRange

namespace Fork

variable (f : Fork q p k) (x : Instance q p)

/-- Location of a raw input to be compared with the first child. -/
inductive Path (p : Shape) where
  /-- The input to one outer slice. -/
  | outer (child : Fin (p.blocks.val + 1)) (slice : Fin p.slices)
  /-- The input to the opening matrix. -/
  | opening (child : Fin (p.blocks.val + 1))
  deriving Repr

/-- The indicated child and the first child open the same payload differently. -/
def Conflict (b : Base) : Path p → Prop
  | .outer t s => PathConflict b x.B (x.outer s) (innerDigits p (f.table t) s)
      (innerDigits p (f.table 0) s)
  | .opening t => PathConflict b x.D x.opening (partialDigits p (f.table t))
      (partialDigits p (f.table 0))

/-- Compare raw digits at a single path, before recomposition. -/
def differs : Path p → Bool
  | .outer t s => decide (innerDigits p (f.table t) s ≠ innerDigits p (f.table 0) s)
  | .opening t => decide (partialDigits p (f.table t) ≠ partialDigits p (f.table 0))

/-- Find the first carried input that disagrees with the first child. The response
and quotient segments are allowed to change. -/
def mismatch : Option (Path p) :=
  let paths := (List.finRange (p.blocks.val + 1)).flatMap fun t ↦
    Path.opening t :: (List.finRange p.slices).map (Path.outer t)
  paths.find? f.differs

/-- The search covers the opening matrix and every outer slice in each child. -/
theorem mismatch_eq_none : f.mismatch = none ↔ f.Agree := by
  simp only [mismatch, List.find?_eq_none]
  constructor
  · intro h
    constructor
    · intro t
      funext s
      simpa [differs] using h (.outer t s)
        (List.mem_flatMap.mpr ⟨t, List.mem_finRange _, List.mem_cons_of_mem _ <|
          List.mem_map.mpr ⟨s, List.mem_finRange _, rfl⟩⟩)
    · intro t
      simpa [differs] using h (.opening t)
        (List.mem_flatMap.mpr ⟨t, List.mem_finRange _, List.mem_cons_self⟩)
  · rintro h (⟨t, s⟩ | ⟨t⟩) _
    · simp [differs, h.outer t]
    · simp [differs, h.opening t]

/-- Return the location of a disagreement or reconstruct the source. The caller
supplies exact branches and checks sibling admissibility separately. -/
def backward : Except (Path p) (WeakOpening q p k) :=
  match f.mismatch with
  | some loc => .error loc
  | none => .ok (f.extract x)

variable {f x} {κ : ℕ} {o : Opening q p E} {φ : ZMod q →+* E} {b : Base}

/-- The reported location specifies both raw inputs and their shared public payload. -/
theorem conflict_of_mismatch (he : f.Exact x o φ b) {loc : Path p}
    (h : f.mismatch = some loc) : f.Conflict x b loc := by
  have hd : f.differs loc = true := List.find?_some h
  cases loc with
  | outer t s =>
    exact ⟨of_decide_eq_true hd, (he.rows t).outer s, (he.rows 0).outer s,
      innerDigits_mem p (he.digits t) s, innerDigits_mem p (he.digits 0) s⟩
  | opening t =>
    exact ⟨of_decide_eq_true hd, (he.rows t).opening, (he.rows 0).opening,
      partialDigits_mem p (he.digits t), partialDigits_mem p (he.digits 0)⟩

/-- The two outcomes of the backward step for one uncompressed evaluation-trace
group and one claim. No injectivity assumption on the commitment matrices is needed. -/
theorem backward_spec (hs : f.Siblings x κ) (he : f.Exact x o φ b) :
    match f.backward x with
    | .ok u => u.Valid x o φ b κ
    | .error loc => f.Conflict x b loc := by
  unfold backward
  cases h : f.mismatch with
  | none => exact extract_valid hs he (f.mismatch_eq_none.mp h)
  | some loc => exact conflict_of_mismatch he h

end Fork

end Akita.TraceFold
