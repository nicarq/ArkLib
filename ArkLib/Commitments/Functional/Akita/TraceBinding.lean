/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
module

public import ArkLib.Commitments.Functional.Akita.TraceTrees
public import ArkLib.Data.Lattices.CyclotomicRing.SharedSetup

/-!
# Binding of the two carried paths in an evaluation-trace fold

The uncompressed fold uses one matrix B across all outer slices and one matrix D
for the partial evaluations. A path identifies a particular input. Its matrix tag
forgets the child and slice so that B appears only once in the shared setup bound.

* `Fork.backward_binding` and `Fork.backward_binding_of_trees` retain the valid
  weak opening on success. On disagreement, the difference of the reported inputs
  satisfies `ModuleSIS.relation` for its matrix, with the centered coefficient bound
  from the common alphabet. No assumption about the distribution of the matrices
  is needed for this step.
* `Fork.pr_disagreement_le` samples the two matrices as overlapping prefixes of
  one uniform setup. The probability of a disagreement with exact branches is at
  most the sum of two ordinary game advantages. The inequality can be strict
  because the matrix game does not check the other branch equations.

The statements cover the two uncompressed digit paths. They do not authenticate
successor tables, compare independently extracted sources or bound running time.
The two inputs share one alphabet. The bound is on centered residues and can
be vacuous if the radius is at least half the modulus.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M.,
  Liu, F., Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based
  Polynomial Commitment Scheme*][DBKVBGLZT26], Lemmas 4.3 and 10.20,
  Theorem 10.31 and Corollary 10.32.

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

namespace Akita.TraceFold

open ArkLib.Lattices ArkLib.Lattices.CyclotomicModulus
open VanishingCheck.DigitRange

variable {q : ℕ} [Fact (Nat.Prime q)] {p : Shape} {k : ℕ} {b : Base}
variable {E : Type} [Field E] {φ : ZMod q →+* E} {κ : ℕ}

/-- The two matrix roles in the uncompressed digit paths. -/
inductive PathMatrix where
  /-- B is shared by every outer slice. -/
  | outer
  /-- D covers the entire opening input. -/
  | opening
  deriving DecidableEq, Fintype, Repr

namespace PathMatrix

variable (p : Shape)

/-- The two matrices can live in different cyclotomic rings. -/
def exponent : PathMatrix → ℕ
  | .outer => p.b
  | .opening => p.d

/-- Number of ring elements in the public image of one matrix application. -/
def rows : PathMatrix → ℕ
  | .outer => p.nB.val
  | .opening => p.nD.val

/-- The outer width is the padded width of one slice. -/
def cols : PathMatrix → ℕ
  | .outer => p.mB
  | .opening => p.mD

/-- Select a public matrix without stacking repeated copies of B. -/
def matrix {p : Shape} (x : Instance q p) :
    (i : PathMatrix) → PolyMatrix (Native q (exponent p i)) (rows p i) (cols p i)
  | .outer => x.B
  | .opening => x.D

/-- The centered coefficient test in the selected ring. -/
def short (radius : PathMatrix → ℕ) (i : PathMatrix)
    (z : Fin (cols p i) → Native q (exponent p i)) : Bool :=
  decide (vecLInftyNorm (powTwoCyclotomic (exponent p i)) z ≤ radius i)

end PathMatrix

open PathMatrix

/-- The matrix for one role reads the setup prefix specified by (35). -/
def Instance.UsesPrefix {N : ℕ} (x : Instance q p)
    (fit : ∀ i, rows p i * cols p i * 2 ^ exponent p i ≤ N)
    (s : Fin N → ZMod q) (i : PathMatrix) : Prop :=
  matrix x i = (SharedSetup.Prefix.view (exponent p) (rows p) (cols p) fit i s).1

private theorem relation_of_pathConflict {e n m η : ℕ} {M : PolyMatrix (Native q e) n m}
    {y : Fin n → Native q e} {u v : Fin m → Native q e}
    (h : PathConflict b M y u v) (hη : b.size - 1 ≤ η) :
    ModuleSIS.relation (powTwoCyclotomic e)
      (fun z ↦ decide (vecLInftyNorm (powTwoCyclotomic e) z ≤ η)) M (u - v) = true := by
  have hz : matVecMul M (u - v) = 0 := by
    rw [matVecMul_sub, h.first, h.second, sub_self]
  simp only [ModuleSIS.relation, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨sub_ne_zero.mpr h.different, h.distance_le.trans hη⟩, hz⟩

namespace Fork

/-- The child and slice locate the two inputs, but do not change the matrix. -/
def Path.tag : Path p → PathMatrix
  | .outer .. => .outer
  | .opening .. => .opening

/-- Difference of the two raw inputs at the reported location, in the same
order as the two equations in `PathConflict`. -/
def difference (f : Fork q p k) :
    (loc : Path p) → Fin (cols p loc.tag) → Native q (exponent p loc.tag)
  | .outer t s => innerDigits p (f.table t) s - innerDigits p (f.table 0) s
  | .opening t => partialDigits p (f.table t) - partialDigits p (f.table 0)

variable {f : Fork q p k} {x : Instance q p} {o : Opening q p E} {loc : Path p}

/-- The uncompressed case of Lemma 4.3 for the path already located by the
fold. The chosen radius must cover the diameter of the common alphabet. -/
theorem Conflict.moduleSIS (h : f.Conflict x b loc) {radius : PathMatrix → ℕ}
    (hr : b.size - 1 ≤ radius loc.tag) :
    ModuleSIS.relation _ (short p radius loc.tag) (matrix x loc.tag) (f.difference loc) =
      true := by
  cases loc with
  | outer t s => exact relation_of_pathConflict h hr
  | opening t => exact relation_of_pathConflict h hr

/-- The coefficient case of Corollary 10.32 for one group, one claim and no
compression. Both paths use the diameter of the branch alphabet. -/
theorem backward_binding (hs : f.Siblings x κ) (he : f.Exact x o φ b) :
    match f.backward x with
    | .ok u => u.Valid x o φ b κ
    | .error l => ModuleSIS.relation _ (short p (fun _ ↦ b.size - 1) l.tag)
        (matrix x l.tag) (f.difference l) = true := by
  have h := backward_spec hs he
  cases heq : f.backward x <;> rw [heq] at h
  case ok => exact h
  case error => exact Conflict.moduleSIS h le_rfl

open SharedSetup OracleComp
open scoped ENNReal Rq

/-- The same conclusion when interpolation supplies the exact branches. True
combined inputs on one table per child are required at all batching leaves. -/
theorem backward_binding_of_trees (f : Fork q p k) {s : ℕ} (P : Plan q p E k s)
    (hs : f.Siblings P.inst κ)
    (h : ∀ t, (f.childPlan P t).Certified φ b (f.table t)) :
    match f.backward P.inst with
    | .ok u => u.Valid P.inst P.opening φ b κ
    | .error l => ModuleSIS.relation _ (short p (fun _ ↦ b.size - 1) l.tag)
        (matrix P.inst l.tag) (f.difference l) = true :=
  backward_binding hs (f.exact_of_trees P φ h)

/-- Project the location reported by the path check into the existing shared
setup experiment. Agreeing paths carry no tag. -/
def report (f : Fork q p k) : Output (ZMod q) (exponent p) (cols p) :=
  f.mismatch.map fun loc ↦ ⟨loc.tag, f.difference loc⟩

variable {N : ℕ} (fit : ∀ i, rows p i * cols p i * 2 ^ exponent p i ≤ N)
variable (radius : PathMatrix → ℕ)

/-- The existing shared setup check keeps the reported tag. Only the exact
branch relation is needed on this side of the backward step. -/
theorem successTag_report {s : Fin N → ZMod q} {f : Fork q p k} {x : Instance q p}
    {o : Opening q p E} {loc : Path p}
    (hx : x.UsesPrefix fit s loc.tag) (he : f.Exact x o φ b) (hm : f.mismatch = some loc)
    (hr : b.size - 1 ≤ radius loc.tag) :
    successTag (α := exponent p) (Prefix.view (exponent p) (rows p) (cols p) fit)
      (short p radius) s f.report = some loc.tag := by
  have h := (conflict_of_mismatch he hm).moduleSIS hr
  unfold Instance.UsesPrefix at hx
  rw [hx] at h
  simp [report, hm, successTag, h]

variable (run : (Fin N → ZMod q) → ProbComp (Fork q p k))

/-- Keep the sampled setup together with the fork chosen after seeing it. -/
def sample : ProbComp ((Fin N → ZMod q) × Fork q p k) := do
  let s ← $ᵗ (Fin N → ZMod q)
  return (s, ← run s)

/-- Equation (168) for the probability of disagreement on exact branches.
The shape, table size, field map and radii are fixed. The public instance,
opening and alphabet may depend on the setup. Both matrices must use that setup.
The event does not require admissible siblings. Disagreement alone selects a
path once the branches are exact. -/
theorem pr_disagreement_le (φ : ZMod q →+* E) :
    Pr{let z ← sample run}[¬z.2.Agree ∧ ∃ x o b, z.2.Exact x o φ b ∧
        (∀ i, x.UsesPrefix fit z.1 i) ∧ (∀ i, b.size - 1 ≤ radius i)] ≤
      ∑ i, ModuleSIS.advantage _ (rows p i) (cols p i) (short p radius i)
        (solver (α := exponent p) (Prefix.view (exponent p) (rows p) (cols p) fit)
          (fun s ↦ report <$> run s) i) := by
  rw [← SharedSetup.advantage_eq_sum]
  unfold advantage
  have h : (do
      let z ← sample run
      return successTag (α := exponent p) (Prefix.view (exponent p) (rows p) (cols p) fit)
        (short p radius) z.1 z.2.report) = experiment
        (α := exponent p) (Prefix.view (exponent p) (rows p) (cols p) fit)
        (short p radius) (fun s ↦ report <$> run s) := by
    simp only [sample, experiment, bind_assoc, bind_map_left, pure_bind]
  rw [← h]
  simp only [prEvent_norm]
  apply prEvent_mono
  rintro ⟨s, f⟩ ⟨ha, x, o, b, he, hx, hr⟩
  cases hm : f.mismatch with
  | none => exact (ha (f.mismatch_eq_none.mp hm)).elim
  | some loc => simp [successTag_report fit radius (hx loc.tag) he hm (hr loc.tag)]

end Fork

end Akita.TraceFold
