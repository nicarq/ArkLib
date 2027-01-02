/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
module

public import ArkLib.Commitments.Functional.Akita.TraceBinding
public import ArkLib.Data.Lattices.CyclotomicRing.NormBounds.MicciancioYoung

/-!
# Source uniqueness for a fixed evaluation-trace shape

Two successful backward steps can have different evaluation points, claimed
values, opening matrices and opening payloads. The shape and source commitment are
common. At depth zero the source projection consists of the source blocks and the
inner digits in their padded slices. In particular the unit factors that
certify the blocks are outside the projection.

* `WeakOpening.Certified.compare` checks the first differing outer slice or,
  when the slices agree, the first differing block. It needs only the source
  equations and bounds. The factors and certified alphabets can differ.
* `WeakOpening.Certified.source_eq_iff` characterizes equality by the absence
  of a matrix conflict on this pair, without any injectivity hypothesis.
* `Fork.backward_source_eq_iff` applies the comparison to two successful runs
  of the backward step. Each run supplies its own exact branches.

This is the coefficient case of Corollary 10.25 for one group and one claim
without compression. We fix the whole shape, including the response encoding,
but the two tables can have different numbers of variables. We do not compare
against a registered setup reference or prove a probability bound. Bounds on
centered coefficients can be vacuous at or above half the modulus.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M.,
  Liu, F., Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based
  Polynomial Commitment Scheme*][DBKVBGLZT26], Definition 10.22,
  Corollary 10.25 and Theorem 10.31.

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

namespace Akita.TraceFold

open ArkLib.Lattices ArkLib.Lattices.CyclotomicModulus
open VanishingCheck.DigitRange

variable {q k k' : ℕ} [Fact (Nat.Prime q)] {p : Shape}
variable {x y : Instance q p} {u : WeakOpening q p k} {v : WeakOpening q p k'}
variable {E E' : Type} [Field E] [Field E'] {o : Opening q p E} {o' : Opening q p E'}
variable {φ : ZMod q →+* E} {ψ : ZMod q →+* E'} {b b' : Base} {κ κ' : ℕ}

/-- The public input in (178) for a fixed shape. We record the matrix views
explicitly since the two fold instances can carry different public data. -/
structure SourceCommitment (q : ℕ) [Fact (Nat.Prime q)] (p : Shape) where
  /-- Inner matrix on a source block. -/
  A : PolyMatrix (Native q p.a) p.nA.val p.mA
  /-- Outer matrix shared by the slices. -/
  B : PolyMatrix (Native q p.b) p.nB.val p.mB
  /-- Ordered public images of the slices. -/
  outer : Fin p.slices → Fin p.nB.val → Native q p.b

/-- Forget the evaluation point, challenges and opening path. -/
def Instance.commitment (x : Instance q p) : SourceCommitment q p :=
  ⟨x.A, x.B, x.outer⟩

namespace WeakOpening

variable {c : SourceCommitment q p} {β β' ηA ηB : ℕ}

/-- The source clauses of Definition 10.22. Only the inner digits of the
table are read. No evaluation data or equations for D are needed. -/
structure Certified (u : WeakOpening q p k) (c : SourceCommitment q p)
    (b : Base) (κ β : ℕ) : Prop where
  /-- Each source block has an invertible scale. -/
  unit : ∀ i, IsUnit (u.factor i)
  /-- Coefficient mass of the scale. -/
  small : ∀ i, Rq.l1Norm (powTwoCyclotomic p.a) (u.factor i) ≤ κ
  /-- The bound applies after scaling. -/
  short : ∀ i, vecLInftyNorm (powTwoCyclotomic p.a)
    (scalarVecMul (u.factor i) (u.source i)) ≤ β
  /-- Recomposition of the inner digits recovers the inner image. -/
  inner : ∀ i r, matVecMul c.A (u.source i) r = read (innerRead p r i) u.table
  /-- Every slice has its prescribed image. -/
  outer : ∀ s, matVecMul c.B (innerDigits p u.table s) = c.outer s
  /-- The certified alphabet covers each raw slice. -/
  innerRange : ∀ s, InAlphabet b (innerDigits p u.table s)

/-- Restrict a successful extraction to its source certificate, using (78)
for the response bound. -/
theorem Valid.certified (h : u.Valid x o φ b κ) :
    u.Certified x.commitment b κ (differenceBound b p.response) :=
  ⟨h.unit, h.small, h.short, h.inner, h.outer, h.innerRange⟩

/-- The projection `Src` after Definition 10.22, before decoding the block grid.
At depth zero the raw slices include only inner digits and fixed zero padding. -/
def projection (u : WeakOpening q p k) :
    (Fin p.blocks.val → Fin p.mA → Native q p.a) ×
      (Fin p.slices → Fin p.mB → Native q p.b) :=
  (u.source, innerDigits p u.table)

/-- Compare raw slices before blocks. A left index names a slice and a
right index names a block. The comparison never reads the factors. -/
def firstDifference (u : WeakOpening q p k) (v : WeakOpening q p k') :
    Option (Fin p.slices ⊕ Fin p.blocks.val) :=
  if h : ∃ s, innerDigits p u.table s ≠ innerDigits p v.table s then
    some (.inl (Fin.find _ h))
  else if g : ∃ i, u.source i ≠ v.source i then
    some (.inr (Fin.find _ g))
  else none

/-- Check one location of the supplied pair at the chosen class radii.
B reads raw digits. A reads blocks scaled by both units, in the order
that exposes the two shortness certificates in (164). -/
def SourceConflict (u : WeakOpening q p k) (v : WeakOpening q p k')
    (c : SourceCommitment q p) (ηA ηB : ℕ) : Fin p.slices ⊕ Fin p.blocks.val → Prop
  | .inl s => ModuleSIS.relation (powTwoCyclotomic p.b)
      (fun z ↦ decide (vecLInftyNorm _ z ≤ ηB)) c.B
      (innerDigits p u.table s - innerDigits p v.table s) = true
  | .inr i => ModuleSIS.relation (powTwoCyclotomic p.a)
      (fun z ↦ decide (vecLInftyNorm _ z ≤ ηA)) c.A
      (scalarVecMul (v.factor i * u.factor i) (u.source i) -
        scalarVecMul (u.factor i * v.factor i) (v.source i)) = true

/-- Equal projections exclude both conflicts even if their unit factors differ.
This direction needs no validity or commitment hypotheses. -/
theorem not_sourceConflict_of_eq (h : u.projection = v.projection) :
    ¬ ∃ loc, u.SourceConflict v c ηA ηB loc := by
  have hs : u.source = v.source := congrArg Prod.fst h
  have ht : innerDigits p u.table = innerDigits p v.table := congrArg Prod.snd h
  rintro ⟨s | i, hc⟩
  · simp [SourceConflict, ht, ModuleSIS.relation] at hc
  · simp only [SourceConflict] at hc
    rw [hs, mul_comm (v.factor i) (u.factor i), sub_self] at hc
    simp [ModuleSIS.relation] at hc

private theorem scaled_bound (hu : u.Certified c b κ β) (hv : v.Certified c b' κ' β')
    (i : Fin p.blocks.val) :
    vecLInftyNorm (powTwoCyclotomic p.a)
      (scalarVecMul (v.factor i * u.factor i) (u.source i) -
        scalarVecMul (u.factor i * v.factor i) (v.source i)) ≤
      κ' * β + κ * β' := by
  have mul := powTwoCyclotomic_hasMulLInftyBound (q := q) p.a
  have hl := vecLInftyNorm_scalarVecMul_le _ mul _ _ (hv.small i) (hu.short i)
  have hr := vecLInftyNorm_scalarVecMul_le _ mul _ _ (hu.small i) (hv.short i)
  refine Finset.sup_le fun j _ ↦ ?_
  simp only [Pi.sub_apply, scalarVecMul_apply, mul_assoc]
  exact (Rq.lInftyNorm_sub_le _ _ _).trans (Nat.add_le_add
    (Rq.lInftyNorm_le_of_vecLInftyNorm_le _ hl j)
    (Rq.lInftyNorm_le_of_vecLInftyNorm_le _ hr j))

/-- Corollary 10.25 for one uncompressed group. The two radii may exceed
the pair bounds of (164) and (167), as they do for a class maximum. -/
theorem Certified.compare (hu : u.Certified c b κ β) (hv : v.Certified c b' κ' β')
    (hA : κ' * β + κ * β' ≤ ηA) (hB : b.size / 2 + b'.size / 2 - 1 ≤ ηB) :
    match u.firstDifference v with
    | none => u.projection = v.projection
    | some loc => u.SourceConflict v c ηA ηB loc := by
  unfold firstDifference
  by_cases hd : ∃ s, innerDigits p u.table s ≠ innerDigits p v.table s
  · rw [dite_eq_left hd]
    let s := Fin.find _ hd
    have he : matVecMul c.B (innerDigits p u.table s - innerDigits p v.table s) = 0 := by
      rw [matVecMul_sub, hu.outer s, hv.outer s, sub_self]
    simp only [SourceConflict, ModuleSIS.relation, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨sub_ne_zero.mpr (Fin.find_spec hd),
      ((hu.innerRange s).sub_le_mixed (hv.innerRange s)).trans hB⟩, he⟩
  · rw [dite_eq_right hd]
    have ht : innerDigits p u.table = innerDigits p v.table :=
      funext fun s ↦ not_ne_iff.mp fun ne ↦ hd ⟨s, ne⟩
    by_cases hs : ∃ i, u.source i ≠ v.source i
    · rw [dite_eq_left hs]
      let i := Fin.find _ hs
      have he : matVecMul c.A (u.source i) = matVecMul c.A (v.source i) := by
        funext r
        rw [hu.inner, hv.inner]
        exact inner_eq_of_slices ht r i
      have ne := scalarVecMul_mul_ne_of_ne (hv.unit i) (hu.unit i) (Fin.find_spec hs)
      simp only [SourceConflict, ModuleSIS.relation, Bool.and_eq_true, decide_eq_true_eq,
        matVecMul_sub]
      exact ⟨⟨sub_ne_zero.mpr ne, (scaled_bound hu hv i).trans hA⟩,
        sub_eq_zero.mpr (matVecMul_scalarVecMul_mul_eq_of_eq c.A _ _ he)⟩
    · rw [dite_eq_right hs]
      have he : u.source = v.source := funext fun i ↦ not_ne_iff.mp fun ne ↦ hs ⟨i, ne⟩
      exact Prod.ext he ht

/-- At radii covering this pair, equality is equivalent to absence of a
conflict on these two openings. No condition is imposed on unrelated inputs. -/
theorem Certified.source_eq_iff (hu : u.Certified c b κ β) (hv : v.Certified c b' κ' β')
    (hA : κ' * β + κ * β' ≤ ηA) (hB : b.size / 2 + b'.size / 2 - 1 ≤ ηB) :
    u.projection = v.projection ↔ ¬ ∃ loc, u.SourceConflict v c ηA ηB loc := by
  refine ⟨not_sourceConflict_of_eq, fun hn ↦ ?_⟩
  have h := hu.compare hv hA hB
  cases he : u.firstDifference v <;> rw [he] at h
  case none => exact h
  case some loc => exact (hn ⟨loc, h⟩).elim

end WeakOpening

/-- The uniqueness clause of Theorem 10.31 at the pair bounds. Each run
supplies its own exact branches and sibling certificate. The success hypotheses
exclude the within-run failures covered by `Fork.backward_binding`. -/
theorem Fork.backward_source_eq_iff {f : Fork q p k} {g : Fork q p k'}
    (hs : f.Siblings x κ) (he : f.Exact x o φ b) (hf : f.backward x = .ok u)
    (hs' : g.Siblings y κ') (he' : g.Exact y o' ψ b') (hg : g.backward y = .ok v)
    (h : x.commitment = y.commitment) :
    u.projection = v.projection ↔ ¬ ∃ loc, u.SourceConflict v x.commitment
      (κ' * differenceBound b p.response + κ * differenceBound b' p.response)
      (b.size / 2 + b'.size / 2 - 1) loc := by
  have hu := backward_binding hs he
  have hv := backward_binding hs' he'
  rw [hf] at hu
  rw [hg] at hv
  have hc := WeakOpening.Valid.certified hv
  rw [← h] at hc
  exact (WeakOpening.Valid.certified hu).source_eq_iff hc le_rfl le_rfl

end Akita.TraceFold
