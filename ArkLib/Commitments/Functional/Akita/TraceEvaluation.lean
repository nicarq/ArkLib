/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
module

public import ArkLib.Commitments.Functional.Akita.PackedTrace
public import ArkLib.Commitments.Functional.Akita.WeakBinding

/-!
# Evaluation by trace for one weak opening

For one group in [DBKVBGLZT26], specialize `PackedPoint.row_eq_eval` (98)
to the source layout of the opening. `Opening.Weak.trace_eq` applies this
identity to a weak opening for any supplied batching weights and reduced target.
`Opening.weak_iff_trace` also gives the converse with authentication and the
partial equations fixed. A zero weight imposes no condition on that claim's value.

For the single group in (101), supply claim weights ϑ times the tensor
factor θ and the target ∑ ϑ · ṽ. The tensor protocol, its nonzero check,
the digit expansion (99) and per-claim batching soundness are separate.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M.,
    Liu, F., Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based Polynomial
    Commitment Scheme*][DBKVBGLZT26]

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

open ArkLib.Lattices ArkLib.Lattices.CyclotomicModulus CompPoly CMlPolynomialEval

namespace Akita.FoldShape

variable (F : FoldShape) (q κ : ℕ) [Fact (Nat.Prime q)]

/-- The scalar subring at the source layout's inner degree. -/
abbrev TraceScalar := PackedScalar q κ F.source.layout.inner

/-- The packing point for the source table of this fold. -/
abbrev TracePoint :=
  PackedPoint q κ F.source.layout.inner F.source.entries F.source.layout.blocks

variable {F q κ}

namespace TracePoint

variable (ρ : F.TracePoint q κ)

/-- Evaluation data for one group. The weights include any tensor reduction factors. -/
def evaluation (weight : PolyVec (F.TraceScalar q κ) F.source.layout.claims)
    (value : F.TraceScalar q κ) : F.Evaluation q (F.TraceScalar q κ) where
  position := ρ.positionWeights
  observe := ρ.observe
  block := ρ.blockWeights
  weight := weight
  value := value

/-- For every target, the scalar row on the full-ring partials batches the evaluations of the
decoded tables. Computing the row is independent of the supplied target. -/
theorem scalar_eq (weight : PolyVec (F.TraceScalar q κ) F.source.layout.claims)
    (value : F.TraceScalar q κ)
    (message : Fin F.source.layout.claims → Fin F.source.layout.blocks →
      PolyVec (PrimePowTwoRing q F.source.layout.inner) F.source.entries) :
    (ρ.evaluation weight value).scalar (fun p i ↦ dot ρ.positionWeights (message p i)) =
      dot weight (fun p ↦ (ρ.decode (message p)).eval ρ.point) := by
  simp_rw [← ρ.row_eq_eval]
  rfl

end TracePoint

/-- The weighted evaluations of the decoded source messages attain the reduced target. -/
theorem Opening.Weak.trace_eq {x : F.Opening q} {st : F.Commitments q}
    {ρ : F.TracePoint q κ} {weight : PolyVec (F.TraceScalar q κ) F.source.layout.claims}
    {value : F.TraceScalar q κ} {r β : ℕ} (h : x.Weak st (ρ.evaluation weight value) r β) :
    dot weight (fun p ↦ (ρ.decode (x.src.message p)).eval ρ.point) = value :=
  (ρ.scalar_eq weight value x.src.message).symm.trans h.scalar_eq

/-- For given commitments and digits, the trace route checks authentication, the full-ring
partials and one weighted evaluation at the common point. -/
theorem Opening.weak_iff_trace (x : F.Opening q) (st : F.Commitments q)
    (ρ : F.TracePoint q κ) (weight : PolyVec (F.TraceScalar q κ) F.source.layout.claims)
    (value : F.TraceScalar q κ) (r β : ℕ) :
    x.Weak st (ρ.evaluation weight value) r β ↔
      x.Authenticates st r β ∧
      (∀ p i, x.evaluation p i = dot ρ.positionWeights (x.src.message p i)) ∧
      dot weight (fun p ↦ (ρ.decode (x.src.message p)).eval ρ.point) = value := by
  constructor
  · exact fun h ↦ ⟨h.toAuthenticates, h.partials, h.trace_eq⟩
  · rintro ⟨ha, hp, hv⟩
    refine ⟨ha, hp, ?_⟩
    rw [show x.evaluation = _ from funext fun p ↦ funext (hp p)]
    exact (ρ.scalar_eq weight value x.src.message).trans hv

end Akita.FoldShape
