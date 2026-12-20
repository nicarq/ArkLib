import General

open Finset Module

namespace AkitaGeneral

variable {I F : Type*} [Field F] [Fintype I] [DecidableEq I]

def supported (s : Finset I) (v : I → F) : Prop :=
  ∀ i, i ∉ s → v i = 0

noncomputable def relations (bad : Set (I → F)) (s : Finset I) : Submodule F (I → F) :=
  Submodule.span F {v | v ∈ bad ∧ supported s v}

theorem drop_rank {s : Finset I} {bad : Set (I → F)} {v : I → F} {i : I}
    (hv : v ∈ bad) (hs : supported s v) (hi : v i ≠ 0) :
    finrank F (relations bad (s.erase i)) < finrank F (relations bad s) := by
  have sub : relations bad (s.erase i) ≤ relations bad s := by
    apply Submodule.span_mono
    rintro z ⟨hz, hm⟩
    exact ⟨hz, fun j hj => hm j (fun h => hj (mem_of_mem_erase h))⟩
  have vanish : relations bad (s.erase i) ≤
      LinearMap.ker (LinearMap.proj i : (I → F) →ₗ[F] F) := by
    apply Submodule.span_le.mpr
    rintro z ⟨_,hm⟩
    exact hm i (notMem_erase _ _)
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge sub (fun h => hi ?_)
  have hmem : v ∈ relations bad s := Submodule.subset_span ⟨hv,hs⟩
  exact vanish (h hmem)

inductive Splits (bad : Set (I → F)) : Finset I → ℕ → Prop
  | done (s : Finset I) (n : ℕ) (h : ∀ v ∈ bad, ¬ supported s v) : Splits bad s n
  | node (s : Finset I) (n : ℕ) (i j : I) (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j)
      (left : Splits bad (s.erase i) n) (right : Splits bad (s.erase j) n) :
      Splits bad s (n+1)

theorem split_relations {bad : Set (I → F)}
    (two : ∀ v ∈ bad, ∃ i j, i ≠ j ∧ v i ≠ 0 ∧ v j ≠ 0)
    (s : Finset I) (n : ℕ) (size : finrank F (relations bad s) ≤ n) :
    Splits bad s n := by
  induction n generalizing s with
  | zero =>
    refine .done s 0 (fun v hv hs => ?_)
    obtain ⟨i,_,_,hi,_⟩ := two v hv
    have := drop_rank hv hs hi
    omega
  | succ n ih =>
    by_cases ready : ∀ v ∈ bad, ¬ supported s v
    · exact .done s (n+1) ready
    push Not at ready
    obtain ⟨v,hv,hs⟩ := ready
    obtain ⟨i,j,ne,hi,hj⟩ := two v hv
    have li := drop_rank hv hs hi
    have lj := drop_rank hv hs hj
    refine .node s n i j (by_contra fun h => hi (hs i h)) (by_contra fun h => hj (hs j h))
      ne (ih _ ?_) (ih _ ?_) <;> omega

theorem merge {r a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a/(a+b) * (r + (a+b)*x) + b/(a+b) * (r + (a+b)*y) = r + a*x + b*y := by
  field_simp
  ring

noncomputable def fourth (a b c d e x : ℝ) : ℝ :=
  a + b*x + c*x^2 + d*x^3 + e*x^4

theorem quartic_tangent (a b c d e x y : ℝ) (he : 0 < e) (hc : 3*d^2 ≤ 8*c*e) :
    fourth a b c d e x + (b+2*c*x+3*d*x^2+4*e*x^3)*(y-x) ≤ fourth a b c d e y := by
  have hs : 0 ≤ c+d*(2*x+y)+e*(3*x^2+2*x*y+y^2) := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 8*e by positivity)
    linarith only [hc,sq_nonneg (4*e*x+d),sq_nonneg (2*e*(x+y)+d)]
  unfold fourth
  linarith only [mul_nonneg hs (sq_nonneg (y-x))]

theorem split_cost {a b c d e x y t : ℝ} (he : 0 < e) (hc : 3*d^2 ≤ 8*c*e)
    (ht : 0 ≤ t) (hu : t ≤ 1) :
    fourth a b c d e (t*x+(1-t)*y) ≤ t*fourth a b c d e x + (1-t)*fourth a b c d e y := by
  let z := t*x+(1-t)*y
  have h := mul_le_mul_of_nonneg_left (quartic_tangent a b c d e z x he hc) ht
  have k := mul_le_mul_of_nonneg_left (quartic_tangent a b c d e z y he hc) (sub_nonneg.mpr hu)
  change fourth a b c d e z ≤ _
  have hz : t*(x-z)+(1-t)*(y-z) = 0 := by unfold z; ring
  linarith only [h,k,congrArg (fun r => (b+2*c*z+3*d*z^2+4*e*z^3)*r) hz]

end AkitaGeneral
