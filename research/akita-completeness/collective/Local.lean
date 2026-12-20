import Collective

open Finset

namespace AkitaCollective

variable {I A : Type*}

def Reads (s : Finset I) (f : (I → A) → ℝ) : Prop :=
  ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y

inductive Test (k : ℕ) : ((I → A) → ℝ) → Prop
  | atom (s : Finset I) (f : (I → A) → ℝ) (small : s.card ≤ k) (locality : Reads s f) :
      Test k f
  | add {f g : (I → A) → ℝ} (left : Test k f) (right : Test k g) :
      Test k (fun x => f x + g x)

namespace Test

variable {m n : ℕ} {f g : (I → A) → ℝ}

theorem const (a : ℝ) : Test (I := I) (A := A) m (fun _ => a) :=
  atom ∅ _ (by simp) (fun _ _ _ => rfl)

theorem raise (hf : Test m f) (h : m ≤ n) : Test n f := by
  induction hf with
  | atom s f small rd => exact atom s f (small.trans h) rd
  | add _ _ ih ik => exact add ih ik

theorem mul (hf : Test m f) (hg : Test n g) :
    Test (m+n) (fun x => f x * g x) := by
  classical
  induction hf with
  | atom s f small rf =>
    induction hg with
    | atom t g size rg =>
      refine atom (s ∪ t) _ ((card_union_le s t).trans (Nat.add_le_add small size)) ?_
      intro x y eq
      change f x * g x = f y * g y
      rw [rf x y (fun i hi => eq i (mem_union_left _ hi)),
        rg x y (fun i hi => eq i (mem_union_right _ hi))]
    | add _ _ ih ik => simp only [mul_add]; exact add ih ik
  | add _ _ ih ik => simp only [add_mul]; exact add ih ik

theorem scale (a : ℝ) (hf : Test m f) : Test m (fun x => a*f x) := by
  simpa using mul (const (m := 0) a) hf

theorem power (hf : Test m f) (n : ℕ) : Test (n*m) (fun x => f x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const _
  | succ n ih =>
    simp only [pow_succ, Nat.succ_mul]
    exact mul ih hf

theorem sum {J : Type*} (s : Finset J) (v : J → (I → A) → ℝ)
    (h : ∀ j ∈ s, Test m (v j)) : Test m (fun x => ∑ j ∈ s, v j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const _
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact add (h i (mem_insert_self _ _)) (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem plane [Fintype I] (a : ℝ) (term : I → A → ℝ) :
    Test 1 (fun x : I → A => a + ∑ i, term i (x i)) := by
  refine add (const _) (sum univ (fun i x => term i (x i)) (fun i _ => ?_))
  exact atom {i} _ (by simp) (fun x y eq => congrArg (term i) (eq i (mem_singleton_self _)))

theorem quartic (hf : Test 1 f) (coeff : ℕ → ℝ) :
    Test 4 (fun x => ∑ j ∈ range 5, coeff j * (f x)^j) := by
  apply sum (range 5) (fun j x => coeff j * (f x)^j)
  intro j hj
  exact scale _ ((hf.power j).raise (by have := mem_range.mp hj; omega))

theorem price (hf : Test 4 f) (p c : ℝ) :
    Test 32 (fun x => cost p c (f x)) := by
  unfold cost
  exact add (add (const p) (scale c (add (hf.raise (by decide))
    (scale _ ((hf.power 2).raise (by decide)))))) (scale _ (hf.power 8))

theorem image [Fintype I] (offset factor p c : ℝ) (base : Fin 8 → ℝ)
    (term : Fin 8 → I → A → ℝ) (coeff : Fin 8 → ℕ → ℝ) :
    Test 32 (fun x : I → A => cost p c (factor * (offset +
      ∑ j, ∑ k ∈ range 5, coeff j k * (base j + ∑ i, term j i (x i))^k))) := by
  apply price
  refine scale factor (add (const offset) ?_)
  exact sum univ _ (fun j _ => quartic (plane (base j) (term j)) (coeff j))

theorem expectation [Fintype I] [DecidableEq I] [Fintype A] (hf : Test m f) (μ ν : (I → A) → ℝ)
    (localLaw : ∀ s : Finset I, s.card ≤ m → ∀ g, Reads s g →
      (∑ x, μ x * g x) = ∑ x, ν x * g x) :
    (∑ x, μ x * f x) = ∑ x, ν x * f x := by
  induction hf with
  | atom s f small rd => exact localLaw s small f rd
  | add _ _ ih ik => simp only [mul_add, sum_add_distrib, ih, ik]

end Test
end AkitaCollective
