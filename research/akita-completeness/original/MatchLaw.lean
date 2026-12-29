import MomentLaw
import Replica

open Finset
open scoped Classical

noncomputable section

namespace AkitaOriginal.Stock
namespace Match

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

def hit (x y : A) : ℝ :=
  (if x = y then (Fintype.card A : ℝ) else 0) - 1

def block (s : Finset I) (x y : I → A) : ℝ :=
  ∏ i ∈ s, hit (x i) (y i)

def kernel (d : ℕ) (x y : I → A) : ℝ :=
  ∑ s ∈ univ.powerset with s.card ≤ d, block s x y

theorem total (x y : I → A) :
    (∑ s ∈ univ.powerset, block s x y) =
    if x = y then (Fintype.card (I → A) : ℝ) else 0 := by
  have h : ∏ i, (hit (x i) (y i) + 1) = ∑ s ∈ univ.powerset, block s x y := by
    rw [Finset.prod_add]
    simp [block]
  rw [← h]
  by_cases hx : x = y
  · subst y
    simp [hit]
  · rw [ite_eq_right hx]
    have ne : ∃ i, x i ≠ y i := not_forall.mp (mt funext hx)
    obtain ⟨i, hi⟩ := ne
    exact prod_eq_zero (mem_univ i) (by simp [hit, hi])

theorem hit_sum (x : A) : ∑ y, hit x y = 0 := by
  simp [hit, Finset.sum_sub_distrib]

def uses (s : Finset I) (f : (I → A) → ℝ) : Prop :=
  ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y

variable [AddCommGroup A]

theorem vanish (s t : Finset I) (ht : ¬t ⊆ s) (x : I → A) (f : (I → A) → ℝ)
    (hf : uses s f) : ∑ y, block t x y * f y = 0 := by
  obtain ⟨i, hit', his⟩ := Finset.not_subset.mp ht
  let shifted := fun (a : A) (y : I → A) => y + Pi.single i a
  have outside (a : A) (y : I → A) (j : I) (hj : j ≠ i) : shifted a y j = y j := by
    simp [shifted, hj]
  have hfix (y : I → A) (a : A) :
      block t x (shifted a y) * f (shifted a y) =
      (block (t.erase i) x y * f y) * hit (x i) (y i + a) := by
    rw [hf _ y (fun j hj => outside a y j (by rintro rfl; exact his hj))]
    have eq : block (t.erase i) x (shifted a y) = block (t.erase i) x y := by
      unfold block
      apply prod_congr rfl
      intro j hj
      rw [outside a y j (mem_erase.mp hj).1]
    have at_i : shifted a y i = y i + a := by simp [shifted]
    unfold block at *
    rw [← prod_erase_mul t _ hit', eq, at_i, mul_right_comm]
  have reindex (a : A) :
      ∑ y, block t x (shifted a y) * f (shifted a y) = ∑ y, block t x y * f y :=
    Equiv.sum_comp (Equiv.addRight (Pi.single i a : I → A)) (fun y => block t x y * f y)
  have zero : (Fintype.card A : ℝ) * (∑ y, block t x y * f y) = 0 := by
    calc
      _ = ∑ a : A, ∑ y, block t x (shifted a y) * f (shifted a y) := by
        simp_rw [reindex]
        simp
      _ = 0 := by
        rw [sum_comm]
        apply sum_eq_zero
        intro y _
        simp_rw [hfix, ← Finset.mul_sum]
        have hz : ∑ a : A, hit (x i) (y i + a) = 0 :=
          (Equiv.sum_comp (Equiv.addLeft (y i)) (hit (x i))).trans (hit_sum _)
        rw [hz, mul_zero]
  exact (mul_eq_zero.mp zero).resolve_left (by positivity)

theorem reproduce_site (d : ℕ) (x : I → A) (f : (I → A) → ℝ)
    (s : Finset I) (hs : s.card ≤ d) (hf : uses s f) :
    mean (fun y => kernel d x y * f y) = f x := by
  unfold mean
  rw [← Finset.mul_sum]
  have e : ∑ y, kernel d x y * f y = ∑ y, (∑ t ∈ univ.powerset, block t x y) * f y := by
    simp only [kernel, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_comm (s := univ) (t := univ.powerset)]
    apply Finset.sum_subset (filter_subset _ _)
    intro t ht hnot
    apply vanish _ t _ x f hf
    intro h
    exact hnot (mem_filter.mpr ⟨ht, (card_le_card h).trans hs⟩)
  rw [e]
  simp only [total, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, ite_eq_left (mem_univ x)]
  rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

inductive Span (d : ℕ) : ((I → A) → ℝ) → Prop
  | basic {s f} (hs : Finset.card s ≤ d) (hf : uses s f) : Span d f
  | add {f g} (hf : Span d f) (hg : Span d g) : Span d (fun y => f y + g y)

section SpanLemmas

omit [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [AddCommGroup A]

variable {d e : ℕ} {f g : (I → A) → ℝ}

theorem Span.mono (hf : Span d f) (de : d ≤ e) : Span e f := by
  induction hf with
  | basic hs hf => exact .basic (hs.trans de) hf
  | add _ _ ih jh => exact .add ih jh

theorem Span.const (c : ℝ) : Span d (fun _ : I → A => c) :=
  .basic (s := ∅) (by simp) (by intro x y h; rfl)

theorem Span.sum {J : Type} (s : Finset J) (b : J → (I → A) → ℝ)
    (h : ∀ j ∈ s, Span d (b j)) : Span d (fun y => ∑ j ∈ s, b j y) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Span.const (I := I) (A := A) (d := d) 0)
  | insert a t ha ih =>
    simp only [sum_insert ha]
    exact .add (h a (mem_insert_self _ _)) (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem Span.mul (hf : Span d f) (hg : Span e g) :
    Span (d + e) (fun y => f y * g y) := by
  induction hf with
  | add _ _ ih jh =>
    simp only [add_mul]
    exact .add ih jh
  | @basic s f hs hf =>
    induction hg with
    | add _ _ ih jh =>
      simp only [mul_add]
      exact .add ih jh
    | @basic t g ht hg =>
      apply Span.basic (s := s ∪ t) ((card_union_le _ _).trans (Nat.add_le_add hs ht))
      intro x y h
      change f x * g x = f y * g y
      rw [hf x y (fun i hi => h i (mem_union_left _ hi)),
        hg x y (fun i hi => h i (mem_union_right _ hi))]

theorem Span.pow (hf : Span d f) (n : ℕ) : Span (d * n) (fun y => (f y) ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .const _
  | succ n ih =>
    simp only [pow_succ, Nat.mul_succ]
    exact .mul ih hf

end SpanLemmas

theorem reproduce {d : ℕ} {f : (I → A) → ℝ} (hf : Span d f) (x : I → A) :
    mean (fun y => kernel d x y * f y) = f x := by
  induction hf with
  | basic hs hf => exact reproduce_site d x _ _ hs hf
  | add _ _ ih jh => simp only [mul_add, mean_add, ih, jh]

omit [AddCommGroup A] [DecidableEq I] in
theorem flip (d : ℕ) (x y : I → A) : kernel d x y = kernel d y x := by
  unfold kernel block
  refine sum_congr rfl (fun s _ => prod_congr rfl (fun i _ => ?_))
  simp only [hit, eq_comm]

omit [AddCommGroup A] [DecidableEq I] in
theorem member (d : ℕ) (x : I → A) : Span d (kernel d x) := by
  apply Span.sum _ (fun s y => block s x y)
  intro s hs
  apply Span.basic (s := s) (mem_filter.mp hs).2
  intro y z h
  exact prod_congr rfl fun i hi => congrArg (hit (x i)) (h i hi)

variable {U V : Type} [Fintype U] [Fintype V]

theorem swap (f : U → V → ℝ) :
    mean (fun u => mean (f u)) = mean (fun v => mean (fun u => f u v)) := by
  exact (mean_prod_left (fun p : U × V => f p.1 p.2)).symm.trans
    (mean_pair (fun p : U × V => f p.1 p.2))

def density (d : ℕ) (w : U → ℝ) (z : U → I → A) (y : I → A) : ℝ :=
  mean fun u => w u * kernel d (z u) y

def cost (d : ℕ) (w : U → ℝ) (z : U → I → A) : ℝ :=
  mean fun u => w u * mean (fun v => w v * kernel d (z v) (z u))

omit [AddCommGroup A] [DecidableEq I] in
theorem density_span (d : ℕ) (w : U → ℝ) (z : U → I → A) :
    Span d (density d w z) := by
  apply Span.sum univ
    (fun u y => (Fintype.card U : ℝ)⁻¹ * (w u * kernel d (z u) y))
  intro u _
  simp only [← mul_assoc]
  have h := Span.mul (Span.const (d := 0) ((Fintype.card U : ℝ)⁻¹ * w u)) (member d (z u))
  simpa only [zero_add] using h

theorem evaluate {d : ℕ} {f : (I → A) → ℝ} (hf : Span d f) (w : U → ℝ)
    (z : U → I → A) :
    mean (fun y => density d w z y * f y) = mean (fun u => w u * f (z u)) := by
  simp only [density, ← mean_right_mul]
  rw [swap (fun y u => w u * kernel d (z u) y * f y)]
  simp only [mul_assoc, mean_scale, reproduce hf]

theorem cost_sq (d : ℕ) (w : U → ℝ) (z : U → I → A) :
    mean (fun y => density d w z y ^ 2) = cost d w z := by
  simp only [sq]
  exact evaluate (density_span d w z) w z

theorem bound {d : ℕ} {f : (I → A) → ℝ} (hf : Span d f) (w : U → ℝ)
    (z : U → I → A) :
    mean (fun u => w u * f (z u)) ^ 2 ≤ cost d w z * mean (fun y => f y ^ 2) := by
  rw [← evaluate hf w z, ← cost_sq]
  exact mean_product_sq _ _

theorem sq_mean [Nonempty U] (g : U → ℝ) :
    mean g ^ 2 ≤ mean (fun u => g u ^ 2) := by
  simpa only [mul_one, one_pow, mean_const] using mean_product_sq g (fun _ => 1)

theorem mixture [Nonempty U] (d : ℕ) (w : U → V → ℝ) (z : U → V → I → A) :
    cost d (fun p : U × V => w p.1 p.2) (fun p => z p.1 p.2) ≤
      mean (fun u => cost d (w u) (z u)) := by
  simp only [← cost_sq]
  rw [swap (fun u y => density d (w u) (z u) y ^ 2)]
  apply mean_mono
  intro y
  rw [density, mean_prod_left]
  exact sq_mean (fun u => density d (w u) (z u) y)

omit [DecidableEq I] in
theorem translate (d : ℕ) (w : U → ℝ) (z : U → I → A) (t : I → A) :
    cost d w (fun u => z u + t) = cost d w z := by
  simp only [cost, kernel, block, hit, Pi.add_apply, add_left_inj]

theorem convolve [Nonempty V] (d : ℕ) (w : U → ℝ) (z : U → I → A) (t : V → I → A) :
    cost d (fun p : V × U => w p.2) (fun p => z p.2 + t p.1) ≤ cost d w z := by
  refine (mixture d (fun _ => w) (fun v u => z u + t v)).trans_eq ?_
  simp only [translate, mean_const]

abbrev PairDraw (U : Type) := EarlyDraw × Attempt 2 × U

def keep (f : Coefficients) (r : Query) (B : Tape → Vector → Prop)
    (p : PairDraw U) : ℝ :=
  paid (fun x => flag (B p.1.1 x)) (afterOne f r p.1)

def letters (f : Coefficients) (r : Query)
    (Z : Tape → Vector → Attempt 2 → U → I → A) (p : PairDraw U) : I → A :=
  match afterOne f r p.1 with
  | none => 0
  | some x => Z p.1.1 x p.2.1 p.2.2

def test (F : (I → A) → ℝ) (Z : Tape → Vector → Attempt 2 → U → I → A) : Majorant :=
  fun t x a => mean fun u => F (Z t x a u)

omit [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] in
theorem integral_eq (f : Coefficients) (r : Query) (B : Tape → Vector → Prop)
    (F : (I → A) → ℝ) (Z : Tape → Vector → Attempt 2 → U → I → A) :
    prefixIntegral f r B (test F Z) =
      mean (fun p => keep f r B p * F (letters f r Z p)) := by
  unfold prefixIntegral prefixMean
  rw [mean_prod_left (α := EarlyDraw) (β := Attempt 2 × U)]
  apply congrArg (mean (α := EarlyDraw))
  funext h
  rw [mean_prod_left (α := Attempt 2) (β := U)]
  unfold keep letters
  dsimp only
  cases afterOne f r h with
  | none => simp [paid, mean]
  | some x =>
    by_cases hx : B h.1 x
    · simp only [paid, hx, ↓reduceIte]
      apply congrArg (@mean (Attempt 2) _)
      funext a
      apply congrArg (@mean U _)
      funext u
      simp only [flag, ↓reduceIte, one_mul]
    · simp [paid, flag, hx, mean]

theorem third_of_matches (f : Coefficients) (r : Query) (B : Tape → Vector → Prop)
    (F : (I → A) → ℝ) (Z : Tape → Vector → Attempt 2 → U → I → A) (E : DrawTest)
    {d : ℕ} {C : ℝ} (hF : Span d F)
    (transfer : boundsThird f r (withBase B (test F Z)) E)
    (excluded : drawMass f r E ≤ 0.004 / 2 ^ 136)
    (base : prefixMiss f r B ≤ 0.975 / 2 ^ 136)
    (pairBound : cost d (keep f r B) (letters f r Z) ≤ C)
    (reference : C * mean (fun y => F y ^ 2) ≤ (1 / 2 ^ 143) ^ 2) :
    exceptional f r 3 ≤ 1 / 2 ^ 136 := by
  apply third_of_moment f r B _ E transfer base (m := 1 / 128) _ excluded (by norm_num)
  rw [integral_eq]
  have h := (bound hF (keep f r B) (letters f r Z)).trans
    ((mul_le_mul_of_nonneg_right pairBound (by unfold mean; positivity)).trans reference)
  apply le_of_sq_le_sq _ (by norm_num)
  exact h.trans_eq (by norm_num)

end Match
end AkitaOriginal.Stock
