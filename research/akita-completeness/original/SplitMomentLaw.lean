import ActivityLaw

open Finset
open scoped Classical
noncomputable section

namespace AkitaOriginal.Stock
namespace SplitMoment

abbrev Prefix := Tape × Points × Attempt 0 × Attempt 1

def insertDraw (x : Prefix) (m : Attempt 2) : FreshDraw :=
  (x.1,x.2.1,x.2.2.1,x.2.2.2,m)

def arrange : Prefix × Attempt 2 ≃ FreshDraw where
  toFun z := insertDraw z.1 z.2
  invFun d := ((d.1,d.2.1,d.2.2.1,d.2.2.2.1),d.2.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def reject (f : Coefficients) (r : Query) (x : Prefix) (m : Attempt 2) (u : Endpoint) :=
  paid (fun b => flag (missesThird b u)) (beforeOpening f r (insertDraw x m))

theorem paid_flag_le_one {α : Type} (P : α → Prop) (v : Option α) :
    paid (fun b => flag (P b)) v ≤ 1 := by
  cases v with
  | none => simp [paid]
  | some b => by_cases h : P b <;> simp [paid, flag, h]

theorem reject_le_one (f : Coefficients) (r : Query) (x : Prefix) (m : Attempt 2)
    (u : Endpoint) : reject f r x m u ≤ 1 := by
  exact paid_flag_le_one (fun b => missesThird b u) _

theorem transfer (f : Coefficients) (r : Query) :
    0.992 * exceptional f r 3 ≤
      mean fun x => mean fun m => mean (reject f r x m) := by
  refine (fresh_exceptional f r).trans ?_
  unfold drawMass
  rw [mean_reindex arrange, mean_prod_left]
  exact le_rfl

theorem mean_sum {I α : Type} [Fintype α] (s : Finset I) (F : I → α → ℝ) :
    mean (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, mean (F i) := by
  simp only [mean, Finset.mul_sum]
  rw [sum_comm]

theorem mean_right {α : Type} [Fintype α] (c : ℝ) (F : α → ℝ) :
    mean (fun x => F x * c) = mean F * c := by
  simp only [mean, sum_mul, mul_assoc]

structure Test (I : Type) where
  events : Finset I
  weight : Prefix → I → ℝ
  nonneg : ∀ x i, 0 ≤ weight x i
  covered : Prefix → I → ℝ
  other : Prefix → I → ℝ
  response : Prefix → I → Attempt 2 → ℝ
  opening : Prefix → I → Endpoint → ℝ

variable {I : Type} (T : Test I)

def raw (x : Prefix) (m : Attempt 2) (u : Endpoint) :=
  ∑ i ∈ T.events, T.weight x i * T.covered x i * T.other x i *
    T.response x i m * T.opening x i u

def combined (x : Prefix) (i : I) :=
  T.other x i * mean (T.response x i) * mean (T.opening x i)

def integral (x : Prefix) (g : Prefix → I → ℝ) :=
  ∑ i ∈ T.events, T.weight x i * g x i

theorem separate (x : Prefix) :
    mean (fun m => mean (raw T x m)) =
      integral T x (fun y i => T.covered y i * combined T y i) := by
  unfold raw integral combined
  simp only [mean_sum, mean_scale, mean_right]
  simp only [mul_assoc]

def caps (g : Prefix → I → ℝ) := mean fun x => min 1 (integral T x g)

def h2 (x : Prefix) (i : I) := 524288 * T.covered x i ^ 2
def pair2 (x : Prefix) (i : I) := combined T x i ^ 2 / 2097152

def b8 (x : Prefix) (i : I) := 131072 * (mean (T.response x i) / 128) ^ 8
def o8 (x : Prefix) (i : I) := 131072 * (mean (T.opening x i) / 128) ^ 8
def j4 (x : Prefix) (i : I) := 262144 * (T.other x i / 64) ^ 4

theorem two (x : Prefix) (i : I) :
    T.covered x i * combined T x i ≤ h2 T x i + pair2 T x i := by
  unfold h2 pair2
  nlinarith only [sq_nonneg (1048576 * T.covered x i - combined T x i)]

theorem four {a b c : ℝ} :
    4 * (a*b*c)^2 ≤ a^8 + b^8 + 2*c^4 := by
  nlinarith only [sq_nonneg (a^4-b^4), sq_nonneg (a^2*b^2-c^2)]

theorem other_three (x : Prefix) (i : I) :
    pair2 T x i ≤ b8 T x i + o8 T x i + j4 T x i := by
  unfold pair2 combined b8 o8 j4
  have h := @four (mean (T.response x i)/128) (mean (T.opening x i)/128) (T.other x i/64)
  linarith only [h]

theorem clip_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min 1 (a+b) ≤ min 1 a + min 1 b := by
  rcases le_total 1 a with hx | hx
  · rw [min_eq_left hx]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min zero_le_one hb))
  rw [min_eq_right hx]
  rcases le_total 1 b with hy | hy
  · rw [min_eq_left hy]
    exact (min_le_left _ _).trans (le_add_of_nonneg_left ha)
  rw [min_eq_right hy]
  exact min_le_right _ _


theorem integral_add (x : Prefix) (g h : Prefix → I → ℝ) :
    integral T x (fun y i => g y i + h y i) = integral T x g + integral T x h := by
  simp [integral, mul_add, sum_add_distrib]

theorem integral_mono (x : Prefix) {g h : Prefix → I → ℝ}
    (hg : ∀ i ∈ T.events, g x i ≤ h x i) :
    integral T x g ≤ integral T x h :=
  sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hg i hi) (T.nonneg x i))

theorem integral_nn (x : Prefix) (g : Prefix → I → ℝ) (hg : ∀ i, 0 ≤ g x i) :
    0 ≤ integral T x g :=
  sum_nonneg (fun i _ => mul_nonneg (T.nonneg x i) (hg i))

theorem caps_add (g h : Prefix → I → ℝ)
    (hg : ∀ x i, 0 ≤ g x i) (hh : ∀ x i, 0 ≤ h x i) :
    caps T (fun x i => g x i + h x i) ≤ caps T g + caps T h := by
  unfold caps
  rw [← mean_add]
  apply mean_mono
  intro x
  rw [integral_add]
  exact clip_add (integral_nn T x g (hg x)) (integral_nn T x h (hh x))



theorem mean_bound {α : Type} [Fintype α] [Nonempty α] {F : α → ℝ} {b : ℝ}
    (h : ∀ a, F a ≤ b) : mean F ≤ b :=
  (mean_mono (G := fun _ => b) h).trans_eq (mean_const b)

theorem avg_nonneg {α : Type} [Fintype α] {F : α → ℝ}
    (h : ∀ a, 0 ≤ F a) : 0 ≤ mean F :=
  sum_nonneg fun a _ => mul_nonneg (by positivity) (h a)

theorem compare (f : Coefficients) (r : Query) (err : Prefix → Attempt 2 → Endpoint → ℝ)
    (herr : ∀ x m u, 0 ≤ err x m u)
    (cover : ∀ x m u, reject f r x m u ≤ err x m u + raw T x m u)
    (x : Prefix) :
    mean (fun m => mean (reject f r x m)) ≤ mean (fun m => mean (err x m)) +
      min 1 (integral T x (fun y i => T.covered y i * combined T y i)) := by
  let : Nonempty Endpoint := ⟨fun _ _ => ⟨0, by decide⟩⟩
  rw [← min_add_add_left]
  apply le_min
  · apply le_add_of_nonneg_of_le
    · exact avg_nonneg (fun m => avg_nonneg (herr x m))
    exact mean_bound (fun m => mean_bound (reject_le_one f r x m))
  rw [← separate, ← mean_add]
  apply mean_mono
  intro m
  rw [← mean_add]
  exact mean_mono (cover x m)



theorem third_of_coupled (f : Coefficients) (r : Query)
    (err : Prefix → Attempt 2 → Endpoint → ℝ)
    (herr : ∀ x m u, 0 ≤ err x m u)
    (cover : ∀ x m u, reject f r x m u ≤ err x m u + raw T x m u)
    (fee : (mean fun x => mean fun m => mean (err x m)) ≤ 0.001 / 2^136)
    (images : caps T (h2 T) ≤ 129 / 512 / 2^136)
    (unpaid : caps T (pair2 T) ≤ 0.739 / 2^136) :
    exceptional f r 3 ≤ 1 / 2^136 := by
  have h := (transfer f r).trans (mean_mono (compare T f r err herr cover))
  rw [mean_add] at h
  have he : caps T (fun y i => T.covered y i * combined T y i) ≤
      caps T (h2 T) + caps T (pair2 T) := by
    refine le_trans ?_ (caps_add T (h2 T) (pair2 T) ?_ ?_)
    · apply mean_mono
      intro x
      exact min_le_min le_rfl (integral_mono T x fun i _ => two T x i)
    · intros
      unfold h2
      positivity
    · intros
      unfold pair2
      positivity
  have hu := h.trans (add_le_add fee (he.trans (add_le_add images unpaid)))
  linarith only [hu]


end SplitMoment
end AkitaOriginal.Stock
