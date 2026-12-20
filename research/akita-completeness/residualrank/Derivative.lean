import Mathlib

open scoped BigOperators ComplexConjugate
open Finset

namespace AkitaDerivative

variable {G A : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup A] [Fintype A]

noncomputable def diff {B : Type*} [Add B] (f : B → ℂ) (h x : B) : ℂ :=
  f x * conj (f (x+h))

noncomputable def moment : ℕ → (G → ℂ) → ℝ
  | 0, _ => 0
  | 1, f => ‖𝔼 x, f x‖^2
  | n+2, f => 𝔼 h, moment (n+1) (diff f h)

theorem shift (f : A → ℂ) (a : A) : (𝔼 x, f (x+a)) = 𝔼 x, f x :=
  Fintype.expect_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

theorem triangle (f : A → ℂ) : ‖𝔼 x, f x‖ ≤ 𝔼 x, ‖f x‖ := by
  simp only [Fintype.expect_eq_sum_div_card,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

theorem square (f : A → ℝ) : (𝔼 x, f x)^2 ≤ 𝔼 x, f x^2 := by
  simpa using expect_mul_sq_le_sq_mul_sq univ f (fun _ => 1)

theorem jensen (f : A → ℝ) (hf : ∀ x, 0 ≤ f x) (d : ℕ) :
    (𝔼 x, f x)^(2^d : ℕ) ≤ 𝔼 x, f x^(2^d : ℕ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    simp only [pow_succ (2 : ℕ) d,pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg (expect_nonneg (fun x _ => hf x)) _) ih 2).trans
      (square (fun x => f x^(2^d : ℕ)))

noncomputable def smooth (r : G →+ A) (f : A → ℂ) (x : A) := 𝔼 t, f (x+r t)

omit [Fintype A] in
theorem smooth_inv (r : G →+ A) (f : A → ℂ) (t : G) (x : A) :
    smooth r f (x+r t) = smooth r f x := by
  unfold smooth
  exact Fintype.expect_equiv (Equiv.addLeft t) _ _ (fun y => by simp [add_assoc])

theorem mean_smooth (r : G →+ A) (f : A → ℂ) : (𝔼 x, smooth r f x) = 𝔼 x, f x := by
  unfold smooth
  rw [expect_comm]
  simp only [shift,Fintype.expect_const]

theorem correlation (r : G →+ A) (f : A → ℂ) :
    (↑(𝔼 x, ‖smooth r f x‖^2) : ℂ) = 𝔼 t, 𝔼 x, diff f (r t) x := by
  calc
    _ = 𝔼 x, smooth r f x * conj (smooth r f x) := by
      simp only [Complex.ofReal_expect,Complex.sq_norm,Complex.mul_conj]
    _ = 𝔼 x, smooth r (fun z => f z * conj (smooth r f z)) x := by
      apply expect_congr rfl
      intro x _
      change (𝔼 t, f (x+r t)) * _ = 𝔼 t, f (x+r t) * conj (smooth r f (x+r t))
      simp only [expect_mul,smooth_inv]
    _ = 𝔼 x, f x * conj (smooth r f x) := mean_smooth r _
    _ = 𝔼 x, 𝔼 t, diff f (r t) x := by
      apply expect_congr rfl
      intro x _
      unfold smooth diff
      have hc (a : G → ℂ) : conj (𝔼 t, a t) = 𝔼 t, conj (a t) := by
        simp [Fintype.expect_eq_sum_div_card]
      rw [hc,mul_expect]
    _ = _ := expect_comm _ _ _

theorem differencing (r : G →+ A) (f : A → ℂ) :
    ‖𝔼 x, f x‖^2 ≤ 𝔼 t, ‖𝔼 x, diff f (r t) x‖ := by
  have hn : 0 ≤ 𝔼 x, ‖smooth r f x‖^2 := expect_nonneg (fun _ _ => sq_nonneg _)
  calc
    _ = ‖𝔼 x, smooth r f x‖^2 := by rw [mean_smooth]
    _ ≤ (𝔼 x, ‖smooth r f x‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (triangle _) _
    _ ≤ 𝔼 x, ‖smooth r f x‖^2 := square _
    _ = ‖(↑(𝔼 x, ‖smooth r f x‖^2) : ℂ)‖ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
    _ ≤ _ := by rw [correlation]; exact triangle _

structure SectionFactor (L : A →+ G) (g : A → ℂ) where
  lift : G →+ A
  right : ∀ t, L (lift t) = t
  unit : ∀ x, ‖g x‖ = 1
  invariant : ∀ x t, g (x+lift t) = g x

inductive Factors (L : A →+ G) : ℕ → (A → ℂ) → Prop
  | single {g} : SectionFactor L g → Factors L 1 g
  | cons {n g u} : SectionFactor L g → Factors L n u → Factors L (n+1) (fun x => g x*u x)

variable {L : A →+ G} {g u : A → ℂ} {n : ℕ}

def SectionFactor.derivative (k : SectionFactor L g) (a : A) : SectionFactor L (diff g a) where
  lift := k.lift
  right := k.right
  unit x := by simp [diff,k.unit]
  invariant x t := by
    unfold diff
    rw [k.invariant,add_right_comm x (k.lift t) a,k.invariant]

omit [Fintype G] [Fintype A] in
theorem Factors.derivative (hu : Factors L n u) (a : A) : Factors L n (diff u a) := by
  induction hu with
  | single k => exact .single (k.derivative a)
  | @cons m g v k _ ih =>
    have eq : diff (fun x => g x*v x) a = fun x => diff g a x * diff v a x := by
      funext x
      simp only [diff,map_mul]
      ring
    rw [eq]
    exact .cons (k.derivative a) ih

theorem one_factor (k : SectionFactor L g) (f : G → ℂ) :
    ‖𝔼 x, f (L x)*g x‖ ≤ ‖𝔼 z, f z‖ := by
  have h (x : A) : smooth k.lift (fun z => f (L z)*g z) x = (𝔼 z, f z)*g x := by
    unfold smooth
    simp only [map_add,k.right,k.invariant,← expect_mul]
    exact congrArg (fun z : ℂ => z*g x) (Fintype.expect_equiv (Equiv.addLeft (L x)) _ f (fun _ => rfl))
  rw [← mean_smooth k.lift (fun x => f (L x)*g x)]
  refine (triangle _).trans ?_
  simp only [h,norm_mul,k.unit,mul_one,Fintype.expect_const,le_refl]

theorem remove_factor (k : SectionFactor L g) (f : G → ℂ) (u : A → ℂ) :
    ‖𝔼 x, f (L x)*(g x*u x)‖^2 ≤
      𝔼 t, ‖𝔼 x, diff f t (L x)*diff u (k.lift t) x‖ := by
  have eq (t : G) (x : A) :
      diff (fun z => f (L z)*(g z*u z)) (k.lift t) x =
      diff f t (L x)*diff u (k.lift t) x := by
    have unit : g x*conj (g x) = 1 := by
      rw [Complex.mul_conj,← Complex.sq_norm,k.unit]
      norm_num
    simp only [diff,map_add,k.right,k.invariant,map_mul]
    linear_combination (f (L x) * conj (f (L x+t)) * u x * conj (u (x+k.lift t))) * unit
  simpa only [eq] using differencing k.lift (fun x => f (L x)*(g x*u x))

theorem gowers_bound (hu : Factors L n u) (f : G → ℂ) :
    ‖𝔼 x, f (L x)*u x‖^(2^n : ℕ) ≤ moment n f := by
  induction n generalizing u f with
  | zero => cases hu
  | succ n ih =>
    cases hu with
    | single k =>
      simpa [moment] using pow_le_pow_left₀ (norm_nonneg _) (one_factor k f) 2
    | @cons _ g v k hv =>
      cases n with
      | zero => cases hv
      | succ m =>
        rw [pow_succ' (2 : ℕ),pow_mul,moment]
        refine (pow_le_pow_left₀ (sq_nonneg _) (remove_factor k f v) _).trans ?_
        refine (jensen _ (fun _ => norm_nonneg _) _).trans ?_
        exact expect_le_expect (fun t _ => ih (hv.derivative (k.lift t)) (diff f t))

theorem product_bound {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (g : ι → A → ℂ)
    (sections : ∀ i ∈ s, SectionFactor L (g i)) (f : G → ℂ) :
    ‖𝔼 x, f (L x)*(∏ i ∈ s, g i x)‖^(2^s.card : ℕ) ≤ moment s.card f := by
  classical
  apply gowers_bound (u := fun x => ∏ i ∈ s, g i x)
  induction s using Finset.induction_on with
  | empty => exact (hs.ne_empty rfl).elim
  | @insert i s hi ih =>
    have k := sections i (mem_insert_self i s)
    rcases s.eq_empty_or_nonempty with h|h
    · subst s
      simpa using (Factors.single k)
    simp only [card_insert_of_notMem hi,prod_insert hi]
    exact Factors.cons k (ih h (fun j hj => sections j (mem_insert_of_mem hj)))

end AkitaDerivative
