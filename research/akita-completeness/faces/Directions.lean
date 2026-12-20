import Derivative

open Finset AkitaDerivative
open scoped BigOperators ComplexConjugate

namespace AkitaDirections

variable {S A T : Type*} [AddCommGroup S] [AddCommGroup A] [AddCommGroup T]
  [Fintype S] [Fintype A] [Fintype T]

noncomputable def cube : List (S →+ T) → (T → ℂ) → ℂ
  | [], f => 𝔼 y, f y
  | r :: rs, f => 𝔼 t, cube rs (diff f (r t))

noncomputable def energy : List (S →+ T) → (T → ℂ) → ℝ
  | [], _ => 0
  | [r], f => 𝔼 y, ‖smooth r f y‖^2
  | r :: s :: rs, f => 𝔼 t, energy (s :: rs) (diff f (r t))

theorem energy_cube (rs : List (S →+ T)) (h : rs ≠ []) (f : T → ℂ) :
    (↑(energy rs f) : ℂ) = cube rs f := by
  induction rs generalizing f with
  | nil => contradiction
  | cons r rs ih =>
    cases rs with
    | nil => simpa [energy, cube] using correlation r f
    | cons s ss =>
      rw [energy, cube, Complex.ofReal_expect]
      exact expect_congr rfl (fun _ _ => ih (by simp) _)

theorem energy_nonneg (rs : List (S →+ T)) (f : T → ℂ) : 0 ≤ energy rs f := by
  induction rs generalizing f with
  | nil => simp [energy]
  | cons r rs ih =>
    cases rs with
    | nil => exact expect_nonneg (fun _ _ => sq_nonneg _)
    | cons s ss => exact expect_nonneg (fun _ _ => ih _)

structure Lift (L : A →+ T) (r : S →+ T) (g : A → ℂ) where
  sectionMap : S →+ A
  right : ∀ t, L (sectionMap t) = r t
  unit : ∀ x, ‖g x‖ = 1
  invariant : ∀ x t, g (x+sectionMap t) = g x

inductive Groups (L : A →+ T) : List (S →+ T) → (A → ℂ) → Prop
  | single {g r} : Lift L r g → Groups L [r] g
  | cons {rs r g u} : Lift L r g → Groups L rs u → Groups L (r :: rs) (fun x => g x*u x)

variable {L : A →+ T} {r : S →+ T} {rs : List (S →+ T)} {g u : A → ℂ}

def Lift.derivative (k : Lift L r g) (a : A) : Lift L r (diff g a) where
  sectionMap := k.sectionMap
  right := k.right
  unit x := by simp [diff, k.unit]
  invariant x t := by
    unfold diff
    rw [k.invariant, add_right_comm x (k.sectionMap t) a, k.invariant]

omit [Fintype S] [Fintype A] [Fintype T] in
theorem Groups.derivative (hu : Groups L rs u) (a : A) : Groups L rs (diff u a) := by
  induction hu with
  | single k => exact .single (k.derivative a)
  | @cons ss s p v k _ ih =>
    have eq : diff (fun x => p x*v x) a = fun x => diff p a x * diff v a x := by
      funext x
      simp only [diff, map_mul]
      ring
    rw [eq]
    exact .cons (k.derivative a) ih

theorem projection (b : T →+ A) (hb : ∀ t, L (b t) = t) (f : T → ℝ) :
    (𝔼 x, f (L x)) = 𝔼 t, f t := by
  have eq (x : A) : (𝔼 t, f (L (x+b t))) = 𝔼 t, f t := by
    simpa only [map_add, hb] using
      (Fintype.expect_equiv (Equiv.addLeft (L x)) (fun y => f (L x+y)) f (fun _ => rfl))
  have step (t : T) : (𝔼 x, f (L (x+b t))) = 𝔼 x, f (L x) :=
    Fintype.expect_equiv (Equiv.addRight (b t)) _ _ (fun _ => rfl)
  have key := expect_comm univ univ (fun x t => f (L (x+b t)))
  simpa only [eq, step, Fintype.expect_const] using key.symm

theorem final_group (b : T →+ A) (hb : ∀ t, L (b t) = t)
    (k : Lift L r g) (f : T → ℂ) :
    ‖𝔼 x, f (L x)*g x‖^2 ≤ energy [r] f := by
  let a := fun x => f (L x)*g x
  have h (x : A) : smooth k.sectionMap a x = smooth r f (L x)*g x := by
    simp only [a, smooth, map_add, k.right, k.invariant, ← expect_mul]
  calc
    _ = ‖𝔼 x, smooth k.sectionMap a x‖^2 := by rw [mean_smooth]
    _ ≤ (𝔼 x, ‖smooth k.sectionMap a x‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (triangle _) _
    _ ≤ 𝔼 x, ‖smooth k.sectionMap a x‖^2 := square _
    _ = _ := by
      simp only [h, norm_mul, k.unit, mul_one, energy]
      exact projection b hb (fun y => ‖smooth r f y‖^2)

omit [Fintype T] in
theorem next_group (k : Lift L r g) (f : T → ℂ) (v : A → ℂ) :
    ‖𝔼 x, f (L x)*(g x*v x)‖^2 ≤
      𝔼 t, ‖𝔼 x, diff f (r t) (L x)*diff v (k.sectionMap t) x‖ := by
  have h (t : S) (x : A) :
      diff (fun z => f (L z)*(g z*v z)) (k.sectionMap t) x =
      diff f (r t) (L x)*diff v (k.sectionMap t) x := by
    have unit : g x * conj (g x) = 1 := by
      rw [Complex.mul_conj, ← Complex.sq_norm, k.unit]
      norm_num
    simp only [diff, map_add, k.right, k.invariant, map_mul]
    linear_combination (f (L x) * conj (f (L x + r t)) * v x * conj (v (x+k.sectionMap t))) * unit
  simpa only [h] using differencing k.sectionMap (fun x => f (L x)*(g x*v x))

theorem directional_bound (b : T →+ A) (hb : ∀ t, L (b t) = t)
    (h : Groups L rs u) (f : T → ℂ) :
    ‖𝔼 x, f (L x)*u x‖^(2^rs.length : ℕ) ≤ energy rs f := by
  induction rs generalizing u f with
  | nil => cases h
  | cons r rs ih =>
    cases h with
    | single k => simpa using final_group b hb k f
    | @cons _ _ g v k hv =>
      cases rs with
      | nil => cases hv
      | cons s ss =>
        rw [List.length_cons, pow_succ' (2 : ℕ), pow_mul, energy]
        refine (pow_le_pow_left₀ (sq_nonneg _) (next_group k f v) _).trans ?_
        refine (jensen _ (fun _ => norm_nonneg _) _).trans ?_
        exact expect_le_expect (fun t _ =>
          ih (hv.derivative (k.sectionMap t)) (diff f (r t)))

end AkitaDirections
