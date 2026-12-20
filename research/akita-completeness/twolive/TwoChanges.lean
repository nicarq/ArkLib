import Derivative

open AkitaDerivative Finset
open scoped BigOperators ComplexConjugate

namespace AkitaTwoChanges

variable {V D G H K ι : Type*} [AddCommGroup V] [AddCommGroup D] [AddCommGroup G]
  [AddCommGroup H] [AddCommGroup K] [Fintype ι]

structure Row (V D G : Type*) [AddCommGroup V] [AddCommGroup D] [AddCommGroup G] where
  digits : V → D
  offset : D →+ G
  slope : V →+ (D →+ G)

def Row.value (u : Row V D G) (x : V) : G := (u.offset + u.slope x) (u.digits x)

def delta (a : V) (f : V → G) (x : V) : G := f (x+a) - f x

def Fixed (d : V → D) (a : V) : Prop := ∀ x, d (x+a) = d x

def Twice (d : V → D) (a b c : V) : Prop :=
  (Fixed d a ∧ Fixed d b) ∨ (Fixed d b ∧ Fixed d c) ∨ (Fixed d c ∧ Fixed d a)

theorem swap (a b : V) (f : V → G) : delta a (delta b f) = delta b (delta a f) := by
  funext x
  unfold delta
  rw [add_right_comm x a b]
  abel

theorem affine (u : Row V D G) (c : V) (hc : Fixed u.digits c) :
    delta c u.value = fun x => u.slope c (u.digits x) := by
  ext x
  simp [delta, Row.value, hc x]

theorem isolated (u : Row V D G) (a b c : V) (hc : Fixed u.digits c) (x : V) :
    delta c (delta b (delta a u.value)) x = u.slope c (delta b (delta a u.digits) x) := by
  rw [swap c b, swap c a, affine u c hc]
  simp only [delta, map_sub]

theorem cancellation (u : Row V D G) (a b c : V) (h : Twice u.digits a b c) :
    delta c (delta b (delta a u.value)) = 0 := by
  have aux (r s : V) (hr : Fixed u.digits r) (hs : Fixed u.digits s) :
      delta s (delta r u.value) = 0 := by
    rw [affine u r hr]
    funext x
    simp [delta, hs x]
  rcases h with h | h | h
  · rw [aux a b h.1 h.2]
    ext x
    simp [delta]
  · rw [swap b a, swap c a, aux b c h.1 h.2]
    ext x
    simp [delta]
  · rw [swap c b, swap c a, aux c a h.1 h.2]
    ext x
    simp [delta]

def phase (u : Row V D G) (v : ι → Row V D G) (x : V) := u.value x + ∑ i, (v i).value x

theorem translation (u : Row V D G) (v : ι → Row V D G) (a b c : V)
    (hc : Fixed u.digits c) (hv : ∀ i, Twice (v i).digits a b c) (x : V) :
    delta c (delta b (delta a (phase u v))) x =
      u.slope c (delta b (delta a u.digits) x) := by
  have dist (r : V) (f : V → G) (g : ι → V → G) :
      delta r (fun y => f y + ∑ i, g i y) =
      fun y => delta r f y + ∑ i, delta r (g i) y := by
    funext y
    simp only [delta, sum_sub_distrib]
    abel
  unfold phase
  rw [dist a u.value (fun i => (v i).value), dist b, dist c]
  have cancel (i : ι) : delta c (delta b (delta a (v i).value)) x = 0 := by
    rw [cancellation (v i) a b c (hv i)]
    rfl
  simp only [cancel, sum_const_zero, add_zero, isolated u a b c hc]

variable [Fintype V] [Fintype H] [Fintype K]

open Classical in
noncomputable def accepts (χ : G → ℂ) (u : Row V D G) (w : K →+ V)
    (a b x : V) : ℝ :=
  if ∀ t, χ (u.slope (w t) (delta b (delta a u.digits) x)) = 1 then 1 else 0

theorem fourth_power (r s : H →+ V) (f : V → ℂ) :
    ‖𝔼 x, f x‖ ^ 4 ≤ 𝔼 h, 𝔼 k, ‖𝔼 x, diff (diff f (r h)) (s k) x‖ := by
  calc
    _ = (‖𝔼 x, f x‖ ^ 2) ^ 2 := by ring
    _ ≤ (𝔼 h, ‖𝔼 x, diff f (r h) x‖) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) (differencing r f) _
    _ ≤ 𝔼 h, ‖𝔼 x, diff f (r h) x‖ ^ 2 := square _
    _ ≤ _ := expect_le_expect (fun h _ => differencing s (diff f (r h)))

omit [Fintype V] in
theorem kill_mean (f : V → ℂ) (w : K →+ V) (z : K → ℂ) (x : V)
    (action : ∀ t y, f (x + w y + w t) = f (x + w y) * z t)
    (hne : ∃ t, z t ≠ 1) : smooth w f x = 0 := by
  obtain ⟨t, ht⟩ := hne
  have e : smooth w f x * z t = smooth w f x := by
    unfold smooth
    rw [expect_mul]
    refine Fintype.expect_equiv (Equiv.addRight t) _ _ ?_
    intro y
    simp only [Equiv.coe_addRight, map_add, ← add_assoc, action]
  exact (mul_eq_zero.mp (show smooth w f x * (z t - 1) = 0 by
    rw [mul_sub, mul_one, e, sub_self])).resolve_right (sub_ne_zero.mpr ht)

theorem kernel_average (χ : G → ℂ) (hadd : ∀ x y, χ (x+y) = χ x * χ y)
    (hu : ∀ x, ‖χ x‖ = 1) (u : Row V D G) (v : ι → Row V D G)
    (a b : V) (w : K →+ V) (hc : ∀ t, Fixed u.digits (w t))
    (hv : ∀ i t, Twice (v i).digits a b (w t)) :
    ‖𝔼 x, χ (delta b (delta a (phase u v)) x)‖ ≤ 𝔼 x, accepts χ u w a b x := by
  classical
  let F := delta b (delta a (phase u v))
  let f := fun x => χ (F x)
  have bound (x : V) : ‖smooth w f x‖ ≤ accepts χ u w a b x := by
    unfold accepts
    split
    · exact (triangle _).trans (by simp [f, hu])
    next h =>
      push Not at h
      have act (t y : K) : f (x+w y+w t) =
          f (x+w y) * χ (u.slope (w t) (delta b (delta a u.digits) x)) := by
        have eq := translation u v a b (w t) (hc t) (fun i => hv i t) (x+w y)
        have dig : delta b (delta a u.digits) (x+w y) = delta b (delta a u.digits) x := by
          unfold delta
          rw [add_right_comm x (w y) b, add_right_comm (x+b) (w y) a,
            add_right_comm x (w y) a, hc y, hc y, hc y, hc y]
        rw [dig] at eq
        change F (x+w y+w t) - F (x+w y) = _ at eq
        unfold f
        rw [sub_eq_iff_eq_add.mp eq, hadd, mul_comm]
      rw [kill_mean f w _ x act h, norm_zero]
  change ‖𝔼 x, f x‖ ≤ _
  rw [← mean_smooth w f]
  exact (triangle _).trans (expect_le_expect (fun x _ => bound x))

theorem two_changes (χ : G → ℂ) (hadd : ∀ x y, χ (x+y) = χ x * χ y)
    (hsub : ∀ x y, χ (x-y) = χ x * conj (χ y)) (hu : ∀ x, ‖χ x‖ = 1)
    (u : Row V D G) (v : ι → Row V D G) (r s : H →+ V) (w : K →+ V)
    (hc : ∀ t, Fixed u.digits (w t))
    (hv : ∀ h k i t, Twice (v i).digits (r h) (s k) (w t)) :
    ‖𝔼 x, χ (phase u v x)‖ ^ 4 ≤ 𝔼 h, 𝔼 k, 𝔼 x, accepts χ u w (r h) (s k) x := by
  refine (fourth_power r s _).trans ?_
  refine expect_le_expect (fun h _ => expect_le_expect (fun k _ => ?_))
  have eq (a b x : V) :
      diff (diff (fun z => χ (phase u v z)) a) b x = χ (delta b (delta a (phase u v)) x) := by
    let f := phase u v
    have sign : delta b (delta a f) x = (f x - f (x+a)) - (f (x+b) - f (x+b+a)) := by
      unfold delta
      abel
    change diff (diff (fun z => χ (f z)) a) b x = χ (delta b (delta a f) x)
    rw [sign, hsub, hsub, hsub]
    rfl
  simp only [eq]
  exact kernel_average χ hadd hu u v _ _ w hc (hv h k)

end AkitaTwoChanges
