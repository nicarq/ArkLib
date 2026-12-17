import Mathlib

namespace AkitaJoint

variable {K : Type*} [Field K]
variable {I : Type*} [Fintype I] {V W U : Type*}
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]

theorem jointReadout (f : V →ₗ[K] U) (g : W →ₗ[K] U) (v : I → V) (w : I → W)
    (t : I → K) (hv : ∑ i, t i • v i = 0) (hw : ∑ i, t i • w i = 0)
    (seen : I → U) (h : ∀ i, seen i = f (v i) + g (w i)) :
    ∑ i, t i • seen i = 0 := by
  simp only [h, smul_add, Finset.sum_add_distrib, ← map_smul, ← map_sum, hv, hw, map_zero, add_zero]

theorem byLabel {B : Type*} [DecidableEq B] (key : I → B) (read : B → V) (t : I → K)
    (balance : ∀ b, ∑ i ∈ Finset.univ.filter (fun i => key i = b), t i = 0) :
    ∑ i, t i • read (key i) = 0 := by
  have maps : ∀ i ∈ (Finset.univ : Finset I), key i ∈ Finset.univ.image key :=
    fun i hi => Finset.mem_image_of_mem key hi
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  apply Finset.sum_eq_zero
  intro b _
  calc
    _ = ∑ i ∈ Finset.univ.filter (fun i => key i = b), t i • read b := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    _ = 0 := by rw [← Finset.sum_smul, balance, zero_smul]

theorem digitPages {D : Type*} [Fintype D] (v : I → D → V) (radix : D → K) (t : I → K)
    (obs : ∑ i, t i • ∑ d, radix d • v i d = 0) (f : V →ₗ[K] W) :
    ∑ i, t i • ∑ d, radix d • f (v i d) = 0 := by
  simpa only [map_sum, map_smul, map_zero] using congrArg f obs

theorem fixedTranslation (direction : V →ₗ[K] W) (v w : V) (x y : W)
    (cancel : direction v + x = direction w + y) (h : v = w) : x = y := by
  rw [h] at cancel
  exact add_left_cancel cancel

theorem uniquePair {a b c d x y z w : K} (n : a*d-b*c ≠ 0)
    (h : a*x+b*y = a*z+b*w) (g : c*x+d*y = c*z+d*w) : x = z ∧ y = w := by
  have h₁ : (a*d-b*c)*(x-z) = 0 := by linear_combination d*h - b*g
  have h₂ : (a*d-b*c)*(y-w) = 0 := by linear_combination a*g - c*h
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left n),
         sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left n)⟩

theorem countCompletions {A B : Type*} [Fintype A] [Fintype B] {a b c d : K}
    (n : a*d-b*c ≠ 0) (keep : A → B) (x y : A → K) (rhs₁ rhs₂ : B → K)
    (r : ∀ i, a*x i+b*y i = rhs₁ (keep i)) (s : ∀ i, c*x i+d*y i = rhs₂ (keep i))
    (ext : ∀ i j, keep i = keep j → x i = x j → y i = y j → i = j) :
    Fintype.card A ≤ Fintype.card B := by
  apply Fintype.card_le_of_injective keep
  intro i j eq
  obtain ⟨e,f⟩ := uniquePair n ((r i).trans ((congrArg rhs₁ eq).trans (r j).symm))
    ((s i).trans ((congrArg rhs₂ eq).trans (s j).symm))
  exact ext i j eq e f

def detAt (a b c d e f g h x : K) : K :=
  (a*x+e)*(d*x+h) - (b*x+f)*(c*x+g)

theorem twoBadValues {a b c d : K} (ha : a*d-b*c ≠ 0) (e f g h : K)
    (s : Finset K) (hits : ∀ x ∈ s, detAt a b c d e f g h x = 0) : s.card ≤ 2 := by
  by_contra! hcard
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := Finset.two_lt_card_iff.mp hcard
  have eq : (a*d-b*c)*(x-y)*(x-z)*(y-z) = 0 := by
    have p := hits x hx
    have q := hits y hy
    have r := hits z hz
    unfold detAt at p q r
    linear_combination (y-z)*p - (x-z)*q + (x-y)*r
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha (sub_ne_zero.mpr xy))
    (sub_ne_zero.mpr xz)) (sub_ne_zero.mpr yz) eq

theorem packedFailures {A : Type*} (read : A → K) (inj : Function.Injective read)
    {a b c d : K} (ha : a*d-b*c ≠ 0) (e f g h : K)
    (bad : Finset A) (hits : ∀ x ∈ bad, detAt a b c d e f g h (read x) = 0) :
    bad.card ≤ 2 := by
  classical
  rw [← Finset.card_image_of_injective bad inj]
  apply twoBadValues ha e f g h
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  exact hits x hx

end AkitaJoint
