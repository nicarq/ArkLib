module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace AkitaPaired

open Module

section

variable {F K W : Type*} [Field F] [Field K] [Algebra F K]
  [FiniteDimensional F K] [AddCommGroup W] [Module F W]

theorem two_kernel_rows (R : K →ₗ[F] W) (t : K)
    (hK : finrank F K = 4) (hR : finrank F (LinearMap.range R) ≤ 1) :
    ∃ u : K, u ≠ 0 ∧ R u = 0 ∧ R (t * u) = 0 := by
  let g := R.rangeRestrict
  let f := g.prod (g.comp (LinearMap.mulLeft F t))
  have h : finrank F (LinearMap.range R × LinearMap.range R) < finrank F K := by
    rw [finrank_prod, hK]
    omega
  obtain ⟨u, hu, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := f) h)
  rw [LinearMap.mem_ker] at hu
  change (g u, g (t * u)) = 0 at hu
  rw [Prod.mk_eq_zero] at hu
  exact ⟨u, hne, congrArg Subtype.val hu.1, congrArg Subtype.val hu.2⟩

end

section

variable {E : Type*} [Field E]

def turn (x : E × E) : E × E := (x.2, 2 * x.1)

def coupled (Z c d : E) (x : E × E) : E × E :=
  ((c - Z * d) * x.1 + Z * d * x.2, (d - c) * x.1 + c * x.2)

def onLine (t : E) (x : E × E) : Prop := x.2 = t * x.1

theorem commutator {Z c d : E} {A B : E × E}
    (h₀ : A + coupled Z c d B = 0)
    (h₂ : turn A + coupled Z c d (turn B) = 0) :
    (c + (2 * Z - 1) * d) * B.1 = Z * d * B.2 ∧
    (c + (2 * Z - 1) * d) * B.2 = 2 * Z * d * B.1 := by
  have a := congrArg Prod.fst h₀
  have b := congrArg Prod.snd h₀
  have u := congrArg Prod.fst h₂
  have v := congrArg Prod.snd h₂
  simp only [turn, coupled, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at a b u v
  constructor
  · linear_combination u - b
  · linear_combination 2 * a - v

theorem same_line {Z c d t : E} {A B : E × E} (hZ : Z ≠ 0)
    (hT : c ≠ 0 ∨ d ≠ 0) (ht : t ^ 2 = 2)
    (h₀ : A + coupled Z c d B = 0)
    (h₂ : turn A + coupled Z c d (turn B) = 0) :
    (onLine t A ∧ onLine t B) ∨ (onLine (-t) A ∧ onLine (-t) B) := by
  obtain ⟨h, k⟩ := commutator h₀ h₂
  have hsq : B.2 ^ 2 = (t * B.1) ^ 2 := by
    by_cases hd : d = 0
    · have hc := hT.resolve_right (not_not.mpr hd)
      simp [hd, hc] at h k
      rw [h, k]
      simp
    apply mul_left_cancel₀ (mul_ne_zero hZ hd)
    rw [mul_pow, ht]
    linear_combination B.1 * k - B.2 * h
  have both (s : E) (hs : s ^ 2 = 2) (hB : B.2 = s * B.1) :
      onLine s A ∧ onLine s B := by
    refine ⟨?_, hB⟩
    have a := congrArg Prod.fst h₀
    have u := congrArg Prod.fst h₂
    simp only [turn, coupled, Prod.fst_add, Prod.fst_zero] at a u
    unfold onLine
    rw [hB] at u
    rw [hB] at a
    linear_combination u - s * a + Z * d * B.1 * hs
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hb | hb
  · exact Or.inl (both t ht hb)
  · exact Or.inr (both (-t) (by simpa using ht) (by simpa using hb))

def inOrbitSpan (A B X : E × E) : Prop :=
  ∃ a b c d : E, X = a • A + b • turn A + c • B + d • turn B

theorem inverse_action {t : E} {A B X : E × E} (ht : t ^ 2 = 2)
    (hA : onLine t A) (hB : onLine t B) (hX : inOrbitSpan A B X) : onLine t X := by
  obtain ⟨a, b, c, d, rfl⟩ := hX
  unfold onLine at *
  change a * A.2 + b * (2 * A.1) + c * B.2 + d * (2 * B.1) =
    t * (a * A.1 + b * A.2 + c * B.1 + d * B.2)
  rw [hA, hB]
  linear_combination -(b * A.1 + d * B.1) * ht

variable {F K W : Type*} [Field F] [Field K] [Algebra F K]
  [FiniteDimensional F K] [AddCommGroup W] [Module F W]

theorem paired_obstruction (R : K →ₗ[F] W) (j : K) (X Y : K → E × E)
    (Z c d t : E) (hZ : Z ≠ 0) (hT : c ≠ 0 ∨ d ≠ 0) (ht : t ^ 2 = 2)
    (hK : finrank F K = 4) (hR : finrank F (LinearMap.range R) ≤ 1)
    (hread : ∀ u, R u = 0 → X u + coupled Z c d (Y u) = 0)
    (hturn : ∀ u, X (j * u) = turn (X u) ∧ Y (j * u) = turn (Y u))
    (hinv : ∀ u, u ≠ 0 → inOrbitSpan (X u) (Y u) (X 1) ∧
      inOrbitSpan (X u) (Y u) (Y 1)) :
    (onLine t (X 1) ∧ onLine t (Y 1)) ∨ (onLine (-t) (X 1) ∧ onLine (-t) (Y 1)) := by
  obtain ⟨u, hne, hu, hj⟩ := two_kernel_rows R j hK hR
  obtain ⟨hx, hy⟩ := hinv u hne
  have h₂ := hread (j * u) hj
  rw [(hturn u).1, (hturn u).2] at h₂
  rcases same_line hZ hT ht (hread u hu) h₂ with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨inverse_action ht a b hx, inverse_action ht a b hy⟩
  · have ht' : (-t) ^ 2 = 2 := by simpa using ht
    exact Or.inr ⟨inverse_action ht' a b hx, inverse_action ht' a b hy⟩

end

end AkitaPaired
