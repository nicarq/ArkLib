import First
import Mathlib.Tactic.Linarith

open Finset
open scoped Classical

namespace AkitaOriginal.Stock.Initial

/-- Apply to the projective classes of the nonzero columns on each of the two factors. -/
theorem common_pair {I A B : Type*} (f : I → A) (g : I → B)
    (hf : ∃ i j, f i ≠ f j) (hg : ∃ i j, g i ≠ g j) :
    ∃ i j, f i ≠ f j ∧ g i ≠ g j := by
  obtain ⟨i, j, h⟩ := hf
  by_cases hij : g i = g j
  · obtain ⟨a, b, hab⟩ := hg
    have : ∃ k, g i ≠ g k := by
      by_cases e : g i = g a
      · exact ⟨b, e ▸ hab⟩
      · exact ⟨a, e⟩
    obtain ⟨k, hk⟩ := this
    by_cases e : f i = f k
    · exact ⟨j, k, fun e' => h (e.trans e'.symm), fun e' => hk (hij.trans e')⟩
    · exact ⟨i, k, e, hk⟩
  · exact ⟨i, j, h, hij⟩

theorem slice_margin {h k p : ℕ} (hk : 2 ≤ k) (hs : h ≤ 8*k)
    (hp : (p = 1 ∧ h+7 ≤ 8*k) ∨ p = 2) :
    4001*h + 4096 + 1138 ≤ 32767*k + 1858*p ∧
    6144*(h/2) + 8192 + 1138 ≤ 32767*k := by
  omega

abbrev Slice := Fin 256 → Word

def firstBit (s : Fin 8) : ℕ := if s.val < 2 then 19 else 18

theorem visible (s : Fin 8) (i : Fin 256) (b : Fin 32) :
    let pos := 128 * 2048 + 50688 + 2048*b.val + 256*s.val + i.val
    (171 * 2048 ≤ pos ∧ pos < 184 * 2048) ↔
      firstBit s ≤ b.val ∧ b.val < firstBit s + 13 := by
  dsimp only [firstBit]
  split <;> omega

theorem in_row (c j : ℕ) (hc : 171 ≤ c) (hc' : c < 184) (hj : j < 48) :
    (48 * c + j) / 1024 = 8 := by omega

def shown (s : Fin 8) (x : Word) : ℕ := x.val / 2 ^ firstBit s % 8192

def rest (s : Fin 8) (x : Word) : Fin (2^19) :=
  ⟨x.val % 2 ^ firstBit s + 2 ^ firstBit s * (x.val / 2 ^ (firstBit s + 13)), by
    have hx : x.val < 4294967197 := x.isLt
    unfold firstBit
    split <;> norm_num <;> omega⟩

theorem recover (s : Fin 8) {x y : Word} (hv : shown s x = shown s y)
    (hr : rest s x = rest s y) : x = y := by
  have h := congrArg Fin.val hr
  apply Fin.ext
  simp only [shown, rest, firstBit] at hv h
  split at hv <;> simp_all only [↓reduceIte] <;> norm_num at hv h <;> omega

private theorem count_section {X A B : Type} [Fintype X] [Fintype B] [DecidableEq A]
    (V : Finset A) (f : X → A) (g : X → B)
    (hi : ∀ x y, f x = f y → g x = g y → x = y) :
    #{x | f x ∈ V} ≤ #V * Fintype.card B := by
  let u (x : X) := (f x, g x)
  have hu : Function.Injective u := by
    intro x y h
    exact hi x y (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hb := card_le_card_of_injOn (s := {x | f x ∈ V})
    (t := V ×ˢ (univ : Finset B)) u (by
      intro x hx
      exact mem_product.mpr ⟨(mem_filter.mp hx).2, mem_univ _⟩) hu.injOn
  simpa only [card_product, card_univ] using hb

private theorem card_words (n d : ℕ) : Fintype.card (Fin d → Fin n) = n ^ d := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- A candidate list can depend on the earlier observations held fixed on a uniform slice. -/
theorem list_size (s : Fin 8) (V : Finset (Fin 256 → ℕ)) :
    #{x : Slice | (fun i => shown s (x i)) ∈ V} ≤ #V * (2 ^ 19) ^ 256 := by
  rw [← card_words (2^19) 256]
  refine count_section V (fun (x : Slice) i => shown s (x i))
    (fun x i => rest s (x i)) ?_
  intro x y hv hr
  funext i
  exact recover s (congrFun hv i) (congrFun hr i)

/-- In counts on the uniform slice, include a separate exceptional mass of 2⁻¹¹³⁶. -/
theorem six_row_count (s : Fin 8) (V : Finset (Fin 256 → ℕ))
    (h : #V ≤ 2 * 4096 * 2 ^ (512 * 6)) :
    Fintype.card Slice + 2 ^ 1136 * #{x : Slice | (fun i => shown s (x i)) ∈ V} ≤
      2 ^ (1136 - 242) * Fintype.card Slice := by
  have t := (list_size s V).trans (Nat.mul_le_mul_right _ h)
  refine (Nat.add_le_add_left (Nat.mul_le_mul_left (2^1136) t) _).trans ?_
  rw [show Fintype.card Slice = modulus ^ 256 from card_words modulus 256]
  rw [show (1136-242:ℕ) = 149 * 6 by decide, pow_mul 2 149 6,
    show (1136:ℕ) = 142 * 8 by decide, pow_mul 2 142 8,
    show (512*6:ℕ) = 128 * 24 by decide, pow_mul 2 128 24]
  decide

end AkitaOriginal.Stock.Initial
