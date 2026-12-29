import OutputLaw

open Finset

namespace AkitaOriginal.Stock.ThirdDeficit

def reads (p : Fin 128) : Finset ℕ :=
  let t := 4 * (p.val % 16)
  let j := p.val / 16 % 4
  if j = 0 then {t + p.val / 64 * 64}
  else if p.val < 64 then {t + j, t + 64 + (4 - j)}
  else {t + 64 + j, t + (4 - j)}

private theorem pack_at (x : Vector) (n : ℕ) (p : Fin 128) :
    pack x (n * 128 + p.val) =
      let t := 4 * (p.val % 16)
      let j := p.val / 16 % 4
      if j = 0 then x (n * 128 + (t + p.val / 64 * 64))
      else if p.val < 64 then x (n * 128 + (t + j)) + x (n * 128 + (t + (64 + (4 - j))))
      else x (n * 128 + (t + (64 + j))) - x (n * 128 + (t + (4 - j))) := by
  have hp := p.isLt
  have hs : (n * 128 + p.val) % 128 = p.val := by omega
  have hd : (n * 128 + p.val) / 128 = n := by omega
  have ht : (n * 128 + p.val) % 16 = p.val % 16 := by omega
  have hj : (n * 128 + p.val) / 16 % 4 = p.val / 16 % 4 := by omega
  simp only [pack, hs, hd, ht, hj, Nat.add_assoc]

theorem pack_local (x y : Vector) (n : ℕ) (p : Fin 128)
    (h : ∀ i ∈ reads p, x (n * 128 + i) = y (n * 128 + i)) :
    pack x (n * 128 + p.val) = pack y (n * 128 + p.val) := by
  simp only [pack_at, reads, Nat.add_assoc] at *
  split_ifs at h ⊢ <;> simp [h]

private def owner (d h : ℕ) : ℕ :=
  64 * h + d % 64 / 4 + 16 * (if d / 64 = h then d % 4 else (4 - d % 4) % 4)

private theorem exact_owner : ∀ p : Fin 128, ∀ d ∈ reads p,
    d < 128 ∧ owner d (p.val / 64) = p.val := by
  decide +kernel

private theorem same_half {p q : Fin 128} {d : ℕ} (hp : d ∈ reads p) (hq : d ∈ reads q)
    (he : p.val / 64 = q.val / 64) : p = q := by
  apply Fin.ext
  exact (exact_owner p d hp).2.symm.trans
    ((congrArg (owner d) he).trans (exact_owner q d hq).2)

private theorem incidence (d : ℕ) (S : Finset (Fin 128)) (t : Fin 128 → Fin 128)
    (ht : Function.Injective t) :
    (S.filter fun s => d ∈ reads (t s)).card ≤ 2 := by
  have b : (S.filter fun s => d ∈ reads (t s)).card ≤ (range 2).card := by
    apply card_le_card_of_injOn (fun s => (t s).val / 64)
    · intro x _
      apply mem_range.mpr
      change (t x).val / 64 < 2
      omega
    · intro x hx y hy he
      exact ht (same_half (mem_filter.mp hx).2 (mem_filter.mp hy).2 he)
  simpa only [card_range] using b

theorem overlap (d : ℕ) (S : Finset (Fin 128)) (i j : Fin 128) :
    (S.filter fun s => d ∈ reads (i - s) ∨ d ∈ reads (j - s)).card ≤ 4 := by
  have h (t : Fin 128) := incidence d S (fun s => t - s) (by
    intro a b e
    exact sub_right_injective e)
  rw [filter_or]
  exact (card_union_le _ _).trans (Nat.add_le_add (h i) (h j))

private def low (d : ℕ) := if d < 64 then d else d % 64 / 4 * 4 + (4 - d % 4)
private def high (d : ℕ) := if d < 64 then d / 4 * 4 + 64 + (4 - d % 4) else d

private theorem digit_table : ∀ p : Fin 128, ∀ d ∈ reads p,
    (d % 4 = 0 → p.val / 64 = d / 64) ∧
    (d % 4 ≠ 0 →
      let t := 4 * (p.val % 16)
      let j := p.val / 16 % 4
      j ≠ 0 ∧ low d < 64 ∧ 64 ≤ high d ∧ high d < 128 ∧
        (p.val < 64 → t + j = low d ∧ t + (64 + (4 - j)) = high d) ∧
        (64 ≤ p.val → t + (64 + j) = high d ∧ t + (4 - j) = low d)) := by
  decide +kernel

theorem shared_pair {p q : Fin 128} {d : ℕ} (hp : d ∈ reads p) (hq : d ∈ reads q)
    (hlt : p.val < q.val) :
    ∃ a b : ℕ, a < 64 ∧ 64 ≤ b ∧ b < 128 ∧ ∀ (x : Vector) (n : ℕ),
      pack x (n * 128 + p.val) = x (n * 128 + a) + x (n * 128 + b) ∧
      pack x (n * 128 + q.val) = x (n * 128 + b) - x (n * 128 + a) := by
  have ne : p.val / 64 ≠ q.val / 64 := fun h => (ne_of_lt hlt) (congrArg Fin.val (same_half hp hq h))
  have hd : d % 4 ≠ 0 := fun h =>
    ne (((digit_table p d hp).1 h).trans ((digit_table q d hq).1 h).symm)
  have l : p.val < 64 := by omega
  have u : 64 ≤ q.val := by omega
  obtain ⟨jp, ha, hb, hc, L, _⟩ := (digit_table p d hp).2 hd
  obtain ⟨jq, _, _, _, _, U⟩ := (digit_table q d hq).2 hd
  refine ⟨low d, high d, ha, hb, hc, fun x n => ?_⟩
  simp only [pack_at, jp, jq, l, not_lt.mpr u, ↓reduceIte, (L l).1, (L l).2, (U u).1, (U u).2, and_self]

end AkitaOriginal.Stock.ThirdDeficit
