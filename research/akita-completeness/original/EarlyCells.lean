import StockFold

namespace AkitaOriginal.Stock

def DigitSource (half : ℕ) (x : Vector) : Prop :=
  ∀ j, -(half : ℤ) ≤ x j ∧ x j < half

variable {a : ℕ}

theorem decompose_digits (ha : 0 < a) (n d : ℕ) (x : Vector) :
    DigitSource a (decompose (2 * a) n d x) := by
  intro j
  unfold decompose digit
  dsimp only
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  push_cast
  generalize _ + (a : ℤ) = z
  have hneg := Int.emod_nonneg z (by omega : (2 : ℤ) * a ≠ 0)
  have hpos := Int.emod_lt_of_pos z (by omega : 0 < (2 : ℤ) * a)
  omega

private theorem bit_digits (ha : 0 < a) (n : ℕ) (x : Vector) :
    DigitSource a (negBits n x) := by
  intro j
  unfold negBits
  omega

private def Legal (a : ℕ) (ys : Pieces) : Prop := ∀ y ∈ ys, DigitSource a y.2

private theorem digits_concat {ys : Pieces} (ha : 0 < a) (hy : Legal a ys) :
    DigitSource a (concat ys) := by
  induction ys with
  | nil =>
    intro j
    simp only [concat]
    omega
  | cons h t ih =>
    intro j
    simp only [concat]
    split
    · exact hy h (by simp) j
    · exact ih (fun y h => hy y (List.mem_cons_of_mem _ h)) _

private theorem legal_append {xs ys : Pieces} (hx : Legal a xs) (hy : Legal a ys) :
    Legal a (xs ++ ys) := by
  intro z hz
  exact (List.mem_append.mp hz).elim (hx z) (hy z)

private theorem legal_compression (ha : 0 < a) (u : Tape) (s : Level) (hs : s.radix = 2 * a)
    (d b c : ℕ) (y h : Vector) : Legal a (compression u s d b c y h).1 := by
  unfold compression
  dsimp only
  apply legal_append
  · simp [Legal, bit_digits ha]
  · split <;> simp [Legal, quotient, hs, decompose_digits ha]

private theorem legal_suffix (ha : 0 < a) (u : Tape) (s : Level) (hs : s.radix = 2 * a)
    (m : Mask) (t e z td ed : Vector) : Legal a (suffix u s m t e z td ed) := by
  unfold suffix
  dsimp only
  split
  · simp [Legal]
  · apply legal_append
    · split <;> simp [Legal, quotient, hs, decompose_digits ha]
    · exact legal_append (legal_compression ha u s hs _ _ _ _ _)
        (legal_compression ha u s hs _ _ _ _ _)

theorem fold_digits (ha : 0 < a) (u : Tape) (s : Level) (hs : s.radix = 2 * a)
    (p : Point) (x : Vector) (m : Mask) :
    DigitSource a (concat (foldParts u s p x m)) := by
  apply digits_concat ha
  unfold foldParts
  dsimp only
  apply legal_append
  · simp [Legal, hs, decompose_digits ha]
  · exact legal_suffix ha u s hs _ _ _ _ _ _

theorem native_digits (f : Coefficients) : DigitSource 64 (native f) :=
  decompose_digits (a := 64) (by decide) _ _ _

theorem first_digits (u : Tape) (p : Point) (x : Vector) (m : Mask) :
    DigitSource 4 (next u root p x m) := by
  rw [next, ite_eq_left rfl]
  exact fold_digits (by decide) u _ rfl p x m

theorem second_digits (u : Tape) (p : Point) (x : Vector) (m : Mask) :
    ∃ y, DigitSource 8 y ∧ next u one p x m = pack y := by
  rw [next, ite_eq_right (by decide : one ≠ root)]
  exact ⟨_, fold_digits (by decide) u _ rfl p x m, rfl⟩

private theorem third_suffix (u : Tape) (m : Mask) (t e z td ed : Vector) :
    DigitSource 1 (concat (suffix u three m t e z td ed)) := by
  apply digits_concat (by decide)
  simp [suffix, three, four, five, compressed, compression, Legal, bit_digits (by decide : 0 < 1)]

theorem third_binary (u : Tape) (p : Point) (x : Vector) (m : Mask)
    (i : ℕ) (hi : 227840 ≤ i) :
    -1 ≤ concat (foldParts u three p x m) i ∧ concat (foldParts u three p x m) i < 1 := by
  have h1 : ¬i < three.zWidth := by change ¬i < 131072; omega
  have h2 : ¬i - three.zWidth < three.blocks * three.openWidth * three.planes := by
    change ¬i - 131072 < 10752
    omega
  have h3 : ¬i - three.zWidth - three.blocks * three.openWidth * three.planes <
      three.blocks * three.tWidth := by
    change ¬i - 131072 - 10752 < 86016
    omega
  simp only [foldParts, List.cons_append, List.nil_append, concat, h1, h2, h3, ↓reduceIte]
  exact third_suffix u m _ _ _ _ _ _

end AkitaOriginal.Stock
