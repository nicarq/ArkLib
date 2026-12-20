import Mathlib

namespace AkitaSignedDigits

theorem nextDigit {x y h b s c : ℤ} (hh : h ≠ 0) (hs : s = 1 ∨ s = -1)
    (low : x ≡ y [ZMOD h]) :
    (s * x + c) / h ≡ (s * y + c) / h [ZMOD b] ↔ x ≡ y [ZMOD h * b] := by
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp low
  have e : s * y + c = s * x + c + h * (s * t) := by
    linear_combination s * ht
  rw [e, Int.add_mul_ediv_left _ _ hh, Int.modEq_iff_dvd, Int.modEq_iff_dvd, add_sub_cancel_left]
  constructor
  · rintro ⟨w, hw⟩
    have sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    refine ⟨s * w, ?_⟩
    linear_combination ht + h * s * hw - h * t * sq
  · rintro ⟨w, hw⟩
    refine ⟨s * w, ?_⟩
    apply mul_left_cancel₀ hh
    linear_combination s * hw - s * ht

theorem lower {x y : ℤ} (s c : ℕ → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (n : ℕ) :
    (∀ i < n, (s i * x + c i) / 8 ^ i ≡ (s i * y + c i) / 8 ^ i [ZMOD 8]) ↔
      x ≡ y [ZMOD 8 ^ n] := by
  induction n with
  | zero =>
    simp [Int.modEq_iff_dvd]
  | succ n ih =>
    rw [pow_succ]
    constructor
    · intro h
      have l := ih.mp (fun i hi => h i (by omega))
      exact (nextDigit (by positivity) (hs n) l).mp (h n (by omega))
    · intro h
      have l := h.of_dvd (dvd_mul_right _ _)
      intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hit
      · exact (nextDigit (by positivity) (hs i) l).mpr h
      · exact ih.mpr l i hit

theorem parity {x y : ℤ} (s c : ℕ → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (n : ℕ) :
    ((∀ i < n, (s i * x + c i) / 8 ^ i ≡ (s i * y + c i) / 8 ^ i [ZMOD 8]) ∧
      (s n * x + c n) / 8 ^ n ≡ (s n * y + c n) / 8 ^ n [ZMOD 2]) ↔
      x ≡ y [ZMOD 8 ^ n * 2] := by
  rw [lower s c hs]
  constructor
  · exact fun ⟨l, h⟩ => (nextDigit (by positivity) (hs n) l).mp h
  · intro h
    have l := h.of_dvd (dvd_mul_right _ _)
    exact ⟨l, (nextDigit (by positivity) (hs n) l).mpr h⟩

theorem full {x y : ℤ} (s c : ℕ → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (close : (y - x).natAbs < 8 ^ 11)
    (same : ∀ i < 11, (s i * x + c i) / 8 ^ i ≡ (s i * y + c i) / 8 ^ i [ZMOD 8]) :
    x = y := by
  have hd := Int.modEq_iff_dvd.mp ((lower s c hs 11).mp same)
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using close))).symm

end AkitaSignedDigits
