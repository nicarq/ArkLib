import Charges

namespace AkitaColumns

noncomputable def signedTail : List ℕ → ℤ → ℝ
  | [], t => if t ≤ 0 then 1 else 0
  | a :: xs, t => (signedTail xs (t-a) + signedTail xs (t+a))/2

def variance : List ℕ → ℕ
  | [] => 0
  | a :: xs => a*a + variance xs

def descending : ℕ → List ℕ → Prop
  | _, [] => True
  | h, a :: xs => 0 < a ∧ a ≤ h ∧ descending a xs

theorem signedReflection (xs : List ℕ) (t : ℤ) :
    signedTail xs t + signedTail xs (1-t) = 1 := by
  induction xs generalizing t with
  | nil =>
    simp only [signedTail]
    split_ifs <;> first | omega | norm_num
  | cons a xs ih =>
    rw [signedTail, signedTail]
    have h := ih (t+a)
    have g := ih (t-a)
    rw [show 1-(t+(a:ℤ))=1-t-a by ring] at h
    rw [show 1-(t-(a:ℤ))=1-t+a by ring] at g
    linarith

theorem signedAntitone (xs : List ℕ) : Antitone (signedTail xs) := by
  induction xs with
  | nil =>
    intro x y h
    simp only [signedTail]
    split_ifs <;> first | omega | norm_num
  | cons a xs ih =>
    intro x y h
    simp only [signedTail]
    exact div_le_div_of_nonneg_right
      (add_le_add (ih (by omega)) (ih (by omega))) (by norm_num)

theorem halfTail (xs : List ℕ) (t : ℤ) (ht : 0 < t) : signedTail xs t ≤ 1/2 := by
  have h := signedAntitone xs (show 1-t ≤ t by omega)
  linarith [signedReflection xs t]

theorem outside (xs : List ℕ) (h : ℕ) (t : ℤ) (hs : descending h xs)
    (ht : (xs.length:ℤ)*h < t) : signedTail xs t = 0 := by
  induction xs generalizing h t with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero, zero_mul] at ht
    simp [signedTail,not_le.mpr ht]
  | cons a xs ih =>
    obtain ⟨ha,hab,hs⟩ := hs
    rw [List.length_cons, Nat.cast_add, Nat.cast_one] at ht
    have e := mul_le_mul_of_nonneg_left (show (a:ℤ) ≤ h by exact_mod_cast hab)
      (show (0:ℤ) ≤ xs.length by positivity)
    rw [signedTail, ih a _ hs (by nlinarith), ih a _ hs (by nlinarith)]
    norm_num

theorem tableBound (p : ℕ → ℕ → ℤ → ℝ)
    (positive : ∀ h v t, 0 ≤ p h v t)
    (base : ∀ h t, signedTail [] t ≤ p h 0 t)
    (near : ∀ h xs t, descending h xs → xs.length ≤ 372 →
      t ≤ 0 → signedTail xs t ≤ p h (variance xs) t)
    (step : ∀ (h a v : ℕ) (t : ℤ), 0 < a → a ≤ h → 0 < t → t ≤ 372*(a:ℤ) →
      min (1/2) ((p a v (t-a) + p a v (t+a))/2) ≤ p h (a*a+v) t)
    (xs : List ℕ) (h : ℕ) (t : ℤ) (sorted : descending h xs) (hn : xs.length ≤ 372) :
    signedTail xs t ≤ p h (variance xs) t := by
  induction xs generalizing h t with
  | nil => exact base h t
  | cons a xs ih =>
    rcases le_or_gt t 0 with ht|ht
    · exact near h (a::xs) t sorted hn ht
    obtain ⟨ha,hab,hs⟩ := sorted
    have hk : xs.length ≤ 372 := by simp only [List.length_cons] at hn; omega
    by_cases inRange : t ≤ 372*(a:ℤ)
    · apply le_trans _ (step h a (variance xs) t ha hab ht inRange)
      refine le_min (halfTail _ _ ht) ?_
      rw [signedTail]
      exact div_le_div_of_nonneg_right
        (add_le_add (ih a (t-a) hs hk) (ih a (t+a) hs hk)) (by norm_num)
    · have bound := mul_le_mul_of_nonneg_right
        (show ((a::xs).length:ℤ) ≤ 372 by exact_mod_cast hn) (Int.natCast_nonneg a)
      rw [outside (a::xs) a t ⟨ha,le_rfl,hs⟩ (lt_of_le_of_lt bound (lt_of_not_ge inRange))]
      exact positive _ _ _

end AkitaColumns
