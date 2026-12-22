import Pool.MissingRows

namespace PooledCost.WindowChains

def length (m n w : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (min m n), min w (m + n - 1 - 2*j)

theorem align (x y : ℕ → ℤ) (hx : StrictMono x) (hy : StrictMono y)
    (p q : ℕ × ℕ)
    (same : min p.1 p.2 = min q.1 q.2)
    (value : x p.1 - y p.2 = x q.1 - y q.2) : p = q := by
  have e : p.1 = q.1 := by
    rcases lt_trichotomy p.1 q.1 with h | h | h
    · have h₁ := hx h
      have h₂ : p.2 < q.2 := hy.lt_iff_lt.mp (by omega)
      omega
    · exact h
    · have h₁ := hx h
      have h₂ : q.2 < p.2 := hy.lt_iff_lt.mp (by omega)
      omega
  refine Prod.ext e (hy.injective ?_)
  rw [e] at value
  omega

theorem count (x y : ℕ → ℤ) (hx : StrictMono x) (hy : StrictMono y)
    (m n w : ℕ) (s : Finset (ℕ × ℕ))
    (inside : ∀ p ∈ s, p.1 < m ∧ p.2 < n)
    (read : ∀ p ∈ s, 0 ≤ x p.1 - y p.2 ∧ x p.1 - y p.2 < w) :
    s.card ≤ length m n w := by
  have maps : Set.MapsTo (fun p : ℕ × ℕ => min p.1 p.2) ↑s
      ↑(Finset.range (min m n)) := by
    intro p hp
    have z := inside p hp
    exact Finset.mem_range.mpr (by dsimp only; omega)
  rw [Finset.card_eq_sum_card_fiberwise maps]
  apply Finset.sum_le_sum
  intro j _
  apply le_min
  · rw [← Finset.card_range w]
    apply Finset.card_le_card_of_injOn (fun p => (x p.1 - y p.2).toNat)
    · intro p hp
      have a := read p (Finset.mem_filter.mp hp).1
      exact Finset.mem_range.mpr (by dsimp only; omega)
    · intro p hp q hq eq
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hp
      obtain ⟨h₃,h₄⟩ := Finset.mem_filter.mp hq
      apply align x y hx hy p q (h₂.trans h₄.symm)
      have a := read p h₁
      have b := read q h₃
      change (x p.1 - y p.2).toNat = (x q.1 - y q.2).toNat at eq
      omega
  · rw [← Finset.card_range (m+n-1-2*j)]
    apply Finset.card_le_card_of_injOn (fun p => p.1 + n - p.2 - j - 1)
    · intro p hp
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hp
      have a := inside p h₁
      exact Finset.mem_range.mpr (by dsimp only; omega)
    · intro p hp q hq eq
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hp
      obtain ⟨h₃,h₄⟩ := Finset.mem_filter.mp hq
      have a := inside p h₁
      have b := inside q h₃
      change p.1 + n - p.2 - j - 1 = q.1 + n - q.2 - j - 1 at eq
      exact Prod.ext (by omega) (by omega)


theorem projected (J dropped δ z a : ℕ) (lost rank : Fin 8 → ℕ)
    (size : dropped ≤ J) (window : J ≤ 64)
    (scatter : 8*z ≤ 2048*(64-dropped)+1024*δ)
    (filter : (∑ i, lost i) ≤ z + 8*(64-dropped))
    (free : ∀ i, 256*(J-dropped) ≤ rank i + lost i + a) :
    8*(256*J) ≤ (∑ i, rank i)+8*(2112+16*δ+a+224*dropped) := by
  have total : ∑ _i : Fin 8, 256*(J-dropped) ≤ ∑ i, (rank i + lost i + a) :=
    Finset.sum_le_sum fun i _ => free i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at total
  omega

theorem projectedHalf (J dropped δ z a : ℕ) (lost rank : Fin 8 → ℕ)
    (size : dropped ≤ J) (window : J ≤ 64)
    (scatter : 8*z ≤ 2048*(64-dropped)+1024*δ)
    (filter : 2*(∑ i, lost i) ≤ z)
    (free : ∀ i, 128*(J-dropped) ≤ rank i + lost i + a) :
    8*(128*J) ≤ (∑ i, rank i)+8*(1024+8*δ+a+112*dropped) := by
  have total : ∑ _i : Fin 8, 128*(J-dropped) ≤ ∑ i, (rank i + lost i + a) :=
    Finset.sum_le_sum fun i _ => free i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at total
  omega

theorem weighted (n : ℕ) (a b drops : ℕ → ℕ)
    (pref : ∀ i < n, ∑ j ∈ Finset.range (i+1), b j ≤ ∑ j ∈ Finset.range (i+1), a j) :
    ∑ j ∈ Finset.range n, b j * (∑ i ∈ Finset.range n, if j ≤ i then drops i else 0) ≤
    ∑ j ∈ Finset.range n, a j * (∑ i ∈ Finset.range n, if j ≤ i then drops i else 0) := by
  have reorder (f : ℕ → ℕ) (i : ℕ) (hi : i < n) :
      ∑ j ∈ Finset.range n, f j * (if j ≤ i then drops i else 0) =
        (∑ j ∈ Finset.range (i+1), f j) * drops i := by
    rw [Finset.sum_mul]
    symm
    refine Finset.sum_congr rfl (g := fun j => f j * (if j ≤ i then drops i else 0)) ?_ |>.trans ?_
    · intro j hj
      have := Finset.mem_range.mp hj
      rw [ite_eq_left (by omega)]
    · refine Finset.sum_subset (Finset.range_mono hi) ?_
      intro j _ hj
      simp only [Finset.mem_range] at hj
      rw [ite_eq_right (by omega), mul_zero]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun j i => a j * (if j ≤ i then drops i else 0))]
  apply Finset.sum_le_sum
  intro i hi
  have lt := Finset.mem_range.mp hi
  rw [reorder b i lt, reorder a i lt]
  exact Nat.mul_le_mul_right _ (pref i lt)

theorem critical (d r : ℕ)
    (coverage : d ≤ 4 * (192 * length 13 8 11 + 32 * length 14 8 11))
    (survival : 224 * (44*2944) + 32 * d ≤
      224 * (r + d + 32*632 + 20*2047 + 32*96)) :
    4299 ≤ r ∧ 352*85 ≤ 7*r := by
  have p : length 13 8 11 = 79 := by decide
  have q : length 14 8 11 = 82 := by decide
  rw [p,q] at coverage
  omega

theorem four (joint x y : ℚ)
    (bound : joint ≤ 1/10^9 + 200/199 * (1/65536 + x + y))
    (response : 10^9*x ≤ 1060207) (image : 10^9*y ≤ 2611042) :
    10^9*joint ≤ 3705034 := by
  linarith only [bound, response, image]

end PooledCost.WindowChains
