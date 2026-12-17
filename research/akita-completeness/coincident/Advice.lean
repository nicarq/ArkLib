import Suffix

open Finset

namespace SharedReadout

theorem listWithAdvice {α β γ : Type*} [DecidableEq β] [DecidableEq γ] [Fintype γ]
    (s : Finset α) (g : α → β) (d : α → γ) (predictions : γ → Finset β)
    (a n k : ℕ) (hit : ∀ x ∈ s, g x ∈ predictions (d x))
    (choices : (s.image d).card ≤ a) (size : ∀ j, (predictions j).card ≤ n)
    (atoms : ∀ y, #{x ∈ s | g x = y} ≤ k) :
    s.card ≤ a*n*k := by
  classical
  have part : s.card ≤ (s.image d).card*n*k := by
    apply SuffixRank.countAdaptive s (s.image d)
      (fun j => s.filter fun x => g x ∈ predictions j) g k n _ _ atoms
    · intro x hx
      exact ⟨d x, mem_image_of_mem d hx, mem_filter.mpr ⟨hx, hit x hx⟩⟩
    · intro j _
      refine (card_le_card ?_).trans (size j)
      rintro _ hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hx).2
  exact part.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ choices))

theorem rangeCap {α β γ : Type*} [DecidableEq β] [DecidableEq γ] [Fintype β] [Fintype γ]
    (s : Finset α) (x : α → β) (d : β → γ) (m n : ℕ)
    (raw : Fintype.card β ≤ m) (digits : Fintype.card γ ≤ n) :
    (s.image (d ∘ x)).card ≤ min m n := by
  apply le_min
  · rw [← image_image]
    exact card_image_le.trans ((card_le_univ _).trans raw)
  · exact (card_le_univ _).trans digits

theorem independentCaps {ι α β : Type*} [Fintype ι] [DecidableEq (ι → β)]
    [DecidableEq β] (s : Finset α) (d : α → ι → β) (m : ι → ℕ)
    (bound : ∀ i, (s.image fun x => d x i).card ≤ m i) :
    (s.image d).card ≤ ∏ i, m i := by
  classical
  let box := fun i => s.image fun x => d x i
  have cover : s.image d ⊆ Fintype.piFinset box := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact Fintype.mem_piFinset.mpr fun i => mem_image_of_mem (fun z => d z i) hx
  apply (card_le_card cover).trans
  rw [Fintype.card_piFinset]
  exact prod_le_prod fun i _ => bound i

theorem averageShift {V X : Type*} [AddCommGroup V] [Fintype V] [Fintype X]
    (f : V → ℕ) (delta : X → V) (m : ℕ)
    (h : ∀ u, ∑ x, f (u + delta x) ≤ m) :
    Fintype.card X * ∑ u, f u ≤ Fintype.card V*m := by
  have shift (x : X) : ∑ u, f (u + delta x) = ∑ u, f u :=
    Equiv.sum_comp (Equiv.addRight (delta x)) f
  have t := sum_le_sum (s := (univ : Finset V)) fun u _ => h u
  rw [sum_comm] at t
  simpa only [shift, sum_const, card_univ, smul_eq_mul] using t

theorem parameterLine {R ι : Type*} [CommRing R] [Fintype ι]
    (s u w : ι → R) (v : R) :
    ∑ j, s j*(u j + w j*v) = (∑ j, s j*u j) + (∑ j, s j*w j)*v := by
  simp only [mul_add, ← mul_assoc, sum_add_distrib, sum_mul]

theorem unitReadout {R : Type*} [CommRing R] (b c : R) (hc : IsUnit c) :
    Function.Bijective (fun x : R => b + c*x) := by
  obtain ⟨u, rfl⟩ := hc
  constructor
  · intro x y h
    have hu : (u : R)*x = (u : R)*y := add_left_cancel h
    simpa only [← mul_assoc, Units.inv_mul, one_mul] using
      congrArg (fun z : R => (↑u⁻¹ : R)*z) hu
  · intro y
    exact ⟨(↑u⁻¹ : R)*(y-b), by simp [← mul_assoc]⟩

theorem sharedIndices {ι K L : Type*} [AddZeroClass K] [AddZeroClass L]
    (p : ι → K) (q : ι → L) (hp : ∃ i, p i ≠ 0) (hq : ∃ j, q j ≠ 0) :
    (∃ i, p i ≠ 0 ∧ q i ≠ 0) ∨
      (∃ i j, i ≠ j ∧ p i+p j ≠ 0 ∧ q i+q j ≠ 0) := by
  obtain ⟨i, hi⟩ := hp
  obtain ⟨j, hj⟩ := hq
  by_cases a : q i = 0
  · by_cases b : p j = 0
    · have diff : i ≠ j := fun h => hi (h.symm ▸ b)
      exact Or.inr ⟨i,j,diff,by simpa [b] using hi,by simpa [a] using hj⟩
    · exact Or.inl ⟨j,b,hj⟩
  · exact Or.inl ⟨i,hi,a⟩

theorem adjustLift {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (p : V →ₗ[K] W) (g : V →ₗ[K] K)
    (v z : V) (hz : p z = 0) (nz : g z ≠ 0) :
    ∃ u, p u = p v ∧ g u ≠ 0 := by
  by_cases h : g v = 0
  · exact ⟨v+z, by simp [hz], by simp [h,nz]⟩
  · exact ⟨v,rfl,h⟩

theorem twiceRead (n : ℕ) (start : n < 11) :
    (∑ j ∈ range 7, min 32 (6*((min (n+64) (11*(j+1)))-(max n (11*j))))) ≤ 214 := by
  interval_cases n <;> decide

theorem listMargin (n leak k : ℕ) (h :
    (n = 1 ∧ leak = 0 ∧ k ≤ 1) ∨ (n = 3 ∧ leak ≤ 70 ∧ k ≤ 1) ∨
    (n = 8 ∧ leak ≤ 192 ∧ k ≤ 3) ∨ (n = 8 ∧ leak ≤ 214 ∧ k ≤ 2)) :
    4096+4*(511*k)+516 ≤ 256*(32*n-leak) ∧
    2049+8*(511*k)+516 ≤ 256*(32*n-leak) := by omega

end SharedReadout
