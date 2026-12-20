import Completion

open Finset Module

namespace AkitaMiddle

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem pivotForces [FiniteDimensional K V] (a b : I → V) (P : Set I) (c : I) (e : V)
    (basis : Submodule.span K (a '' P) = Submodule.span K (Set.range a))
    (same : ∀ i ∈ P, a i = b i)
    (rank : finrank K (Submodule.span K (Set.range b)) ≤
      finrank K (Submodule.span K (Set.range a)))
    (change : b c = a c + e) : e ∈ Submodule.span K (Set.range a) := by
  have sub : Submodule.span K (Set.range a) ≤ Submodule.span K (Set.range b) := by
    rw [← basis]
    apply Submodule.span_mono
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨i, (same i hi).symm⟩
  have ha : a c ∈ Submodule.span K (Set.range a) := Submodule.subset_span ⟨c, rfl⟩
  have hb : b c ∈ Submodule.span K (Set.range a) := by
    rw [Submodule.eq_of_le_of_finrank_le sub rank]
    exact Submodule.subset_span ⟨c, rfl⟩
  simpa [change] using Submodule.sub_mem _ hb ha

theorem noUnit {J : Type*} [Fintype J] (p : J → K) (i : J) (v : J → K)
    (nz : p i ≠ 0) (zero : ∑ j, p j * v j = 0) (hit : v i = 1)
    (only : ∀ j, j ≠ i → v j = 0) : False := by
  rw [sum_eq_single i (fun j _ ne => by rw [only j ne, mul_zero])
    (by simp), hit, mul_one] at zero
  exact nz zero

theorem dependentRowCode (W : Submodule K V) (P : V →ₗ[K] (I → K))
    (detect : ∀ z ∈ W, P z = 0 → z = 0) (x y : V)
    (hx : x ∈ W) (hy : y ∈ W) (he : P x = P y) : x = y := by
  exact sub_eq_zero.mp (detect _ (W.sub_mem hx hy) (by rw [map_sub, he, sub_self]))

theorem entryBudget (r s slots saved : ℕ)
    (gap : 33*s + 1 ≤ 16*r + 3*saved) (slotsEq : slots + saved = 11*s) :
    3*slots + 1 ≤ 16*r := by omega

theorem fullRows (s deficiency conditional prior : ℕ)
    (width : s ≤ 25) (near : deficiency ≤ 5) (mass : 2*s ≤ conditional + deficiency)
    (space : prior ≤ 211) :
    33*s + 3 ≤ 16*conditional + 3*(256-(prior+1+8)) := by omega

theorem firstWindow (s deficiency conditional small : ℕ)
    (width : s ≤ 25) (near : deficiency ≤ 19) (mass : 2*s ≤ conditional + deficiency)
    (space : 2*small + deficiency ≤ 164) :
    33*s + 7 ≤ 16*conditional + 3*(256-(small+64+8)) := by omega

theorem supportBudget (r t d m : ℕ) (pos : 1 ≤ d) (loss : t ≤ 2*d)
    (size : 2*m + 8*d ≤ r+t+128) : 2*m+6 ≤ r+128 := by omega

theorem universalCover (r t d m j : ℕ)
    (loss : t ≤ 2*d) (ends : t ≤ d+2)
    (smaller : 2*j ≤ t) (rank : j ≤ 9) (earlier : r ≤ 422)
    (frequency : 16*r ≤ 64 + 3*(249*j+(9-j)*(211+j)))
    (size : 2*m+8*d ≤ r+t+128) : m ≤ 246 := by
  interval_cases j <;> omega

theorem repeatedWindow (g p s h q : ℕ)
    (groups : g ≤ 211) (used : p ≤ g+27) (available : 255 ≤ s+p)
    (rows : h ≤ 9) (few : q < h)
    (count : h*s ≤ h*(h-1)+q*(211-g+8)) : False := by
  have bound : 211-g+8+9 ≤ s := by omega
  have hq : q*(211-g+8) ≤ h*(211-g+8) := by gcongr
  have step : h-1+(211-g+8) < s := by omega
  have m := Nat.mul_lt_mul_of_pos_left step (show 0 < h by omega)
  rw [Nat.mul_add] at m
  omega

theorem mixedWindow (g p s right : ℕ) (groups : g ≤ 82)
    (used : p ≤ g+7) (crowded : 49 ≤ p) (live : 192 ≤ s+p)
    (suffix : 97 ≤ right+p) (count : 3*s+right ≤ 4*8 + 11*(82-g)) : False := by omega

theorem halfCounts (left right a b p : ℕ) (occupied : a+b ≤ p)
    (first : 128 ≤ left+a ∧ 64 ≤ right+b ∧ 33 ≤ a ∧ 16 ≤ b ∨
      64 ≤ left+a ∧ 128 ≤ right+b ∧ 16 ≤ a ∧ 33 ≤ b) :
    49 ≤ p ∧ 97 ≤ right+p ∧ 192 ≤ left+right+p := by omega

theorem spanCover (low w t r m d h s : ℕ)
    (whole : low ≤ r) (support : 2*m+w ≤ low+t+8*h)
    (active : h ≤ 16) (miss : 8*d ≤ w) (seen : s ≤ m) :
    2*s+8*d ≤ r+t+128 := by omega

theorem eraseOne (a s : ℕ) (alphabet : 3*a+1 ≥ 16*2)
    (save : a+s = 11) (omitted : 0 < s) : False := by omega

end AkitaMiddle
