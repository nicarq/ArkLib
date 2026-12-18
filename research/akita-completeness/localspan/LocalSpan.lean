import Mathlib

open Finset Polynomial Matrix

namespace AkitaLocalSpan

variable {K Ω B : Type*} [Field K]

theorem dependentSlice [Fintype B] (bucket : Ω → B) (v : Ω → K)
    (joint : Function.Injective fun w => (bucket w, v w))
    (p : B → Polynomial K) (d : ℕ) (degreeBound : ∀ b, (p b).natDegree ≤ d)
    (s : Finset Ω) (bad : ∀ w ∈ s, p (bucket w) ≠ 0 ∧ (p (bucket w)).eval (v w) = 0) :
    s.card ≤ Fintype.card B * d := by
  classical
  let hits := fun b => s.filter fun w => bucket w = b
  have count : ∀ b, (hits b).card ≤ d := by
    intro b
    have inj : Set.InjOn v (hits b) := by
      intro x hx y hy h
      apply joint
      exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) h
    rw [← card_image_of_injOn inj]
    have sub : (hits b).image v ⊆ (p b).roots.toFinset := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
      obtain ⟨hs, hb⟩ := mem_filter.mp hw
      obtain ⟨hn,h⟩ := bad w hs
      rw [← hb, Multiset.mem_toFinset, Polynomial.mem_roots hn]
      exact h
    exact (card_le_card sub).trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (degreeBound b)))
  have cover : s ⊆ univ.biUnion hits := by
    intro w hw
    exact mem_biUnion.mpr ⟨bucket w,mem_univ _,mem_filter.mpr ⟨hw,rfl⟩⟩
  apply (card_le_card cover).trans
  apply card_biUnion_le.trans
  simpa using sum_le_sum (s := univ) fun b _ => count b

theorem degreeLedger {I : Type*} [Fintype I] (d : I → ℕ) (b : ℕ)
    (s : Finset Ω) (pieces : I → Finset Ω)
    (cover : ∀ w ∈ s, ∃ i, w ∈ pieces i)
    (size : ∀ i, (pieces i).card ≤ b * d i) :
    s.card ≤ b * ∑ i, d i := by
  classical
  have h : s ⊆ univ.biUnion pieces := by
    intro w hw
    obtain ⟨i,hi⟩ := cover w hw
    exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
  rw [mul_sum]
  exact (card_le_card h).trans (card_biUnion_le.trans (sum_le_sum fun i _ => size i))

theorem periodPower (x : K) (L t : ℕ) (hx : x ^ L = 1) :
    x ^ (t % L) = x ^ t := by
  calc
    _ = x ^ (t % L + L * (t / L)) := by rw [pow_add, pow_mul, hx, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div]

theorem cyclicFactor {n m : ℕ} (base L : ℕ) (z : Fin n → K)
    (hz : ∀ i, z i ^ L = 1) :
    (Matrix.of fun r : Fin n => fun j : Fin m =>
      ∑ i, z i ^ ((base + 256*r.val+j.val) % L)) =
    (vandermonde fun i => z i ^ 256)ᵀ *
      (Matrix.of fun i => fun j : Fin m => z i ^ (base+j.val)) := by
  ext r j
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, vandermonde_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [periodPower _ _ _ (hz i), ← pow_mul, ← pow_add]
  congr 1
  omega

theorem shiftDet {n : ℕ} (z : Fin n → K)
    (h : Function.Injective fun i => z i ^ 256) :
    ((vandermonde fun i => z i ^ 256)ᵀ).det ≠ 0 := by
  rw [det_transpose]
  exact det_vandermonde_ne_zero_iff.mpr h

theorem prefixDet {n : ℕ} (z : Fin n → K) (h : Function.Injective z)
    (base : ℕ) (hn : ∀ i, z i ≠ 0) :
    (Matrix.of fun i => fun j : Fin n => z i ^ (base+j.val)).det ≠ 0 := by
  have he : (Matrix.of fun i => fun j : Fin n => z i ^ (base+j.val)) =
      diagonal (fun i => z i ^ base) * vandermonde z := by
    ext i j
    simp [diagonal_mul, vandermonde_apply, pow_add]
  rw [he, det_mul, det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hn i))
    (det_vandermonde_ne_zero_iff.mpr h)

theorem frequencyCount {I J : Type*} [DecidableEq J] (u : Finset I)
    (f : I → J) (g : ℕ) (cap : ∀ j, (u.filter fun i => f i = j).card ≤ g)
    (enough : 42*g < u.card) : 43 ≤ (u.image f).card := by
  classical
  have h : u ⊆ (u.image f).biUnion (fun j => u.filter fun i => f i = j) := by
    intro i hi
    exact mem_biUnion.mpr ⟨f i, mem_image_of_mem _ hi, mem_filter.mpr ⟨hi,rfl⟩⟩
  have b := (card_le_card h).trans (card_biUnion_le.trans
    (sum_le_sum fun j _ => cap j))
  simp only [sum_const, smul_eq_mul] at b
  by_contra! bad
  exact (not_lt_of_ge (b.trans (Nat.mul_le_mul_right g (show (u.image f).card ≤ 42 by omega)))) enough

theorem omitTwo {I : Type*} [DecidableEq I] (a b : Finset I)
    (ha : a.card ≤ 1) (hb : b.card ≤ 1) : (a ∪ b).card ≤ 2 :=
  (card_union_le a b).trans (by omega)

theorem supportCost (available omitted w : ℕ)
    (live : available ≥ 122) (gone : omitted ≤ 16) (hw : w ≤ 78) :
    28 ≤ available - omitted - w := by omega

theorem fullMargin (r : ℕ) (hr : 40 ≤ r) :
    4*6904 + 64*r + 544 ≤ 4*8*24*r := by omega

theorem frequencyBudget (r : ℕ) (hr : r ≤ 39) : 128+3*r+10 ≤ 255 := by omega

theorem imageDistance : (1:ℚ) / (2 * 4294967197^5) < 1/2^160 := by norm_num

theorem invisibleGap : 114 - (110-20) = (24:ℕ) ∧
    (43-19)*256*(744-24*19) > 42*32768+390000 := by decide

theorem fiveClasses : 42+9 < (11:ℕ)*5 ∧ 42+65 < (11:ℕ)*11 := by decide

theorem repeatIndex (p s : ℕ) (hp : 0 < p) (h : p ≤ 69) :
    let t := 59+(s+p-59%p)%p
    59 ≤ t ∧ t < 128 ∧ t%p=s%p := by
  have hsum : 59+(s+p-59%p) = s + p + p*(59/p) := by
    have hi := Nat.mod_add_div 59 p
    have hu := Nat.mod_lt 59 hp
    omega
  dsimp only
  refine ⟨by omega, by have := Nat.mod_lt (s+p-59%p) hp; omega, ?_⟩
  rw [Nat.add_mod_mod,hsum,Nat.add_mul_mod_self_left,Nat.add_mod_right]

theorem negationCarry (a c : ℤ) (ha : -4 ≤ a ∧ a ≤ 3) (hc : c = 0 ∨ c = 1) :
    ∃ b t : ℤ, (-4 ≤ b ∧ b ≤ 3) ∧ (t = 0 ∨ t = 1) ∧ -a+c = b+8*t := by
  by_cases h : -a+c < 4
  · exact ⟨-a+c,0,by omega⟩
  · exact ⟨-a+c-8,1,by omega⟩

theorem ordinaryStep (a c : ℤ) (ha : a = 0 ∨ a = 2) (hc : c = 0 ∨ c = 1) :
    a+1 ≤ 3 ∧ -4 ≤ -a+c-1 ∧ -a+c ≤ 3 := by omega

theorem carryStep (b c : ℤ) (hb : -4 ≤ b ∧ b < 3) (hc : c = 0 ∨ c = 1) :
    3+8*b+1 = -4+8*(b+1) ∧ b+1 ≤ 3 ∧ -4 ≤ -3+c-1 ∧ -3+c ≤ 3 := by omega

theorem twoDirections (z x y : K) (hz : z ≠ 8)
    (hp : x + (z-7)*y = 0) (hn : -x-y = 0) : x = 0 ∧ y = 0 := by
  have h : (z-8)*y = 0 := by linear_combination hp + hn
  have hy := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hz)
  exact ⟨by linear_combination -hn - hy, hy⟩

theorem pairedGrid {A : Type*} [Fintype A] (k : ℕ) (bucket : Ω → Fin k → A)
    (v : Ω → K) (unique : Function.Injective fun w => (bucket w, v w))
    (p : (Fin k → A) → Polynomial K) (d : ℕ) (h : ∀ u, (p u).natDegree ≤ d)
    (s : Finset Ω) (zero : ∀ w ∈ s, p (bucket w) ≠ 0 ∧ (p (bucket w)).eval (v w) = 0) :
    s.card ≤ Fintype.card A ^ k * d := by
  simpa [Fintype.card_fun] using dependentSlice bucket v unique p d h s zero

theorem pairBudget : (2^32 : ℕ) / 4096 * (7*64 + 50*7) - 99 - 8^8 = 819986333 ∧
    (150:ℕ)*2^71*(4294967197-819986333)^256 < 4294967197^256 := by
  decide +kernel

end AkitaLocalSpan
