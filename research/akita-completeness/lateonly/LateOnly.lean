import Mathlib

open Module LinearMap Finset

namespace AkitaLateOnly

section Fibers

variable {K U A B C : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C]

theorem restoreAfterEarly (H : U →ₗ[K] A) (f : U →ₗ[K] B) (g : U →ₗ[K] C)
    (early : ∀ b, ∃ x, H x = 0 ∧ f x = b)
    (late : ∀ c, ∃ y, H y = 0 ∧ f y = 0 ∧ g y = c)
    (z : U) (b : B) (c : C) : ∃ u, H u = H z ∧ f u = b ∧ g u = c := by
  obtain ⟨x, hx, hb⟩ := early (b - f z)
  obtain ⟨y, hy, he, hc⟩ := late (c - g (z + x))
  refine ⟨z + x + y, ?_, ?_, ?_⟩
  · simp [hx, hy]
  · simp [he, hb]
  · rw [map_add, hc, add_sub_cancel]

theorem chargeAddedRows [FiniteDimensional K B] [FiniteDimensional K C]
    (f : U →ₗ[K] B) (g : U →ₗ[K] C) :
    finrank K (range (f.prod g)) ≤ finrank K (range f) + finrank K C := by
  let φ : range (f.prod g) →ₗ[K] range f × C :=
    { toFun := fun u => (⟨u.val.1, by
        obtain ⟨x,hx⟩ := u.property
        exact ⟨x,congrArg Prod.fst hx⟩⟩, u.val.2)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective φ := by
    intro u v eq
    apply Subtype.ext
    exact Prod.ext (congrArg (fun z : range f × C => z.1.val) eq)
      (congrArg (fun z : range f × C => z.2) eq)
  simpa using LinearMap.finrank_le_finrank_of_injective inj

theorem coinFiber [Fintype U] [DecidableEq A] [DecidableEq B]
    (H : U →ₗ[K] A) (f : U →ₗ[K] B) (a : A) (b : B)
    (x : U) (hx : H x = a) (fx : f x = b) :
    Fintype.card {y : U // H y = a ∧ f y = b} =
      Fintype.card {y : U // H y = 0 ∧ f y = 0} := by
  apply Fintype.card_congr
  exact
    { toFun := fun y => ⟨y.val-x, by simp [y.property.1,y.property.2,hx,fx]⟩
      invFun := fun z => ⟨z.val+x, by simp [z.property.1,z.property.2,hx,fx]⟩
      left_inv := fun y => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun z => Subtype.ext (add_sub_cancel_right _ _) }

end Fibers

theorem smallPair (x u v : ℕ) : 3*u+x%3 ≠ 3*v+(x+4)%3 := by omega

theorem sameTemplate (x y a b : ℕ) (phase : x%4 = y%4)
    (copy : 3*a+x%3 = 3*b+y%3) : a = b ∧ x/3%4 = y/3%4 := by omega

theorem smallGrouping (i j : ℕ) (lt : i < j) (near : j ≤ i+3) : i%5 ≠ j%5 := by omega

theorem nextSlot (r x y s : ℕ) (hx : x ≤ r) (hy : y ≤ r)
    (start : s = 72 ∨ s = 132) (off : x ≠ r ∨ y ≠ r) :
    (256*x+s+2*y)/6 < 43*r+s/6 := by omega

theorem openingBefore (r x j s : ℕ) (hx : x ≤ r) (hj : j < 58)
    (start : s = 72 ∨ s = 132) : (256*x+j)/6 < 43*r+s/6 := by omega

theorem partialRankLoss (p q r t g w : ℕ)
    (small : q ≤ p+g) (big : r ≤ q+43) (late : p+43 ≤ t+w) :
    r ≤ t+g+w := by omega

theorem existingCorrection (p q p' q' d : ℕ)
    (bound : q ≤ p+d) (more : p ≤ p') (extra : q' ≤ q+5) :
    q' ≤ p'+d+5 := by omega

theorem bandChoice (x y p : ℕ) (bound : p ≤ x+y+10) :
    p ≤ 2*max x y+10 ∧ (43 ≤ p → 17 ≤ max x y) ∧ (51 ≤ p → 21 ≤ max x y) := by omega

theorem shortMargin (p r e : ℕ) (size : p ≤ 2*r+10)
    (cost : (e = 1275 ∧ 17 ≤ r) ∨ (e = 3322 ∧ 21 ≤ r)) :
    1000*(6000 + 8*(512*(76+p)+e)) < (1024*r-e-256)*31999 := by omega

theorem shortMarginBoth (p r e : ℕ) (size : p ≤ 2*r+10)
    (cost : (e = 1275 ∧ 17 ≤ r) ∨ (e = 3322 ∧ 21 ≤ r)) :
    1000*(6000 + 4*(1024*(76+p)+e)) < (1024*r-e-256)*31999 := by omega

theorem directionBudget (k p n : ℕ)
    (cap : (p = 5368 ∧ n+6 ≤ 8*k) ∨ (p = 7415 ∧ n+8 ≤ 8*k)) :
    p + 1024*n + 40 ≤ 32*(256*k-23) := by omega

theorem complementSlots (i : ℕ) (h : i < 28) (j : ℕ) (l : j < 8) :
    8*i+j < 224 := by omega

theorem openingWitness : (251:ℕ)^2 < 4294967197 := by norm_num

theorem panelOrders :
    (4:ℕ)*8^2*Nat.choose 5 2*Nat.factorial 8 = 103219200 := by decide

theorem allRanks : (103219200:ℕ)*22 = 2270822400 := by norm_num

end AkitaLateOnly
