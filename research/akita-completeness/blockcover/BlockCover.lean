import Mathlib

open Finset Module

namespace AkitaBlockCover

theorem dependencyIncrement {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (old current rest : Submodule K V)
    (inside : rest ≤ current) :
    finrank K ↥(old ⊔ current) + finrank K ↥rest ≤
      finrank K ↥current + finrank K ↥(old ⊔ rest) := by
  have meet := Submodule.finrank_mono (inf_le_inf_left old inside)
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq old current
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq old rest
  omega

theorem localDeficit (first old now next a u extraNull : ℕ)
    (fall : next + first ≤ now + old)
    (newRank : now = first + u) (slots : a = u + extraNull) :
    next + extraNull ≤ old + a := by omega

theorem countedFiber {A B : Type*} [Fintype B] (s : Finset A) (code : A → B)
    (unique : Set.InjOn code s) : s.card ≤ Fintype.card B := by
  simpa using card_le_card_of_injOn code (fun _ _ => mem_univ _) unique

theorem throughPivots {A B : Type*} [Fintype B] (w : ℕ)
    (s : Finset A) (read : A → Fin w → B) (unique : Set.InjOn read s) :
    s.card ≤ (Fintype.card B)^w := by
  simpa using countedFiber s read unique

theorem conditionedBudget (u w margin : ℕ) (room : 3*w + margin ≤ 16*u) :
    8^(2048*w) * 2^(2048*margin) ≤ (2^32:ℕ)^(1024*u) := by
  rw [show (8:ℕ) = 2^3 by decide, ← pow_mul, ← pow_add, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem headOverlap (D d n r tail num : ℕ) (eqn : d + r ≤ n)
    (lower : num ≤ tail + D + 256) :
    r + d + num ≤ n + tail + D + 256 := by omega

theorem localLoss (a d w u : ℕ) (balance : d + u = 2*a)
    (fail : 16*u ≤ 3*w) : 2*a ≤ d + 3*w/16 := by omega

theorem fourRows (a d overlap u t total : ℕ)
    (images : 111 ≤ a) (shared : overlap ≤ 97)
    (ranks : d + u = 2*a) (dependent : d ≤ total)
    (capacity : t+d ≤ 512+2*overlap+total)
    (lost : 32*u ≤ 3*(t+30)) : 153 ≤ total := by omega

theorem fewRows (a d p total : ℕ) (room : 154 + p ≤ 2*a)
    (loss : 2*a ≤ d+p) (localBound : d ≤ total) : 154 ≤ total := by omega

theorem ternaryMargin (t s u : ℕ) (a : t ≤ 3) (b : s ≤ 4) (c : 2 ≤ u) :
    3*(t+s-1)+14 ≤ 16*u := by omega

def symbol (y : Fin 9) (t : Fin 4) : ℕ :=
  if t.val = 3 then y.val/3 else (y.val%3 + t.val*(y.val/3))%3

theorem oneCoincidence : ∀ y z : Fin 9, y ≠ z →
    (univ.filter (fun t : Fin 4 => symbol y t = symbol z t)).card = 1 := by decide

theorem isolate (y : Fin 9) (others : Finset (Fin 9)) (small : others.card ≤ 3)
    (absent : y ∉ others) : ∃ t : Fin 4, ∀ z ∈ others, symbol y t ≠ symbol z t := by
  let bad := fun z : Fin 9 => univ.filter (fun t : Fin 4 => symbol y t = symbol z t)
  have h : (others.biUnion bad).card ≤ 3 := by
    apply card_biUnion_le.trans
    have bound : ∀ z ∈ others, (bad z).card ≤ 1 := by
      intro z hz
      have ne : y ≠ z := fun e => absent (e ▸ hz)
      exact (oneCoincidence y z ne).le
    exact (sum_le_card_nsmul others _ 1 bound).trans (by simpa using small)
  by_contra! none
  have sub : univ ⊆ others.biUnion bad := by
    intro t _
    obtain ⟨z,hz,eq⟩ := none t
    exact mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨mem_univ _,eq⟩⟩
  have := (card_le_card sub).trans h
  simp at this

theorem halfTurns (v : ℤ) (h : (2*v)%16 = 0) :
    v%16 = 0 ∨ v%16 = 8 := by omega

theorem kernelCount {G H K : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup K]
    [Fintype G] [Fintype H] [DecidableEq H] [DecidableEq K]
    (f : G →+ H) (g : H →+ K) :
    (univ.filter (fun x => g (f x) = 0)).card ≤
      (univ.filter (fun y => g y = 0)).card * (univ.filter (fun x => f x = 0)).card := by
  classical
  let ker := univ.filter (fun x => f x = 0)
  let good := univ.filter (fun y => g y = 0)
  let fiber := fun y => univ.filter (fun x => f x = y)
  have sub : univ.filter (fun x => g (f x) = 0) ⊆ good.biUnion fiber := by
    intro x hx
    exact mem_biUnion.mpr ⟨f x,mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩,
      mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have bound : ∀ y ∈ good, (fiber y).card ≤ ker.card := by
    intro y _
    by_cases h : (fiber y).Nonempty
    · obtain ⟨a,ha⟩ := h
      apply card_le_card_of_injOn (fun x => x-a)
      · intro x hx
        exact mem_filter.mpr ⟨mem_univ _,by rw [map_sub, (mem_filter.mp hx).2,
          (mem_filter.mp ha).2, sub_self]⟩
      · intro x _ z _ heq
        exact sub_left_inj.mp heq
    · simp [not_nonempty_iff_eq_empty.mp h]
  exact ((card_le_card sub).trans card_biUnion_le).trans
    ((sum_le_card_nsmul good _ _ bound).trans (by simp [good, ker]))

theorem cumulativeCover {I : Type*} (s : Finset I) (x : I → ℝ) (n : I → ℕ)
    (pos : ∀ i ∈ s, 0 ≤ x i) (unit : ∀ i ∈ s, x i ≤ 1)
    (order : ∀ i ∈ s, 0 < n i) (hit : 1 ≤ ∑ i ∈ s, (n i : ℝ)⁻¹) :
    ∏ i ∈ s, x i ≤ ∑ i ∈ s, (n i : ℝ)⁻¹ * (x i)^(n i) := by
  have a := Real.geom_mean_le_arith_mean s (fun i => (n i : ℝ)⁻¹)
    (fun i => x i ^ n i) (fun i _ => by positivity)
    (lt_of_lt_of_le zero_lt_one hit) (fun i hi => pow_nonneg (pos i hi) _)
  have exactProd : ∏ i ∈ s, (x i ^ n i) ^ (n i : ℝ)⁻¹ = ∏ i ∈ s, x i := by
    apply prod_congr rfl
    intro i hi
    have hn : (n i : ℝ) ≠ 0 := by exact_mod_cast (order i hi).ne'
    rw [← Real.rpow_natCast_mul (pos i hi), mul_inv_cancel₀ hn, Real.rpow_one]
  rw [exactProd] at a
  have base := prod_nonneg pos
  have upper := prod_le_one₀ pos unit
  refine (Real.self_le_rpow_of_le_one base upper (inv_le_one_of_one_le₀ hit)).trans (a.trans ?_)
  exact div_le_self (sum_nonneg fun i hi =>
    mul_nonneg (by positivity) (pow_nonneg (pos i hi) _)) hit

theorem momentPrice (x : ℝ)
    (h : x ≤ (1009/1000)*12*(1/4+1/6+1/8+1/10+1/12)/2^60) :
    x < 1/2^56 := by linarith

theorem allFive (a d t u : Fin 5 → ℕ) (overlap total : ℕ)
    (images : 111 ≤ ∑ i, a i) (shared : overlap ≤ 97)
    (defect : ∀ i, d i + u i = 2*a i)
    (dependent : ∑ i, d i ≤ total)
    (capacity : (∑ i, t i) + (∑ i, d i) ≤ 512+2*overlap+total)
    (lost : ∀ i, 32*u i ≤ 3*(t i+6)) : 153 ≤ total := by
  apply fourRows _ _ _ (∑ i, u i) _ _ images shared _ dependent capacity
  · have h := sum_le_sum (s := univ) (fun i _ => lost i)
    simpa only [← mul_sum, sum_add_distrib, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul, show 5*6 = 30 by decide] using h
  · simp only [← sum_add_distrib, ← mul_sum, defect]

theorem tailFromMass (p integral : ℝ) (volume : integral < 1/2^56)
    (event : p ≤ 2^35*integral) : p < 1/2^21 := by linarith

theorem chargeFromMass (p c : ℝ) (hp : p ≤ 1/2^56) (hc : c ≤ 13/2)
    (nonneg : 0 ≤ c) : c * 809273472^2 * p / 10^12 < 6/10^11 := by
  have h := mul_le_mul_of_nonneg_left hp (show 0 ≤ c*809273472^2 by positivity)
  linarith

theorem responseCaps (z x y h v : ℤ) (raw : |z| ≤ v)
    (low : -8 ≤ x ∧ x ≤ 7) (middle : -8 ≤ y ∧ y ≤ 7)
    (high : -8 ≤ h ∧ h ≤ 7) (digits : z = x+16*(y+16*h)) :
    |x| ≤ min 8 v ∧ |y| ≤ min 8 ((v+8)/16) ∧
      |h| ≤ min 8 (((v+8)/16+8)/16) := by
  rw [abs_le] at raw
  simp only [le_min_iff, abs_le]
  omega

theorem directFloor (response point bit images : ℕ)
    (a : response ≤ 448*4^2) (b : point ≤ 224*8^2)
    (c : bit ≤ 224) (d : images ≤ 5*4816) :
    response + point + bit + images ≤ 46000 := by omega

theorem earlyOnly (a b : ℝ) (initial : a ≤ 1/2^42)
    (transfer : b ≤ 1009/1000*a) :
    13/2 * 809273472^2 * b / 10^12 < 11599/10^10 := by linarith

theorem varianceSum (u v uu vv uv : ℝ) (low : 279549 / 10^6 ≤ u)
    (first : (261/10)^2 * 416 / 10^6 ≤ v)
    (mixed : (279552 * (261/10)^2 * 416 - 201) / 10^12 ≤ uv)
    (fourth : uu + vv + 2*uv ≤ 121/100) :
    uu - u^2 + (vv - v^2) ≤ 894/1000 := by
  have hu := pow_le_pow_left₀ (by norm_num) low 2
  have hv := pow_le_pow_left₀ (by norm_num) first 2
  linarith

theorem pairCost (a b c d x y : ℝ) (first : a+b ≤ 894/1000)
    (second : c+d ≤ 894/1000) (u : 2*|x| ≤ a+c) (v : 2*|y| ≤ b+d) :
    |x| + |y| ≤ 894/1000 := by linarith

theorem residualCap (x y d e : ℝ) (rest : 0 ≤ e)
    (estimate : x ≤ e+d) (joint : |x|+|y| ≤ 894/1000) :
    x+y ≤ e + min (y+d) (894/1000) := by
  rw [← min_add_add_left]
  exact le_min (by linarith) (by linarith [le_abs_self x, le_abs_self y])

theorem initialPairPrice (p b : ℝ) (early : p ≤ 197/10^9)
    (transfer : b ≤ 1009/1000*(13/2)*p) :
    894/1000*b < 11599/10^10 := by linarith

theorem initialUnionPrice (p b : ℝ) (early : p ≤ 228/10^8)
    (transfer : b ≤ 1009/1000*(562/1000)*p) :
    894/1000*b < 11599/10^10 := by linarith

theorem priceBudget (x y z : ℝ) (outside : x ≤ 4/10000)
    (stillOpen : y ≤ 11599/10^10) (leading : z ≤ 0) :
    x+200/199*(358/10^5+17900/11063*(65818/10^12+6/10^11+1/2^50+y+z)) <
      4/1000 := by linarith

end AkitaBlockCover
