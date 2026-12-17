import Defect

open Finset Module

namespace AkitaCoupled

theorem lateOffsets (s c d : ℕ) (hs : 59 ≤ s ∧ s < 128) (hc : c < 8) (hd : d < 11) :
    649 ≤ (88*s+11*c+d)/8 ∧ (88*s+11*c+d)/8 < 1408 ∧
    (88*s+11*c+d)/11 = 8*s+c ∧ (88*s+11*c+d)%11 = d := by omega

theorem pairRecovery {K : Type*} [Field K] (a b t x y h u v : K) (nz : a+b*t ≠ 0)
    (hx : u = t*x+h) (hy : v = t*y+h) (same : a*x+b*u = a*y+b*v) : x = y := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (a+b*t)*(x-y)=0 from ?_)).resolve_left nz
  linear_combination same - b*hx + b*hy

theorem relativeDigit {K : Type*} [Field K] (a b t x y u v : K)
    (nb : b ≠ 0) (cancel : a+b*t = 0) (same : a*x+b*u = a*y+b*v) :
    u-v = t*(x-y) := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show b*(u-v-t*(x-y))=0 from ?_)).resolve_left nb
  linear_combination same - (x-y)*cancel

theorem carryWindow (x a n : ℤ) (pos : 0 < n) (h : a ≤ x ∧ x < a+n) :
    x/n = a/n ∨ x/n = a/n+1 := by
  have lo := Int.ediv_le_ediv pos h.1
  have hi := Int.ediv_le_ediv pos h.2.le
  rw [Int.add_ediv_of_dvd_right (dvd_refl n), Int.ediv_self (ne_of_gt pos)] at hi
  omega

def jump (r x : Fin 8) : ℤ := ((x.val+r.val)%8 : ℕ) - (x.val : ℤ)

def width (r : Fin 8) : ℕ := max r.val (8-r.val)

set_option maxRecDepth 4000 in
theorem jumpCount : ∀ r x : Fin 8, #{y : Fin 8 | jump r y = jump r x} ≤ width r := by
  decide

theorem shiftedTargets (r : Fin 8) (target : ℤ) :
    #{y : Fin 8 | jump r y = target} ≤ width r := by
  by_cases hit : ∃ x, jump r x = target
  · obtain ⟨x,hx⟩ := hit
    rw [← hx]
    exact jumpCount r x
  · push Not at hit
    simp [hit]

theorem twoCarries : ∀ c : Fin 8,
    ∑ h : Fin 8, max (width (h+c)) (width (h+c+1)) = 52 := by decide

theorem shiftedCap (c : Fin 8) (carry : Fin 8 → Fin 8) (target : Fin 8 → ℤ)
    (possible : ∀ h, carry h = c ∨ carry h = c+1) :
    ∑ h : Fin 8, #{x : Fin 8 | jump (h+carry h) x = target h} ≤ 52 := by
  rw [← twoCarries c]
  refine sum_le_sum fun h _ => (shiftedTargets _ _).trans ?_
  rcases possible h with e | e
  · rw [e]
    exact le_max_left _ _
  · rw [e, ← add_assoc]
    exact le_max_right _ _

theorem signCap : width 1 = 7 ∧ width 2 = 6 := by decide

theorem slopeProgression (a b : ℤ) (ha : a ≠ 0) (cop : IsCoprime a b)
    (x y x' y' : ℤ) (hx : -4 ≤ x ∧ x ≤ 3) (hx' : -4 ≤ x' ∧ x' ≤ 3)
    (hy : -4 ≤ y ∧ y ≤ 3) (hy' : -4 ≤ y' ∧ y' ≤ 3)
    (eq : b*x-a*y = b*x'-a*y') :
    ∃ t : ℤ, x-x' = a*t ∧ y-y' = b*t ∧ max |a| |b| * |t| ≤ 7 := by
  obtain ⟨t,h,j,k⟩ := LaterImages.scaledDigits a b x y x' y' ha cop hx hx' eq
  refine ⟨t,h,j,?_⟩
  rcases le_total |a| |b| with le | le
  · rw [max_eq_right le, ← abs_mul, ← j, abs_le]
    omega
  · rwa [max_eq_left le]

theorem prefixProduct {A : Type*} [Fintype A] [Nonempty A] {n : ℕ}
    (w : Fin n → (Fin n → A) → ℕ) (m : Fin n → ℕ)
    (past : ∀ i x y, (∀ j, j ≤ i → x j = y j) → w i x = w i y)
    (cap : ∀ i (f : A → Fin n → A), (∀ a, f a i = a) →
      (∀ a b j, j < i → f a j = f b j) → ∑ a, w i (f a) ≤ m i) :
    ∑ x, ∏ i, w i x ≤ ∏ i, m i := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => A)
    let g (a : A) (x : Fin n → A) := e (a,x)
    obtain ⟨x₀⟩ := (inferInstance : Nonempty (Fin n → A))
    have start : ∑ a, w 0 (g a x₀) ≤ m 0 := by
      apply cap 0 (fun a => g a x₀)
      · intro a
        simp [g,e]
      · intro a b j hj
        exact (Fin.not_lt_zero j hj).elim
    have rest (a : A) : ∑ x, ∏ i : Fin n, w i.succ (g a x) ≤ ∏ i : Fin n, m i.succ := by
      apply ih (fun i x => w i.succ (g a x)) (fun i => m i.succ)
      · intro i x y hx
        apply past
        intro j hj
        cases j using Fin.cases with
        | zero => simp [g,e]
        | succ j => simpa [g,e] using hx j (Fin.succ_le_succ_iff.mp hj)
      · intro i f now before
        apply cap i.succ (fun b => g a (f b))
        · intro b
          simp [g,e,now]
        · intro b c j hj
          cases j using Fin.cases with
          | zero => simp [g,e]
          | succ j => simpa [g,e] using before b c j (Fin.succ_lt_succ_iff.mp hj)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fin.prod_univ_succ]
    apply le_trans _ (Nat.mul_le_mul_right _ start)
    rw [Finset.sum_mul]
    refine sum_le_sum fun a _ => ?_
    have common (x : Fin n → A) : w 0 (g a x) = w 0 (g a x₀) := by
      apply past
      intro j hj
      have he : j = 0 := le_antisymm hj (Fin.zero_le j)
      simp [he,g,e]
    apply le_trans _ (Nat.mul_le_mul_left _ (rest a))
    rw [Finset.mul_sum]
    apply le_of_eq
    apply sum_congr rfl
    intro x _
    change (∏ i, w i (g a x)) = _
    rw [Fin.prod_univ_succ, common]

theorem productBound {K V W A B : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (x : A → V) (y : B → W)
    (a b : ℕ → ℕ)
    (left : ∀ (s : Finset A) (D : Submodule K V),
      (∀ i ∈ s, ∀ j ∈ s, x i - x j ∈ D) → s.card ≤ a (finrank K D))
    (right : ∀ (s : Finset B) (D : Submodule K W),
      (∀ i ∈ s, ∀ j ∈ s, y i - y j ∈ D) → s.card ≤ b (finrank K D))
    (s : Finset (A × B)) (U : Submodule K (V × W)) [Module.Finite K U]
    (dif : ∀ i ∈ s, ∀ j ∈ s, (x i.1 - x j.1, y i.2 - y j.2) ∈ U) :
    ∃ d e, d+e = finrank K U ∧ s.card ≤ a d * b e := by
  classical
  let p := (LinearMap.fst K V W).comp U.subtype
  let q := ((LinearMap.snd K V W).comp U.subtype).comp (LinearMap.ker p).subtype
  have inj : Function.Injective q := by
    intro i j h
    have hi : i.val.val.1 = 0 := LinearMap.mem_ker.mp i.property
    have hj : j.val.val.1 = 0 := LinearMap.mem_ker.mp j.property
    exact Subtype.ext (Subtype.ext (Prod.ext (hi.trans hj.symm) h))
  refine ⟨finrank K (LinearMap.range p), finrank K (LinearMap.range q),
    ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj inj]
    exact LinearMap.finrank_range_add_finrank_ker p
  have first : (s.image Prod.fst).card ≤ a (finrank K (LinearMap.range p)) := by
    apply left
    intro i hi j hj
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hj
    exact ⟨⟨_,dif r hr t ht⟩, rfl⟩
  rw [card_eq_sum_card_image Prod.fst s]
  apply le_trans _ (Nat.mul_le_mul_right _ first)
  rw [← Nat.nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun u _ => ?_
  let t := s.filter (fun i => i.1 = u)
  have unique : Set.InjOn Prod.snd (t : Set (A × B)) := by
    intro i hi j hj h
    exact Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) h
  rw [← card_image_of_injOn unique]
  apply right
  intro i hi j hj
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
  obtain ⟨hr,er⟩ := mem_filter.mp hr
  obtain ⟨hv,ev⟩ := mem_filter.mp hv
  refine ⟨⟨⟨_,dif r hr v hv⟩,LinearMap.mem_ker.mpr ?_⟩,rfl⟩
  change x r.1 - x v.1 = 0
  rw [er,ev,sub_self]

theorem eightDirections {K : Type*} [Field K] (x : Fin 8 → K) (nine : (9 : K) ≠ 0)
    (h : ∀ i, (∑ j, x j) + x i = 0) : ∀ i, x i = 0 := by
  have hs : ∑ i, ((∑ j, x j) + x i) = 0 := sum_eq_zero (fun i _ => h i)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hz : ∑ j, x j = 0 := by
    apply (mul_eq_zero.mp (show 9 * (∑ j, x j) = 0 from ?_)).resolve_left nine
    push_cast at hs
    linear_combination hs
  intro i
  simpa [hz] using h i

theorem sharedOffset {K : Type*} [Field K] (x y d : K) :
    ((x+d)+(y+d)-(x+y+d) = d) ∧ (-2*(x+d)-(-2*x-d) = -d) := by
  constructor <;> ring

theorem onePair {K ι : Type*} [Field K] [DecidableEq ι] [Fintype ι]
    (v x : ι → K) (i j : ι) (h : i ≠ j) (eq : x i = x j)
    (other : ∀ k, k ≠ i → k ≠ j → v k = 0) (opposite : v i + v j = 0) :
    ∑ k, v k * x k = 0 := by
  rw [← sum_subset (s₁ := {i,j}) (subset_univ _) ?_]
  · rw [sum_insert (by simp [h]),sum_singleton,eq,← add_mul,opposite,zero_mul]
  · intro k _ hn
    simp only [mem_insert,mem_singleton,not_or] at hn
    rw [other k hn.1 hn.2,zero_mul]

theorem duplicateBudget {I D : Type*} [Fintype I] [DecidableEq D] (tag : I → D)
    (skip : I → Prop) [DecidablePred skip] (size : Fintype.card I = 69)
    (freq : ∀ d, #{i | tag i = d} ≤ 3) (d : D)
    (single : ∀ i, skip i → tag i = d) : 66 ≤ #{i | ¬skip i} := by
  have small : #{i | skip i} ≤ 3 := by
    apply le_trans _ (freq d)
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_univ i,single i (mem_filter.mp hi).2⟩
  have total := card_filter_add_card_filter_not (s := (univ : Finset I)) skip
  rw [card_univ,size] at total
  have count := Nat.sub_le_sub_left small 69
  rw [← total, Nat.add_sub_cancel_left, total] at count
  exact count

end AkitaCoupled
