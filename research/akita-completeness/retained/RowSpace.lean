import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

open Module Finset

namespace Retained

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W]

theorem projectRank (U : Submodule K V) (p : V →ₗ[K] W) :
    finrank K (U.map p) + finrank K (U ⊓ LinearMap.ker p : Submodule K V) = finrank K U := by
  let g := p.domRestrict U
  have he : (LinearMap.ker g).map U.subtype = U ⊓ LinearMap.ker p := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property,hy⟩
    · rintro ⟨hx, hp⟩
      exact ⟨⟨x,hx⟩,hp,rfl⟩
  have ht := (Submodule.equivSubtypeMap U (LinearMap.ker g)).finrank_eq
  rw [he] at ht
  rw [← ht, ← LinearMap.range_domRestrict]
  exact g.finrank_range_add_finrank_ker

theorem rowIncrement (L U Z : Submodule K V) (p : V →ₗ[K] W) (d : ℕ)
    (sub : L ≤ U) (cost : finrank K U ≤ finrank K L + d) :
    finrank K ((U ⊓ Z).map p) ≤ finrank K ((L ⊓ Z).map p) + d := by
  have a := L.finrank_sup_add_finrank_inf_eq Z
  have b := U.finrank_sup_add_finrank_inf_eq Z
  have c := Submodule.finrank_mono (sup_le_sup_right sub Z)
  have e := projectRank (L ⊓ Z) p
  have f := projectRank (U ⊓ Z) p
  have h := Submodule.finrank_mono (show L ⊓ Z ⊓ LinearMap.ker p ≤ U ⊓ Z ⊓ LinearMap.ker p from
    inf_le_inf (inf_le_inf sub le_rfl) le_rfl)
  omega

theorem firstRow {n : ℕ} (f : Fin n → V) (nz : ∃ i, f i ≠ 0) :
    ∃ i, f i ≠ 0 ∧ ∀ j, j < i → f j = 0 := by
  classical
  obtain ⟨i, hi⟩ := nz
  let s := univ.filter (fun k => f k ≠ 0)
  have ne : s.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  refine ⟨s.min' ne, (mem_filter.mp (s.min'_mem ne)).2, ?_⟩
  intro j hj
  by_contra h
  exact (not_lt_of_ge (min'_le s j (mem_filter.mpr ⟨mem_univ _,h⟩))) hj

theorem gridCount {ι α : Type*} [Fintype ι] (f : α → ι → K) (m n : ℕ) (hm : 0 < m)
    (s : Finset α) (U : Submodule K (ι → K)) (dim : finrank K U ≤ n)
    (inj : Set.InjOn f (s : Set α)) (dif : ∀ x ∈ s, ∀ y ∈ s, f x - f y ∈ U)
    (small : ∀ i, ∃ c : Finset K, c.card ≤ m ∧ ∀ x ∈ s, f x i ∈ c) :
    s.card ≤ m^n := by
  classical
  induction n generalizing s U with
  | zero =>
    have h : U = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero dim)
    rw [pow_zero]
    apply card_le_one.mpr
    intro x hx y hy
    apply inj hx hy
    simpa only [h, Submodule.mem_bot, sub_eq_zero] using dif x hx y hy
  | succ n ih =>
    by_cases hs : s = ∅
    · simp [hs]
    by_cases hz : U = ⊥
    · have bound : s.card ≤ 1 := by
        apply card_le_one.mpr
        intro x hx y hy
        apply inj hx hy
        simpa only [hz, Submodule.mem_bot, sub_eq_zero] using dif x hx y hy
      exact bound.trans (Nat.one_le_pow _ _ hm)
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
    obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! h
      exact hv0 (funext h)
    let T := U ⊓ LinearMap.ker (LinearMap.proj i : (ι → K) →ₗ[K] K)
    have strict : T < U := lt_of_le_not_ge inf_le_left (fun h => hi (h hv).2)
    have rank : finrank K T ≤ n := Nat.le_of_lt_succ ((Submodule.finrank_lt_finrank_of_lt strict).trans_le dim)
    obtain ⟨c,hc,hf⟩ := small i
    let a := fun x => f x i
    calc
      s.card = ∑ z ∈ c, #{x ∈ s | a x = z} := card_eq_sum_card_fiberwise hf
      _ ≤ ∑ _z ∈ c, m^n := by
        refine sum_le_sum fun z _ => ih _ T rank (inj.mono (filter_subset _ _)) ?_ ?_
        · intro x hx y hy
          obtain ⟨xs,hx⟩ := mem_filter.mp hx
          obtain ⟨ys,hy⟩ := mem_filter.mp hy
          exact ⟨dif x xs y ys, sub_eq_zero.mpr (hx.trans hy.symm)⟩
        · intro j
          obtain ⟨d,hd,hdx⟩ := small j
          exact ⟨d,hd,fun x hx => hdx x (mem_filter.mp hx).1⟩
      _ ≤ m^(n+1) := by
        rw [sum_const, smul_eq_mul, pow_succ']
        exact Nat.mul_le_mul_right _ hc

theorem gridFibres {ι α β : Type*} [Fintype ι] [DecidableEq β] (g : α → β)
    (f : β → ι → K) (m n k : ℕ) (hm : 0 < m)
    (s : Finset α) (U : Submodule K (ι → K)) (dim : finrank K U ≤ n)
    (inj : Set.InjOn f (s.image g : Set β)) (mem : ∀ a ∈ s, f (g a) ∈ U)
    (small : ∀ i, ∃ c : Finset K, c.card ≤ m ∧ ∀ a ∈ s, f (g a) i ∈ c)
    (atoms : ∀ b, #{a ∈ s | g a = b} ≤ k) : s.card ≤ m^n*k := by
  have bound : (s.image g).card ≤ m^n := by
    refine gridCount f m n hm (s.image g) U dim inj ?_ ?_
    · intro x hx y hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      exact U.sub_mem (mem a ha) (mem b hb)
    · intro i
      obtain ⟨c,hc,hv⟩ := small i
      refine ⟨c,hc,?_⟩
      intro x hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      exact hv a ha
  calc
    s.card = ∑ b ∈ s.image g, #{a ∈ s | g a = b} :=
      card_eq_sum_card_fiberwise (fun _ ha => mem_image_of_mem g ha)
    _ ≤ ∑ _b ∈ s.image g, k := sum_le_sum fun b _ => atoms b
    _ ≤ m^n*k := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right k bound

theorem droppedRestriction {α β : Type*} [DecidableEq β] (s t : Finset α) (g : α → β)
    (h : s ⊆ t) (k : ℕ) (atoms : ∀ b, #{a ∈ t | g a = b} ≤ k) :
    ∀ b, #{a ∈ s | g a = b} ≤ k :=
  fun b => (card_le_card (filter_subset_filter _ h)).trans (atoms b)

theorem shortPair {q : ℕ} (i : ZMod q) (hi : i^2 = -1) (a b : ℤ)
    (small : a^2 + b^2 < (q:ℤ)) (eq : (a : ZMod q) + i * b = 0) :
    a = 0 ∧ b = 0 := by
  have hz : ((a^2 + b^2 : ℤ) : ZMod q) = 0 := by
    push_cast
    calc
      _ = ((a:ZMod q)+i*b) * (a-i*b) := by
        rw [← sq_sub_sq, mul_pow, hi]
        ring
      _ = 0 := by rw [eq, zero_mul]
  have dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have he : a^2+b^2 = 0 := by
    by_contra h
    have pos : 0 < a^2+b^2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    exact (not_le_of_gt small) (Int.le_of_dvd pos dvd)
  exact ⟨by nlinarith, by nlinarith⟩

omit [FiniteDimensional K V] in
theorem extendRows {ι A B : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (obs : V →ₗ[K] W) (early : V →ₗ[K] A) (late : V →ₗ[K] (ι → B))
    (onto : ∀ a, ∃ v, obs v = 0 ∧ early v = a)
    (pivot : ∀ i b, ∃ u, obs u = 0 ∧ early u = 0 ∧ late u = Pi.single i b)
    (a : A) (y : ι → B) : ∃ v, obs v = 0 ∧ early v = a ∧ late v = y := by
  obtain ⟨v,hv,ha⟩ := onto a
  choose u hu he hl using fun i => pivot i (y i - late v i)
  refine ⟨v + ∑ i, u i, ?_, ?_, ?_⟩
  · simp only [map_add, hv, map_sum, hu, sum_const_zero, zero_add]
  · simp only [map_add, ha, map_sum, he, sum_const_zero, add_zero]
  · rw [map_add, map_sum]
    ext i
    simp [Finset.sum_apply, hl, Pi.single_apply]

end Retained
