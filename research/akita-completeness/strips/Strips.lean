import Defect

open Polynomial Module

noncomputable section

namespace AkitaStrips

variable {K : Type*} [Field K]

def shift (K : Type*) [Field K] : K[X] →ₗ[K] K[X] where
  toFun x := x * X
  map_add' := fun _ _ => add_mul _ _ _
  map_smul' := fun _ _ => smul_mul_assoc _ _ _

def grow (U : Submodule K K[X]) := U ⊔ U.map (shift K)

instance finiteGrowth (U : Submodule K K[X]) [Module.Finite K U] :
    Module.Finite K (grow U) := by unfold grow; infer_instance

def times (U : Submodule K K[X]) : ℕ → Submodule K K[X]
  | 0 => U
  | n+1 => grow (times U n)

theorem strictGrowth (U : Submodule K K[X]) [Module.Finite K U] (nz : U ≠ ⊥) :
    U < grow U := by
  obtain ⟨s, hs, span⟩ := Submodule.fg_def.mp (Module.Finite.iff_fg.mp ‹Module.Finite K U›)
  have ne : s.Nonempty := by
    by_contra! h
    rw [h, Submodule.span_empty] at span
    exact nz span.symm
  obtain ⟨p, hp, maxp⟩ := exists_degree_le_of_mem_span_of_finite hs ne
  rw [span] at maxp
  have mem : p ∈ U := span ▸ Submodule.subset_span hp
  obtain ⟨z, hz, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  have pn : p ≠ 0 := by
    intro h
    have bad := maxp z hz
    rw [h, degree_zero, le_bot_iff, degree_eq_bot] at bad
    exact hn bad
  refine lt_of_le_not_ge le_sup_left fun h => (degree_lt_degree_mul_X pn).not_ge ?_
  exact maxp _ (h (le_sup_right (b := U.map (shift K)) ⟨p, mem, rfl⟩))

theorem minimalGrowth (n : ℕ) (U : Submodule K K[X]) [Module.Finite K U]
    (dim : finrank K U = n+1) (small : finrank K (grow U) ≤ n+2) :
    ∃ p : K[X], p ≠ 0 ∧ U = times (Submodule.span K {p}) n := by
  induction n generalizing U with
  | zero =>
    obtain ⟨p, hp, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show U ≠ ⊥ by intro h; have := Submodule.finrank_eq_zero.mpr h; omega)
    exact ⟨p, hn, eq_span_singleton_of_mem_of_finrank_eq_one dim hp hn⟩
  | succ n ih =>
    let V := U ⊓ U.comap (shift K)
    have inj : Function.Injective (shift K) := fun _ _ h => mul_right_cancel₀ X_ne_zero h
    have vm : V.map (shift K) = U ⊓ U.map (shift K) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨hy.2, y, hy.1, rfl⟩
      · rintro ⟨hx, y, hy, rfl⟩
        exact ⟨y, ⟨hy,hx⟩, rfl⟩
    have fin : Module.Finite K V := Submodule.finiteDimensional_of_le
      (show V ≤ U from inf_le_left)
    have eq := U.finrank_sup_add_finrank_inf_eq (U.map (shift K))
    rw [← vm, ← (Submodule.equivMapOfInjective _ inj U).finrank_eq,
      ← (Submodule.equivMapOfInjective _ inj V).finrank_eq] at eq
    have du := Submodule.finrank_lt_finrank_of_lt (strictGrowth U
      (show U ≠ ⊥ by intro h; have := Submodule.finrank_eq_zero.mpr h; omega))
    unfold grow at small du
    have dv : finrank K V = n+1 := by omega
    have sub : grow V ≤ U := sup_le inf_le_left (by rw [vm]; exact inf_le_left)
    have bound := Submodule.finrank_mono sub
    obtain ⟨p,hp,he⟩ := ih V dv (by omega)
    have big := Submodule.finrank_lt_finrank_of_lt (strictGrowth V
      (show V ≠ ⊥ by intro h; have := Submodule.finrank_eq_zero.mpr h; omega))
    have exactV : grow V = U := Submodule.eq_of_le_of_finrank_le sub (by omega)
    exact ⟨p,hp,by rw [← exactV, he, times]⟩

instance finiteTimes (U : Submodule K K[X]) [Module.Finite K U] (n : ℕ) :
    Module.Finite K (times U n) := by
  induction n with
  | zero => exact ‹Module.Finite K U›
  | succ n ih => rw [times]; exact finiteGrowth _

theorem included (U : Submodule K K[X]) (n : ℕ) : U ≤ times U n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [times]; exact ih.trans le_sup_left

theorem iterated (U : Submodule K K[X]) [Module.Finite K U] (nz : U ≠ ⊥) (m : ℕ) :
    finrank K U + 2*m ≤ finrank K (times U m) ∨
    ∃ p : K[X], p ≠ 0 ∧ ∃ n : ℕ, n+1 ≤ finrank K (times U m) ∧
      times U m = times (Submodule.span K {p}) n := by
  induction m with
  | zero => left; rw [times, Nat.mul_zero, add_zero]
  | succ m ih =>
    have ne : times U m ≠ ⊥ := fun h => nz (eq_bot_iff.mpr (h ▸ included U m))
    have pos : 0 < finrank K (times U m) := Nat.pos_of_ne_zero
      (fun h => ne (Submodule.finrank_eq_zero.mp h))
    have inc := Submodule.finrank_lt_finrank_of_lt (strictGrowth _ ne)
    rw [times]
    rcases ih with big | ⟨p,hp,n,le,he⟩
    · by_cases high : finrank K (times U m)+2 ≤ finrank K (grow (times U m))
      · left; omega
      · let n := finrank K (times U m)-1
        have hn : finrank K (times U m) = n+1 := by unfold n; omega
        obtain ⟨p,hp,he⟩ := minimalGrowth n _ hn (by omega)
        exact Or.inr ⟨p,hp,n+1, by omega, by rw [he, times]⟩
    · exact Or.inr ⟨p,hp,n+1, by omega, by rw [he, times]⟩

theorem multiple (g x : K[X]) (n : ℕ)
    (hx : x ∈ times (Submodule.span K {g}) n) :
    ∃ y, x = g*y ∧ natDegree y ≤ n := by
  induction n generalizing x with
  | zero =>
    rw [times] at hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact ⟨C c, by rw [smul_eq_C_mul, mul_comm], by simp⟩
  | succ n ih =>
    rw [times, grow] at hx
    obtain ⟨v,hv,_,⟨w,hw,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨p,rfl,hp⟩ := ih v hv
    obtain ⟨q,rfl,hq⟩ := ih w hw
    refine ⟨p+q*X, ?_, ?_⟩
    · change g*p+g*q*X = _
      ring
    · exact (natDegree_add_le _ _).trans (max_le (by omega)
        (natDegree_mul_le.trans (by rw [natDegree_X]; omega)))

theorem containsMultiple (g y : K[X]) (n : ℕ) (hy : y.natDegree ≤ n) :
    g*y ∈ times (Submodule.span K {g}) n := by
  have constant (m : ℕ) (c : K) : g * C c ∈ times (Submodule.span K {g}) m := by
    apply included
    exact Submodule.mem_span_singleton.mpr ⟨c, by rw [smul_eq_C_mul, mul_comm]⟩
  induction n generalizing y with
  | zero =>
    rw [Polynomial.eq_C_of_natDegree_eq_zero (by omega : y.natDegree = 0)]
    exact constant _ _
  | succ n ih =>
    have hd : y.divX.natDegree ≤ n := by rw [natDegree_divX_eq_natDegree_tsub_one]; omega
    have a : g*y.divX*X ∈ times (Submodule.span K {g}) (n+1) := by
      rw [times, grow]
      exact (le_sup_right : (times (Submodule.span K {g}) n).map (shift K) ≤
        grow (times (Submodule.span K {g}) n)) ⟨g*y.divX, ih _ hd, rfl⟩
    have b := Submodule.add_mem _ a (constant (n+1) (y.coeff 0))
    rwa [mul_assoc, ← mul_add, divX_mul_X_add] at b

theorem shifted (U : Submodule K K[X]) (m : ℕ) {x : K[X]} (hx : x ∈ U) :
    x * X^m ∈ times U m := by
  induction m with
  | zero => simpa [times] using hx
  | succ n ih =>
    rw [times, grow, pow_succ, ← mul_assoc]
    exact (le_sup_right : (times U n).map (shift K) ≤ grow (times U n)) ⟨_, ih, rfl⟩

theorem alternatives (U : Submodule K K[X]) [Module.Finite K U] (dim : 15 ≤ finrank K U) :
    511 ≤ finrank K (times U 248) ∨ ∃ p : K[X], p ≠ 0 ∧
      ((∀ y : K[X], y.natDegree ≤ 455 → p*y ∈ times U 248) ∨
      (∀ x ∈ U, ∃ y, x = p*y ∧ natDegree y ≤ 206)) := by
  have nz : U ≠ ⊥ := by
    intro h
    have := Submodule.finrank_eq_zero.mpr h
    omega
  rcases iterated U nz 248 with big | ⟨p,hp,n,_,he⟩
  · left; omega
  refine Or.inr ⟨p,hp,?_⟩
  by_cases bound : 455 ≤ n
  · left
    rw [he]
    exact fun y hy => containsMultiple _ _ _ (hy.trans bound)
  right
  intro x hx
  have one := included U 248 hx
  have two := shifted U 248 hx
  rw [he] at one two
  obtain ⟨y,rfl,_⟩ := multiple _ _ _ one
  obtain ⟨z,hz,d⟩ := multiple _ _ _ two
  rw [mul_assoc] at hz
  have eq := mul_left_cancel₀ hp hz
  refine ⟨y,rfl,?_⟩
  by_cases h : y = 0
  · simp [h]
  rw [← eq, natDegree_mul_X_pow _ h] at d
  omega

theorem translated {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {ι : Type*} [Fintype ι] (f : V →ₗ[K] W) (c : ι → K) (x : V) (helper : ι → V)
    (identity : x = ∑ i, c i • helper i) (left : W) (right : ι → W)
    (a : W) (b : ι → W) (target : a = f x + left) (other : ∀ i, b i = f (helper i) + right i) :
    a - ∑ i, c i • b i = left - ∑ i, c i • right i := by
  simp only [target, other, identity, map_sum, map_smul, smul_add, Finset.sum_add_distrib]
  abel

theorem killOpening {ι : Type*} [Fintype ι] (f d : K[X] →ₗ[K] K)
    (r e a : ι → K[X]) (z : K[X]) (rel : ∑ i, a i * e i = 0)
    (h : ∀ i, f (r i * (a i*z)) + d (e i * (a i*z)) = 0) :
    f ((∑ i, a i*r i)*z) = 0 := by
  have eq := Finset.sum_eq_zero (s := Finset.univ) fun i _ => h i
  simp only [Finset.sum_add_distrib, ← map_sum, ← mul_assoc, ← Finset.sum_mul] at eq
  simp only [mul_comm (e _) (a _), rel, zero_mul, map_zero, add_zero, mul_comm (r _) (a _)] at eq
  exact eq

theorem signDigit (x y c : ℤ) (hx : -4 ≤ x ∧ x ≤ 3) (hy : -4 ≤ y ∧ y ≤ 3)
    (hc : c = 0 ∨ c = 1) (h : x+y ≡ c [ZMOD 8]) :
    x+y = c - 8 * (if x < c-3 then 1 else 0) := by
  unfold Int.ModEq at h
  split <;> omega

theorem signCounts (c : ℤ) (hc : c = 0 ∨ c = 1) :
    ((Finset.Icc (-4 : ℤ) 3).filter fun x => x < c-3).card = (c+1).toNat := by
  rcases hc with rfl | rfl <;> decide

theorem restriction (p : K[X]) (f : K[X] →ₗ[K] K)
    (zero : ∀ z : K[X], z.natDegree ≤ 455 → f (p*z) = 0)
    (d z : K[X]) (hd : d.natDegree ≤ 255) (hz : z.natDegree ≤ 200) :
    f (d*(p*z)) = 0 := by
  rw [mul_left_comm]
  exact zero _ (natDegree_mul_le.trans (by omega))

theorem degreeBound (p : K[X]) (hp : p ≠ 0)
    (limit : ∀ z : K[X], z.natDegree ≤ 455 → (p*z).natDegree ≤ 510) :
    p.natDegree ≤ 55 := by
  have le := limit (X^455) (by simp)
  rw [natDegree_mul_X_pow _ hp] at le
  omega

theorem determinedWithTag (c : ℤ) (hc : c = 0 ∨ c = 1) (x y : Fin 8)
    (same : ((x.val : ℤ)-4 < c-3 ↔ (y.val : ℤ)-4 < c-3))
    (tag : x.val%7 = y.val%7) : x = y := by
  apply Fin.ext
  omega

open Finset in
theorem biasedGrid {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset (ι → Fin 8)) (U : Submodule K (ι → K))
    (gap : ι → Fin 8 → K)
    (decode : ∀ i a b, gap i a = gap i b → a.val%7 = b.val%7 → a = b)
    (diff : ∀ x ∈ s, ∀ y ∈ s, (fun i => gap i (x i)) - (fun i => gap i (y i)) ∈ U) :
    ∃ n ≤ finrank K U, s.card ≤ 8^n * 7^(Fintype.card ι - n) := by
  obtain ⟨t,ht,det⟩ := LaterImages.determiningSet U _ le_rfl
  let encode : ↥s → (↥t → Fin 8) × (↥(tᶜ) → Fin 7) :=
    fun x => (fun i => x.val i.val, fun i => ⟨(x.val i.val).val%7, Nat.mod_lt _ (by decide)⟩)
  have inj : Function.Injective encode := by
    intro x y h
    have sel (i : ι) (hi : i ∈ t) : x.val i = y.val i :=
      congrFun (congrArg Prod.fst h) ⟨i,hi⟩
    have eq := det _ (diff _ x.property _ y.property) (by
      intro i hi
      simp only [Pi.sub_apply, sel i hi, sub_self])
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ t
    · exact sel i hi
    apply decode i
    · exact congrFun (sub_eq_zero.mp eq) i
    · exact congrArg Fin.val (congrFun (congrArg Prod.snd h) ⟨i,mem_compl.mpr hi⟩)
  refine ⟨t.card,ht,?_⟩
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    card_compl] using Fintype.card_le_of_injective encode inj

theorem conditionalSpace {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]
    (f : V →ₗ[K] W) (inj : Function.Injective f) (U : Submodule K W) :
    finrank K (U.comap f) ≤ finrank K U := by
  rw [(Submodule.equivMapOfInjective _ inj (U.comap f)).finrank_eq]
  exact Submodule.finrank_mono (Submodule.map_comap_le _ _)

open Finset in
theorem firstActive {A : Type*} [Zero A] (order : Fin 10 ≃ Fin 10) (out : Fin 10 → A)
    (nonzero : ∃ i, out i ≠ 0) :
    ∃ a, out (order a) ≠ 0 ∧ ∀ b < a, out (order b) = 0 := by
  classical
  let active := univ.filter fun i => out (order i) ≠ 0
  obtain ⟨i, hi⟩ := nonzero
  have h : active.Nonempty := ⟨order.symm i, mem_filter.mpr
    ⟨mem_univ _, by rwa [order.apply_symm_apply]⟩⟩
  refine ⟨active.min' h, (mem_filter.mp (min'_mem active h)).2, ?_⟩
  intro b hb
  by_contra hn
  exact (not_le_of_gt hb) (min'_le active _ (mem_filter.mpr ⟨mem_univ b, hn⟩))

open Finset in
theorem translatedLists {B : Type*} [Fintype B] {A : Type*} [DecidableEq A] (n budget : ℕ)
    (lists : (Fin n → Fin 128 → B) → Finset A)
    (size : ∀ u, (lists u).card ≤ budget) :
    (univ.biUnion lists).card ≤ Fintype.card B ^ (128*n) * budget := by
  classical
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun u _ => size u)).trans
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul, pow_mul, le_refl]

theorem room (fail : ℕ) (cap : 8*fail ≤ 263) : 48 ≤ 80-fail := by omega

theorem leakage (h : ℕ) (hh : h ≤ 55) : 511+16*h ≤ 1391 := by omega

end AkitaStrips
