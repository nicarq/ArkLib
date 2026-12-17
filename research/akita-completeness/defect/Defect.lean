import Mathlib

open Finset Module

namespace LaterImages

section Linear

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

theorem crtChunks (f : V →ₗ[K] W) (j : K) (x y : V) (a b : W)
    (first : f x + a = 0) (second : f y + b = 0) :
    f (x + j • y) + (a + j • b) = 0 := by
  rw [map_add, map_smul, add_add_add_comm, first, ← smul_add, second, smul_zero, add_zero]

theorem combine {ι : Type*} [Fintype ι]
    (f : V →ₗ[K] W) (u : ι → K) (x : ι → V) (a : ι → W)
    (zero : ∀ i, f (x i) + a i = 0) :
    f (∑ i, u i • x i) + ∑ i, u i • a i = 0 := by
  simp only [map_sum, map_smul, ← sum_add_distrib, ← smul_add, zero, smul_zero, sum_const_zero]

theorem step {ι : Type*} [Fintype ι]
    (f : V →ₗ[K] W) (k : Submodule K V) (v : ι → V) (u : ι → K)
    (x : V) (known : k ≤ f.ker) (split : x - ∑ i, u i • v i ∈ k) :
    f x = ∑ i, u i • f (v i) := by
  have h := LinearMap.mem_ker.mp (known split)
  rw [map_sub, map_sum, sub_eq_zero] at h
  simpa only [map_smul] using h

theorem extend {ι : Type*} (f : V →ₗ[K] W) (k : Submodule K V) (v : ι → V)
    (known : k ≤ f.ker) (ok : ∀ i, f (v i) = 0) :
    k ⊔ Submodule.span K (Set.range v) ≤ f.ker := by
  apply sup_le known
  rw [Submodule.span_le]
  rintro x ⟨i, rfl⟩
  exact LinearMap.mem_ker.mpr (ok i)

theorem firstFailure {n : ℕ} (s : ℕ → Prop) (start : s 0) (bad : ¬ s n) :
    ∃ j < n, s j ∧ ¬ s (j+1) := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    by_cases h : s n
    · exact ⟨n, Nat.lt_succ_self _, h, bad⟩
    obtain ⟨j, hj, fail⟩ := ih h
    exact ⟨j, Nat.lt_succ_of_lt hj, fail⟩

theorem dimensionStep [FiniteDimensional K V]
    (s t : Submodule K V) (n : ℕ) (start : finrank K s = n)
    (proper : s < t) : n+1 ≤ finrank K t := by
  by_contra! h
  exact proper.ne (Submodule.eq_of_le_of_finrank_le proper.le (by omega))

theorem pairedRank (A : Submodule K V) [Module.Finite K A] (shift : V →ₗ[K] V)
    (c : K) (inj : Function.Injective (⇑(shift - c • (LinearMap.id : V →ₗ[K] V))))
    (d : ℕ) (cost : finrank K ↥(A ⊔ A.map shift) ≤ d) :
    2 * (finrank K ↥(A ⊔ A.map shift) -
        finrank K ↥(A.map (shift - c • (LinearMap.id : V →ₗ[K] V)))) ≤ d := by
  have h := A.finrank_sup_add_finrank_inf_eq (A.map shift)
  have j := Submodule.finrank_map_le shift A
  have f := (Submodule.equivMapOfInjective _ inj A).finrank_eq
  omega

theorem pairedMap (A : Submodule K V) (shift : V →ₗ[K] V) (c : K) :
    A.map (shift - c • (LinearMap.id : V →ₗ[K] V)) ≤ A ⊔ A.map shift := by
  rintro _ ⟨x, hx, rfl⟩
  change shift x - c • x ∈ _
  apply Submodule.sub_mem
  · exact (le_sup_right : A.map shift ≤ A ⊔ A.map shift) ⟨x, hx, rfl⟩
  · exact (le_sup_left : A ≤ A ⊔ A.map shift) (A.smul_mem _ hx)

open Polynomial in
theorem injectShift (n : ℕ) (hn : 0 < n) (c : K) :
    Function.Injective fun p : Polynomial K × Polynomial K =>
      ((X^n-C c)*p.1, (X^n-C c)*p.2) := by
  intro p q eq
  have nz := Polynomial.X_pow_sub_C_ne_zero (n := n) hn c
  obtain ⟨a,b⟩ := Prod.mk.inj eq
  exact Prod.ext (mul_left_cancel₀ nz a) (mul_left_cancel₀ nz b)

theorem openingRank (e h : ℕ) (he : e ≤ 255) (hh : 1 ≤ h ∧ h < 256) :
    (256+e) - (2*(256-h) - (256-h-e)) ≤ 2*h-1 := by omega

theorem quotientCost (p m h : ℕ) (hh : 1 ≤ h ∧ h < 256)
    (hm : p+3 ≤ m) :
    (h+1) + p*h + (2*h-1) + (m-p-3)*h = m*h := by
  have g : (m-p-3)*h = m*h - (p+3)*h := by
    rw [Nat.sub_sub, Nat.sub_mul]
  have j := Nat.mul_le_mul_right h hm
  rw [Nat.add_mul] at j g
  omega

theorem projectiveCount [Fintype K] [DecidableEq K] (a : Finset V)
    (b : Finset V) (choose : ∀ x ∈ b, x ≠ 0)
    (incl : ∀ x ∈ b, ∀ c : Kˣ, (c : K) • x ∈ a)
    (one : ∀ x ∈ b, ∀ y ∈ b, ∀ c d : Kˣ, (c : K) • x = (d : K) • y → x = y) :
    b.card * (Fintype.card K - 1) ≤ a.card := by
  let f : ↥b × Kˣ → ↥a := fun p => ⟨(p.2 : K) • p.1.val, incl _ p.1.property p.2⟩
  have inj : Function.Injective f := by
    rintro ⟨⟨x, hx⟩, c⟩ ⟨⟨y, hy⟩, d⟩ h
    have e : (c : K) • x = (d : K) • y := congrArg Subtype.val h
    obtain rfl := one x hx y hy c d e
    have cd : (c : K) = (d : K) := (smul_left_injective K (choose x hx)) e
    rw [Units.ext cd]
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_units]
    using Fintype.card_le_of_injective f inj

end Linear

def unpack : List ℤ → ℤ
  | [] => 0
  | a :: v => a + 8 * unpack v

theorem recoverLow (u v : List ℤ)
    (same : u.map (fun a => a / 8) = v.map (fun a => a / 8))
    (eq : unpack u ≡ unpack v [ZMOD (8:ℤ)^u.length]) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v <;> simp_all
  | cons a u ih =>
    cases v with
    | nil => simp at same
    | cons b v =>
      simp only [List.map_cons, List.cons.injEq] at same
      rw [List.length_cons, pow_succ', unpack, unpack] at eq
      have h := Int.ModEq.of_dvd (dvd_mul_right (8:ℤ) ((8:ℤ)^u.length)) eq
      unfold Int.ModEq at h
      have ab : a = b := by omega
      subst b
      have r := Int.ModEq.mul_left_cancel' (show (8:ℤ) ≠ 0 by decide) (Int.ModEq.add_left_cancel (Int.ModEq.refl a) eq)
      rw [ih v same.2 r]

theorem digitBounds (v : List ℤ) (ok : ∀ x ∈ v, -8 ≤ x ∧ x ≤ 7) :
    -8*(8^v.length - 1) ≤ 7 * unpack v ∧ 7 * unpack v ≤ 7*(8^v.length - 1) := by
  induction v with
  | nil => simp [unpack]
  | cons a v ih =>
    have b := ok a (by simp)
    have h := ih fun x hx => ok x (by simp [hx])
    rw [List.length_cons, pow_succ, unpack]
    constructor <;> linarith

theorem residueLifts (x y : ℤ)
    (lx : -8*(8^11-1) ≤ 7*x) (uy : 7*y ≤ 7*(8^11-1))
    (eq : x ≡ y [ZMOD 4294967197]) : y / 4294967197 - x / 4294967197 ≤ 4 := by
  unfold Int.ModEq at eq
  norm_num at lx uy
  omega

theorem shortMix (a b c d : ℤ)
    (ha : -8 ≤ a ∧ a ≤ 7) (hb : -8 ≤ b ∧ b ≤ 7)
    (hc : -8 ≤ c ∧ c ≤ 7) (hd : -8 ≤ d ∧ d ≤ 7) :
    -135 ≤ (a+8*b) - (c+8*d) ∧ (a+8*b) - (c+8*d) ≤ 135 := by omega

theorem pairDecode {F : Type*} [Field F] (i : F) (root : i^2 = -1)
    (a b : ℤ) (mix : (a : F) + i*(b : F) = 0)
    (small : ∀ n : ℤ, 0 ≤ n → n ≤ 36450 → (n : F) = 0 → n = 0)
    (ha : -135 ≤ a ∧ a ≤ 135) (hb : -135 ≤ b ∧ b ≤ 135) : a = 0 ∧ b = 0 := by
  have z : ((a^2+b^2:ℤ) : F) = 0 := by
    push_cast
    linear_combination ((a:F) - i*b)*mix + (b:F)^2*root
  have hz := small _ (by positivity) (by nlinarith [ha.1,ha.2,hb.1,hb.2]) z
  constructor <;> nlinarith [sq_nonneg a,sq_nonneg b]

theorem headPlacement (piece : ℕ) (h : 231 ≤ piece ∧ piece < 297) :
    28 ≤ piece/8 ∧ piece/8 ≤ 37 ∧ 21 ≤ piece/11 ∧ piece/11 ≤ 26 ∧
    (piece < 256 ↔ piece/8 < 32) ∧
    (piece/11 = 26 → (piece < 288 ↔ piece%11 < 2)) := by omega

theorem cleanCount (start : ℕ) :
    (start+64)/11 ≥ (start+10)/11 + 4 := by omega

theorem elevenAtom (s : Finset (Fin 11 → ℤ))
    (valid : ∀ x ∈ s, ∀ i, -8 ≤ x i ∧ x i ≤ 7)
    (same : ∀ x ∈ s, ∀ y ∈ s,
      unpack (List.ofFn x) ≡ unpack (List.ofFn y) [ZMOD 4294967197]) :
    s.card ≤ 5*2^11 := by
  let flag (a : ℤ) := decide (0 ≤ a)
  let value (x : Fin 11 → ℤ) := unpack (List.ofFn x)
  let code : ↥s → ZMod 5 × (Fin 11 → Bool) :=
    fun x => (↑(value x / 4294967197 : ℤ), fun i => flag (x.val i))
  have bounds (x : ↥s) :
      -8*(8^11-1) ≤ 7*value x ∧ 7*value x ≤ 7*(8^11-1) := by
    have h := digitBounds (List.ofFn x.val) (by
      intro z hz
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
      exact valid x x.property i)
    simpa only [List.length_ofFn] using h
  have inj : Function.Injective code := by
    intro x y eq
    have q : value x / 4294967197 ≡ value y / 4294967197 [ZMOD 5] :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg Prod.fst eq)
    have r : value x ≡ value y [ZMOD 4294967197] := same x x.property y y.property
    have le := residueLifts _ _ (bounds x).1 (bounds y).2 r
    have ge := residueLifts _ _ (bounds y).1 (bounds x).2 r.symm
    have he : value x = value y := by
      unfold Int.ModEq at q r
      omega
    apply Subtype.ext
    apply List.ofFn_injective
    apply recoverLow
    · rw [List.map_ofFn, List.map_ofFn]
      apply congrArg
      funext i
      have h : flag (x.val i) = flag (y.val i) := congrFun (congrArg Prod.snd eq) i
      simp only [flag, decide_eq_decide] at h
      have hx := valid x x.property i
      have hy := valid y y.property i
      simp only [Function.comp_apply]
      omega
    · change value x ≡ value y [ZMOD _]
      rw [he]
  simpa only [Fintype.card_coe, Fintype.card_prod, ZMod.card, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin] using Fintype.card_le_of_injective code inj

theorem sevenDirections {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (y : Fin 7 → V) (last : V) (known : ∀ i, y i + last = 0)
    (x : Fin 7 → K) :
    ∑ i, x i • y i + (∑ i, x i) • last = 0 := by
  rw [Finset.sum_smul, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ => by rw [← smul_add, known, smul_zero]

theorem residueWidth (a x y u v : ℤ) (ha : 2 ≤ a)
    (hu : -4 ≤ u ∧ u ≤ 3) (hv : -4 ≤ v ∧ v ≤ 3)
    (same : u-a*x = v-a*y) :
    a * |x-y| ≤ 7 := by
  have e : a*(x-y) = u-v := by linear_combination -same
  rw [← abs_of_nonneg (show 0 ≤ a by omega), ← abs_mul, e]
  rw [abs_le]
  omega

theorem ratioEight (a x y u v : ℤ) (ha : 8 ≤ a)
    (hu : -4 ≤ u ∧ u ≤ 3) (hv : -4 ≤ v ∧ v ≤ 3)
    (same : u-a*x = v-a*y) : x = y := by
  have h := residueWidth a x y u v (by omega) hu hv same
  have le : 8*|x-y| ≤ 7 := (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans h
  have nn := abs_nonneg (x-y)
  have z : |x-y| = 0 := by omega
  exact sub_eq_zero.mp (abs_eq_zero.mp z)

theorem scalarResidual {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (a u w : K) (y z : V) (raw : y + a • z = 0) :
    u • y + w • z = (w-a*u) • z := by
  rw [eq_neg_of_add_eq_zero_left raw, smul_neg, smul_smul, sub_smul, mul_comm u, sub_eq_add_neg,
    add_comm]

theorem carryChoices (a : ℤ) (ha : 2 ≤ a) (s : Finset ℤ)
    (bound : ∀ x ∈ s, ∀ y ∈ s, a * |x-y| ≤ 7) :
    s.card ≤ (7/a+1).toNat := by
  by_cases h : s.Nonempty
  · let low := s.min' h
    have cover : s ⊆ Icc low (low+7/a) := by
      intro x hx
      have le : low ≤ x := s.min'_le x hx
      have b := bound x hx low (s.min'_mem h)
      rw [abs_of_nonneg (sub_nonneg.mpr le), mul_comm] at b
      have c := (Int.le_ediv_iff_mul_le (show 0 < a by omega)).mpr b
      exact mem_Icc.mpr ⟨le, by omega⟩
    apply (card_le_card cover).trans
    rw [Int.card_Icc]
    omega
  · simp [not_nonempty_iff_eq_empty.mp h]

theorem determiningSet {ι : Type*} [Fintype ι] {K : Type*} [Field K]
    (U : Submodule K (ι → K)) (n : ℕ) (dim : finrank K U ≤ n) :
    ∃ t : Finset ι, t.card ≤ n ∧ ∀ z ∈ U, (∀ i ∈ t, z i = 0) → z = 0 := by
  classical
  induction n generalizing U with
  | zero =>
    refine ⟨∅, le_rfl, fun z hz _ => ?_⟩
    have h := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero dim)
    rwa [h, Submodule.mem_bot] at hz
  | succ n ih =>
    by_cases h : ∀ z ∈ U, z = 0
    · exact ⟨∅, by simp, fun z hz _ => h z hz⟩
    push Not at h
    obtain ⟨z, hz, hn⟩ := h
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra! a
      exact hn (funext a)
    let V := U ⊓ LinearMap.ker (LinearMap.proj i : (ι → K) →ₗ[K] K)
    have lt : V < U := by
      refine lt_of_le_not_ge inf_le_left fun le => hi ?_
      exact LinearMap.mem_ker.mp ((le hz).2)
    have d := Submodule.finrank_lt_finrank_of_lt lt
    obtain ⟨t, ht, det⟩ := ih V (by omega)
    refine ⟨insert i t, (card_insert_le i t).trans (Nat.succ_le_succ ht), ?_⟩
    intro y hy zero
    apply det y
    · exact ⟨hy, LinearMap.mem_ker.mpr (zero i (mem_insert_self i t))⟩
    · exact fun j hj => zero j (mem_insert_of_mem hj)

theorem affineAlphabet {ι : Type*} [Fintype ι] {K : Type*} [Field K]
    (U : Submodule K (ι → K)) (s : Finset (ι → K)) (c : Finset K) (nonempty : c.Nonempty)
    (diff : ∀ x ∈ s, ∀ y ∈ s, x-y ∈ U) (small : ∀ x ∈ s, ∀ i, x i ∈ c) :
    s.card ≤ c.card ^ finrank K U := by
  classical
  obtain ⟨t, ht, det⟩ := determiningSet U _ le_rfl
  let code : ↥s → (↥t → ↥c) := fun x i => ⟨x.val i.val, small _ x.property i.val⟩
  have inj : Function.Injective code := by
    intro x y eq
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply det _ (diff _ x.property _ y.property)
    intro i hi
    exact sub_eq_zero.mpr (congrArg Subtype.val (congrFun eq ⟨i,hi⟩))
  have h := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_fun, Fintype.card_coe] at h
  exact h.trans (Nat.pow_le_pow_right (card_pos.mpr nonempty) ht)

theorem scaledDigits (a b x y x' y' : ℤ) (hn : a ≠ 0) (cop : IsCoprime a b)
    (hx : -4 ≤ x ∧ x ≤ 3) (hx' : -4 ≤ x' ∧ x' ≤ 3)
    (same : b*x-a*y = b*x'-a*y') :
    ∃ t : ℤ, x-x' = a*t ∧ y-y' = b*t ∧ |a| * |t| ≤ 7 := by
  have h : b*(x-x') = a*(y-y') := by linear_combination same
  obtain ⟨t, ht⟩ := cop.dvd_of_dvd_mul_left (show a ∣ b*(x-x') from ⟨y-y',h⟩)
  refine ⟨t, ht, mul_left_cancel₀ hn ?_, ?_⟩
  · rw [← h, ht]
    ring
  · rw [← abs_mul, ← ht, abs_le]
    omega

theorem topWidth (a x y t : ℤ)
    (hx : -2147483598 ≤ x ∧ x ≤ 2147483598) (hy : -2147483598 ≤ y ∧ y ≤ 2147483598)
    (same : x-y = 8^10*(a*t)) : |a| * |t| ≤ 3 := by
  rw [← abs_mul, abs_le]
  norm_num at same
  omega

theorem doublingTop (a x y x' y' : ℤ) (ha : a = 2 ∨ a = -2)
    (hy : -2147483598 ≤ y ∧ y ≤ 2147483598)
    (hy' : -2147483598 ≤ y' ∧ y' ≤ 2147483598)
    (same : y-a*x = y'-a*x') (low : x ≡ x' [ZMOD 2*8^10]) : x = x' := by
  unfold Int.ModEq at low
  rcases ha with rfl | rfl <;> norm_num at low <;> omega

end LaterImages
