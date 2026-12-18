import Mathlib

open Finset Module
namespace CompressionQuotient

section Space

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem pairedDimension [FiniteDimensional K V] (A C S : Submodule K V) (D : V →ₗ[K] V)
    (inj : Function.Injective D) (sub : S ≤ C) (moves : S.map D ≤ C) :
    2 * (finrank K ↥(A ⊔ (C ⊔ A.map D)) - finrank K ↥(C ⊔ A.map D)) + finrank K S
      ≤ finrank K ↥(A ⊔ (C ⊔ A.map D)) := by
  let B := C ⊔ A.map D
  have bound : (A ⊔ S).map D ≤ B := by
    rw [Submodule.map_sup]
    exact sup_le le_sup_right (moves.trans le_sup_left)
  have dm := Submodule.finrank_mono bound
  rw [← (Submodule.equivMapOfInjective D inj (A ⊔ S)).finrank_eq] at dm
  have sb : S ≤ B := sub.trans le_sup_left
  have si := Submodule.finrank_mono (show S ≤ (A ⊔ S) ⊓ B from le_inf le_sup_right sb)
  have dim := (A ⊔ S).finrank_sup_add_finrank_inf_eq B
  rw [sup_assoc, sup_eq_right.mpr sb] at dim
  change 2 * (finrank K ↥(A ⊔ B) - finrank K B) + finrank K S ≤ finrank K ↥(A ⊔ B)
  have le := Submodule.finrank_mono (show B ≤ A ⊔ B from le_sup_right)
  omega

theorem observedRank [FiniteDimensional K V] (U B : Submodule K V) (h : B ≤ U) :
    finrank K (U ⧸ B.comap U.subtype) + finrank K B = finrank K U := by
  have dim := Submodule.finrank_quotient_add_finrank (B.comap U.subtype)
  have map := (Submodule.equivMapOfInjective U.subtype U.subtype_injective
    (B.comap U.subtype)).finrank_eq
  rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr h] at map
  rw [map] at dim
  exact dim

theorem pairedAction (f : V →ₗ[K] K) (T : V →ₗ[K] V) (c : K) (A C : Submodule K V)
    (helper : C ≤ LinearMap.ker f)
    (pair : ∀ a ∈ A, f (T a) = c * f a) :
    C ⊔ A.map (T - c • LinearMap.id) ≤ LinearMap.ker f := by
  refine sup_le helper ?_
  rintro _ ⟨a,ha,rfl⟩
  simp [LinearMap.mem_ker, pair a ha]

theorem shiftSpan (T : V →ₗ[K] V) (c : K) (A : Submodule K V) :
    A ⊔ A.map (T - c • LinearMap.id) = A ⊔ A.map T := by
  apply le_antisymm
  · refine sup_le le_sup_left ?_
    rintro _ ⟨a,ha,rfl⟩
    exact Submodule.sub_mem _ (Submodule.mem_sup_right ⟨a,ha,rfl⟩)
      (Submodule.mem_sup_left (A.smul_mem c ha))
  · refine sup_le le_sup_left ?_
    rintro _ ⟨a,ha,rfl⟩
    have h : T a - c • a ∈ A.map (T - c • LinearMap.id) := ⟨a,ha,rfl⟩
    simpa using Submodule.add_mem (A ⊔ A.map (T - c • LinearMap.id))
      (Submodule.mem_sup_right h) (Submodule.mem_sup_left (A.smul_mem c ha))

theorem mixedShift (T : V →ₗ[K] V) (c : K) (hc : c^2 = -1)
    (two : (2 : K) ≠ 0)
    (law : ∀ x, (T^40) x + (T^8) x = 0) :
    Function.Injective (T - c • (LinearMap.id : V →ₗ[K] V)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  have tx : T x = c • x := sub_eq_zero.mp h
  have power (n : ℕ) : (T^n) x = c^n • x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, tx, smul_smul, pow_succ]
  have e : c^8 = 1 := by rw [show 8 = 2*4 by decide, pow_mul, hc]; norm_num
  have f : c^40 = 1 := by rw [show 40 = 8*5 by decide, pow_mul, e, one_pow]
  have z := law x
  rw [power, power, e, f, one_smul, ← two_smul K] at z
  exact (smul_eq_zero.mp z).resolve_left two

end Space

theorem lateWidth (s c d : ℕ) (h : 59 ≤ s ∧ s < 128) (hc : c < 8) (hd : d < 11) :
    11*s ≤ (88*s+11*c+d)/8 ∧ (88*s+11*c+d)/8 < 11*s+11 ∧
    640 ≤ (88*s+11*c+d)/8 ∧ (88*s+11*c+d)/8 < 1408 := by omega

theorem shiftRoom (j : ℕ) (h : j < 192) : j+64 < 256 ∧ j+64+255 < 511 := by omega

theorem charge (k : ℕ) (h : 6 ≤ k) :
    12*1024+9*511-(511+(k-1)*256) ≤ 15096 ∧
    (12*1024+9*511-(511+(k-1)*192))/2 ≤ 7708 := by omega

theorem forcedWords {A B : Type*} [Fintype A] [DecidableEq B] {n b : ℕ}
    (read : A → B) (s : Finset (Fin n → A))
    (cap : ∀ z, #{x : A | read x = z} ≤ b)
    (forced : ∀ x ∈ s, ∀ y ∈ s, ∀ i, (∀ j, j < i → x j = y j) → read (x i) = read (y i)) :
    s.card ≤ b^n := by
  classical
  have localCode (z : B) : ∃ f : A → ℕ,
      (∀ x, read x = z → f x < b) ∧
      (∀ x y, read x = z → read y = z → f x = f y → x = y) := by
    let t := univ.filter fun x => read x = z
    obtain ⟨e⟩ : Nonempty (↥t ↪ Fin b) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe,Fintype.card_fin]; exact cap z)
    let f (x : A) := if h : x ∈ t then (e ⟨x,h⟩).val else 0
    refine ⟨f,?_,?_⟩
    · intro x hx
      have xt : x ∈ t := mem_filter.mpr ⟨mem_univ _,hx⟩
      simp [f,xt]
    · intro x y hx hy eq
      have xt : x ∈ t := mem_filter.mpr ⟨mem_univ _,hx⟩
      have yt : y ∈ t := mem_filter.mpr ⟨mem_univ _,hy⟩
      simp only [f, dite_eq_left xt, dite_eq_left yt] at eq
      exact congrArg Subtype.val (e.injective (Fin.ext eq))
  choose f bounded unique using localCode
  let code (x : ↥s) (i : Fin n) : Fin b := ⟨f (read (x.val i)) (x.val i), bounded _ _ rfl⟩
  have inj : Function.Injective code := by
    intro x y h
    apply Subtype.ext
    funext i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have same := forced x.val x.property y.val y.property i ih
      have eq := congrArg Fin.val (congrFun h i)
      change f (read (x.val i)) (x.val i) = f (read (y.val i)) (y.val i) at eq
      rw [same] at eq
      exact unique _ _ _ same rfl eq
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective code inj

section Convolution

open Polynomial
variable {K ι : Type*} [Field K] [Fintype ι]

theorem firstCoefficient (a z : K[X]) (n : ℕ) (h : ∀ j < n, z.coeff j = 0) :
    (a*z).coeff n = a.coeff 0 * z.coeff n := by
  rw [coeff_mul, sum_eq_single_of_mem (0,n) (by simp)]
  · rintro ⟨i,j⟩ hij ne
    have ij : i + j = n := mem_antidiagonal.mp hij
    have lt : j < n := by
      by_contra! ge
      exact ne (Prod.ext (show i = 0 by omega) (show j = n by omega))
    simp [h j lt]

theorem leadingTest (a x y : ι → K[X]) (n : ℕ)
    (past : ∀ i j, j < n → (x i).coeff j = (y i).coeff j)
    (eq : ∑ i, a i * x i = ∑ i, a i * y i) :
    ∑ i, (a i).coeff 0 * (x i).coeff n = ∑ i, (a i).coeff 0 * (y i).coeff n := by
  have zero : ∑ i, a i * (x i - y i) = 0 := by
    simp only [mul_sub,sum_sub_distrib,eq,sub_self]
  have atn := congrArg (fun p : K[X] => p.coeff n) zero
  simp only [finsetSum_coeff, coeff_zero] at atn
  rw [← sub_eq_zero, ← sum_sub_distrib, ← atn]
  refine Finset.sum_congr rfl fun i _ => ?_
  have lo (j) (hj : j < n) : (x i - y i).coeff j = 0 := by simp [past i j hj]
  rw [firstCoefficient _ _ n lo, coeff_sub, mul_sub]

theorem affineCarry (v c d : ι → K) (n x y : K) (hn : n ≠ 0)
    (cancel : ∑ i, v i * c i = 0)
    (eq : ∑ i, v i * (c i * x - n * d i) = y) :
    ∑ i, v i * d i = -y / n := by
  have factor (i : ι) : v i * (c i * x - n * d i) =
      v i * c i * x - v i * d i * n := by ring
  simp only [factor, sum_sub_distrib, ← sum_mul, cancel, zero_mul, zero_sub] at eq
  exact (eq_div_iff hn).mpr (by rw [← eq, neg_neg])

end Convolution

theorem openingCredit (k d : ℕ) (hk : 4 ≤ k) (hd : 32 ≤ d) :
    12*1024+9*511-(511+(k-1)*256+256+d) ≤ 15320 ∧
    (12*1024+9*511-(511+(k-1)*192+192+min d 192))/2 ≤ 7788 := by omega

section Unified

open Polynomial
variable {K ι α J : Type*} [Field K] [Fintype ι] [Fintype α] [Fintype J]

theorem annihilatedChunk [DecidableEq K] {n m : ℕ}
    (digit : α → J → ι → K)
    (a : ι → K[X]) (poly : (Fin n → α) → J → ι → K[X])
    (input : ∀ x j b i, (poly x j b).coeff (i : Fin n).val = digit (x i) j b)
    (s : Finset (Fin n → α))
    (kills : ∀ x ∈ s, ∀ j, ∑ b, a b * poly x j b = 0)
    (cap : ∀ w : J → K, #{v : α | (fun j => ∑ b, (a b).coeff 0 * digit v j b) = w} ≤ m) :
    s.card ≤ m^n := by
  refine forcedWords (fun v j => ∑ b, (a b).coeff 0 * digit v j b) s cap ?_
  intro x hx y hy i same
  funext j
  have earlier (b : ι) (u : ℕ) (hu : u < i.val) :
      (poly x j b).coeff u = (poly y j b).coeff u := by
    let l : Fin n := ⟨u,hu.trans i.isLt⟩
    change (poly x j b).coeff l.val = (poly y j b).coeff l.val
    rw [input,input,same l hu]
  simpa only [input] using leadingTest a (poly x j) (poly y j) i.val earlier
    ((kills x hx j).trans (kills y hy j).symm)

omit [Fintype ι] [Fintype α] [Fintype J] in
theorem separateOpening {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module K V] [Module K W] (S : Submodule K (V × W)) (v : V) (w : W)
    (joint : (v,w) ∈ S) (raw : (v,0) ∈ S) : ((0 : V),w) ∈ S := by
  simpa using S.sub_mem joint raw

omit [Fintype ι] [Fintype α] [Fintype J] in
theorem independentShifts {V : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup α] [Module K α] (C A : Submodule K V) (H : V →ₗ[K] α)
    (hC : C ≤ LinearMap.ker H) (inj : Set.InjOn H (A : Set V)) :
    Disjoint C A := by
  apply disjoint_iff.mpr
  apply le_bot_iff.mp
  intro x hx
  show x = 0
  exact inj hx.2 A.zero_mem ((LinearMap.mem_ker.mp (hC hx.1)).trans (map_zero H).symm)

end Unified

theorem universalRankLoss {ι Ω : Type*} [Fintype ι] [DecidableEq Ω]
    (loss : ι → Finset Ω) (s : Finset Ω) (m : ℕ)
    (first : ∀ x ∈ s, ∃ i, x ∈ loss i)
    (localCap : ∀ i, (loss i).card ≤ m) :
    s.card ≤ Fintype.card ι * m := by
  have incl : s ⊆ univ.biUnion loss := by
    intro x hx
    obtain ⟨i,hi⟩ := first x hx
    exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
  apply le_trans (card_le_card incl)
  apply le_trans card_biUnion_le
  simpa using sum_le_sum (s := univ) (fun i _ => localCap i)

theorem scalarDegree (i j : ℕ) (slot : i < 4) (pos : j < 256) :
    64*i+j < 448 := by omega

theorem scalarDimensions (k : ℕ) (haveOpening : Bool)
    (enough : 5 ≤ k + haveOpening.toNat) :
    12*1024+8*511+448 - (511+(k-1)*256+haveOpening.toNat*256) ≤ 15289 ∧
    (12*1024+8*511+448 - (511+(k-1)*192+haveOpening.toNat*192))/2 ≤ 7772 := by
  cases haveOpening <;> simp_all <;> omega

theorem scalarEmpty (k : ℕ) (h : 4 ≤ k) :
    12*1024+8*511 - (511+(k-1)*256) ≤ 15097 ∧
    (12*1024+8*511 - (511+(k-1)*192))/2 ≤ 7644 := by omega

theorem radixSum :
    ∑ i ∈ range 5, (128 : ℕ)^i = 270549121 ∧ 4*270549121 < 4294967197 / 2 := by
  decide

theorem constantOpening {K ι : Type*} [Field K] [Fintype ι] (w : ι → K)
    (total : ∑ i, w i = 1) (a t : K) (nonzero : t ≠ 0) :
    a = 0 ∨ ∑ i, (w i * a) * t ≠ 0 := by
  rw [← sum_mul, ← sum_mul, total, one_mul]
  by_cases h : a = 0
  · exact Or.inl h
  · exact Or.inr (mul_ne_zero h nonzero)

theorem splitWeights {K ι : Type*} [Field K] [Fintype ι] (w : ι → K)
    (total : ∑ i, w i = 1) (x : K) :
    (∑ i, w i * (1-x)) + (∑ i, w i * x) = 1 := by
  rw [← sum_mul, ← sum_mul, total]
  ring

section Residues

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem stationaryShifts [FiniteDimensional K V]
    (W : ℕ → Submodule K V) (T : V →ₗ[K] V) (A : Submodule K V)
    (succ : ∀ n, W (n+1) = A ⊔ (W n).map T) (mono : Monotone W)
    (n : ℕ) (small : finrank K (W n) < n) :
    ∀ m, W (n+m) = W n := by
  have adjacent (j : ℕ) (h : finrank K (W j) < j) : W (j+1) = W j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have prev : W (j+1) = W j := by
        by_cases low : finrank K (W j) < j
        · exact ih low
        · exact (Submodule.eq_of_le_of_finrank_le (mono (Nat.le_succ j))
            ((Nat.le_of_lt_succ h).trans (le_of_not_gt low))).symm
      rw [succ (j+1), prev]
      exact (succ j).symm.trans prev
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.add_succ, succ (n+m), ih, ← succ n, adjacent n small]

theorem reducedDeterminant {R : Type*} [CommRing R] [IsDomain R]
    (a b c d x y u v t f h : R) (hf : f ≠ 0)
    (det : a*d - b*c = f*h) (left : a + t*c = f*x) (right : b + t*d = f*y) :
    x * (b*u + d*v) - y * (a*u + c*v) = h * (v - t*u) := by
  apply mul_left_cancel₀ hf
  calc
    _ = (f*x) * (b*u + d*v) - (f*y) * (a*u + c*v) := by ring
    _ = (a*d - b*c) * (v - t*u) := by rw [← left, ← right]; ring
    _ = _ := by rw [det]; ring

theorem tripleDegree (dp db df : ℕ) (p : 223 ≤ dp) (b : dp+204 ≤ db)
    (f : df ≤ 33) (upper : db ≤ 510) :
    394 ≤ db-df ∧ db-df ≤ 510 ∧ 170 ≤ min 256 (db-df-224) := by omega

theorem tripleBudget (n : ℕ) (hn : n ≤ 12*1024+8*511+4) :
    n+448-(511+2*256+225+256) ≤ 15324 ∧
    (n+448-(511+2*192+192))/2 ≤ 7870 ∧
    n-(511+2*256+225) ≤ 15132 := by omega

end Residues

end CompressionQuotient
