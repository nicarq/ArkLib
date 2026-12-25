import L3Prelude

/-! ## The L3 fold as a matrix, and the mask-by-mask facts of Step 5

`negMul c (pack l) k = Σ_j Lm c k j · l_j`. For a mask `c` with 31 entries `±1`:
`tr(LᵀWL) = 31 · 392` (Step 5a), `‖LᵀW^{1/2}‖²_op ≤ 4 · 31²` (Step 5c) and the two pointwise
bounds behind `E‖K_r‖_F²` (Step 5b). -/

open Finset

open scoped Classical

noncomputable section

namespace AkitaOffset

namespace L3

open OffsetDigit Chain Chain.FinProb C1

/-- `k − p` in `ℤ/128`. -/
def sub (k p : Fin 128) : Fin 128 := ⟨(k.val + 128 - p.val) % 128, Nat.mod_lt _ (by norm_num)⟩

/-- `p + 64` in `ℤ/128`. -/
def add64 (p : Fin 128) : Fin 128 := ⟨(p.val + 64) % 128, Nat.mod_lt _ (by norm_num)⟩

/-- The sign of `X^p · X^(k−p)` in `ℤ[X]/(X^128 + 1)`. -/
def sg (k p : Fin 128) : ℤ := if p.val ≤ k.val then 1 else -1

theorem sg_sq (k p : Fin 128) : sg k p * sg k p = 1 := by
  unfold sg
  split_ifs <;> norm_num

theorem sub_sub (k p : Fin 128) : sub k (sub k p) = p := by
  have hk := k.isLt
  have hp := p.isLt
  apply Fin.ext
  simp only [sub]
  omega

theorem sub_left_inj (k : Fin 128) {p p' : Fin 128} (h : sub k p = sub k p') : p = p' := by
  rw [← sub_sub k p, h, sub_sub]

theorem sub_right_inj (p : Fin 128) : Function.Injective fun k => sub k p := by
  intro k k' h
  have hk := k.isLt
  have hk' := k'.isLt
  have hp := p.isLt
  have h2 := congrArg Fin.val h
  simp only [sub] at h2
  apply Fin.ext
  omega

theorem sub_ne {k k' : Fin 128} (h : k ≠ k') (p : Fin 128) : sub k p ≠ sub k' p :=
  fun e => h (sub_right_inj p e)

theorem sum_sub_left {M : Type*} [AddCommMonoid M] (k : Fin 128) (F : Fin 128 → M) :
    ∑ p, F (sub k p) = ∑ i, F i :=
  (Function.Involutive.bijective (sub_sub k)).sum_comp F

theorem sum_sub_right {M : Type*} [AddCommMonoid M] (p : Fin 128) (F : Fin 128 → M) :
    ∑ k, F (sub k p) = ∑ i, F i :=
  (Finite.injective_iff_bijective.1 (sub_right_inj p)).sum_comp F

theorem add64_add64 (p : Fin 128) : add64 (add64 p) = p := by
  have hp := p.isLt
  apply Fin.ext
  simp only [add64]
  omega

theorem add64_ne (p : Fin 128) : p ≠ add64 p := by
  intro h
  have hp := p.isLt
  have h2 := congrArg Fin.val h
  simp only [add64] at h2
  omega

theorem sum_add64 {M : Type*} [AddCommMonoid M] (F : Fin 128 → M) :
    ∑ p, F (add64 p) = ∑ i, F i :=
  (Function.Involutive.bijective add64_add64).sum_comp F

theorem sub_add64 (k p : Fin 128) : sub (add64 k) p = add64 (sub k p) := by
  have hk := k.isLt
  have hp := p.isLt
  apply Fin.ext
  simp only [sub, add64]
  omega

/-- The coefficient of `s_p` in `(c · s)_k`. -/
def nm (c : Fin 128 → ℤ) (k p : Fin 128) : ℤ := sg k p * c (sub k p)

theorem negMul_eq (c s : Fin 128 → ℤ) (k : Fin 128) : negMul c s k = ∑ p, nm c k p * s p := by
  unfold negMul
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  have hk := k.isLt
  have hp := p.isLt
  rw [Fintype.sum_eq_single (sub k p)]
  · have h1 : ((sub k p).val + p.val) % 128 = k.val := by
      simp only [sub]
      omega
    rw [ite_eq_left h1]
    unfold nm sg
    by_cases h : p.val ≤ k.val
    · have h2 : (sub k p).val + p.val < 128 := by
        simp only [sub]
        omega
      rw [ite_eq_left h2, ite_eq_left h, one_mul]
    · have h2 : ¬ (sub k p).val + p.val < 128 := by
        simp only [sub]
        omega
      rw [ite_eq_right h2, ite_eq_right h]
      ring
  · intro i hi
    have hi' := i.isLt
    have h1 : ¬ (i.val + p.val) % 128 = k.val := by
      intro h
      apply hi
      apply Fin.ext
      simp only [sub]
      omega
    rw [ite_eq_right h1]

/-- The matrix of `l ↦ c · pack l`. -/
def Lm (c : Fin 128 → ℤ) (k j : Fin 128) : ℤ := ∑ p, nm c k p * pc j p

theorem negMul_pack (c l : Fin 128 → ℤ) (k : Fin 128) :
    negMul c (pack l) k = ∑ j, Lm c k j * l j := by
  rw [negMul_eq]
  simp only [pack_eq, Lm, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun p _ => by ring

/-- `(N Ω Nᵀ)[k, k']`. -/
def Am (c : Fin 128 → ℤ) (k k' : Fin 128) : ℤ := ∑ p, wPhys p.val * (nm c k p * nm c k' p)

/-- `L Lᵀ = N P Pᵀ Nᵀ = N Ω Nᵀ`. -/
theorem Lm_gram (c : Fin 128 → ℤ) (k k' : Fin 128) : ∑ j, Lm c k j * Lm c k' j = Am c k k' := by
  simp only [Lm, Am, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  have h : ∀ p', ∑ j, nm c k p * pc j p * (nm c k' p' * pc j p')
      = (if p = p' then wPhys p.val else 0) * (nm c k p * nm c k' p') := by
    intro p'
    rw [← pc_gram_phys p p', sum_mul]
    exact sum_congr rfl fun j _ => by ring
  simp only [h, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]

theorem nm_sq (c : Fin 128 → ℤ) (k p : Fin 128) : nm c k p * nm c k p = c (sub k p) ^ 2 := by
  unfold nm
  calc sg k p * c (sub k p) * (sg k p * c (sub k p))
      = sg k p * sg k p * c (sub k p) ^ 2 := by ring
    _ = c (sub k p) ^ 2 := by rw [sg_sq, one_mul]

theorem Am_diag (c : Fin 128 → ℤ) (k : Fin 128) :
    Am c k k = ∑ i, wPhys (sub k i).val * c i ^ 2 := by
  unfold Am
  rw [← sum_sub_left k fun i => wPhys (sub k i).val * c i ^ 2]
  refine sum_congr rfl fun p _ => ?_
  rw [sub_sub, nm_sq]

/-- Step 5a: `tr(W N Ω Nᵀ) = 392 · ‖c‖²`. -/
theorem trace_eq (c : Fin 128 → ℤ) :
    ∑ k : Fin 128, wLog k.val * Am c k k = 392 * ∑ i, c i ^ 2 := by
  simp only [Am_diag, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← overlap_392 i, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  show wLog k.val * (wPhys ((k.val + 128 - i.val) % 128) * c i ^ 2) = _
  ring

/-- A mask of the 31-of-128 family: 31 entries `±1`. -/
def IsMask (c : Fin 128 → ℤ) : Prop := (∀ i, c i = 0 ∨ c i = 1 ∨ c i = -1) ∧ ∑ i, c i ^ 2 = 31

theorem mask31_isMask (a : Fin (2 ^ 129)) : IsMask (mask31 a.val) := by
  have hcard : #(colexSet 128 31 (a.val / 2 ^ 31)) = 31 :=
    ColexLaw.card_colexSet (ColexLaw.mask31_inRange a)
  constructor
  · intro i
    unfold mask31 signedMask
    split_ifs <;> simp
  · have h : ∀ i, mask31 a.val i ^ 2 = if i ∈ colexSet 128 31 (a.val / 2 ^ 31) then 1 else 0 := by
      intro i
      unfold mask31 signedMask
      split_ifs <;> norm_num
    simp only [h, sum_ite_mem, univ_inter, sum_const, hcard]
    norm_num

section Mask

variable {c : Fin 128 → ℤ} (hc : IsMask c)

include hc

theorem IsMask.sq_le (i : Fin 128) : c i ^ 2 ≤ 1 := by
  rcases hc.1 i with h | h | h <;> rw [h] <;> norm_num

theorem IsMask.sq_sq (i : Fin 128) : (c i ^ 2) ^ 2 = c i ^ 2 := by
  rcases hc.1 i with h | h | h <;> rw [h] <;> norm_num

theorem IsMask.cube (i : Fin 128) : c i * c i ^ 2 = c i := by
  rcases hc.1 i with h | h | h <;> rw [h] <;> norm_num

theorem IsMask.sum_sq_real : ∑ i, (c i : ℝ) ^ 2 = 31 := by
  exact_mod_cast hc.2

omit hc in
theorem Am_diag_nonneg (k : Fin 128) : 0 ≤ Am c k k := by
  rw [Am_diag]
  refine sum_nonneg fun i _ => mul_nonneg ?_ (sq_nonneg _)
  unfold wPhys
  split_ifs <;> norm_num

theorem Am_diag_le (k : Fin 128) : Am c k k ≤ 62 := by
  rw [Am_diag]
  calc ∑ i, wPhys (sub k i).val * c i ^ 2 ≤ ∑ i, 2 * c i ^ 2 := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        unfold wPhys
        split_ifs <;> norm_num
    _ = 62 := by rw [← mul_sum, hc.2]; norm_num

/-- The pairs `i`, `i + 64` both in the support: at most 30 positions, because 31 is odd. -/
theorem IsMask.pairs_le : ∑ i, c i ^ 2 * c (add64 i) ^ 2 ≤ 30 := by
  have hsplit : ∀ F : Fin 128 → ℤ,
      ∑ i, F i = ∑ i : Fin 64, (F (Fin.castAdd 64 i) + F (Fin.natAdd 64 i)) := by
    intro F
    rw [sum_add_distrib]
    exact Fin.sum_univ_add (a := 64) (b := 64) F
  have h1 : ∀ i : Fin 64, add64 (Fin.castAdd 64 i) = Fin.natAdd 64 i := by
    intro i
    have hi := i.isLt
    apply Fin.ext
    simp only [add64, Fin.val_castAdd, Fin.val_natAdd]
    omega
  have h2 : ∀ i : Fin 64, add64 (Fin.natAdd 64 i) = Fin.castAdd 64 i := by
    intro i
    have hi := i.isLt
    apply Fin.ext
    simp only [add64, Fin.val_castAdd, Fin.val_natAdd]
    omega
  have hT : ∑ i, c i ^ 2 * c (add64 i) ^ 2
      = 2 * ∑ i : Fin 64, c (Fin.castAdd 64 i) ^ 2 * c (Fin.natAdd 64 i) ^ 2 := by
    rw [hsplit, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [h1, h2]
    ring
  have hS : 2 * ∑ i : Fin 64, c (Fin.castAdd 64 i) ^ 2 * c (Fin.natAdd 64 i) ^ 2 ≤ 31 := by
    rw [← hc.2, hsplit, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have a1 := hc.sq_le (Fin.castAdd 64 i)
    have a2 := hc.sq_le (Fin.natAdd 64 i)
    have b1 := sq_nonneg (c (Fin.castAdd 64 i))
    have b2 := sq_nonneg (c (Fin.natAdd 64 i))
    nlinarith [mul_nonneg b1 (sub_nonneg.2 a2), mul_nonneg b2 (sub_nonneg.2 a1)]
  rw [hT]
  omega

end Mask

/-! ### Real forms -/

/-- The physical weight as a real number. -/
def wP (p : Fin 128) : ℝ := ((wPhys p.val : ℤ) : ℝ)

theorem wP_nonneg (p : Fin 128) : 0 ≤ wP p := by
  unfold wP wPhys
  split_ifs <;> norm_num

theorem wP_le_two (p : Fin 128) : wP p ≤ 2 := by
  unfold wP wPhys
  split_ifs <;> norm_num

theorem sum_wP_sq : ∑ p : Fin 128, wP p ^ 2 = 416 := by
  have h : ∑ p : Fin 128, wPhys p.val ^ 2 = 416 := by decide +kernel
  unfold wP
  exact_mod_cast h

/-- `(N Ω Nᵀ)[k, k']` over the reals. -/
def AmR (c : Fin 128 → ℤ) (k k' : Fin 128) : ℝ := ∑ p, wP p * ((nm c k p : ℝ) * (nm c k' p : ℝ))

theorem AmR_eq (c : Fin 128 → ℤ) (k k' : Fin 128) : AmR c k k' = ((Am c k k' : ℤ) : ℝ) := by
  unfold AmR Am wP
  push_cast
  rfl

theorem Lm_gram_real (c : Fin 128 → ℤ) (k k' : Fin 128) :
    ∑ j, (Lm c k j : ℝ) * (Lm c k' j : ℝ) = AmR c k k' := by
  rw [AmR_eq, ← Lm_gram]
  push_cast
  rfl

theorem sum4_comm {α β : Type*} [Fintype α] [Fintype β] (f : α → α → β → β → ℝ) :
    ∑ j, ∑ j', ∑ k, ∑ k', f j j' k k' = ∑ k, ∑ k', ∑ j, ∑ j', f j j' k k' := by
  calc ∑ j, ∑ j', ∑ k, ∑ k', f j j' k k'
      = ∑ j, ∑ k, ∑ j', ∑ k', f j j' k k' := sum_congr rfl fun j _ => sum_comm
    _ = ∑ k, ∑ j, ∑ j', ∑ k', f j j' k k' := sum_comm
    _ = ∑ k, ∑ j, ∑ k', ∑ j', f j j' k k' :=
        sum_congr rfl fun k _ => sum_congr rfl fun j _ => sum_comm
    _ = ∑ k, ∑ k', ∑ j, ∑ j', f j j' k k' := sum_congr rfl fun k _ => sum_comm

/-- `‖L_cᵀ W L_c'‖_F² = ⟨K_c, K_c'⟩`, with `K = W^{1/2} N Ω Nᵀ W^{1/2}`. -/
def Fro (c c' : Fin 128 → ℤ) : ℝ := ∑ k, ∑ k', wL k * wL k' * (AmR c k k' * AmR c' k k')

theorem fro_eq (c c' : Fin 128 → ℤ) :
    ∑ j, ∑ j', (∑ k, wL k * ((Lm c k j : ℝ) * (Lm c' k j' : ℝ))) ^ 2 = Fro c c' := by
  unfold Fro
  calc ∑ j, ∑ j', (∑ k, wL k * ((Lm c k j : ℝ) * (Lm c' k j' : ℝ))) ^ 2
      = ∑ j, ∑ j', ∑ k, ∑ k', wL k * wL k'
          * (((Lm c k j : ℝ) * (Lm c k' j : ℝ)) * ((Lm c' k j' : ℝ) * (Lm c' k' j' : ℝ))) := by
        refine sum_congr rfl fun j _ => sum_congr rfl fun j' _ => ?_
        rw [sq, sum_mul_sum]
        exact sum_congr rfl fun k _ => sum_congr rfl fun k' _ => by ring
    _ = ∑ k, ∑ k', ∑ j, ∑ j', wL k * wL k'
          * (((Lm c k j : ℝ) * (Lm c k' j : ℝ)) * ((Lm c' k j' : ℝ) * (Lm c' k' j' : ℝ))) :=
        sum4_comm _
    _ = _ := by
        refine sum_congr rfl fun k _ => sum_congr rfl fun k' _ => ?_
        rw [← Lm_gram_real, ← Lm_gram_real, sum_mul_sum, mul_sum]
        exact sum_congr rfl fun j _ => by rw [mul_sum]

/-- Step 5a over the reals: `tr(Lᵀ W L) = 31 · 392` for every mask. -/
theorem trace_real {c : Fin 128 → ℤ} (hc : IsMask c) :
    ∑ j, ∑ k, wL k * ((Lm c k j : ℝ) * (Lm c k j : ℝ)) = 12152 := by
  rw [sum_comm]
  have h : ∀ k, ∑ j, wL k * ((Lm c k j : ℝ) * (Lm c k j : ℝ)) = wL k * AmR c k k := by
    intro k
    rw [← Lm_gram_real, mul_sum]
  simp only [h, AmR_eq]
  have h2 := trace_eq c
  rw [hc.2] at h2
  unfold wL
  exact_mod_cast h2

theorem pc_gram_phys_real (p p' : Fin 128) :
    ∑ a : Fin 128, (pc a p : ℝ) * (pc a p' : ℝ) = if p = p' then wP p else 0 := by
  have h := pc_gram_phys p p'
  unfold wP
  split_ifs with hp
  · rw [ite_eq_left hp] at h
    exact_mod_cast h
  · rw [ite_eq_right hp] at h
    exact_mod_cast h

theorem pc_gram_real (a b : Fin 128) :
    ∑ p : Fin 128, (pc a p : ℝ) * (pc b p : ℝ) = if a = b then wL a else 0 := by
  have h := pc_gram a b
  unfold wL
  split_ifs with hp
  · rw [ite_eq_left hp] at h
    exact_mod_cast h
  · rw [ite_eq_right hp] at h
    exact_mod_cast h

/-- `‖Pᵀ z‖² = Σ ω_p z_p²` over the reals. -/
theorem packT_sq_real (z : Fin 128 → ℝ) :
    ∑ a : Fin 128, (∑ p : Fin 128, (pc a p : ℝ) * z p) ^ 2 = ∑ p : Fin 128, wP p * z p ^ 2 := by
  simp only [sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  have h : ∀ p', ∑ a, (pc a p : ℝ) * z p * ((pc a p' : ℝ) * z p')
      = (if p = p' then wP p else 0) * (z p * z p') := by
    intro p'
    rw [← pc_gram_phys_real p p', Finset.sum_mul]
    exact sum_congr rfl fun a _ => by ring
  simp only [h, ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ↓reduceIte]

/-- `‖P l‖² = Σ w_a l_a²` over the reals. -/
theorem pack_sq_real (l : Fin 128 → ℝ) :
    ∑ p : Fin 128, (∑ a : Fin 128, (pc a p : ℝ) * l a) ^ 2 = ∑ a : Fin 128, wL a * l a ^ 2 := by
  simp only [sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  have h : ∀ b, ∑ p, (pc a p : ℝ) * l a * ((pc b p : ℝ) * l b)
      = (if a = b then wL a else 0) * (l a * l b) := by
    intro b
    rw [← pc_gram_real a b, Finset.sum_mul]
    exact sum_congr rfl fun p _ => by ring
  simp only [h, ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ↓reduceIte]

/-- Step 5c: `‖Lᵀ u‖² ≤ 2 · 31² ‖u‖²`, from `‖Pᵀ‖² ≤ 2` and `‖Nᵀ‖ ≤ ‖c‖_1 = 31`. -/
theorem Lm_op {c : Fin 128 → ℤ} (hc : IsMask c) (u : Fin 128 → ℝ) :
    ∑ j, (∑ k, (Lm c k j : ℝ) * u k) ^ 2 ≤ 1922 * ∑ k, u k ^ 2 := by
  set t : Fin 128 → ℝ := fun p => ∑ k, (nm c k p : ℝ) * u k with ht
  have h1 : ∀ j, ∑ k, (Lm c k j : ℝ) * u k = ∑ p, (pc j p : ℝ) * t p := by
    intro j
    simp only [ht, Lm, Int.cast_sum, Int.cast_mul, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun p _ => sum_congr rfl fun k _ => by ring
  have hreal : ∀ i, (c i : ℝ) * (c i : ℝ) ^ 2 = (c i : ℝ) := fun i => by
    exact_mod_cast hc.cube i
  have hreal2 : ∀ i, ((c i : ℝ) ^ 2) ^ 2 = (c i : ℝ) ^ 2 := fun i => by
    exact_mod_cast hc.sq_sq i
  have h2 : ∀ p, t p ^ 2 ≤ 31 * ∑ k, (c (sub k p) : ℝ) ^ 2 * u k ^ 2 := by
    intro p
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun k => (nm c k p : ℝ))
      (fun k => (c (sub k p) : ℝ) ^ 2 * u k)
    have e1 : ∑ k, (nm c k p : ℝ) * ((c (sub k p) : ℝ) ^ 2 * u k) = t p := by
      refine sum_congr rfl fun k _ => ?_
      unfold nm
      push_cast
      calc (sg k p : ℝ) * (c (sub k p) : ℝ) * ((c (sub k p) : ℝ) ^ 2 * u k)
          = (sg k p : ℝ) * ((c (sub k p) : ℝ) * (c (sub k p) : ℝ) ^ 2) * u k := by ring
        _ = _ := by rw [hreal]
    have e2 : ∑ k, (nm c k p : ℝ) ^ 2 = 31 := by
      have h : ∀ k, (nm c k p : ℝ) ^ 2 = (c (sub k p) : ℝ) ^ 2 := by
        intro k
        rw [sq]
        exact_mod_cast nm_sq c k p
      simp only [h]
      rw [sum_sub_right p fun i => (c i : ℝ) ^ 2]
      exact hc.sum_sq_real
    have e3 : ∑ k, ((c (sub k p) : ℝ) ^ 2 * u k) ^ 2 = ∑ k, (c (sub k p) : ℝ) ^ 2 * u k ^ 2 :=
      sum_congr rfl fun k _ => by rw [mul_pow, hreal2]
    rw [e1, e2, e3] at hcs
    exact hcs
  calc ∑ j, (∑ k, (Lm c k j : ℝ) * u k) ^ 2
      = ∑ p, wP p * t p ^ 2 := by
        simp only [h1]
        exact packT_sq_real t
    _ ≤ ∑ p, 2 * (31 * ∑ k, (c (sub k p) : ℝ) ^ 2 * u k ^ 2) :=
        sum_le_sum fun p _ => mul_le_mul (wP_le_two p) (h2 p) (sq_nonneg _) (by norm_num)
    _ = 62 * ∑ k, (∑ p, (c (sub k p) : ℝ) ^ 2) * u k ^ 2 := by
        simp only [← mul_sum, sum_mul]
        rw [sum_comm]
        ring
    _ = 1922 * ∑ k, u k ^ 2 := by
        have h : ∀ k, ∑ p, (c (sub k p) : ℝ) ^ 2 = 31 := fun k => by
          rw [sum_sub_left k fun i => (c i : ℝ) ^ 2]
          exact hc.sum_sq_real
        simp only [h, ← mul_sum]
        ring

/-- The diagonal of `N Ω Nᵀ`: `A_kk² ≤ 62 A_kk`. -/
theorem AmR_diag_sq_le {c : Fin 128 → ℤ} (hc : IsMask c) (k : Fin 128) :
    AmR c k k ^ 2 ≤ 62 * AmR c k k := by
  rw [AmR_eq]
  have h1 : (0 : ℝ) ≤ ((Am c k k : ℤ) : ℝ) := by exact_mod_cast Am_diag_nonneg k
  have h2 : ((Am c k k : ℤ) : ℝ) ≤ 62 := by exact_mod_cast Am_diag_le hc k
  nlinarith

/-- The squared support indicator `c_{k−p}²`. -/
def gI (c : Fin 128 → ℤ) (k p : Fin 128) : ℝ := (c (sub k p) : ℝ) ^ 2

theorem sum_ne {α : Type*} [Fintype α] [DecidableEq α] (F : α → α → ℝ) :
    ∑ k, ∑ k', (if k ≠ k' then F k k' else 0) = ∑ k, ∑ k', F k k' - ∑ k, F k k := by
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  have h : ∀ k', (if k ≠ k' then F k k' else 0) = F k k' - if k = k' then F k k' else 0 := by
    intro k'
    by_cases hk : k = k' <;> simp [hk]
  simp only [h, sum_sub_distrib, sum_ite_eq, mem_univ, ↓reduceIte]

theorem sum2_const_mul {α β : Type*} [Fintype α] [Fintype β] (a : ℝ) (F : α → β → ℝ) :
    ∑ k, ∑ k', a * F k k' = a * ∑ k, ∑ k', F k k' := by
  simp only [mul_sum]

/-- Step 5b, off-diagonal part, for every mask: the identity pairing gives
`|S|(|S| − 1) = 930` and the pairing through shift 64 at most 30. -/
theorem offdiag_le {c : Fin 128 → ℤ} (hc : IsMask c) :
    ∑ k, ∑ k', (if k ≠ k' then wL k * wL k'
        * ((if k' = add64 k then 2 else 1) * ∑ p, wP p ^ 2 * (gI c k p * gI c k' p)) else 0)
      ≤ 4 * 416 * 960 := by
  have hg0 : ∀ k p, 0 ≤ gI c k p := fun k p => sq_nonneg _
  have hgsum : ∀ p, ∑ k, gI c k p = 31 := fun p => by
    unfold gI
    rw [sum_sub_right p fun i => (c i : ℝ) ^ 2]
    exact hc.sum_sq_real
  have hgsq : ∀ k p, gI c k p * gI c k p = gI c k p := fun k p => by
    unfold gI
    have := hc.sq_sq (sub k p)
    rw [← sq]
    exact_mod_cast this
  have hS0 : ∀ k k', 0 ≤ ∑ p, wP p ^ 2 * (gI c k p * gI c k' p) := fun k k' =>
    sum_nonneg fun p _ => mul_nonneg (sq_nonneg _) (mul_nonneg (hg0 k p) (hg0 k' p))
  have hterm : ∀ k k', (if k ≠ k' then wL k * wL k'
        * ((if k' = add64 k then 2 else 1) * ∑ p, wP p ^ 2 * (gI c k p * gI c k' p)) else 0)
      ≤ (if k ≠ k' then 4 * ∑ p, wP p ^ 2 * (gI c k p * gI c k' p) else 0)
        + (if k' = add64 k then 4 * ∑ p, wP p ^ 2 * (gI c k p * gI c k' p) else 0) := by
    intro k k'
    have hw : wL k * wL k' ≤ 4 := by
      have a1 := wL_nonneg k
      have a2 := wL_le_two k
      have b1 := wL_nonneg k'
      have b2 := wL_le_two k'
      nlinarith
    have hw0 : 0 ≤ wL k * wL k' := mul_nonneg (wL_nonneg k) (wL_nonneg k')
    have hS := hS0 k k'
    by_cases hk : k ≠ k'
    · by_cases h64 : k' = add64 k
      · rw [ite_eq_left hk, ite_eq_left h64, ite_eq_left hk, ite_eq_left h64]
        nlinarith
      · rw [ite_eq_left hk, ite_eq_right h64, ite_eq_left hk, ite_eq_right h64]
        nlinarith
    · rw [ite_eq_right hk, ite_eq_right hk]
      split_ifs
      · linarith
      · linarith
  refine (sum_le_sum fun k _ => sum_le_sum fun k' _ => hterm k k').trans ?_
  simp only [sum_add_distrib]
  have h1 : ∑ k, ∑ k', (if k ≠ k' then 4 * ∑ p, wP p ^ 2 * (gI c k p * gI c k' p) else 0)
      = 4 * 416 * 930 := by
    rw [sum_ne fun k k' => 4 * ∑ p, wP p ^ 2 * (gI c k p * gI c k' p)]
    have e1 : ∑ k, ∑ k', 4 * ∑ p, wP p ^ 2 * (gI c k p * gI c k' p) = 4 * (416 * 961) := by
      rw [sum2_const_mul]
      refine congrArg (fun t : ℝ => 4 * t) ?_
      calc ∑ k, ∑ k', ∑ p, wP p ^ 2 * (gI c k p * gI c k' p)
          = ∑ k, ∑ p, ∑ k', wP p ^ 2 * (gI c k p * gI c k' p) :=
            sum_congr rfl fun k _ => sum_comm
        _ = ∑ p, ∑ k, ∑ k', wP p ^ 2 * (gI c k p * gI c k' p) := sum_comm
        _ = ∑ p, wP p ^ 2 * ((∑ k, gI c k p) * ∑ k', gI c k' p) := by
            refine sum_congr rfl fun p _ => ?_
            rw [sum_mul_sum, mul_sum]
            exact sum_congr rfl fun k _ => by rw [mul_sum]
        _ = ∑ p, wP p ^ 2 * (31 * 31) := by simp only [hgsum]
        _ = 416 * 961 := by
            rw [← sum_mul, sum_wP_sq]
            norm_num
    have e2 : ∑ k, 4 * ∑ p, wP p ^ 2 * (gI c k p * gI c k p) = 4 * (416 * 31) := by
      rw [← mul_sum]
      refine congrArg (fun t : ℝ => 4 * t) ?_
      calc ∑ k, ∑ p, wP p ^ 2 * (gI c k p * gI c k p)
          = ∑ p, ∑ k, wP p ^ 2 * gI c k p := by
            rw [sum_comm]
            exact sum_congr rfl fun p _ => sum_congr rfl fun k _ => by rw [hgsq]
        _ = ∑ p, wP p ^ 2 * 31 := sum_congr rfl fun p _ => by rw [← mul_sum, hgsum]
        _ = 416 * 31 := by rw [← sum_mul, sum_wP_sq]
    rw [e1, e2]
    norm_num
  have h2 : ∑ k, ∑ k', (if k' = add64 k then 4 * ∑ p, wP p ^ 2 * (gI c k p * gI c k' p) else 0)
      ≤ 4 * 416 * 30 := by
    have e0 : ∑ k, ∑ k', (if k' = add64 k then 4 * ∑ p, wP p ^ 2 * (gI c k p * gI c k' p) else 0)
        = 4 * ∑ p, ∑ k, wP p ^ 2 * (gI c k p * gI c (add64 k) p) := by
      simp only [sum_ite_eq', mem_univ, ↓reduceIte]
      rw [← mul_sum, sum_comm]
    rw [e0]
    have hp : ∀ p, ∑ k, wP p ^ 2 * (gI c k p * gI c (add64 k) p) ≤ wP p ^ 2 * 30 := by
      intro p
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have e : ∑ k, gI c k p * gI c (add64 k) p
          = ∑ i, (c i : ℝ) ^ 2 * (c (add64 i) : ℝ) ^ 2 := by
        unfold gI
        simp only [sub_add64]
        exact sum_sub_right p fun i => (c i : ℝ) ^ 2 * (c (add64 i) : ℝ) ^ 2
      rw [e]
      exact_mod_cast hc.pairs_le
    calc 4 * ∑ p, ∑ k, wP p ^ 2 * (gI c k p * gI c (add64 k) p)
        ≤ 4 * ∑ p, wP p ^ 2 * 30 := by
          have := sum_le_sum fun p (_ : p ∈ (univ : Finset (Fin 128))) => hp p
          linarith
      _ = 4 * 416 * 30 := by
          rw [← sum_mul, sum_wP_sq]
          ring
  linarith

end L3

end AkitaOffset

end
