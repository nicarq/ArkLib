import L3Prelude
import part1_masks
import part2_law

/-! ## Step 5 for a fold of cells `ξ + M` under independent colex masks

`Cx` indexes the cells that hold centered uniform digits `ξ`; cell `t` sits in row `row t` and
column `col t`. The other content of cell `(r, e)` is `Mn r e` (the means `−1/2`, the top digits,
the binary digits), which may read the digits of the columns that `Rd e` allows. -/

open Finset

open scoped Classical

noncomputable section

namespace AkitaOffset

namespace L3

open OffsetDigit Chain Chain.FinProb C1 L4

/-- The centered value of a uniform base-16 digit code: `ξ = (d − 8) + 1/2`. -/
def xi (d : Fin 16) : ℝ := (d.val : ℝ) - 15 / 2

theorem xi_mean : (uniform (Fin 16)).E xi = 0 := by
  rw [uniform_E]
  simp only [xi, Fintype.card_fin, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num

theorem xi_sq : (uniform (Fin 16)).E (fun d => xi d ^ 2) = 85 / 4 := by
  rw [uniform_E]
  simp only [xi, Fintype.card_fin, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num

theorem xi_four : (uniform (Fin 16)).E (fun d => xi d ^ 4) ≤ 3 * (85 / 4 : ℝ) ^ 2 := by
  rw [uniform_E]
  simp only [xi, Fintype.card_fin, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num

section Fiber

variable {ι E : Type*} [Fintype ι] [Fintype E] [DecidableEq E]

theorem fiber_mul (c : ι → E) (u v : ι → ℝ) :
    ∑ e, (∑ i, if c i = e then u i else 0) * (∑ i', if c i' = e then v i' else 0)
      = ∑ i, ∑ i', if c i = c i' then u i * v i' else 0 := by
  simp only [sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i' _ => ?_
  rw [Fintype.sum_eq_single (c i)]
  · rw [ite_eq_left rfl]
    by_cases h : c i = c i'
    · rw [ite_eq_left h.symm, ite_eq_left h]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
  · intro e he
    rw [ite_eq_right (Ne.symm he), zero_mul]

theorem fiber_eval (c : ι → E) (u : ι → ℝ) (g : E → ℝ) :
    ∑ e, (∑ i, if c i = e then u i else 0) * g e = ∑ i, u i * g (c i) := by
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_eq_single (c i)]
  · rw [ite_eq_left rfl]
  · intro e he
    rw [ite_eq_right (Ne.symm he), zero_mul]

theorem sum_fiber (c : ι → E) (q : E → ℝ) :
    ∑ t, q (c t) = ∑ e, (#(univ.filter fun t => c t = e) : ℝ) * q e := by
  have h : ∀ t, q (c t) = ∑ e, if c t = e then q e else 0 := fun t => by
    rw [sum_ite_eq]
    simp only [mem_univ, ↓reduceIte]
  simp only [h]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]

end Fiber

section Core

variable {Γ2 Cx Ec : Type} {R : ℕ} [Fintype Γ2] [Fintype Cx] [DecidableEq Cx] [Fintype Ec]
  [DecidableEq Ec]

/-- `G = ⊕_e B_eᵀ W B_e` of Step 5: the Gram matrix of the digit cells, column by column. -/
def Gm (row : Cx → Fin R) (col : Cx → Ec) (γ : (Fin R → Fin (2 ^ 129)) × Γ2)
    (i i' : Cx × Fin 128) : ℝ :=
  if col i.1 = col i'.1 then
    ∑ k, wL k * ((Lm (mk (γ.1 (row i.1))) k i.2 : ℝ) * (Lm (mk (γ.1 (row i'.1))) k i'.2 : ℝ))
  else 0

/-- `b_e = Σ_r c_r · pack(M_{r,e})`. -/
def bm (Mn : Γ2 → (Cx × Fin 128 → Fin 16) → Fin R → Ec → Fin 128 → ℝ)
    (γ : (Fin R → Fin (2 ^ 129)) × Γ2) (x : Cx × Fin 128 → Fin 16) (e : Ec) (k : Fin 128) : ℝ :=
  ∑ r, ∑ j, (Lm (mk (γ.1 r)) k j : ℝ) * Mn γ.2 x r e j

/-- The coefficient of `ξ_i` in the cross term: `(B_eᵀ W b_e)_i`. -/
def am (row : Cx → Fin R) (col : Cx → Ec)
    (Mn : Γ2 → (Cx × Fin 128 → Fin 16) → Fin R → Ec → Fin 128 → ℝ)
    (γ : (Fin R → Fin (2 ^ 129)) × Γ2) (x : Cx × Fin 128 → Fin 16) (i : Cx × Fin 128) : ℝ :=
  ∑ k, wL k * ((Lm (mk (γ.1 (row i.1))) k i.2 : ℝ) * bm Mn γ x (col i.1) k)

/-- `Q = Σ_e ‖b_e‖²_w`. -/
def Qm (Mn : Γ2 → (Cx × Fin 128 → Fin 16) → Fin R → Ec → Fin 128 → ℝ)
    (γ : (Fin R → Fin (2 ^ 129)) × Γ2) (x : Cx × Fin 128 → Fin 16) : ℝ :=
  ∑ e, ∑ k, wL k * bm Mn γ x e k ^ 2

/-- `B_e ξ_e`. -/
def Tm (row : Cx → Fin R) (col : Cx → Ec) (γ : (Fin R → Fin (2 ^ 129)) × Γ2)
    (x : Cx × Fin 128 → Fin 16) (e : Ec) (k : Fin 128) : ℝ :=
  ∑ i : Cx × Fin 128, if col i.1 = e then (Lm (mk (γ.1 (row i.1))) k i.2 : ℝ) * xi (x i) else 0

variable (row : Cx → Fin R) (col : Cx → Ec)
  (Mn : Γ2 → (Cx × Fin 128 → Fin 16) → Fin R → Ec → Fin 128 → ℝ)

omit [Fintype Γ2] [DecidableEq Cx] in
theorem quad_part (γ : (Fin R → Fin (2 ^ 129)) × Γ2) (x : Cx × Fin 128 → Fin 16) :
    ∑ e, ∑ k, wL k * Tm row col γ x e k ^ 2
      = ∑ i, ∑ i', Gm row col γ i i' * (xi (x i) * xi (x i')) := by
  calc ∑ e, ∑ k, wL k * Tm row col γ x e k ^ 2
      = ∑ k, wL k * ∑ e, Tm row col γ x e k * Tm row col γ x e k := by
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun e _ => by rw [sq]
    _ = ∑ k, wL k * ∑ i : Cx × Fin 128, ∑ i' : Cx × Fin 128,
          if col i.1 = col i'.1 then (Lm (mk (γ.1 (row i.1))) k i.2 : ℝ) * xi (x i)
            * ((Lm (mk (γ.1 (row i'.1))) k i'.2 : ℝ) * xi (x i')) else 0 := by
        refine sum_congr rfl fun k _ => ?_
        rw [← fiber_mul (fun i : Cx × Fin 128 => col i.1)
          (fun i => (Lm (mk (γ.1 (row i.1))) k i.2 : ℝ) * xi (x i))
          (fun i => (Lm (mk (γ.1 (row i.1))) k i.2 : ℝ) * xi (x i))]
        rfl
    _ = ∑ i : Cx × Fin 128, ∑ i' : Cx × Fin 128, ∑ k,
          if col i.1 = col i'.1 then wL k * ((Lm (mk (γ.1 (row i.1))) k i.2 : ℝ) * xi (x i)
            * ((Lm (mk (γ.1 (row i'.1))) k i'.2 : ℝ) * xi (x i'))) else 0 := by
        simp only [mul_sum, mul_ite, mul_zero]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_comm
    _ = _ := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun i' _ => ?_
        unfold Gm
        by_cases h : col i.1 = col i'.1
        · simp only [h, ↓reduceIte]
          rw [sum_mul]
          exact sum_congr rfl fun k _ => by ring
        · simp only [h, ↓reduceIte, sum_const_zero, zero_mul]

omit [Fintype Γ2] [DecidableEq Cx] in
theorem cross_part (γ : (Fin R → Fin (2 ^ 129)) × Γ2) (x : Cx × Fin 128 → Fin 16) :
    ∑ e, ∑ k, wL k * (Tm row col γ x e k * bm Mn γ x e k)
      = ∑ i, xi (x i) * am row col Mn γ x i := by
  calc ∑ e, ∑ k, wL k * (Tm row col γ x e k * bm Mn γ x e k)
      = ∑ k, wL k * ∑ e, Tm row col γ x e k * bm Mn γ x e k := by
        rw [sum_comm]
        exact sum_congr rfl fun k _ => by rw [mul_sum]
    _ = ∑ k, wL k * ∑ i : Cx × Fin 128,
          (Lm (mk (γ.1 (row i.1))) k i.2 : ℝ) * xi (x i) * bm Mn γ x (col i.1) k := by
        refine sum_congr rfl fun k _ => ?_
        rw [← fiber_eval (fun i : Cx × Fin 128 => col i.1)
          (fun i => (Lm (mk (γ.1 (row i.1))) k i.2 : ℝ) * xi (x i)) (fun e => bm Mn γ x e k)]
        rfl
    _ = _ := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        unfold am
        rw [mul_sum]
        exact sum_congr rfl fun k _ => by ring

omit [Fintype Γ2] [DecidableEq Cx] in
/-- `‖z‖²_w = ξᵀ G ξ + 2 Σ_i ξ_i a_i + Q`. -/
theorem norm_decomp (γ : (Fin R → Fin (2 ^ 129)) × Γ2) (x : Cx × Fin 128 → Fin 16) :
    ∑ e, ∑ k, wL k * (Tm row col γ x e k + bm Mn γ x e k) ^ 2
      = ∑ i, ∑ i', Gm row col γ i i' * (xi (x i) * xi (x i'))
        + 2 * ∑ i, xi (x i) * am row col Mn γ x i + Qm Mn γ x := by
  rw [← quad_part, ← cross_part row col Mn, mul_sum]
  unfold Qm
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring

omit [Fintype Γ2] [DecidableEq Cx] [Fintype Ec] [Fintype Cx] in
theorem Gm_symm (γ : (Fin R → Fin (2 ^ 129)) × Γ2) (i i' : Cx × Fin 128) :
    Gm row col γ i i' = Gm row col γ i' i := by
  unfold Gm
  by_cases h : col i.1 = col i'.1
  · rw [ite_eq_left h, ite_eq_left h.symm]
    exact sum_congr rfl fun k _ => by ring
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

omit [Fintype Γ2] [DecidableEq Cx] [Fintype Ec] in
/-- Step 5a: `tr G = 31 · 392 · #cells` for every mask. -/
theorem Gm_trace (γ : (Fin R → Fin (2 ^ 129)) × Γ2) :
    ∑ i, Gm row col γ i i = (Fintype.card Cx : ℝ) * 12152 := by
  rw [Fintype.sum_prod_type]
  have h : ∀ t : Cx, ∑ j, Gm row col γ (t, j) (t, j) = 12152 := by
    intro t
    unfold Gm
    simp only [↓reduceIte]
    exact trace_real (mk_isMask _)
  simp only [h, sum_const, card_univ, nsmul_eq_mul]

omit [Fintype Ec] in
/-- Step 5b: `E‖G‖_F² ≤ Σ_e (m_e E‖K_r‖_F² + m_e (m_e − 1) Σ_k d_k²)`. -/
theorem Gm_fro (Λ2 : FinProb Γ2) (hcard : (Fintype.card Cx : ℝ) = 4688)
    (hcount : ∑ t : Cx, ∑ t' : Cx, (if col t = col t' then (1 : ℝ) else 0) ≤ 42992)
    (hinj : ∀ t t', t ≠ t' → col t = col t' → row t ≠ row t') :
    ((pi fun _ : Fin R => Mk).prod fun _ => Λ2).E
        (fun γ => ∑ i, ∑ i', Gm row col γ i i' ^ 2) ≤ 60945032805.4761 := by
  have h1 : ∀ γ : (Fin R → Fin (2 ^ 129)) × Γ2, ∑ i, ∑ i', Gm row col γ i i' ^ 2
      = ∑ t, ∑ t', if col t = col t' then Fro (mk (γ.1 (row t))) (mk (γ.1 (row t'))) else 0 := by
    intro γ
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun t _ => ?_
    have h2 : ∀ j, ∑ i' : Cx × Fin 128, Gm row col γ (t, j) i' ^ 2
        = ∑ t', ∑ j', Gm row col γ (t, j) (t', j') ^ 2 := fun j => Fintype.sum_prod_type _
    simp only [h2]
    rw [sum_comm]
    refine sum_congr rfl fun t' _ => ?_
    unfold Gm
    by_cases h : col t = col t'
    · simp only [h, ↓reduceIte]
      exact fro_eq _ _
    · simp only [h, ↓reduceIte]
      simp
  simp only [h1]
  rw [E_prod]
  have h3 : ((pi fun _ : Fin R => Mk).E fun m => Λ2.E fun _ : Γ2 =>
        ∑ t, ∑ t', if col t = col t' then Fro (mk (m (row t))) (mk (m (row t'))) else 0)
      = ∑ t, ∑ t', (pi fun _ : Fin R => Mk).E fun m =>
          if col t = col t' then Fro (mk (m (row t))) (mk (m (row t'))) else 0 := by
    simp only [E_const]
    rw [E_sum]
    exact sum_congr rfl fun t _ => E_sum _ _
  rw [h3]
  have h4 : ∀ t t', ((pi fun _ : Fin R => Mk).E fun m =>
        if col t = col t' then Fro (mk (m (row t))) (mk (m (row t'))) else 0)
      ≤ (if col t = col t' then (1224329.299224 : ℝ) else 0)
        + (if t = t' then 2996656 - 1224329.299224 else 0) := by
    intro t t'
    by_cases ht : t = t'
    · subst ht
      simp only [↓reduceIte]
      rw [E_pi_eval (fun _ : Fin R => Mk) (row t) fun a => Fro (mk a) (mk a)]
      have := E_Fro_self
      linarith
    · by_cases h : col t = col t'
      · simp only [h, ht, ↓reduceIte, add_zero]
        rw [E_Fro_cross (row t) (row t') (hinj t t' ht h)]
        exact sd2_le
      · simp only [h, ht, ↓reduceIte, add_zero]
        exact (E_const _ 0).le
  refine (sum_le_sum fun t _ => sum_le_sum fun t' _ => h4 t t').trans ?_
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_univ,
    nsmul_eq_mul]
  have h5 : ∑ t : Cx, ∑ t' : Cx, (if col t = col t' then (1224329.299224 : ℝ) else 0)
      = 1224329.299224 * ∑ t : Cx, ∑ t' : Cx, (if col t = col t' then (1 : ℝ) else 0) := by
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun t' _ => by split_ifs <;> simp
  rw [h5, hcard]
  have h6 := mul_le_mul_of_nonneg_left hcount (by norm_num : (0 : ℝ) ≤ 1224329.299224)
  have h7 := kappa0_of_inputs (le_refl (1224329.299224 : ℝ))
  norm_num at h6 h7 ⊢
  linarith

omit [Fintype Γ2] [DecidableEq Cx] in
/-- Step 5c: `Σ_e ‖B_eᵀ W b_e‖² ≤ 4 · 31² · max m_e · Q`. -/
theorem am_sq_le (hm : ∀ e, (#(univ.filter fun t => col t = e) : ℝ) ≤ 10)
    (γ : (Fin R → Fin (2 ^ 129)) × Γ2) (x : Cx × Fin 128 → Fin 16) :
    ∑ i, am row col Mn γ x i ^ 2 ≤ 38440 * Qm Mn γ x := by
  have h1 : ∀ t : Cx, ∑ j, am row col Mn γ x (t, j) ^ 2
      ≤ 3844 * ∑ k, wL k * bm Mn γ x (col t) k ^ 2 := by
    intro t
    have e : ∀ j, am row col Mn γ x (t, j)
        = ∑ k, (Lm (mk (γ.1 (row t))) k j : ℝ) * (wL k * bm Mn γ x (col t) k) := by
      intro j
      unfold am
      exact sum_congr rfl fun k _ => by ring
    simp only [e]
    refine (Lm_op (mk_isMask _) fun k => wL k * bm Mn γ x (col t) k).trans ?_
    have h2 : ∑ k, (wL k * bm Mn γ x (col t) k) ^ 2 ≤ 2 * ∑ k, wL k * bm Mn γ x (col t) k ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun k _ => ?_
      have a1 := wL_nonneg k
      have a2 := wL_le_two k
      have a3 := sq_nonneg (bm Mn γ x (col t) k)
      rw [mul_pow]
      nlinarith [mul_nonneg (mul_nonneg a1 (sub_nonneg.2 a2)) a3]
    linarith
  have hq0 : ∀ e, 0 ≤ ∑ k, wL k * bm Mn γ x e k ^ 2 := fun e =>
    sum_nonneg fun k _ => mul_nonneg (wL_nonneg k) (sq_nonneg _)
  rw [Fintype.sum_prod_type]
  calc ∑ t, ∑ j, am row col Mn γ x (t, j) ^ 2
      ≤ ∑ t, 3844 * ∑ k, wL k * bm Mn γ x (col t) k ^ 2 := sum_le_sum fun t _ => h1 t
    _ = 3844 * ∑ e, (#(univ.filter fun t => col t = e) : ℝ) * ∑ k, wL k * bm Mn γ x e k ^ 2 := by
        rw [← mul_sum, sum_fiber col fun e => ∑ k, wL k * bm Mn γ x e k ^ 2]
    _ ≤ 3844 * ∑ e, 10 * ∑ k, wL k * bm Mn γ x e k ^ 2 :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hm e) (hq0 e)) (by norm_num)
    _ = 38440 * Qm Mn γ x := by
        unfold Qm
        rw [← mul_sum]
        ring

omit [Fintype Γ2] [Fintype Cx] [Fintype Ec] [DecidableEq Ec] in
theorem am_dep (Rd : Ec → Ec → Prop)
    (hM : ∀ g e (l : Cx × Fin 128), ¬ Rd e (col l.1) → ∀ x d r j,
      Mn g (Function.update x l d) r e j = Mn g x r e j)
    (γ : (Fin R → Fin (2 ^ 129)) × Γ2) (j l : Cx × Fin 128) (h : ¬ Rd (col j.1) (col l.1))
    (x : Cx × Fin 128 → Fin 16) (d : Fin 16) :
    am row col Mn γ (Function.update x l d) j = am row col Mn γ x j := by
  unfold am bm
  simp only [hM γ.2 (col j.1) l h x d]

omit [DecidableEq Ec] in
/-- Step 5d: `E Q ≤ W* · E Σ_cells ‖M‖²_w`. -/
theorem E_Qm (Λ2 : FinProb Γ2) {S0 : ℝ}
    (hS : (Λ2.prod fun _ => pi fun _ : Cx × Fin 128 => uniform (Fin 16)).E
      (fun p => ∑ e, ∑ r, ∑ j, wL j * Mn p.1 p.2 r e j ^ 2) ≤ S0) :
    (((pi fun _ : Fin R => Mk).prod fun _ => Λ2).prod
        fun _ => pi fun _ : Cx × Fin 128 => uniform (Fin 16)).E (fun p => Qm Mn p.1 p.2)
      ≤ Wstar * S0 := by
  rw [E_prod, E_prod]
  rw [E_comm (pi fun _ : Fin R => Mk) Λ2
    (fun m g => (pi fun _ : Cx × Fin 128 => uniform (Fin 16)).E fun x => Qm Mn (m, g) x)]
  have hswap : ∀ g : Γ2, ((pi fun _ : Fin R => Mk).E fun m =>
        (pi fun _ : Cx × Fin 128 => uniform (Fin 16)).E fun x => Qm Mn (m, g) x)
      = (pi fun _ : Cx × Fin 128 => uniform (Fin 16)).E fun x =>
          (pi fun _ : Fin R => Mk).E fun m => Qm Mn (m, g) x := fun g =>
    E_comm (pi fun _ : Fin R => Mk) (pi fun _ : Cx × Fin 128 => uniform (Fin 16))
      (fun m x => Qm Mn (m, g) x)
  simp only [hswap]
  have hpt : ∀ (g : Γ2) (x : Cx × Fin 128 → Fin 16),
      ((pi fun _ : Fin R => Mk).E fun m => Qm Mn (m, g) x)
        ≤ Wstar * ∑ e, ∑ r, ∑ j, wL j * Mn g x r e j ^ 2 := by
    intro g x
    have hb : ∀ (m : Fin R → Fin (2 ^ 129)) (e : Ec) (k : Fin 128), bm Mn (m, g) x e k
        = ∑ r, ∑ p, (nm (mk (m r)) k p : ℝ) * ∑ j, (pc j p : ℝ) * Mn g x r e j := by
      intro m e k
      unfold bm
      refine sum_congr rfl fun r _ => ?_
      simp only [Lm, Int.cast_sum, Int.cast_mul, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun p _ => sum_congr rfl fun j _ => by ring
    unfold Qm
    simp only [hb]
    rw [E_sum, mul_sum]
    refine sum_le_sum fun e _ => ?_
    refine (maskfold_energy fun r p => ∑ j, (pc j p : ℝ) * Mn g x r e j).trans (le_of_eq ?_)
    simp only [pack_sq_real]
  refine (Λ2.E_mono fun g =>
    (pi fun _ : Cx × Fin 128 => uniform (Fin 16)).E_mono fun x => hpt g x).trans ?_
  simp only [E_const_mul]
  rw [E_prod] at hS
  exact mul_le_mul_of_nonneg_left hS Wstar_nonneg

/-- **Step 5 of Lemma 5.4.** For 4,688 digit cells laid out with at most 10 per column and
`Σ_e m_e² ≤ 42,992`, independent colex masks, independent uniform digit codes, and other cell
content `Mn` that reads only the digits of the columns `Rd` allows, with
`E Σ_cells ‖M‖²_w ≤ 262,528 + 229,376 (105,744.4398224/65,536 + 1/4) + 43,008`:
`‖z‖²_w = 1,210,582,240 + X + Q` with `E X = 0`, `‖X‖_2 ≤ 7,418,961.03 + 25,524,876.71`, `Q ≥ 0`
and `E Q ≤ 39,879,985.98`. -/
theorem core (Λ2 : FinProb Γ2) (hcard : (Fintype.card Cx : ℝ) = 4688)
    (hcount : ∑ t : Cx, ∑ t' : Cx, (if col t = col t' then (1 : ℝ) else 0) ≤ 42992)
    (hm : ∀ e, (#(univ.filter fun t => col t = e) : ℝ) ≤ 10)
    (hinj : ∀ t t', t ≠ t' → col t = col t' → row t ≠ row t')
    (Rd : Ec → Ec → Prop) (hirr : ∀ e, ¬ Rd e e)
    (hn : ∀ e, #(univ.filter fun e' => e' = e ∨ (Rd e e' ∧ Rd e' e)) ≤ 5)
    (hM : ∀ g e (l : Cx × Fin 128), ¬ Rd e (col l.1) → ∀ x d r j,
      Mn g (Function.update x l d) r e j = Mn g x r e j)
    (hS : (Λ2.prod fun _ => pi fun _ : Cx × Fin 128 => uniform (Fin 16)).E
      (fun p => ∑ e, ∑ r, ∑ j, wL j * Mn p.1 p.2 r e j ^ 2)
        ≤ 262528 + 229376 * (105744.4398224 / 65536 + 1 / 4) + 43008) :
    ∃ X Qr : ((Fin R → Fin (2 ^ 129)) × Γ2) × (Cx × Fin 128 → Fin 16) → ℝ,
      (∀ p, ∑ e, ∑ k, wL k * (Tm row col p.1 p.2 e k + bm Mn p.1 p.2 e k) ^ 2
        = 1210582240 + X p + Qr p) ∧ (∀ p, 0 ≤ Qr p) ∧
      (((pi fun _ : Fin R => Mk).prod fun _ => Λ2).prod
        fun _ => pi fun _ : Cx × Fin 128 => uniform (Fin 16)).E X = 0 ∧
      (((pi fun _ : Fin R => Mk).prod fun _ => Λ2).prod
        fun _ => pi fun _ : Cx × Fin 128 => uniform (Fin 16)).E (fun p => X p ^ 2)
          ≤ (7418961.029176903 + 25524876.707169098) ^ 2 ∧
      (((pi fun _ : Fin R => Mk).prod fun _ => Λ2).prod
        fun _ => pi fun _ : Cx × Fin 128 => uniform (Fin 16)).E Qr ≤ 39879985.9776081 := by
  have hm1 : ∀ _ : Cx × Fin 128, (uniform (Fin 16)).E xi = 0 := fun _ => xi_mean
  have hm2 : ∀ _ : Cx × Fin 128, (uniform (Fin 16)).E (fun d => xi d ^ 2) = 85 / 4 :=
    fun _ => xi_sq
  have hm4 : ∀ _ : Cx × Fin 128, (uniform (Fin 16)).E (fun d => xi d ^ 4) ≤ 3 * (85 / 4 : ℝ) ^ 2 :=
    fun _ => xi_four
  have hD : ∀ γ : (Fin R → Fin (2 ^ 129)) × Γ2, 85 / 4 * ∑ j, Gm row col γ j j = 1210582240 := by
    intro γ
    rw [Gm_trace, hcard]
    norm_num
  have hdep : ∀ (γ : (Fin R → Fin (2 ^ 129)) × Γ2) (j l : Cx × Fin 128),
      ¬ Rd (col j.1) (col l.1) → ∀ x d,
        am row col Mn γ (Function.update x l d) j = am row col Mn γ x j :=
    fun γ j l h x d => am_dep row col Mn Rd hM γ j l h x d
  have hQ0 : ∀ (γ : (Fin R → Fin (2 ^ 129)) × Γ2) (x : Cx × Fin 128 → Fin 16), 0 ≤ Qm Mn γ x :=
    fun γ x => sum_nonneg fun e _ => sum_nonneg fun k _ =>
      mul_nonneg (wL_nonneg k) (sq_nonneg _)
  have hQ := (E_Qm Mn Λ2 hS).trans
    (EQ0_of_inputs Wstar_le (by norm_num) (le_refl (105744.4398224 : ℝ)))
  have hXm := normX_mean ((pi fun _ : Fin R => Mk).prod fun _ => Λ2)
    (fun _ : Cx × Fin 128 => uniform (Fin 16)) xi (Gm row col) (am row col Mn) hm1 hm2 hD
    fun γ j x d => hdep γ j j (hirr _) x d
  have hs : (0 : ℝ) ≤ 85 / 4 := by norm_num
  have hK : (0 : ℝ) ≤ 38440 := by norm_num
  have hXs := normX_sq ((pi fun _ : Fin R => Mk).prod fun _ => Λ2)
    (fun _ : Cx × Fin 128 => uniform (Fin 16)) xi (Gm row col) (am row col Mn) hm1 hm2 hm4
    hs hD (Gm_symm row col) (Gm_fro row col Λ2 hcard hcount hinj)
    (fun i : Cx × Fin 128 => col i.1) Rd hirr hdep hn (Qm Mn) hK
    (am_sq_le row col Mn hm) hQ
  refine ⟨normX xi 1210582240 (Gm row col) (am row col Mn), fun p => Qm Mn p.1 p.2,
    fun p => ?_, fun p => hQ0 _ _, hXm, ?_, hQ⟩
  · exact (norm_decomp row col Mn p.1 p.2).trans
      (normX_decomp xi (Gm row col) (am row col Mn) (Qm Mn) p)
  · exact hXs.trans (pow_le_pow_left₀ (by positivity) (add_le_add r2_bound r3_bound) 2)

end Core

end L3

end AkitaOffset

end
