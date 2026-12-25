import L3Prelude
import part1_masks

/-! ## The mask law: moments of a uniform 129-bit candidate (Steps 5b and 5d) -/

open Finset

open scoped Classical

noncomputable section

namespace AkitaOffset

namespace L3

open OffsetDigit Chain Chain.FinProb C1 TopRows ColexLaw

/-- The law of one L3 (or L2) challenge answer. -/
def Mk : FinProb (Fin (2 ^ 129)) := uniform _

/-- The mask of a candidate. -/
def mk (a : Fin (2 ^ 129)) : Fin 128 → ℤ := mask31 a.val

theorem mk_isMask (a : Fin (2 ^ 129)) : IsMask (mk a) := mask31_isMask a

/-- The inclusion probability `π_i`. -/
def piK (i : Fin 128) : ℝ := (inclCount i.val : ℝ) / 2 ^ 98

theorem piK_nonneg (i : Fin 128) : 0 ≤ piK i := by
  unfold piK
  positivity

theorem Mk_E (F : (Fin 128 → ℤ) → ℝ) : Mk.E (fun a => F (mk a)) = maskE F := by
  unfold Mk mk
  rw [uniform_E, Fintype.card_fin, ← mask31_law, Nat.cast_pow, Nat.cast_ofNat]

/-- Fair signs: a function that changes sign when one coefficient is negated has mean zero. -/
theorem maskE_odd (a : Fin 128) (F : (Fin 128 → ℤ) → ℝ)
    (h : ∀ c c' : Fin 128 → ℤ, c' a = -c a → (∀ i, i ≠ a → c' i = c i) → F c' = -F c) :
    maskE F = 0 := by
  have hflip : Function.Involutive fun e : Fin 128 → Bool => Function.update e a (!e a) := by
    intro e
    funext i
    by_cases hi : i = a
    · subst hi
      simp
    · simp [Function.update_of_ne hi]
  have hzero : ∀ A : Finset (Fin 128), ∑ e : Fin 128 → Bool, F (maskOf A e) = 0 := by
    intro A
    have h1 := hflip.bijective.sum_comp fun e : Fin 128 → Bool => F (maskOf A e)
    have h2 : ∀ e : Fin 128 → Bool,
        F (maskOf A (Function.update e a (!e a))) = -F (maskOf A e) := by
      intro e
      apply h
      · by_cases hA : a ∈ A
        · cases he : e a <;> simp [maskOf, hA, he]
        · simp [maskOf, hA]
      · intro i hi
        simp [maskOf, Function.update_of_ne hi]
    rw [sum_congr rfl fun e _ => h2 e, sum_neg_distrib] at h1
    linarith
  unfold maskE suppE
  simp [hzero]

theorem Mk_one (i : Fin 128) : Mk.E (fun a => (mk a i : ℝ)) = 0 := by
  rw [Mk_E fun c => (c i : ℝ)]
  refine maskE_odd i _ fun c c' h1 _ => ?_
  rw [h1]
  push_cast
  rfl

theorem Mk_two (i j : Fin 128) :
    Mk.E (fun a => (mk a i : ℝ) * (mk a j : ℝ)) = if i = j then piK i else 0 := by
  rw [Mk_E fun c => (c i : ℝ) * (c j : ℝ)]
  by_cases h : i = j
  · subst h
    rw [ite_eq_left rfl]
    have e : (fun c : Fin 128 → ℤ => (c i : ℝ) * (c i : ℝ)) = fun c => ((c i : ℤ) : ℝ) ^ 2 := by
      funext c
      ring
    rw [e]
    exact maskE_sq i
  · rw [ite_eq_right h]
    exact maskE_cross i j h

theorem Mk_four (a b a' b' : Fin 128) (h1 : a ≠ b) (h2 : a ≠ a') (h3 : a ≠ b') :
    Mk.E (fun m => (mk m a : ℝ) * (mk m b : ℝ) * (mk m a' : ℝ) * (mk m b' : ℝ)) = 0 := by
  rw [Mk_E fun c => (c a : ℝ) * (c b : ℝ) * (c a' : ℝ) * (c b' : ℝ)]
  refine maskE_odd a _ fun c c' ha ho => ?_
  rw [ha, ho b (Ne.symm h1), ho a' (Ne.symm h2), ho b' (Ne.symm h3)]
  push_cast
  ring

theorem nmR_eq (a : Fin (2 ^ 129)) (k p : Fin 128) :
    ((nm (mk a) k p : ℤ) : ℝ) = (sg k p : ℝ) * (mk a (sub k p) : ℝ) := by
  unfold nm
  push_cast
  rfl

theorem sgR_sq (k p : Fin 128) : (sg k p : ℝ) * (sg k p : ℝ) = 1 := by
  exact_mod_cast sg_sq k p

theorem E_nm (k p : Fin 128) : Mk.E (fun a => ((nm (mk a) k p : ℤ) : ℝ)) = 0 := by
  simp only [nmR_eq]
  rw [E_const_mul, Mk_one, mul_zero]

theorem E_nm_nm (k k' p p' : Fin 128) :
    Mk.E (fun a => (nm (mk a) k p : ℝ) * (nm (mk a) k' p' : ℝ))
      = (sg k p : ℝ) * (sg k' p' : ℝ) * (if sub k p = sub k' p' then piK (sub k p) else 0) := by
  have h : (fun a => (nm (mk a) k p : ℝ) * (nm (mk a) k' p' : ℝ))
      = fun a => ((sg k p : ℝ) * (sg k' p' : ℝ))
        * ((mk a (sub k p) : ℝ) * (mk a (sub k' p') : ℝ)) := by
    funext a
    rw [nmR_eq, nmR_eq]
    ring
  rw [h, E_const_mul, Mk_two]

/-- `(E N Ω Nᵀ)[k, k]`, so that `d_k = w_k · dk k`. -/
def dk (k : Fin 128) : ℝ := ∑ p, wP p * piK (sub k p)

/-- Fair signs: `E N Ω Nᵀ` is diagonal. -/
theorem E_Am (k k' : Fin 128) : Mk.E (fun a => AmR (mk a) k k') = if k = k' then dk k else 0 := by
  unfold AmR
  rw [E_sum]
  have h : ∀ p, Mk.E (fun a => wP p * ((nm (mk a) k p : ℝ) * (nm (mk a) k' p : ℝ)))
      = if k = k' then wP p * piK (sub k p) else 0 := by
    intro p
    rw [E_const_mul, E_nm_nm]
    by_cases hk : k = k'
    · subst hk
      rw [ite_eq_left rfl, ite_eq_left rfl, sgR_sq, one_mul]
    · rw [ite_eq_right (sub_ne hk p), ite_eq_right hk]
      ring
  simp only [h]
  by_cases hk : k = k'
  · simp only [hk, ↓reduceIte]
    rfl
  · simp only [hk, ↓reduceIte, sum_const_zero]

/-- Independent rows: `E⟨K_r, K_r'⟩ = Σ_k d_k²`. -/
theorem E_Fro_cross {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (r r' : ρ) (h : r ≠ r') :
    (pi fun _ : ρ => Mk).E (fun m => Fro (mk (m r)) (mk (m r'))) = ∑ k, wL k ^ 2 * dk k ^ 2 := by
  unfold Fro
  have h1 : ∀ k k', (pi fun _ : ρ => Mk).E
      (fun m => wL k * wL k' * (AmR (mk (m r)) k k' * AmR (mk (m r')) k k'))
        = if k = k' then wL k ^ 2 * dk k ^ 2 else 0 := by
    intro k k'
    rw [E_const_mul, E_pi_two (fun _ : ρ => Mk) h (fun a => AmR (mk a) k k')
      (fun a => AmR (mk a) k k'), E_Am]
    by_cases hk : k = k'
    · subst hk
      rw [ite_eq_left rfl, ite_eq_left rfl]
      ring
    · rw [ite_eq_right hk, ite_eq_right hk]
      ring
  rw [E_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [E_sum]
  simp only [h1, sum_ite_eq, mem_univ, ↓reduceIte]

/-! ### Numbers from the inclusion table -/

/-- `2^98 · dk k`. -/
def dkZ (k : Fin 128) : ℤ := ∑ p : Fin 128, wPhys p.val * (inclCount (sub k p).val : ℤ)

theorem dk_eq (k : Fin 128) : dk k = (dkZ k : ℝ) / 2 ^ 98 := by
  unfold dk dkZ piK wP
  push_cast
  rw [sum_div]
  exact sum_congr rfl fun p _ => by ring

theorem sd2_tab :
    (∑ k : Fin 128, wLog k.val ^ 2 * (∑ p : Fin 128,
      wPhys p.val * (inclTab.getD ((k.val + 128 - p.val) % 128) 0 : ℤ)) ^ 2) * 10 ^ 6
        ≤ 1224329299224 * 2 ^ 196 := by
  decide +kernel

theorem sd2_int :
    (∑ k : Fin 128, wLog k.val ^ 2 * dkZ k ^ 2) * 10 ^ 6 ≤ 1224329299224 * 2 ^ 196 := by
  have e : ∀ k : Fin 128, dkZ k = ∑ p : Fin 128,
      wPhys p.val * (inclTab.getD ((k.val + 128 - p.val) % 128) 0 : ℤ) := by
    intro k
    unfold dkZ
    refine sum_congr rfl fun p _ => ?_
    rw [show (sub k p).val = (k.val + 128 - p.val) % 128 from rfl, inclCount_shift p k]
  simp only [e]
  exact sd2_tab

/-- `Σ_k d_k² ≤ 1,224,329.299224`. -/
theorem sd2_le : ∑ k, wL k ^ 2 * dk k ^ 2 ≤ 1224329.299224 := by
  have hS : ((∑ k : Fin 128, wLog k.val ^ 2 * dkZ k ^ 2 : ℤ) : ℝ) * 10 ^ 6
      ≤ 1224329299224 * 2 ^ 196 := by
    exact_mod_cast sd2_int
  have e : ∑ k, wL k ^ 2 * dk k ^ 2
      = ((∑ k : Fin 128, wLog k.val ^ 2 * dkZ k ^ 2 : ℤ) : ℝ) / 2 ^ 196 := by
    simp only [dk_eq]
    unfold wL
    push_cast
    rw [sum_div]
    exact sum_congr rfl fun k _ => by ring
  rw [e, div_le_iff₀ (by positivity)]
  revert hS
  generalize ((∑ k : Fin 128, wLog k.val ^ 2 * dkZ k ^ 2 : ℤ) : ℝ) = S
  intro hS
  norm_num at hS ⊢
  linarith

theorem overlap_728 :
    ∀ i : Fin 128, ∑ k : Fin 128, wLog k.val ^ 2 * wPhys ((k.val + 128 - i.val) % 128) = 728 := by
  decide +kernel

theorem sum_piK : ∑ i, piK i = 31 := by
  unfold piK
  rw [← sum_div]
  have h : ((∑ k : Fin 128, inclCount k.val : ℕ) : ℝ) = 31 * 2 ^ 98 := by
    exact_mod_cast sum_incl
  rw [Nat.cast_sum] at h
  rw [h]
  field_simp

/-- `Σ_k w_k² Σ_x ω_x π_{k−x} = 728 · 31 = 22,568`. -/
theorem diag_sum : ∑ k, wL k ^ 2 * dk k = 22568 := by
  have h1 : ∀ k, dk k = ∑ i, wP (sub k i) * piK i := by
    intro k
    unfold dk
    rw [← sum_sub_left k fun i => wP (sub k i) * piK i]
    exact sum_congr rfl fun p _ => by rw [sub_sub]
  have h2 : ∀ i : Fin 128, ∑ k, wL k ^ 2 * wP (sub k i) = 728 := by
    intro i
    have h := overlap_728 i
    unfold wL wP
    exact_mod_cast h
  simp only [h1, mul_sum]
  rw [sum_comm]
  calc ∑ i, ∑ k, wL k ^ 2 * (wP (sub k i) * piK i)
      = ∑ i, 728 * piK i := by
        refine sum_congr rfl fun i _ => ?_
        rw [← h2 i, sum_mul]
        exact sum_congr rfl fun k _ => by ring
    _ = 22568 := by
        rw [← mul_sum, sum_piK]
        norm_num

/-- `W*`, attained at shift 1. -/
def Wstar : ℝ := 17242457540321941940625981548854 / 2 ^ 98

theorem Wstar_le : Wstar ≤ 54.407602653973 := by
  unfold Wstar
  rw [div_le_iff₀ (by positivity)]
  norm_num

theorem Wstar_nonneg : 0 ≤ Wstar := by
  unfold Wstar
  positivity

theorem wstar_p (p : Fin 128) : ∑ k, wL k * piK (sub k p) ≤ Wstar := by
  have h : ∑ j : Fin 128, wLog j.val * (inclCount (sub j p).val : ℤ)
      ≤ 17242457540321941940625981548854 := wstar_attained.2 p
  have hR : ((∑ j : Fin 128, wLog j.val * (inclCount (sub j p).val : ℤ) : ℤ) : ℝ)
      ≤ 17242457540321941940625981548854 := by
    exact_mod_cast h
  have e : ∑ k, wL k * piK (sub k p)
      = ((∑ j : Fin 128, wLog j.val * (inclCount (sub j p).val : ℤ) : ℤ) : ℝ) / 2 ^ 98 := by
    unfold wL piK
    push_cast
    rw [sum_div]
    exact sum_congr rfl fun k _ => by ring
  rw [e]
  unfold Wstar
  exact div_le_div_of_nonneg_right hR (by positivity)

theorem top56_tab :
    30 * 256 * (56 * 77919807135636092105045571036 +
      ∑ k : Fin 128, (inclTab.getD k.val 0 - 77919807135636092105045571036)) * 10 ^ 7 ≤
      1057444398224 * 2 ^ 98 := by
  decide +kernel

theorem top56_nat' :
    30 * 256 * (56 * 77919807135636092105045571036 +
      ∑ k : Fin 128, (inclCount k.val - 77919807135636092105045571036)) * 10 ^ 7 ≤
      1057444398224 * 2 ^ 98 := by
  have e : ∑ k : Fin 128, (inclCount k.val - 77919807135636092105045571036) =
      ∑ k : Fin 128, (inclTab.getD k.val 0 - 77919807135636092105045571036) :=
    sum_congr rfl fun k _ => by rw [inclCount_tab k.val k.2]
  rw [e]
  exact top56_tab

/-- `completeness.md` Lemma 7.3, step 2, with the sharp constant: for `x_k ∈ [0, 256]` of total
at most `56 · 256`, `30 · Σ_k π_k x_k ≤ 105,744.4398224`. -/
theorem top_energy' (x : Fin 128 → ℝ) (h0 : ∀ k, 0 ≤ x k) (h1 : ∀ k, x k ≤ 256)
    (hs : ∑ k, x k ≤ 56 * 256) : 30 * ∑ k : Fin 128, piK k * x k ≤ 105744.4398224 := by
  unfold piK
  have hk : ∀ k : Fin 128, (inclCount k.val : ℝ) * x k ≤
      (77919807135636092105045571036 : ℝ) * x k +
        ((inclCount k.val - 77919807135636092105045571036 : ℕ) : ℝ) * 256 := by
    intro k
    have h2 : (inclCount k.val : ℝ) ≤ (77919807135636092105045571036 : ℝ) +
        ((inclCount k.val - 77919807135636092105045571036 : ℕ) : ℝ) := by
      exact_mod_cast (le_add_tsub : inclCount k.val ≤ 77919807135636092105045571036 +
        (inclCount k.val - 77919807135636092105045571036))
    calc (inclCount k.val : ℝ) * x k
        ≤ ((77919807135636092105045571036 : ℝ) +
            ((inclCount k.val - 77919807135636092105045571036 : ℕ) : ℝ)) * x k :=
          mul_le_mul_of_nonneg_right h2 (h0 k)
      _ = (77919807135636092105045571036 : ℝ) * x k +
            ((inclCount k.val - 77919807135636092105045571036 : ℕ) : ℝ) * x k := by ring
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left (h1 k)
            (Nat.cast_nonneg (α := ℝ) (inclCount k.val - 77919807135636092105045571036))
          linarith
  have hsum : ∑ k : Fin 128, (inclCount k.val : ℝ) * x k ≤
      (77919807135636092105045571036 : ℝ) * (56 * 256) + 256 *
        ((∑ k : Fin 128, (inclCount k.val - 77919807135636092105045571036) : ℕ) : ℝ) := by
    calc ∑ k : Fin 128, (inclCount k.val : ℝ) * x k
        ≤ ∑ k : Fin 128, ((77919807135636092105045571036 : ℝ) * x k +
            ((inclCount k.val - 77919807135636092105045571036 : ℕ) : ℝ) * 256) :=
          sum_le_sum fun k _ => hk k
      _ = (77919807135636092105045571036 : ℝ) * ∑ k, x k + 256 *
            ((∑ k : Fin 128, (inclCount k.val - 77919807135636092105045571036) : ℕ) : ℝ) := by
          rw [sum_add_distrib, ← mul_sum, ← sum_mul, Nat.cast_sum]
          ring
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hs
            (by positivity : (0 : ℝ) ≤ 77919807135636092105045571036)
          linarith
  have hR : (30 * 256 * (56 * 77919807135636092105045571036 +
      ((∑ k : Fin 128, (inclCount k.val - 77919807135636092105045571036) : ℕ) : ℝ)) * 10 ^ 7 : ℝ) ≤
      1057444398224 * 2 ^ 98 := by exact_mod_cast top56_nat'
  have e : ∑ k : Fin 128, (inclCount k.val : ℝ) / 2 ^ 98 * x k =
      (∑ k : Fin 128, (inclCount k.val : ℝ) * x k) / 2 ^ 98 := by
    rw [sum_div]
    exact sum_congr rfl fun k _ => by ring
  rw [e, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  revert hsum hR
  generalize ∑ k : Fin 128, (inclCount k.val : ℝ) * x k = S
  generalize ((∑ k : Fin 128, (inclCount k.val - 77919807135636092105045571036) : ℕ) : ℝ) = E
  intro hsum hR
  norm_num at hR ⊢
  linarith

/-! ### Step 5b: `E‖K_r‖_F² ≤ 62 · 22,568 + 4 · 416 · 960` -/

/-- The off-diagonal entries of `N Ω Nᵀ`: products of distinct sign pairs are uncorrelated, except
that shift 64 pairs `p` with `p + 64` when `k' = k + 64`. -/
theorem E_Am_sq_off (k k' : Fin 128) (hkk : k ≠ k') :
    Mk.E (fun a => AmR (mk a) k k' * AmR (mk a) k k')
      ≤ Mk.E (fun a => (if k' = add64 k then 2 else 1)
          * ∑ p, wP p ^ 2 * (gI (mk a) k p * gI (mk a) k' p)) := by
  set f : Fin 128 → Fin (2 ^ 129) → ℝ :=
    fun p a => wP p * ((nm (mk a) k p : ℝ) * (nm (mk a) k' p : ℝ)) with hf
  have hsq : ∀ p a, wP p ^ 2 * (gI (mk a) k p * gI (mk a) k' p) = f p a ^ 2 := by
    intro p a
    have h1 : (nm (mk a) k p : ℝ) * (nm (mk a) k p : ℝ) = gI (mk a) k p := by
      unfold gI
      exact_mod_cast nm_sq (mk a) k p
    have h2 : (nm (mk a) k' p : ℝ) * (nm (mk a) k' p : ℝ) = gI (mk a) k' p := by
      unfold gI
      exact_mod_cast nm_sq (mk a) k' p
    simp only [hf]
    rw [← h1, ← h2]
    ring
  have hA : ∀ a, AmR (mk a) k k' * AmR (mk a) k k' = (∑ p, f p a) ^ 2 := fun a => by
    rw [sq]
    rfl
  have hzero : ∀ p p', p' ≠ p → ¬ (p' = add64 p ∧ k' = add64 k) →
      Mk.E (fun a => f p a * f p' a) = 0 := by
    intro p p' hp hnot
    have hfun : (fun a => f p a * f p' a)
        = fun a => (wP p * wP p' * ((sg k p : ℝ) * (sg k' p : ℝ) * (sg k p' : ℝ) * (sg k' p' : ℝ)))
          * ((mk a (sub k p) : ℝ) * (mk a (sub k' p) : ℝ) * (mk a (sub k p') : ℝ)
            * (mk a (sub k' p') : ℝ)) := by
      funext a
      simp only [hf, nmR_eq]
      ring
    rw [hfun, E_const_mul]
    have hab : sub k p ≠ sub k' p := sub_ne hkk p
    have haa : sub k p ≠ sub k p' := fun e => hp (sub_left_inj k e).symm
    have hbb : sub k' p ≠ sub k' p' := fun e => hp (sub_left_inj k' e).symm
    by_cases h1 : sub k p = sub k' p'
    · have h2 : sub k' p ≠ sub k p' := by
        intro h2
        apply hnot
        have e1 := congrArg Fin.val h1
        have e2 := congrArg Fin.val h2
        simp only [sub] at e1 e2
        have hk := k.isLt
        have hk' := k'.isLt
        have hp1 := p.isLt
        have hp2 := p'.isLt
        have hkv : k.val ≠ k'.val := fun e => hkk (Fin.ext e)
        constructor
        · apply Fin.ext
          simp only [add64]
          omega
        · apply Fin.ext
          simp only [add64]
          omega
      have h4 := Mk_four (sub k' p) (sub k p) (sub k p') (sub k' p') hab.symm h2 hbb
      have hfun2 : (fun m => (mk m (sub k p) : ℝ) * (mk m (sub k' p) : ℝ) * (mk m (sub k p') : ℝ)
            * (mk m (sub k' p') : ℝ))
          = fun m => (mk m (sub k' p) : ℝ) * (mk m (sub k p) : ℝ) * (mk m (sub k p') : ℝ)
            * (mk m (sub k' p') : ℝ) := by
        funext m
        ring
      rw [hfun2, h4, mul_zero]
    · rw [Mk_four _ _ _ _ hab haa h1, mul_zero]
  set A : Fin 128 → ℝ := fun p => Mk.E (fun a => f p a ^ 2) with hAdef
  have hrow : ∀ p, ∑ p', Mk.E (fun a => f p a * f p' a)
      ≤ A p + (if k' = add64 k then 1 / 2 * (A p + A (add64 p)) else 0) := by
    intro p
    rw [Fintype.sum_eq_add p (add64 p) (add64_ne p)
      (fun x hx => hzero p x hx.1 (fun h => hx.2 h.1))]
    have e : (fun a => f p a * f p a) = fun a => f p a ^ 2 := by
      funext a
      ring
    rw [e]
    refine add_le_add le_rfl ?_
    by_cases h64 : k' = add64 k
    · rw [ite_eq_left h64]
      have hE : 1 / 2 * (A p + A (add64 p))
          = Mk.E (fun a => 1 / 2 * (f p a ^ 2 + f (add64 p) a ^ 2)) := by
        rw [E_const_mul, E_add]
      rw [hE]
      exact Mk.E_mono fun a => by nlinarith [sq_nonneg (f p a - f (add64 p) a)]
    · rw [ite_eq_right h64]
      exact (hzero p (add64 p) (add64_ne p).symm (fun h => h64 h.2)).le
  have hB : Mk.E (fun a => (if k' = add64 k then 2 else 1)
        * ∑ p, wP p ^ 2 * (gI (mk a) k p * gI (mk a) k' p))
      = (if k' = add64 k then 2 else 1) * ∑ p, A p := by
    simp only [hsq]
    rw [E_const_mul, E_sum]
  rw [hB]
  calc Mk.E (fun a => AmR (mk a) k k' * AmR (mk a) k k')
      = ∑ p, ∑ p', Mk.E (fun a => f p a * f p' a) := by
        simp only [hA]
        exact E_sq_sum Mk f
    _ ≤ ∑ p, (A p + (if k' = add64 k then 1 / 2 * (A p + A (add64 p)) else 0)) :=
        sum_le_sum fun p _ => hrow p
    _ = (if k' = add64 k then 2 else 1) * ∑ p, A p := by
        by_cases h64 : k' = add64 k
        · rw [ite_eq_left h64]
          simp only [ite_eq_left h64]
          rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_add64 A]
          ring
        · rw [ite_eq_right h64]
          simp only [ite_eq_right h64, add_zero, one_mul]

/-- Step 5b: `E‖K_r‖_F² ≤ 62 · 22,568 + 4 · 416 · 960 = 2,996,656`. -/
theorem E_Fro_self : Mk.E (fun a => Fro (mk a) (mk a)) ≤ 2996656 := by
  unfold Fro
  have h1 : Mk.E (fun a => ∑ k, ∑ k', wL k * wL k' * (AmR (mk a) k k' * AmR (mk a) k k'))
      = ∑ k, ∑ k', wL k * wL k' * Mk.E (fun a => AmR (mk a) k k' * AmR (mk a) k k') := by
    rw [E_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [E_sum]
    exact sum_congr rfl fun k' _ => E_const_mul _ _ _
  have hEB : Mk.E (fun a => ∑ k, ∑ k', (if k ≠ k' then wL k * wL k'
        * ((if k' = add64 k then 2 else 1) * ∑ p, wP p ^ 2 * (gI (mk a) k p * gI (mk a) k' p))
        else 0))
      = ∑ k, ∑ k', (if k ≠ k' then wL k * wL k' * Mk.E (fun a => (if k' = add64 k then 2 else 1)
          * ∑ p, wP p ^ 2 * (gI (mk a) k p * gI (mk a) k' p)) else 0) := by
    rw [E_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [E_sum]
    refine sum_congr rfl fun k' _ => ?_
    by_cases h : k = k'
    · simp only [h, ne_eq, not_true_eq_false, ↓reduceIte]
      exact E_const _ 0
    · simp only [ne_eq, h, not_false_eq_true, ↓reduceIte]
      exact E_const_mul _ _ _
  have key : ∀ k k', wL k * wL k' * Mk.E (fun a => AmR (mk a) k k' * AmR (mk a) k k')
      ≤ (if k = k' then wL k ^ 2 * (62 * dk k) else 0)
        + (if k ≠ k' then wL k * wL k' * Mk.E (fun a => (if k' = add64 k then 2 else 1)
          * ∑ p, wP p ^ 2 * (gI (mk a) k p * gI (mk a) k' p)) else 0) := by
    intro k k'
    by_cases h : k = k'
    · subst h
      rw [ite_eq_left rfl, ite_eq_right (not_not.2 rfl), add_zero]
      have h2 := Mk.E_mono fun a => AmR_diag_sq_le (mk_isMask a) k
      rw [E_const_mul, E_Am, ite_eq_left rfl] at h2
      have e : (fun a => AmR (mk a) k k * AmR (mk a) k k) = fun a => AmR (mk a) k k ^ 2 := by
        funext a
        ring
      rw [e]
      have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (wL k))
      linarith
    · rw [ite_eq_right h, ite_eq_left h, zero_add]
      exact mul_le_mul_of_nonneg_left (E_Am_sq_off k k' h)
        (mul_nonneg (wL_nonneg k) (wL_nonneg k'))
  rw [h1]
  refine (sum_le_sum fun k _ => sum_le_sum fun k' _ => key k k').trans ?_
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte]
  rw [← hEB]
  have hd : ∑ k, wL k ^ 2 * (62 * dk k) = 62 * 22568 := by
    rw [← diag_sum, mul_sum]
    exact sum_congr rfl fun k _ => by ring
  have ho := Mk.E_le_of_le fun a => offdiag_le (mk_isMask a)
  rw [hd]
  linarith

/-! ### Step 5d: the second moment of a fold of fixed cells -/

/-- For independent masks with the colex law and fixed packed cells `t_r`,
`E (Σ_r (c_r · t_r)_k)² = Σ_r Σ_p π_{k−p} t_{r,p}²`. -/
theorem maskfold_sq {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (k : Fin 128)
    (t : ρ → Fin 128 → ℝ) :
    (pi fun _ : ρ => Mk).E (fun m => (∑ r, ∑ p, (nm (mk (m r)) k p : ℝ) * t r p) ^ 2)
      = ∑ r, ∑ p, piK (sub k p) * t r p ^ 2 := by
  have h0 : ∀ m : ρ → Fin (2 ^ 129), (∑ r, ∑ p, (nm (mk (m r)) k p : ℝ) * t r p)
      = ∑ x : ρ × Fin 128, (nm (mk (m x.1)) k x.2 : ℝ) * t x.1 x.2 := fun m =>
    (Fintype.sum_prod_type' fun r p => (nm (mk (m r)) k p : ℝ) * t r p).symm
  simp only [h0]
  rw [E_sq_sum]
  have h1 : ∀ x x' : ρ × Fin 128, (pi fun _ : ρ => Mk).E
      (fun m => (nm (mk (m x.1)) k x.2 : ℝ) * t x.1 x.2
        * ((nm (mk (m x'.1)) k x'.2 : ℝ) * t x'.1 x'.2))
      = if x = x' then piK (sub k x.2) * t x.1 x.2 ^ 2 else 0 := by
    rintro ⟨r, p⟩ ⟨r', p'⟩
    have hfun : (fun m : ρ → Fin (2 ^ 129) => (nm (mk (m r)) k p : ℝ) * t r p
          * ((nm (mk (m r')) k p' : ℝ) * t r' p'))
        = fun m => (t r p * t r' p')
          * ((nm (mk (m r)) k p : ℝ) * (nm (mk (m r')) k p' : ℝ)) := by
      funext m
      ring
    show (pi fun _ : ρ => Mk).E (fun m => (nm (mk (m r)) k p : ℝ) * t r p
      * ((nm (mk (m r')) k p' : ℝ) * t r' p')) = _
    rw [hfun, E_const_mul]
    by_cases hr : r = r'
    · subst hr
      rw [E_pi_eval (fun _ : ρ => Mk) r
        (fun a => (nm (mk a) k p : ℝ) * (nm (mk a) k p' : ℝ)), E_nm_nm]
      by_cases hp : p = p'
      · subst hp
        rw [ite_eq_left rfl, ite_eq_left rfl, sgR_sq]
        ring
      · rw [ite_eq_right fun e => hp (sub_left_inj k e),
          ite_eq_right fun e => hp (Prod.mk.inj e).2]
        ring
    · rw [E_pi_two (fun _ : ρ => Mk) hr (fun a => (nm (mk a) k p : ℝ))
        (fun a => (nm (mk a) k p' : ℝ)), E_nm, zero_mul, mul_zero,
        ite_eq_right fun e => hr (Prod.mk.inj e).1]
  simp only [h1, sum_ite_eq, mem_univ, ↓reduceIte]
  exact Fintype.sum_prod_type' fun r p => piK (sub k p) * t r p ^ 2

/-- Step 5d: `E_c ‖Σ_r c_r · t_r‖²_w ≤ W* Σ_r ‖t_r‖²`. -/
theorem maskfold_energy {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (t : ρ → Fin 128 → ℝ) :
    (pi fun _ : ρ => Mk).E
        (fun m => ∑ k, wL k * (∑ r, ∑ p, (nm (mk (m r)) k p : ℝ) * t r p) ^ 2)
      ≤ Wstar * ∑ r, ∑ p, t r p ^ 2 := by
  rw [E_sum]
  simp only [E_const_mul, maskfold_sq]
  calc ∑ k, wL k * ∑ r, ∑ p, piK (sub k p) * t r p ^ 2
      = ∑ r, ∑ p, (∑ k, wL k * piK (sub k p)) * t r p ^ 2 := by
        simp only [mul_sum, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun r _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun p _ => sum_congr rfl fun k _ => by ring
    _ ≤ ∑ r, ∑ p, Wstar * t r p ^ 2 := sum_le_sum fun r _ => sum_le_sum fun p _ =>
        mul_le_mul_of_nonneg_right (wstar_p p) (sq_nonneg _)
    _ = Wstar * ∑ r, ∑ p, t r p ^ 2 := by simp only [mul_sum]

/-! ### `E z_2² ≤ 105,744.4398224` for a fold of base-16 digit cells -/

theorem sq_le_64 {x : ℤ} (h1 : -8 ≤ x) (h2 : x ≤ 7) : x ^ 2 ≤ 64 := by nlinarith

theorem pc_tern : ∀ a p : Fin 128, pc a p = 0 ∨ pc a p = 1 ∨ pc a p = -1 := by decide +kernel

/-- A committed coordinate of a cell with digits in `[−8, 7]` has square at most 256. -/
theorem pack_sq_le (l : Fin 128 → ℤ) (hl : ∀ j, -8 ≤ l j ∧ l j ≤ 7) (p : Fin 128) :
    pack l p ^ 2 ≤ 256 := by
  have hterm : ∀ a, -8 ≤ pc a p * l a ∧ pc a p * l a ≤ 8 := by
    intro a
    have h1 := hl a
    rcases pc_tern a p with h | h | h <;> rw [h] <;> constructor <;> linarith
  rw [pack_eq]
  by_cases h : dig2 p = dig1 p
  · rw [Fintype.sum_eq_single (dig1 p)]
    · have := hterm (dig1 p)
      nlinarith
    · intro a ha
      rcases pc_supp_phys p a with h1 | h1 | h1
      · exact absurd h1 ha
      · exact absurd (h1.trans h) ha
      · rw [h1, zero_mul]
  · rw [Fintype.sum_eq_add (dig1 p) (dig2 p) (Ne.symm h)]
    · have a1 := hterm (dig1 p)
      have a2 := hterm (dig2 p)
      nlinarith
    · intro a ha
      rcases pc_supp_phys p a with h1 | h1 | h1
      · exact absurd h1 ha.1
      · exact absurd h1 ha.2
      · rw [h1, zero_mul]

/-- `completeness.md` Lemma 7.3 for any number of rows: the second moment of a coordinate of a
fold of cells with digits in `[−8, 7]` under independent colex masks. -/
theorem fold_sq_le {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (k : Fin 128) (l : ρ → Fin 128 → ℤ)
    (hl : ∀ r j, -8 ≤ l r j ∧ l r j ≤ 7) :
    (pi fun _ : ρ => Mk).E (fun m => ((∑ r, negMul (mk (m r)) (pack (l r)) k : ℤ) : ℝ) ^ 2)
      ≤ (Fintype.card ρ : ℝ) * (105744.4398224 / 30) := by
  have h0 : ∀ m : ρ → Fin (2 ^ 129), ((∑ r, negMul (mk (m r)) (pack (l r)) k : ℤ) : ℝ)
      = ∑ r, ∑ p, (nm (mk (m r)) k p : ℝ) * (pack (l r) p : ℝ) := by
    intro m
    simp only [negMul_eq]
    push_cast
    rfl
  simp only [h0]
  rw [maskfold_sq]
  have hrow : ∀ r, ∑ p, piK (sub k p) * (pack (l r) p : ℝ) ^ 2 ≤ 105744.4398224 / 30 := by
    intro r
    have e : ∑ p, piK (sub k p) * (pack (l r) p : ℝ) ^ 2
        = ∑ i, piK i * (pack (l r) (sub k i) : ℝ) ^ 2 := by
      rw [← sum_sub_left k fun i => piK i * (pack (l r) (sub k i) : ℝ) ^ 2]
      exact sum_congr rfl fun p _ => by rw [sub_sub]
    have hx1 : ∀ i, (pack (l r) (sub k i) : ℝ) ^ 2 ≤ 256 := fun i => by
      exact_mod_cast pack_sq_le (l r) (hl r) (sub k i)
    have hxs : ∑ i, (pack (l r) (sub k i) : ℝ) ^ 2 ≤ 56 * 256 := by
      rw [sum_sub_left k fun p => (pack (l r) p : ℝ) ^ 2]
      have h1 : ∑ p : Fin 128, pack (l r) p ^ 2 ≤ 56 * 256 := by
        rw [pack_sq]
        calc ∑ j : Fin 128, wLog j.val * l r j ^ 2 ≤ ∑ j : Fin 128, wLog j.val * 64 := by
              refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (wLog_nonneg j.val)
              exact sq_le_64 (hl r j).1 (hl r j).2
          _ = 56 * 256 := by
              rw [← sum_mul, sum_wLog]
              norm_num
      exact_mod_cast h1
    have h := top_energy' (fun i => (pack (l r) (sub k i) : ℝ) ^ 2) (fun i => sq_nonneg _) hx1 hxs
    rw [e]
    linarith
  calc ∑ r, ∑ p, piK (sub k p) * (pack (l r) p : ℝ) ^ 2
      ≤ ∑ _r : ρ, (105744.4398224 / 30 : ℝ) := sum_le_sum fun r _ => hrow r
    _ = (Fintype.card ρ : ℝ) * (105744.4398224 / 30) := by
        rw [sum_const, card_univ, nsmul_eq_mul]

end L3

end AkitaOffset

end
