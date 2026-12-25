namespace EarlyRows

open AkitaOffset AkitaOffset.C1

/-! ### ρ_0 and ρ_1: Hoeffding's bound per coordinate (`carry/argument.md`, line 37) -/

section Hoeffding

theorem uE_nonneg {α : Type} [Fintype α] {f : α → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ uE α f :=
  div_nonneg (sum_nonneg fun a _ => h a) (Nat.cast_nonneg _)

theorem uPr_or_le {α : Type} [Fintype α] (A B : α → Prop) :
    uPr α (fun a => A a ∨ B a) ≤ uPr α A + uPr α B := by
  simp only [uPr_eq]
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  norm_cast
  refine (card_le_card fun a ha => ?_).trans (card_union_le _ _)
  simp only [mem_filter, mem_univ, true_and, mem_union] at ha ⊢
  exact ha

/-- A signed set with fair sign bits and squared weights summing to at most `V` has moment
generating function at most `exp (V / 2)`. -/
theorem signed_mgf {n : ℕ} (S : Finset (Fin n)) (m : ℕ) (hS : #S ≤ m) (b : Fin n → ℝ) {V : ℝ}
    (hV : ∑ i ∈ S, b i ^ 2 ≤ V) :
    (∑ σ ∈ range (2 ^ m), Real.exp (∑ i, ((signedMask S σ i : ℤ) : ℝ) * b i)) / 2 ^ m ≤
      Real.exp (V / 2) := by
  rw [sign_avg S m hS b]
  exact (prod_cosh_le_exp S b).trans (Real.exp_le_exp.mpr (by linarith))

/-- Chernoff's bound with the Hoeffding moment bound, for a sum over independent rows, in either
direction (`σ = ±1`). -/
theorem tail_le {R : ℕ} (hR : 0 < R) {α : Type} [Fintype α] (X : Fin R → α → ℝ) {v : ℝ}
    (hv : 0 < v)
    (hm : ∀ r (θ : ℝ), uE α (fun c => Real.exp (θ * X r c)) ≤ Real.exp (θ ^ 2 * v / 2))
    {t : ℝ} (ht : 0 ≤ t) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    uPr (Fin R → α) (fun a => t ≤ σ * ∑ r, X r (a r)) ≤ Real.exp (-t ^ 2 / (2 * (R * v))) := by
  have hRv : (0 : ℝ) < R * v := mul_pos (by exact_mod_cast hR) hv
  set θ : ℝ := t / (R * v) with hθ
  have hθ0 : 0 ≤ θ := div_nonneg ht hRv.le
  refine (uPr_le_uE (f := fun a => Real.exp (-(θ * t)) * ∏ r, Real.exp (θ * σ * X r (a r)))
    (fun a => by positivity) fun a ha => ?_).trans ?_
  · rw [← Real.exp_sum, ← Real.exp_add]
    apply Real.one_le_exp
    have e : ∑ r, θ * σ * X r (a r) = θ * (σ * ∑ r, X r (a r)) := by
      rw [mul_sum, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    have := mul_le_mul_of_nonneg_left ha hθ0
    linarith
  · rw [uE_const_mul, uE_pi fun r c => Real.exp (θ * σ * X r c)]
    have h1 : ∏ r : Fin R, uE α (fun c => Real.exp (θ * σ * X r c)) ≤
        ∏ _r : Fin R, Real.exp ((θ * σ) ^ 2 * v / 2) :=
      Finset.prod_le_prod₀ (fun r _ => uE_nonneg fun c => (Real.exp_pos _).le) fun r _ => hm r _
    refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [prod_const, card_univ, Fintype.card_fin, ← Real.exp_nat_mul, ← Real.exp_add, mul_pow, hσ,
      hθ]
    congr 1
    field_simp
    ring

/-- The response of a fold whose coordinates are sums over independent rows with a Hoeffding
moment bound leaves `[lo, hi]` with probability at most the union of the two tails over all
coordinates. -/
theorem hoeffding_rows {R P d : ℕ} (hR : 0 < R) {α : Type} [Fintype α]
    (z : (Fin R → α) → Fin P → Fin d → ℤ) (X : Fin P → Fin d → Fin R → α → ℝ)
    (hz : ∀ a p k, ((z a p k : ℤ) : ℝ) = ∑ r, X p k r (a r)) {v : ℝ} (hv : 0 < v)
    (hm : ∀ p k r (θ : ℝ), uE α (fun c => Real.exp (θ * X p k r c)) ≤ Real.exp (θ ^ 2 * v / 2))
    (lo hi : ℤ) (hlo : lo ≤ 1) (hhi : -1 ≤ hi) :
    uPr (Fin R → α) (fun a => ¬ InRange lo hi (z a)) ≤
      ((P * d : ℕ) : ℝ) * (Real.exp (-((hi + 1 : ℤ) : ℝ) ^ 2 / (2 * (R * v))) +
        Real.exp (-((1 - lo : ℤ) : ℝ) ^ 2 / (2 * (R * v)))) := by
  have hcov : ∀ a, ¬ InRange lo hi (z a) → ∃ pk : Fin P × Fin d,
      (((hi + 1 : ℤ) : ℝ) ≤ 1 * ∑ r, X pk.1 pk.2 r (a r)) ∨
        (((1 - lo : ℤ) : ℝ) ≤ -1 * ∑ r, X pk.1 pk.2 r (a r)) := by
    intro a ha
    simp only [InRange, not_forall] at ha
    obtain ⟨p, k, h⟩ := ha
    refine ⟨(p, k), ?_⟩
    rw [← hz a p k]
    by_cases h1 : lo ≤ z a p k
    · left
      have h2 : ¬ z a p k ≤ hi := fun h' => h ⟨h1, h'⟩
      have h3 : hi + 1 ≤ z a p k := by omega
      have : ((hi + 1 : ℤ) : ℝ) ≤ ((z a p k : ℤ) : ℝ) := by exact_mod_cast h3
      linarith
    · right
      have h3 : 1 - lo ≤ -z a p k := by omega
      have : ((1 - lo : ℤ) : ℝ) ≤ ((-z a p k : ℤ) : ℝ) := by exact_mod_cast h3
      push_cast at this ⊢
      linarith
  refine (uPr_mono hcov).trans ((uPr_exists_le _).trans ?_)
  have hterm : ∀ pk : Fin P × Fin d,
      uPr (Fin R → α) (fun a => (((hi + 1 : ℤ) : ℝ) ≤ 1 * ∑ r, X pk.1 pk.2 r (a r)) ∨
        (((1 - lo : ℤ) : ℝ) ≤ -1 * ∑ r, X pk.1 pk.2 r (a r))) ≤
      Real.exp (-((hi + 1 : ℤ) : ℝ) ^ 2 / (2 * (R * v))) +
        Real.exp (-((1 - lo : ℤ) : ℝ) ^ 2 / (2 * (R * v))) := by
    intro pk
    refine (uPr_or_le _ _).trans (add_le_add ?_ ?_)
    · exact tail_le hR (X pk.1 pk.2) hv (hm pk.1 pk.2)
        (by exact_mod_cast (by omega : (0 : ℤ) ≤ hi + 1)) (by norm_num)
    · exact tail_le hR (X pk.1 pk.2) hv (hm pk.1 pk.2)
        (by exact_mod_cast (by omega : (0 : ℤ) ≤ 1 - lo)) (by norm_num)
  refine (sum_le_sum fun pk _ => hterm pk).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]

/-- The weight of position `i` of an L0 mask of rank `ρ`. -/
def w0 (U : L0Unrank) (ρ : ℕ) (i : Fin 64) : ℝ := if i ∈ U.ones ρ then 1 else 2

theorem mask0_cast_aux (U : L0Unrank) (ρ σ : ℕ) (i : Fin 64) :
    (((if i ∈ U.ones ρ then signedMask (U.ones ρ ∪ U.twos ρ) σ i
      else if i ∈ U.twos ρ then 2 * signedMask (U.ones ρ ∪ U.twos ρ) σ i else 0 : ℤ)) : ℝ) =
      ((signedMask (U.ones ρ ∪ U.twos ρ) σ i : ℤ) : ℝ) * w0 U ρ i := by
  unfold w0
  by_cases h1 : i ∈ U.ones ρ
  · simp only [h1, ↓reduceIte, mul_one]
  · by_cases h2 : i ∈ U.twos ρ
    · simp only [h1, h2, ↓reduceIte]
      push_cast
      ring
    · have h3 : signedMask (U.ones ρ ∪ U.twos ρ) σ i = 0 := by
        unfold signedMask
        simp only [mem_union, h1, h2, or_self, ↓reduceIte]
      simp only [h1, h2, ↓reduceIte, h3, Int.cast_zero, zero_mul]

theorem mask0_cast (U : L0Unrank) (cand : ℕ) (i : Fin 64) :
    ((mask0 U cand i : ℤ) : ℝ) =
      ((signedMask (U.ones (cand / 2 ^ 41) ∪ U.twos (cand / 2 ^ 41)) (cand % 2 ^ 41) i : ℤ) : ℝ) *
        w0 U (cand / 2 ^ 41) i :=
  mask0_cast_aux U _ _ i

/-- One L0 mask (L15, L17): 31 entries `±1` and 10 entries `±2` with fair signs, against cell
coefficients of square at most `M`. -/
theorem mask0_mgf (N : ℕ) (hN : N = 2 ^ 87 * 2 ^ 41) (U : L0Unrank) (t : Fin 64 → ℝ) {M : ℝ}
    (ht : ∀ i, t i ^ 2 ≤ M) (θ : ℝ) :
    uE (Fin N) (fun c => Real.exp (θ * ∑ i, ((mask0 U c.val i : ℤ) : ℝ) * t i)) ≤
      Real.exp (θ ^ 2 * (71 * M) / 2) := by
  refine uE_cand_le N 87 41 hN _
    (fun ρ σ => Real.exp (∑ i, ((signedMask (U.ones ρ ∪ U.twos ρ) σ i : ℤ) : ℝ) *
      (θ * (w0 U ρ i * t i)))) (fun c => ?_) fun ρ => ?_
  · rw [mul_sum]
    refine congrArg Real.exp (sum_congr rfl fun i _ => ?_)
    rw [mask0_cast]
    ring
  · refine signed_mgf _ 41 ?_ _ ?_
    · exact (card_union_le _ _).trans (by rw [U.card_ones, U.card_twos])
    · rw [sum_union (U.disj ρ)]
      have h1 : ∑ i ∈ U.ones ρ, (θ * (w0 U ρ i * t i)) ^ 2 ≤ ∑ _i ∈ U.ones ρ, θ ^ 2 * M := by
        refine sum_le_sum fun i hi => ?_
        simp only [w0, hi, ↓reduceIte, one_mul, mul_pow]
        exact mul_le_mul_of_nonneg_left (ht i) (sq_nonneg θ)
      have h2 : ∑ i ∈ U.twos ρ, (θ * (w0 U ρ i * t i)) ^ 2 ≤ ∑ _i ∈ U.twos ρ, θ ^ 2 * (4 * M) := by
        refine sum_le_sum fun i hi => ?_
        have hno : i ∉ U.ones ρ := fun h => (disjoint_left.mp (U.disj ρ) h) hi
        simp only [w0, hno, ↓reduceIte, mul_pow]
        have := mul_le_mul_of_nonneg_left (ht i) (sq_nonneg θ)
        nlinarith
      rw [sum_const, U.card_ones, nsmul_eq_mul] at h1
      rw [sum_const, U.card_twos, nsmul_eq_mul] at h2
      push_cast at h1 h2
      linarith

theorem card_colexSet_le (n m r : ℕ) : #(colexSet n m r) ≤ m := by
  unfold colexSet
  split_ifs with h
  · have hmem := orderEmbOfFin_mem (colexSets n m) rfl ⟨r, h⟩
    obtain ⟨A, hA, hAe⟩ := mem_map.mp
      (show _ ∈ (powersetCard m (univ : Finset (Fin n))).map toColex.toEmbedding from hmem)
    rw [← hAe]
    exact (mem_powersetCard.mp hA).2.le
  · simp

/-- One L1 mask (L16, L17): at most 31 entries `±1` with fair signs. -/
theorem mask31_mgf (N : ℕ) (hN : N = 2 ^ 98 * 2 ^ 31) (t : Fin 128 → ℝ) {M : ℝ}
    (ht : ∀ i, t i ^ 2 ≤ M) (θ : ℝ) :
    uE (Fin N) (fun c => Real.exp (θ * ∑ i, ((mask31 c.val i : ℤ) : ℝ) * t i)) ≤
      Real.exp (θ ^ 2 * (31 * M) / 2) := by
  have hM : 0 ≤ M := (sq_nonneg _).trans (ht ⟨0, by norm_num⟩)
  refine uE_cand_le N 98 31 hN _
    (fun ρ σ => Real.exp (∑ i, ((signedMask (colexSet 128 31 ρ) σ i : ℤ) : ℝ) * (θ * t i)))
    (fun c => ?_) fun ρ => ?_
  · rw [mul_sum]
    refine congrArg Real.exp (sum_congr rfl fun i _ => ?_)
    rw [mask31]
    ring
  · refine signed_mgf _ 31 (card_colexSet_le _ _ _) _ ?_
    have h1 : ∑ i ∈ colexSet 128 31 ρ, (θ * t i) ^ 2 ≤ ∑ _i ∈ colexSet 128 31 ρ, θ ^ 2 * M := by
      refine sum_le_sum fun i _ => ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (ht i) (sq_nonneg θ)
    rw [sum_const, nsmul_eq_mul] at h1
    have h2 : (#(colexSet 128 31 ρ) : ℝ) ≤ 31 := by exact_mod_cast card_colexSet_le 128 31 ρ
    have h3 : 0 ≤ θ ^ 2 * M := mul_nonneg (sq_nonneg θ) hM
    exact h1.trans ((mul_le_mul_of_nonneg_right h2 h3).trans (le_of_eq (by ring)))

/-- The L0 cell digits `val − 64`. -/
def dig0 (s : S0) (r : Fin 1024) (p : Fin 2560) (j : Fin 2048) : ℤ := ((s r p j).val : ℤ) - 64

/-- The L1 cell digits `val − 4`. -/
def dig1 (s : S1) (r : Fin 110) (p : Fin 256) (j : Fin 2048) : ℤ := ((s r p j).val : ℤ) - 4

theorem dig0_sq (s : S0) (r : Fin 1024) (p : Fin 2560) (j : Fin 2048) : dig0 s r p j ^ 2 ≤ 4096 := by
  have := (s r p j).isLt
  unfold dig0
  nlinarith

theorem dig1_sq (s : S1) (r : Fin 110) (p : Fin 256) (j : Fin 2048) : dig1 s r p j ^ 2 ≤ 16 := by
  have := (s r p j).isLt
  unfold dig1
  nlinarith

/-- The contribution of block `r` to coordinate `(p, k)` of the L0 response. -/
def X0 (U : L0Unrank) (s : S0) (p : Fin 2560) (k : Fin 2048) (r : Fin 1024) (c : Fin (2 ^ 128)) :
    ℝ :=
  ∑ i : Fin 64, ((mask0 U c.val i : ℤ) : ℝ) *
    ((tw (dig0 s r p) k ⟨i.val * 32, by have := i.isLt; omega⟩ : ℤ) : ℝ)

/-- The contribution of block `r` to coordinate `(p, k)` of the L1 response. -/
def X1 (s : S1) (p : Fin 256) (k : Fin 2048) (r : Fin 110) (c : Fin (2 ^ 129)) : ℝ :=
  ∑ i : Fin 128, ((mask31 c.val i : ℤ) : ℝ) *
    ((tw (dig1 s r p) k ⟨i.val * 16, by have := i.isLt; omega⟩ : ℤ) : ℝ)

theorem X0_mgf (U : L0Unrank) (s : S0) (p : Fin 2560) (k : Fin 2048) (r : Fin 1024) (θ : ℝ) :
    uE (Fin (2 ^ 128)) (fun c => Real.exp (θ * X0 U s p k r c)) ≤
      Real.exp (θ ^ 2 * (71 * 4096) / 2) :=
  mask0_mgf (2 ^ 128) (by norm_num) U
    (fun i => ((tw (dig0 s r p) k ⟨i.val * 32, by have := i.isLt; omega⟩ : ℤ) : ℝ))
    (fun i => by exact_mod_cast tw_sq_le (dig0 s r p) k _ (dig0_sq s r p)) θ

theorem X1_mgf (s : S1) (p : Fin 256) (k : Fin 2048) (r : Fin 110) (θ : ℝ) :
    uE (Fin (2 ^ 129)) (fun c => Real.exp (θ * X1 s p k r c)) ≤
      Real.exp (θ ^ 2 * (31 * 16) / 2) :=
  mask31_mgf (2 ^ 129) (by norm_num)
    (fun i => ((tw (dig1 s r p) k ⟨i.val * 16, by have := i.isLt; omega⟩ : ℤ) : ℝ))
    (fun i => by exact_mod_cast tw_sq_le (dig1 s r p) k _ (dig1_sq s r p)) θ

/-- **ρ_0 before the numerics.** -/
theorem row0_exp (U : L0Unrank) (s : S0) :
    uPr (At 0) (fun a => ¬ ok0 U s a) ≤
      5242880 * (Real.exp (-(112348 ^ 2 / (2 * (1024 * (71 * 4096)) : ℚ) : ℚ)) +
        Real.exp (-(149797 ^ 2 / (2 * (1024 * (71 * 4096)) : ℚ) : ℚ))) := by
  have h := hoeffding_rows (R := 1024) (P := 2560) (d := 2048) (by norm_num)
    (α := Fin (2 ^ 128)) (fun a => z0 U s a) (X0 U s)
    (fun a p k => by
      unfold z0 X0
      push_cast
      refine sum_congr rfl fun r _ => ?_
      rw [negMul_embed 64 32 (by norm_num) (by norm_num)]
      push_cast
      rfl)
    (v := 71 * 4096) (by norm_num) (X0_mgf U s)
    (-149796) 112347 (by norm_num) (by norm_num)
  refine h.trans (le_of_eq ?_)
  push_cast
  norm_num

/-- **ρ_1 before the numerics.** -/
theorem row1_exp (s : S1) :
    uPr (At 1) (fun a => ¬ ok1 s a) ≤
      524288 * (Real.exp (-(1912 ^ 2 / (2 * (110 * (31 * 16)) : ℚ) : ℚ)) +
        Real.exp (-(2185 ^ 2 / (2 * (110 * (31 * 16)) : ℚ) : ℚ))) := by
  have h := hoeffding_rows (R := 110) (P := 256) (d := 2048) (by norm_num)
    (α := Fin (2 ^ 129)) (fun a => z1 s a) (X1 s)
    (fun a p k => by
      unfold z1 X1
      push_cast
      refine sum_congr rfl fun r _ => ?_
      rw [negMul_embed 128 16 (by norm_num) (by norm_num)]
      push_cast
      rfl)
    (v := 31 * 16) (by norm_num) (X1_mgf s)
    (-2184) 1911 (by norm_num) (by norm_num)
  refine h.trans (le_of_eq ?_)
  push_cast
  norm_num

/-- **Row ρ_0** (`completeness-final.md` Section 7, `carry/argument.md` line 37). -/
theorem row0 : Row0 0.003279282600 := by
  intro U s
  refine (row0_exp U s).trans ?_
  have h1 := exp_neg_le (x := 112348 ^ 2 / (2 * (1024 * (71 * 4096)))) (by norm_num)
  have h2 := exp_neg_le (x := 149797 ^ 2 / (2 * (1024 * (71 * 4096)))) (by norm_num)
  have hc : ((5242880 * (1 / expLo (112348 ^ 2 / (2 * (1024 * (71 * 4096)))) +
      1 / expLo (149797 ^ 2 / (2 * (1024 * (71 * 4096))))) : ℚ) : ℝ) ≤
      ((3279282600 / 10 ^ 12 : ℚ) : ℝ) := by exact_mod_cast cert0
  push_cast at h1 h2 hc ⊢
  norm_num at h1 h2 hc ⊢
  linarith

/-- **Row ρ_1**. -/
theorem row1 : Row1 0.000000001500 := by
  intro s
  refine (row1_exp s).trans ?_
  have h1 := exp_neg_le (x := 1912 ^ 2 / (2 * (110 * (31 * 16)))) (by norm_num)
  have h2 := exp_neg_le (x := 2185 ^ 2 / (2 * (110 * (31 * 16)))) (by norm_num)
  have hc : ((524288 * (1 / expLo (1912 ^ 2 / (2 * (110 * (31 * 16)))) +
      1 / expLo (2185 ^ 2 / (2 * (110 * (31 * 16))))) : ℚ) : ℝ) ≤
      ((1500 / 10 ^ 12 : ℚ) : ℝ) := by exact_mod_cast cert1
  push_cast at h1 h2 hc ⊢
  norm_num at h1 h2 hc ⊢
  linarith

end Hoeffding

end EarlyRows
