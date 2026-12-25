namespace EarlyRows

open AkitaOffset AkitaOffset.C1

/-! ### The uniform mean -/

section Mean

/-- The mean of `f` under the uniform law on a finite type. -/
def uE (α : Type) [Fintype α] (f : α → ℝ) : ℝ := (∑ a, f a) / Fintype.card α

variable {α β : Type} [Fintype α] [Fintype β]

theorem uPr_eq (A : α → Prop) : uPr α A = (#(univ.filter A) : ℝ) / Fintype.card α := rfl

theorem uPr_mono {A B : α → Prop} (h : ∀ a, A a → B a) : uPr α A ≤ uPr α B := by
  rw [uPr_eq, uPr_eq]
  have hc : #(univ.filter A) ≤ #(univ.filter B) :=
    card_le_card fun a ha => by
      simp only [mem_filter, mem_univ, true_and] at ha ⊢
      exact h a ha
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)

/-- The union bound. -/
theorem uPr_exists_le {ι : Type} [Fintype ι] (A : ι → α → Prop) :
    uPr α (fun a => ∃ i, A i a) ≤ ∑ i, uPr α (A i) := by
  simp only [uPr_eq]
  rw [← sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← Nat.cast_sum, Nat.cast_le]
  refine (card_le_card fun a ha => ?_).trans card_biUnion_le
  simp only [mem_filter, mem_univ, true_and, mem_biUnion] at ha ⊢
  exact ha

/-- Markov's inequality for an indicator. -/
theorem uPr_le_uE {A : α → Prop} {f : α → ℝ} (h0 : ∀ a, 0 ≤ f a) (h1 : ∀ a, A a → 1 ≤ f a) :
    uPr α A ≤ uE α f := by
  rw [uPr_eq, uE]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  calc (#(univ.filter A) : ℝ) = ∑ _a ∈ univ.filter A, (1 : ℝ) := by simp
    _ ≤ ∑ a ∈ univ.filter A, f a := sum_le_sum fun a ha => h1 a (mem_filter.mp ha).2
    _ ≤ ∑ a, f a := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => h0 a

theorem uE_mono {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : uE α f ≤ uE α g :=
  div_le_div_of_nonneg_right (sum_le_sum fun a _ => h a) (Nat.cast_nonneg _)

theorem uE_const [Nonempty α] (c : ℝ) : uE α (fun _ => c) = c := by
  unfold uE
  rw [sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_ne_zero)

theorem uE_const_mul (c : ℝ) (f : α → ℝ) : uE α (fun a => c * f a) = c * uE α f := by
  unfold uE
  rw [← mul_sum, mul_div_assoc]

theorem uE_prod (f : α → ℝ) (g : β → ℝ) :
    uE (α × β) (fun p => f p.1 * g p.2) = uE α f * uE β g := by
  unfold uE
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, div_mul_div_comm, sum_mul_sum]

theorem uE_pi {ι : Type} [Fintype ι] [DecidableEq ι] (g : ι → α → ℝ) :
    uE (ι → α) (fun a => ∏ i, g i (a i)) = ∏ i, uE α (g i) := by
  unfold uE
  have h := prod_univ_sum (fun _ : ι => (univ : Finset α)) (fun i c => g i c)
  rw [Fintype.piFinset_univ] at h
  rw [← h, prod_div_distrib, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]

theorem uE_eval {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty α] (i : ι) (g : α → ℝ) :
    uE (ι → α) (fun a => g (a i)) = uE α g := by
  have h := uE_pi (α := α) fun j : ι => if j = i then g else fun _ => 1
  have h1 : ∀ a : ι → α, ∏ j, (if j = i then g else fun _ => 1) (a j) = g (a i) := by
    intro a
    rw [prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  simp only [h1] at h
  rw [h, prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj, uE_const]
  · simp

theorem uE_fin (n : ℕ) (f : ℕ → ℝ) :
    uE (Fin n) (fun c => f c.val) = (∑ x ∈ range n, f x) / n := by
  unfold uE
  rw [Fin.sum_univ_eq_sum_range, Fintype.card_fin]

theorem sum_range_mul (a b : ℕ) (F : ℕ → ℝ) :
    ∑ x ∈ range (a * b), F x = ∑ ρ ∈ range a, ∑ σ ∈ range b, F (ρ * b + σ) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

/-- A uniform candidate is a uniform rank and independent uniform sign bits. -/
theorem uE_cand (N w m : ℕ) (hN : N = 2 ^ w * 2 ^ m) (G : ℕ → ℕ → ℝ) :
    uE (Fin N) (fun c => G (c.val / 2 ^ m) (c.val % 2 ^ m)) =
      (∑ ρ ∈ range (2 ^ w), (∑ σ ∈ range (2 ^ m), G ρ σ) / 2 ^ m) / 2 ^ w := by
  subst hN
  rw [uE_fin (2 ^ w * 2 ^ m) fun x => G (x / 2 ^ m) (x % 2 ^ m), sum_range_mul, ← sum_div]
  push_cast
  rw [div_div, mul_comm ((2 : ℝ) ^ m)]
  congr 1
  refine sum_congr rfl fun ρ _ => sum_congr rfl fun σ hσ => ?_
  have hσ' := mem_range.mp hσ
  have h2 : 0 < 2 ^ m := Nat.two_pow_pos m
  rw [show ρ * 2 ^ m + σ = σ + 2 ^ m * ρ by ring, Nat.add_mul_div_left _ _ h2,
    Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hσ', Nat.mod_eq_of_lt hσ', zero_add]

/-- `uE_cand` for a function given pointwise. -/
theorem uE_cand_eq (N w m : ℕ) (hN : N = 2 ^ w * 2 ^ m) (f : Fin N → ℝ) (G : ℕ → ℕ → ℝ)
    (hf : ∀ c : Fin N, f c = G (c.val / 2 ^ m) (c.val % 2 ^ m)) :
    uE (Fin N) f = (∑ ρ ∈ range (2 ^ w), (∑ σ ∈ range (2 ^ m), G ρ σ) / 2 ^ m) / 2 ^ w := by
  rw [← uE_cand N w m hN G]
  exact congrArg (uE (Fin N)) (funext hf)

/-- A bound for every rank bounds the mean over the candidates. -/
theorem uE_cand_le (N w m : ℕ) (hN : N = 2 ^ w * 2 ^ m) (f : Fin N → ℝ) (G : ℕ → ℕ → ℝ)
    (hf : ∀ c : Fin N, f c = G (c.val / 2 ^ m) (c.val % 2 ^ m)) {K : ℝ}
    (hK : ∀ ρ, (∑ σ ∈ range (2 ^ m), G ρ σ) / 2 ^ m ≤ K) : uE (Fin N) f ≤ K := by
  rw [uE_cand_eq N w m hN f G hf]
  refine (div_le_div_of_nonneg_right (sum_le_sum fun ρ _ => hK ρ) (by positivity)).trans
    (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]
  push_cast
  exact mul_div_cancel_left₀ _ (by positivity)

end Mean

/-! ### Fair sign bits -/

section Bits

/-- The sign that bit `t` of `σ` codes. -/
def sb (σ t : ℕ) : ℝ := if σ.testBit t then -1 else 1

theorem sum_bits (m : ℕ) (β : ℕ → ℝ) :
    ∑ σ ∈ range (2 ^ m), Real.exp (∑ t ∈ range m, sb σ t * β t) =
      2 ^ m * ∏ t ∈ range m, Real.cosh (β t) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_two, sum_range_add]
    have h1 : ∀ σ ∈ range (2 ^ m), Real.exp (∑ t ∈ range (m + 1), sb σ t * β t) =
        Real.exp (∑ t ∈ range m, sb σ t * β t) * Real.exp (β m) := by
      intro σ hσ
      rw [sum_range_succ, Real.exp_add]
      have : σ.testBit m = false := Nat.testBit_lt_two_pow (mem_range.mp hσ)
      simp [sb, this]
    have h2 : ∀ σ ∈ range (2 ^ m), Real.exp (∑ t ∈ range (m + 1), sb (2 ^ m + σ) t * β t) =
        Real.exp (∑ t ∈ range m, sb σ t * β t) * Real.exp (-β m) := by
      intro σ hσ
      rw [sum_range_succ, Real.exp_add]
      have h3 : σ.testBit m = false := Nat.testBit_lt_two_pow (mem_range.mp hσ)
      have h4 : (2 ^ m + σ).testBit m = true := by
        rw [Nat.testBit_two_pow_add_eq, h3]
        rfl
      have h5 : ∑ t ∈ range m, sb (2 ^ m + σ) t * β t = ∑ t ∈ range m, sb σ t * β t :=
        sum_congr rfl fun t ht => by
          simp only [sb, Nat.testBit_two_pow_add_gt (mem_range.mp ht)]
      rw [h5]
      simp [sb, h4]
    rw [sum_congr rfl h1, sum_congr rfl h2, ← sum_mul, ← sum_mul, ← mul_add, ih, prod_range_succ,
      Real.cosh_eq]
    ring

variable {n : ℕ}

/-- The index of the sign bit of position `i` of a signed set. -/
def idx (S : Finset (Fin n)) (i : Fin n) : ℕ := #(S.filter (· < i))

theorem idx_lt_idx {S : Finset (Fin n)} {i j : Fin n} (hi : i ∈ S) (hij : i < j) :
    idx S i < idx S j := by
  refine card_lt_card ⟨fun x hx => ?_, fun h => ?_⟩
  · simp only [mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans hij⟩
  · have := h (mem_filter.mpr ⟨hi, hij⟩)
    exact lt_irrefl _ (mem_filter.mp this).2

theorem idx_lt_card {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) : idx S i < #S :=
  card_lt_card ⟨filter_subset _ _, fun h => lt_irrefl _ (mem_filter.mp (h hi)).2⟩

theorem idx_inj {S : Finset (Fin n)} {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S)
    (h : idx S i = idx S j) : i = j := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd h (idx_lt_idx hi hlt).ne
  · exact heq
  · exact absurd h (idx_lt_idx hj hgt).ne'

theorem signedMask_cast (S : Finset (Fin n)) (σ : ℕ) (i : Fin n) :
    ((signedMask S σ i : ℤ) : ℝ) = if i ∈ S then sb σ (idx S i) else 0 := by
  unfold signedMask sb idx
  split_ifs <;> simp

/-- The moment generating function of a signed set with fair sign bits. -/
theorem sign_avg (S : Finset (Fin n)) (m : ℕ) (hS : #S ≤ m) (b : Fin n → ℝ) :
    (∑ σ ∈ range (2 ^ m), Real.exp (∑ i, ((signedMask S σ i : ℤ) : ℝ) * b i)) / 2 ^ m =
      ∏ i ∈ S, Real.cosh (b i) := by
  set β : ℕ → ℝ := fun t => ∑ i ∈ S.filter (fun i => idx S i = t), b i with hβ
  have hmaps : ∀ i ∈ S, idx S i ∈ range m := fun i hi =>
    mem_range.mpr ((idx_lt_card hi).trans_le hS)
  have h1 : ∀ σ : ℕ, ∑ i, ((signedMask S σ i : ℤ) : ℝ) * b i = ∑ t ∈ range m, sb σ t * β t := by
    intro σ
    simp_rw [signedMask_cast, ite_mul, zero_mul]
    rw [sum_ite_mem, univ_inter, ← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun t _ => ?_
    rw [hβ, mul_sum]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  simp_rw [h1]
  rw [sum_bits, mul_div_cancel_left₀ _ (by positivity), ← prod_fiberwise_of_maps_to hmaps]
  refine prod_congr rfl fun t _ => ?_
  rcases (S.filter fun i => idx S i = t).eq_empty_or_nonempty with he | ⟨i, hi⟩
  · simp [hβ, he]
  · have hsing : (S.filter fun i => idx S i = t) = {i} := by
      refine eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj => ?_⟩
      have hi' := mem_filter.mp hi
      have hj' := mem_filter.mp hj
      exact idx_inj hj'.1 hi'.1 (hj'.2.trans hi'.2.symm)
    simp [hβ, hsing]

theorem prod_cosh_le_exp {ι : Type} (S : Finset ι) (y : ι → ℝ) :
    ∏ i ∈ S, Real.cosh (y i) ≤ Real.exp ((∑ i ∈ S, y i ^ 2) / 2) := by
  rw [sum_div, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ => (Real.cosh_pos _).le) fun i _ => Real.cosh_le_exp_half_sq _

end Bits

/-! ### The negacyclic product -/

section Nega

variable {d : ℕ}

/-- The cell `s` as the challenge sees it at coefficient `k` of the product: the coefficient of
`c i` in `negMul c s k`. -/
def tw (s : Fin d → ℤ) (k i : Fin d) : ℤ :=
  ∑ j : Fin d, if (i.val + j.val) % d = k.val then (if i.val + j.val < d then s j else -s j)
    else 0

theorem negMul_eq (c s : Fin d → ℤ) (k : Fin d) : negMul c s k = ∑ i, c i * tw s k i := by
  unfold negMul tw
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-- The position that meets `i` at coefficient `k`. -/
def flip (k i : Fin d) : Fin d :=
  ⟨if i.val ≤ k.val then k.val - i.val else k.val + d - i.val, by
    have := i.isLt
    have := k.isLt
    split_ifs <;> omega⟩

theorem mod_two {x d : ℕ} (hx : x < 2 * d) : x % d = if x < d then x else x - d := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (not_lt.mp h)]
    exact Nat.mod_eq_of_lt (by omega)

theorem tw_eq (s : Fin d → ℤ) (k i : Fin d) :
    tw s k i = if i ≤ k then s (flip k i) else -s (flip k i) := by
  have hi := i.isLt
  have hk := k.isLt
  unfold tw
  rw [sum_eq_single (flip k i)]
  · have hf := (flip k i).isLt
    have hv : (flip k i).val = if i.val ≤ k.val then k.val - i.val else k.val + d - i.val := rfl
    have hm := mod_two (x := i.val + (flip k i).val) (d := d) (by omega)
    by_cases hik : i ≤ k
    · have hik' : i.val ≤ k.val := hik
      simp only [hik', ↓reduceIte] at hv
      have h2 : i.val + (flip k i).val < d := by omega
      have h1 : (i.val + (flip k i).val) % d = k.val := by
        rw [hm]
        simp only [h2, ↓reduceIte]
        omega
      simp only [h1, h2, hik, ↓reduceIte]
    · have hik' : ¬ i.val ≤ k.val := hik
      simp only [hik', ↓reduceIte] at hv
      have h2 : ¬ i.val + (flip k i).val < d := by omega
      have h1 : (i.val + (flip k i).val) % d = k.val := by
        rw [hm]
        simp only [h2, ↓reduceIte]
        omega
      simp only [h1, h2, hik, ↓reduceIte]
  · intro j _ hj
    have hjl := j.isLt
    have hm := mod_two (x := i.val + j.val) (d := d) (by omega)
    have hne : ¬ (i.val + j.val) % d = k.val := by
      intro h
      apply hj
      apply Fin.ext
      simp only [flip]
      split_ifs at hm ⊢ <;> omega
    simp only [hne, ↓reduceIte]
  · simp

theorem flip_flip (k i : Fin d) : flip k (flip k i) = i := by
  have hi := i.isLt
  have hk := k.isLt
  apply Fin.ext
  simp only [flip]
  split_ifs <;> omega

/-- `flip k` as a permutation. -/
def flipEquiv (k : Fin d) : Fin d ≃ Fin d := ⟨flip k, flip k, flip_flip k, flip_flip k⟩

theorem sum_tw (s : Fin d → ℤ) (k : Fin d) (g : ℤ → ℝ) (hg : ∀ x, g (-x) = g x) :
    ∑ i, g (tw s k i) = ∑ j, g (s j) := by
  rw [← Equiv.sum_comp (flipEquiv k) fun j => g (s j)]
  refine sum_congr rfl fun i _ => ?_
  rw [tw_eq]
  split_ifs
  · rfl
  · rw [hg]
    rfl

theorem tw_sq_le (s : Fin d → ℤ) (k i : Fin d) {M : ℤ} (hs : ∀ j, s j ^ 2 ≤ M) :
    tw s k i ^ 2 ≤ M := by
  rw [tw_eq]
  split_ifs
  · exact hs _
  · rw [neg_sq]
    exact hs _

/-- The product with an embedded challenge reads one cell coefficient per challenge
coefficient. -/
theorem negMul_embed (m stride : ℕ) (hd : m * stride = d) (hs : 0 < stride) (a : Fin m → ℤ)
    (s : Fin d → ℤ) (k : Fin d) :
    negMul (embed m stride d a) s k =
      ∑ i : Fin m, a i * tw s k ⟨i.val * stride, by
        have := i.isLt
        calc i.val * stride < m * stride := Nat.mul_lt_mul_of_pos_right this hs
          _ = d := hd⟩ := by
  rw [negMul_eq]
  let emb : Fin m ↪ Fin d :=
    ⟨fun i => ⟨i.val * stride, by
        have := i.isLt
        calc i.val * stride < m * stride := Nat.mul_lt_mul_of_pos_right this hs
          _ = d := hd⟩,
      fun i j h => Fin.ext (Nat.eq_of_mul_eq_mul_right hs (Fin.mk.inj h))⟩
  have hval : ∀ i : Fin m, embed m stride d a (emb i) = a i := by
    intro i
    unfold embed
    have hc : (emb i).val % stride = 0 ∧ (emb i).val / stride < m :=
      ⟨Nat.mul_mod_left _ _, by
        show i.val * stride / stride < m
        rw [Nat.mul_div_cancel _ hs]
        exact i.isLt⟩
    rw [dite_eq_left_of_eq_true (eq_true hc)]
    congr 1
    apply Fin.ext
    show i.val * stride / stride = i.val
    exact Nat.mul_div_cancel _ hs
  have h1 : ∑ i : Fin m, a i * tw s k (emb i) =
      ∑ x ∈ univ.map emb, embed m stride d a x * tw s k x := by
    rw [sum_map]
    exact sum_congr rfl fun i _ => by rw [hval]
  show _ = ∑ i : Fin m, a i * tw s k (emb i)
  rw [h1]
  symm
  refine sum_subset (subset_univ _) fun x _ hx => ?_
  have h0 : embed m stride d a x = 0 := by
    unfold embed
    have hn : ¬ (x.val % stride = 0 ∧ x.val / stride < m) := by
      rintro ⟨h2, h3⟩
      apply hx
      rw [mem_map]
      refine ⟨⟨x.val / stride, h3⟩, mem_univ _, ?_⟩
      apply Fin.ext
      show x.val / stride * stride = x.val
      exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h2)
    rw [dite_eq_right_of_eq_false (eq_false hn)]
  rw [h0, zero_mul]

end Nega

end EarlyRows
