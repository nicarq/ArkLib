namespace FieldDigits

open OffsetDigit AkitaOffset AkitaOffset.C1 Chain

/-! ### Prefix sums of products of digit weights -/

section DP

variable {R : Type*} [CommSemiring R]

/-- `∑ k < n, f k`, by structural recursion. -/
def psum (f : ℕ → R) : ℕ → R
  | 0 => 0
  | n + 1 => psum f n + f n

theorem psum_eq (f : ℕ → R) (n : ℕ) : psum f n = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp [psum]
  | succ n ih => rw [psum, ih, sum_range_succ]

/-- The weight of `n` under level weights `w`: the product over the `L` lowest base-`b` digits. -/
def wt (b : ℕ) (w : ℕ → ℕ → R) (L n : ℕ) : R := ∏ i ∈ range L, w i (n / b ^ i % b)

/-- The total weight of a full block of `b ^ L` consecutive integers. -/
def full (b : ℕ) (w : ℕ → ℕ → R) : ℕ → R
  | 0 => 1
  | L + 1 => psum (w L) b * full b w L

/-- The total weight of `[0, N)` for `N ≤ b ^ L`, by recursion on the leading digit of `N`. -/
def pre (b : ℕ) (w : ℕ → ℕ → R) : ℕ → ℕ → R
  | 0, N => N
  | L + 1, N =>
    psum (w L) (N / b ^ L) * full b w L + w L (N / b ^ L) * pre b w L (N % b ^ L)

theorem sum_range_blocks {M : Type*} [AddCommMonoid M] (G : ℕ → M) (B t r : ℕ) :
    ∑ n ∈ range (B * t + r), G n
      = ∑ τ ∈ range t, ∑ m ∈ range B, G (B * τ + m) + ∑ m ∈ range r, G (B * t + m) := by
  rw [sum_range_add]
  congr 1
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

variable {b : ℕ} (w : ℕ → ℕ → R)

theorem wt_block (hb : 0 < b) (L τ m : ℕ) (hτ : τ < b) (hm : m < b ^ L) :
    wt b w (L + 1) (b ^ L * τ + m) = wt b w L m * w L τ := by
  unfold wt
  rw [prod_range_succ]
  congr 1
  · refine prod_congr rfl fun i hi => ?_
    have hi' := mem_range.1 hi
    obtain ⟨c, hc⟩ : ∃ c, b ^ L = b ^ i * (b * c) :=
      ⟨b ^ (L - i - 1), by rw [← pow_succ', ← pow_add]; congr 1; omega⟩
    rw [hc, mul_assoc, Nat.mul_add_div (pow_pos hb i), mul_assoc, Nat.mul_add_mod]
  · rw [Nat.mul_add_div (pow_pos hb L), Nat.div_eq_of_lt hm, add_zero, Nat.mod_eq_of_lt hτ]

theorem full_eq (hb : 0 < b) : ∀ L, ∑ n ∈ range (b ^ L), wt b w L n = full b w L
  | 0 => by simp [wt, full]
  | L + 1 => by
    have h := sum_range_blocks (wt b w (L + 1)) (b ^ L) b 0
    simp only [add_zero, range_zero, sum_empty] at h
    rw [pow_succ, h, sum_congr rfl fun τ hτ => sum_congr rfl fun m hm =>
      wt_block w hb L τ m (mem_range.1 hτ) (mem_range.1 hm)]
    simp only [← sum_mul, ← mul_sum]
    rw [full_eq hb L, full, psum_eq, mul_comm]

theorem pre_zero : ∀ L, pre b w L 0 = 0
  | 0 => by simp [pre]
  | L + 1 => by simp [pre, psum, pre_zero L]

theorem pre_step (hb : 0 < b) (L t r : ℕ) (ht : t ≤ b) (hr : r < b ^ L) (htr : r = 0 ∨ t < b)
    (ih : ∑ n ∈ range r, wt b w L n = pre b w L r) :
    ∑ n ∈ range (b ^ L * t + r), wt b w (L + 1) n
      = psum (w L) t * full b w L + w L t * pre b w L r := by
  rw [sum_range_blocks]
  congr 1
  · rw [sum_congr rfl fun τ hτ => sum_congr rfl fun m hm =>
      wt_block w hb L τ m (lt_of_lt_of_le (mem_range.1 hτ) ht) (mem_range.1 hm)]
    simp only [← sum_mul, ← mul_sum]
    rw [full_eq w hb L, psum_eq, mul_comm]
  · rcases htr with h | h
    · subst h
      simp [pre_zero]
    · rw [sum_congr rfl fun m hm => wt_block w hb L t m h (lt_trans (mem_range.1 hm) hr),
        ← sum_mul, ih, mul_comm]

/-- **The prefix recursion is the prefix sum.** -/
theorem pre_eq (hb : 0 < b) : ∀ L N, N ≤ b ^ L → ∑ n ∈ range N, wt b w L n = pre b w L N
  | 0, N, _ => by simp [wt, pre]
  | L + 1, N, hN => by
    have hB := pow_pos hb L
    rw [pow_succ] at hN
    have htr : N % b ^ L = 0 ∨ N / b ^ L < b := by
      rcases Nat.lt_or_ge (N / b ^ L) b with h | h
      · exact Or.inr h
      · have h1 := Nat.div_add_mod N (b ^ L)
        have h2 : b ^ L * b ≤ b ^ L * (N / b ^ L) := Nat.mul_le_mul_left _ h
        exact Or.inl (Nat.eq_zero_of_le_zero (by linarith))
    have h := pre_step w hb L (N / b ^ L) (N % b ^ L) (Nat.div_le_of_le_mul hN)
      (Nat.mod_lt _ hB) htr (pre_eq hb L _ (Nat.mod_lt _ hB).le)
    rw [Nat.div_add_mod] at h
    rw [pre]
    exact h

end DP

/-- The total weight of an interval `[A, E)` below `b ^ L`. -/
theorem sum_Ico_wt {R : Type*} [CommRing R] {b : ℕ} (hb : 0 < b) (w : ℕ → ℕ → R) (L A E : ℕ)
    (hAE : A ≤ E) (hE : E ≤ b ^ L) :
    ∑ n ∈ Ico A E, wt b w L n = pre b w L E - pre b w L A := by
  rw [sum_Ico_eq_sub _ hAE, pre_eq w hb L E hE, pre_eq w hb L A (hAE.trans hE)]

/-- An integer below `b ^ δ` is determined by its `δ` lowest digits. -/
theorem eq_of_digits_eq {b : ℕ} (hb : 0 < b) :
    ∀ δ n m, n < b ^ δ → m < b ^ δ → (∀ i < δ, n / b ^ i % b = m / b ^ i % b) → n = m
  | 0, n, m, hn, hm, _ => by
    simp only [pow_zero, Nat.lt_one_iff] at hn hm
    rw [hn, hm]
  | δ + 1, n, m, hn, hm, h => by
    have h0 := h 0 (Nat.succ_pos δ)
    simp only [pow_zero, Nat.div_one] at h0
    have hd : n / b = m / b := by
      refine eq_of_digits_eq hb δ _ _ (Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hn))
        (Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hm)) fun i hi => ?_
      have := h (i + 1) (Nat.succ_lt_succ hi)
      rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
    rw [← Nat.div_add_mod n b, ← Nat.div_add_mod m b, hd, h0]

/-! ### Balanced digits are shifted base-`b` digits -/

theorem top_eq {b : ℕ} (hb : 0 < b) (x : ℤ) : top b x = (x + half b) / b := by
  unfold top lowDigit
  have h : x - ((x + half b) % b - half b) = (b : ℤ) * ((x + half b) / b) := by
    rw [Int.emod_def]
    ring
  rw [h, Int.mul_ediv_cancel_left _ (by exact_mod_cast hb.ne')]

theorem iter_top {b : ℕ} (hb : 0 < b) (x : ℤ) :
    ∀ i, (top b)^[i] x = (x + half b * ∑ k ∈ range i, (b : ℤ) ^ k) / (b : ℤ) ^ i
  | 0 => by simp
  | i + 1 => by
    rw [Function.iterate_succ_apply', iter_top hb x i, top_eq hb, sum_range_succ, pow_succ,
      ← Int.ediv_ediv_of_nonneg (pow_nonneg (Int.natCast_nonneg b) i)]
    congr 1
    rw [mul_add, ← add_assoc,
      Int.add_mul_ediv_right _ _ (pow_ne_zero i (by exact_mod_cast hb.ne'))]

theorem geom_split (b : ℤ) (i m : ℕ) :
    ∑ k ∈ range (i + 1 + m), b ^ k
      = ∑ k ∈ range i, b ^ k + b ^ i + b ^ i * (b * ∑ k ∈ range m, b ^ k) := by
  rw [sum_range_add, sum_range_succ, mul_sum, mul_sum]
  congr 1
  exact sum_congr rfl fun k _ => by rw [pow_add, pow_succ]; ring

/-- **Digits.** If `n = x + h (1 + b + ⋯ + b^(δ−1))` lies in `[0, b^δ)`, digit `i` of the balanced
decomposition of `x` is the `i`-th base-`b` digit of `n` minus `h`, the top digit included. -/
theorem digit_nat {b δ : ℕ} (hb : 0 < b) (x : ℤ) (n : ℕ)
    (hn : (n : ℤ) = x + half b * ∑ k ∈ range δ, (b : ℤ) ^ k) (hlt : n < b ^ δ) (i : ℕ)
    (hi : i < δ) : digit b δ x i = ((n / b ^ i % b : ℕ) : ℤ) - half b := by
  have hb' : (b : ℤ) ≠ 0 := by exact_mod_cast hb.ne'
  have hbi : (b : ℤ) ^ i ≠ 0 := pow_ne_zero i hb'
  push_cast
  obtain ⟨m, rfl⟩ : ∃ m, δ = i + 1 + m := ⟨δ - (i + 1), by omega⟩
  rw [geom_split] at hn
  have hdiv : (n : ℤ) / (b : ℤ) ^ i
      = (x + half b * ∑ k ∈ range i, (b : ℤ) ^ k) / (b : ℤ) ^ i
        + (half b + (b : ℤ) * (half b * ∑ k ∈ range m, (b : ℤ) ^ k)) := by
    rw [hn, ← Int.add_mul_ediv_right _ _ hbi]
    congr 1
    ring
  unfold digit
  split_ifs with h
  · rw [lowDigit, iter_top hb, hdiv, ← add_assoc, Int.add_mul_emod_self_left]
  · have hm : m = 0 := by omega
    subst hm
    have h0 : 0 ≤ (n : ℤ) / (b : ℤ) ^ i := Int.ediv_nonneg (Int.natCast_nonneg n) (by positivity)
    have h1 : (n : ℤ) / (b : ℤ) ^ i < b := by
      have h2 : (n : ℤ) < (b : ℤ) ^ (i + 1 + 0) := by exact_mod_cast hlt
      rw [add_zero, pow_succ, mul_comm] at h2
      exact Int.ediv_lt_of_lt_mul (by positivity) h2
    rw [show i + 1 + 0 - 1 = i by omega, iter_top hb, Int.emod_eq_of_lt h0 h1, hdiv]
    simp

/-! ### The law of the representative -/

theorem sum_zmod {M : Type*} [AddCommMonoid M] (F : ℕ → M) :
    ∑ v : Zq, F v.val = ∑ k ∈ range q, F k := by
  refine sum_nbij' (fun v => v.val) (fun k => (k : Zq)) ?_ ?_ ?_ ?_ ?_
  · intro v _
    exact mem_range.2 (ZMod.val_lt v)
  · intro k _
    exact mem_univ _
  · intro v _
    exact ZMod.natCast_zmod_val v
  · intro k hk
    exact ZMod.val_natCast_of_lt (mem_range.1 hk)
  · intro v _
    rfl

theorem sum_rep {M : Type*} [AddCommMonoid M] (F : ℤ → M) (T s Q : ℕ) (hT : T < Q)
    (hs : Q ≤ s + T + 1) :
    ∑ k ∈ range Q, F (if (k : ℤ) ≤ T then (k : ℤ) else (k : ℤ) - Q)
      = ∑ n ∈ Ico (s + T + 1 - Q) (s + T + 1), F ((n : ℤ) - s) := by
  obtain ⟨d, rfl⟩ : ∃ d, Q = T + 1 + d := ⟨Q - (T + 1), by omega⟩
  obtain ⟨a, rfl⟩ : ∃ a, s = a + d := ⟨s - d, by omega⟩
  have hA : a + d + T + 1 - (T + 1 + d) = a := by omega
  have h1 : ∑ k ∈ range (T + 1),
      F (if (k : ℤ) ≤ T then (k : ℤ) else (k : ℤ) - ((T + 1 + d : ℕ) : ℤ))
      = ∑ n ∈ Ico (a + d) (a + d + T + 1), F ((n : ℤ) - ((a + d : ℕ) : ℤ)) := by
    rw [sum_Ico_eq_sum_range, show a + d + T + 1 - (a + d) = T + 1 by omega]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.1 hk
    rw [ite_eq_left (by omega)]
    congr 1
    push_cast
    ring
  have h2 : ∑ k ∈ range d, F (if ((T + 1 + k : ℕ) : ℤ) ≤ T then ((T + 1 + k : ℕ) : ℤ)
        else ((T + 1 + k : ℕ) : ℤ) - ((T + 1 + d : ℕ) : ℤ))
      = ∑ n ∈ Ico a (a + d), F ((n : ℤ) - ((a + d : ℕ) : ℤ)) := by
    rw [sum_Ico_eq_sum_range, show a + d - a = d by omega]
    refine sum_congr rfl fun k _ => ?_
    rw [ite_eq_right (by omega)]
    congr 1
    push_cast
    ring
  rw [hA, sum_range_add, h1, h2]
  exact (add_comm _ _).trans (sum_Ico_consecutive _ (by omega) (by omega))

theorem sum_fieldRep {M : Type*} [AddCommMonoid M] (b δ T s : ℕ)
    (hmin : min (∑ i ∈ range δ, (half b - 1) * (b : ℤ) ^ i) ((q / 2 : ℕ) : ℤ) = T) (hT : T < q)
    (hs : q ≤ s + T + 1) (F : ℤ → M) :
    ∑ v : Zq, F (fieldRep b δ v) = ∑ n ∈ Ico (s + T + 1 - q) (s + T + 1), F ((n : ℤ) - s) := by
  rw [← sum_rep F T s q hT hs,
    ← sum_zmod fun k => F (if (k : ℤ) ≤ T then (k : ℤ) else (k : ℤ) - q)]
  refine sum_congr rfl fun v _ => ?_
  unfold fieldRep
  rw [hmin]

theorem fieldRep_cast (b δ : ℕ) (v : Zq) : ((fieldRep b δ v : ℤ) : Zq) = v := by
  unfold fieldRep
  split_ifs <;> simp

/-- The facts about a digit layout that the laws use: `T` is the largest representative, `s` the
shift `h (1 + b + ⋯ + b^(δ−1))`, and the shifted representatives fill `[A, E)`, `E ≤ b^δ`. -/
structure Layout (b δ T s A E : ℕ) : Prop where
  hb : 0 < b
  hmin : min (∑ i ∈ range δ, (half b - 1) * (b : ℤ) ^ i) ((q / 2 : ℕ) : ℤ) = T
  hs : (s : ℤ) = half b * ∑ k ∈ range δ, (b : ℤ) ^ k
  hT : T < q
  hA : A + q = E
  hE : E = s + T + 1
  hlt : E ≤ b ^ δ

section Law

variable {b δ T s A E : ℕ} (g : Layout b δ T s A E)
include g

theorem Layout.sum_rep {M : Type*} [AddCommMonoid M] (F : ℤ → M) :
    ∑ v : Zq, F (fieldRep b δ v) = ∑ n ∈ Ico A E, F ((n : ℤ) - s) := by
  have hA : s + T + 1 - q = A := by have := g.hA; have := g.hE; omega
  rw [sum_fieldRep b δ T s g.hmin g.hT (by have := g.hA; have := g.hE; omega) F, hA, ← g.hE]

theorem Layout.digit_of_mem {n : ℕ} (hn : n < E) {i : ℕ} (hi : i < δ) :
    digit b δ ((n : ℤ) - s) i = ((n / b ^ i % b : ℕ) : ℤ) - half b :=
  digit_nat g.hb _ n (by rw [← g.hs]; ring) (lt_of_lt_of_le hn g.hlt) i hi

/-- Every representative is `n − s` for some `n` in `[A, E)`. -/
theorem Layout.rep_mem (v : Zq) : ∃ n, A ≤ n ∧ n < E ∧ fieldRep b δ v = (n : ℤ) - s := by
  have hA := g.hA
  have hE := g.hE
  have hT := g.hT
  have hv := ZMod.val_lt v
  unfold fieldRep
  rw [g.hmin]
  split_ifs with h
  · exact ⟨v.val + s, by omega, by omega, by push_cast; ring⟩
  · refine ⟨v.val + s - q, by omega, by omega, ?_⟩
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring

/-- **The exact law of the digit vector.** The digit vector of a uniform element of `Z_q` is the
vector of shifted base-`b` digits of an integer uniform on `[A, E)`. -/
theorem Layout.law {M : Type*} [AddCommMonoid M] (G : (Fin δ → ℤ) → M) :
    ∑ v : Zq, G (fun i => digit b δ (fieldRep b δ v) i)
      = ∑ n ∈ Ico A E, G (fun i => ((n / b ^ (i : ℕ) % b : ℕ) : ℤ) - half b) := by
  rw [g.sum_rep fun x => G fun i => digit b δ x i]
  refine sum_congr rfl fun n hn => ?_
  congr 1
  funext i
  exact g.digit_of_mem (mem_Ico.1 hn).2 i.2

/-- **Sums of products of digit functions** are differences of two prefix recursions. -/
theorem Layout.sum_prod {R : Type*} [CommRing R] (u : ℕ → ℤ → R) :
    ∑ v : Zq, ∏ i ∈ range δ, u i (digit b δ (fieldRep b δ v) i)
      = pre b (fun i e => u i ((e : ℤ) - half b)) δ E
        - pre b (fun i e => u i ((e : ℤ) - half b)) δ A := by
  rw [g.sum_rep fun x => ∏ i ∈ range δ, u i (digit b δ x i),
    ← sum_Ico_wt g.hb _ δ A E (by have := g.hA; omega) g.hlt]
  refine sum_congr rfl fun n hn => prod_congr rfl fun i hi => ?_
  rw [g.digit_of_mem (mem_Ico.1 hn).2 (mem_range.1 hi)]

/-- Every digit lies in `[−h, b − h)`. -/
theorem Layout.digit_mem (v : Zq) {i : ℕ} (hi : i < δ) :
    -half b ≤ digit b δ (fieldRep b δ v) i ∧ digit b δ (fieldRep b δ v) i < b - half b := by
  obtain ⟨n, _, hn, e⟩ := g.rep_mem v
  rw [e, g.digit_of_mem hn hi]
  have h1 : n / b ^ i % b < b := Nat.mod_lt _ g.hb
  have h2 : ((n / b ^ i % b : ℕ) : ℤ) < (b : ℤ) := by exact_mod_cast h1
  have h3 : (0 : ℤ) ≤ ((n / b ^ i % b : ℕ) : ℤ) := Int.natCast_nonneg _
  constructor <;> linarith

/-- The top digit lies in `[lo − h, hi − h]` when `[A, E) ⊆ [lo b^(δ−1), (hi + 1) b^(δ−1))`. -/
theorem Layout.top_mem (lo hi : ℕ) (hδ : 0 < δ) (hlo : lo * b ^ (δ - 1) ≤ A)
    (hhi : E ≤ (hi + 1) * b ^ (δ - 1)) (hhb : hi < b) (v : Zq) :
    (lo : ℤ) - half b ≤ digit b δ (fieldRep b δ v) (δ - 1)
      ∧ digit b δ (fieldRep b δ v) (δ - 1) ≤ (hi : ℤ) - half b := by
  obtain ⟨n, hA, hn, e⟩ := g.rep_mem v
  have hB := pow_pos g.hb (δ - 1)
  rw [e, g.digit_of_mem hn (by omega)]
  have h1 : lo ≤ n / b ^ (δ - 1) := (Nat.le_div_iff_mul_le hB).2 (hlo.trans hA)
  have h2 : n / b ^ (δ - 1) < hi + 1 := (Nat.div_lt_iff_lt_mul hB).2 (lt_of_lt_of_le hn hhi)
  rw [Nat.mod_eq_of_lt (by omega)]
  have h1' : (lo : ℤ) ≤ ((n / b ^ (δ - 1) : ℕ) : ℤ) := by exact_mod_cast h1
  have h2' : ((n / b ^ (δ - 1) : ℕ) : ℤ) ≤ (hi : ℤ) := by exact_mod_cast Nat.lt_succ_iff.1 h2
  constructor <;> linarith

end Law

