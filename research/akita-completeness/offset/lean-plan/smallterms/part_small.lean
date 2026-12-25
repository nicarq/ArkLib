
/-! ## Slice 14: the small terms of `offset/completeness-final.md` Section 6

Everything above this line is `Model.lean`, copied verbatim by `smallterms/build.sh`, because
`lean-check.sh` checks single files. This part proves the two row predicates of the model that
Section 6 is responsible for, and records that the model has no pre-root event.

* `C1.rowPow : C1.RowPow (Real.exp (-128))` is Section 6.4.
* `C1.rowDelta : C1.RowDelta 0.000000000001` is the δ row of Section 7, through
  `C1.frontZF_le : uPr Front frontZF ≤ 94 / q ^ 4 + 498 * (1 / 2) ^ 161` (Sections 6.1 to 6.3).
* `C1.block_zero` and `C1.abort_inclusion` are `M_0 = 0` (Section 6.2, K5). -/

noncomputable section

open Finset
open scoped Classical

namespace AkitaOffset

theorem uPr_le_one {α : Type} [Fintype α] (A : α → Prop) : uPr α A ≤ 1 := by
  rw [uPr_def]
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast card_le_univ _

/-- An event inside a finite set has probability at most the size of the set over the size of
the space. -/
theorem uPr_le_card_div {α : Type} [Fintype α] (A : α → Prop) (T : Finset α)
    (h : ∀ a, A a → a ∈ T) : uPr α A ≤ (#T : ℝ) / Fintype.card α := by
  rw [uPr_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card fun a ha => h a (by simpa using ha)

/-- The uniform law on `Fin (n + 1) → α` is the first coordinate, uniform, followed by the
uniform law on `Fin n → α`. -/
theorem uPr_cons {α : Type} [Fintype α] [Nonempty α] (n : ℕ) (A : (Fin (n + 1) → α) → Prop) :
    uPr (Fin (n + 1) → α) A
      = ∑ x : α, 1 / (Fintype.card α : ℝ) * uPr (Fin n → α) (fun t => A (Fin.cons x t)) := by
  have h1 : uPr (α × (Fin n → α)) (fun p => A (Fin.cons p.1 p.2)) = uPr (Fin (n + 1) → α) A :=
    (bal_equiv (Fin.consEquiv fun _ : Fin (n + 1) => α)).uPr A
  have hw : ∀ p, ((unif α).prod fun _ => unif (Fin n → α)).w p
      = 1 / Fintype.card (α × (Fin n → α)) := by
    intro p
    simp only [Chain.FinProb.prod, unif, Fintype.card_prod, Nat.cast_mul]
    rw [one_div_mul_one_div]
  rw [← h1, ← Pr_eq_uPr_of_const _ hw, Chain.FinProb.Pr_prod]
  simp only [Chain.FinProb.E, unif_Pr]
  rfl

/-- An average over `Fin M` of a function bounded by `A` on `[q, M)`, by `C` at `0`, plus `B`. -/
theorem avg_le {M q : ℕ} (hM : 0 < M) (hq : q ≤ M) (g : Fin M → ℝ) (A B C : ℝ)
    (h : ∀ x, g x ≤ (if q ≤ x.val then A else 0) + (if x.val = 0 then C else 0) + B) :
    ∑ x : Fin M, 1 / (M : ℝ) * g x ≤ ((M : ℝ) - q) / M * A + C / M + B := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : #(univ.filter fun x : Fin M => q ≤ x.val) = M - q := by
    have h0 : #(univ.filter fun x : Fin M => x.val < q) = q := by
      rw [Fin.card_filter_val_lt]
      exact min_eq_right hq
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin M)))
      (fun x : Fin M => x.val < q)
    rw [h0, card_univ, Fintype.card_fin] at h2
    have h3 : (univ.filter fun x : Fin M => ¬ x.val < q) = univ.filter fun x : Fin M => q ≤ x.val :=
      filter_congr fun x _ => not_lt
    rw [h3] at h2
    omega
  have h2 : #(univ.filter fun x : Fin M => x.val = 0) = 1 := by
    rw [card_eq_one]
    refine ⟨⟨0, hM⟩, ?_⟩
    ext x
    simp [Fin.ext_iff]
  calc ∑ x : Fin M, 1 / (M : ℝ) * g x
      ≤ ∑ x : Fin M, 1 / (M : ℝ)
          * ((if q ≤ x.val then A else 0) + (if x.val = 0 then C else 0) + B) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (by positivity)
    _ = 1 / (M : ℝ) * ((#(univ.filter fun x : Fin M => q ≤ x.val) : ℝ) * A
          + (#(univ.filter fun x : Fin M => x.val = 0) : ℝ) * C + M * B) := by
        rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, sum_const,
          sum_const, sum_const, card_univ, Fintype.card_fin]
        simp only [nsmul_eq_mul]
    _ = ((M : ℝ) - q) / M * A + C / M + B := by
        rw [h1, h2, Nat.cast_sub hq]
        field_simp
        ring

namespace C1

/-! ### Section 6.4: proof-of-work exhaustion -/

/-- At least `2^(64 − g)` of the `2^64` check words have their low `g` bits zero. -/
theorem card_good (g : ℕ) (hg : g ≤ 64) :
    2 ^ (64 - g) ≤ #(univ.filter fun w : Fin (2 ^ 64) => w.val % 2 ^ g = 0) := by
  have hlt : ∀ k : Fin (2 ^ (64 - g)), k.val * 2 ^ g < 2 ^ 64 := by
    intro k
    calc k.val * 2 ^ g < 2 ^ (64 - g) * 2 ^ g :=
          Nat.mul_lt_mul_of_pos_right k.2 (Nat.two_pow_pos g)
      _ = 2 ^ 64 := by rw [← pow_add, Nat.sub_add_cancel hg]
  have h := card_le_card_of_injOn (s := (univ : Finset (Fin (2 ^ (64 - g)))))
    (t := univ.filter fun w : Fin (2 ^ 64) => w.val % 2 ^ g = 0)
    (fun k => ⟨k.val * 2 ^ g, hlt k⟩)
    (fun k _ => by simp)
    (fun a _ b _ hab => by
      have h1 : a.val * 2 ^ g = b.val * 2 ^ g := congrArg Fin.val hab
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos g) h1))
  simpa using h

/-- **Section 6.4, exact form.** A search at target `g ≤ 64` over `2^(g+7)` counters with
independent uniform 64-bit check words fails with probability at most `(1 − 2^-g)^(2^(g+7))`. -/
theorem search_fail_le (g : ℕ) (hg : g ≤ 64) :
    uPr (Search g) (fun a => ¬ searchOK g a) ≤ (1 - 1 / (2 : ℝ) ^ g) ^ 2 ^ (g + 7) := by
  have hset : ∀ a : Search g, ¬ searchOK g a ↔
      a ∈ Fintype.piFinset fun _ : Fin (2 ^ (g + 7)) =>
          univ.filter fun w : Fin (2 ^ 64) => ¬ w.val % 2 ^ g = 0 := by
    intro a
    simp [searchOK, Fintype.mem_piFinset]
  have hbad : (#(univ.filter fun w : Fin (2 ^ 64) => ¬ w.val % 2 ^ g = 0) : ℝ)
      ≤ (2 : ℝ) ^ 64 - 2 ^ (64 - g) := by
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 ^ 64))))
      (fun w : Fin (2 ^ 64) => w.val % 2 ^ g = 0)
    rw [card_univ, Fintype.card_fin] at h2
    have h3 := card_good g hg
    have h4 : (#(univ.filter fun w : Fin (2 ^ 64) => w.val % 2 ^ g = 0) : ℝ)
        + #(univ.filter fun w : Fin (2 ^ 64) => ¬ w.val % 2 ^ g = 0) = 2 ^ 64 := by
      exact_mod_cast h2
    have h5 : ((2 : ℝ) ^ (64 - g)) ≤ #(univ.filter fun w : Fin (2 ^ 64) => w.val % 2 ^ g = 0) := by
      exact_mod_cast h3
    linarith
  have hsplit : (2 : ℝ) ^ 64 = 2 ^ (64 - g) * 2 ^ g := by
    rw [← pow_add, Nat.sub_add_cancel hg]
  have key : (#(univ.filter fun w : Fin (2 ^ 64) => ¬ w.val % 2 ^ g = 0) : ℝ) / 2 ^ 64
      ≤ 1 - 1 / (2 : ℝ) ^ g := by
    rw [div_le_iff₀ (by positivity)]
    refine hbad.trans (le_of_eq ?_)
    have h2g : (2 : ℝ) ^ g ≠ 0 := by positivity
    have h3 : (2 : ℝ) ^ (64 - g) = 2 ^ 64 / 2 ^ g := by
      rw [hsplit]
      field_simp
    rw [h3]
    ring
  refine (uPr_le_card_div _ _ fun a ha => (hset a).1 ha).trans ?_
  rw [Fintype.card_piFinset_const, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  rw [← div_pow, show (18446744073709551616 : ℝ) = 2 ^ 64 by norm_num]
  exact pow_le_pow_left₀ (by positivity) key _

/-- `(1 − 2^-g)^(2^(g+7)) ≤ e^-128`, by `1 − x ≤ e^-x`. -/
theorem exhaust_le_exp (g : ℕ) : (1 - 1 / (2 : ℝ) ^ g) ^ 2 ^ (g + 7) ≤ Real.exp (-128) := by
  have h2g : (0 : ℝ) < 2 ^ g := by positivity
  have h1 : (1 : ℝ) - 1 / 2 ^ g ≤ Real.exp (-(1 / 2 ^ g)) := by
    have := Real.add_one_le_exp (-(1 / (2 : ℝ) ^ g))
    linarith
  have h0 : (0 : ℝ) ≤ 1 - 1 / 2 ^ g := by
    rw [sub_nonneg, div_le_one h2g]
    exact one_le_pow₀ (by norm_num)
  calc (1 - 1 / (2 : ℝ) ^ g) ^ 2 ^ (g + 7) ≤ Real.exp (-(1 / 2 ^ g)) ^ 2 ^ (g + 7) :=
        pow_le_pow_left₀ h0 h1 _
    _ = Real.exp (-128) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        rw [pow_add]
        field_simp
        norm_num

/-- **Section 6.4.** Every search with target `g` in `1..57` fails with probability at most
`e^-128` (the bound holds for every `g ≤ 64`). -/
theorem rowPow : RowPow (Real.exp (-128)) :=
  fun g _ hg => (search_fail_le g (by omega)).trans (exhaust_le_exp g)

/-! ### Section 6.1: a field pool runs out -/

/-- Among `n` independent uniform 32-bit candidates, at least `r` are rejected (`≥ q`) with
probability at most `C(n, r)·(99/2^32)^r`. -/
theorem rej_le : ∀ n r : ℕ,
    uPr (Fin n → Fin (2 ^ 32))
        (fun a => r ≤ (List.ofFn a).countP fun w => decide (q ≤ w.val))
      ≤ (n.choose r : ℝ) * (99 / 2 ^ 32) ^ r
  | n, 0 => by
    simpa using uPr_le_one _
  | 0, r + 1 => by
    have h : ∀ a : Fin 0 → Fin (2 ^ 32),
        (r + 1 ≤ (List.ofFn a).countP fun w => decide (q ≤ w.val)) ↔ False := by
      intro a
      simp
    rw [uPr_congr h, uPr_false]
    positivity
  | n + 1, r + 1 => by
    rw [uPr_cons]
    have hstep := avg_le (M := 2 ^ 32) (q := q) (by norm_num) (by norm_num [q])
      (fun x => uPr (Fin n → Fin (2 ^ 32))
        (fun t => r + 1 ≤ (List.ofFn (Fin.cons x t : Fin (n + 1) → Fin (2 ^ 32))).countP
          fun w => decide (q ≤ w.val)))
      ((n.choose r : ℝ) * (99 / 2 ^ 32) ^ r) ((n.choose (r + 1) : ℝ) * (99 / 2 ^ 32) ^ (r + 1)) 0
      (fun x => by
        by_cases hx : q ≤ x.val
        · have h : ∀ t : Fin n → Fin (2 ^ 32),
              (r + 1 ≤ (List.ofFn (Fin.cons x t : Fin (n + 1) → Fin (2 ^ 32))).countP
                fun w => decide (q ≤ w.val))
              ↔ r ≤ (List.ofFn t).countP fun w => decide (q ≤ w.val) := by
            intro t
            rw [List.ofFn_cons, List.countP_cons]
            simp [hx]
          rw [uPr_congr h]
          have h1 := rej_le n r
          have h2 : (0 : ℝ) ≤ (n.choose (r + 1) : ℝ) * (99 / 2 ^ 32) ^ (r + 1) := by positivity
          simp only [hx, ↓reduceIte]
          split_ifs <;> linarith
        · have h : ∀ t : Fin n → Fin (2 ^ 32),
              (r + 1 ≤ (List.ofFn (Fin.cons x t : Fin (n + 1) → Fin (2 ^ 32))).countP
                fun w => decide (q ≤ w.val))
              ↔ r + 1 ≤ (List.ofFn t).countP fun w => decide (q ≤ w.val) := by
            intro t
            rw [List.ofFn_cons, List.countP_cons]
            simp [hx]
          rw [uPr_congr h]
          have h1 := rej_le n (r + 1)
          simp only [hx, ↓reduceIte]
          split_ifs <;> linarith)
    simp only [Fintype.card_fin]
    refine hstep.trans (le_of_eq ?_)
    rw [Nat.choose_succ_succ]
    push_cast
    norm_num [q]
    ring

/-- The bound of Section 6.1 for a message of `len` elements, with the pool the model squeezes:
more than `poolCands len − 4·len` rejections. -/
def poolBound (len : ℕ) : ℝ :=
  ((poolCands len).choose (poolCands len + 1 - 4 * len) : ℝ)
    * (99 / 2 ^ 32) ^ (poolCands len + 1 - 4 * len)

theorem le_poolCands (len : ℕ) : 4 * len ≤ poolCands len := by
  unfold poolCands
  omega

/-- **Section 6.1.** The pool of a field message runs out with probability at most
`C(B, B + 1 − 4·len)·ρ^(B + 1 − 4·len)`, where `B` is the number of candidates. -/
theorem pool_fail_le (len : ℕ) : uPr (PoolAns len) (fun a => ¬ poolOK len a) ≤ poolBound len := by
  refine (uPr_mono fun a ha => ?_).trans (rej_le (poolCands len) (poolCands len + 1 - 4 * len))
  unfold poolOK at ha
  have h1 := List.length_eq_countP_add_countP (fun w : Fin (2 ^ 32) => decide (w.val < q))
    (l := List.ofFn a)
  have h2 : (List.ofFn a).countP (fun w : Fin (2 ^ 32) => decide (w.val < q))
      = #(univ.filter fun i => (a i).val < q) := by
    rw [List.countP_ofFn]
    congr 1
  have h3 : (List.ofFn a).countP (fun w : Fin (2 ^ 32) => decide ¬ (decide (w.val < q) = true))
      = (List.ofFn a).countP fun w : Fin (2 ^ 32) => decide (q ≤ w.val) := by
    congr 1
    ext w
    simp
  rw [List.length_ofFn, h2, h3] at h1
  omega

/-! ### Section 6.3: a challenge element is zero -/

/-- The accepted candidates number `k, ..., k + m − 1` of a list exist and are zero. -/
def zeroRun : List (Fin (2 ^ 32)) → ℕ → ℕ → Prop
  | _, _, 0 => True
  | [], _, _ + 1 => False
  | x :: l, 0, m + 1 => if q ≤ x.val then zeroRun l 0 (m + 1) else x.val = 0 ∧ zeroRun l 0 m
  | x :: l, k + 1, m + 1 => if q ≤ x.val then zeroRun l (k + 1) (m + 1) else zeroRun l k (m + 1)

theorem zeroRun_zero (l : List (Fin (2 ^ 32))) (k : ℕ) : zeroRun l k 0 := by
  cases l <;> cases k <;> simp [zeroRun]

theorem zeroRun_of_getD : ∀ (l : List (Fin (2 ^ 32))) (k m : ℕ),
    k + m ≤ (l.filter fun w => decide (w.val < q)).length →
    (∀ c < m, ((l.filter fun w => decide (w.val < q)).getD (k + c) 0).val = 0) → zeroRun l k m
  | l, k, 0, _, _ => zeroRun_zero l k
  | [], k, m + 1, hl, _ => by simp at hl
  | x :: l, k, m + 1, hl, hz => by
    by_cases hx : q ≤ x.val
    · have hf : ((x :: l).filter fun w => decide (w.val < q))
          = l.filter fun w => decide (w.val < q) := by
        rw [List.filter_cons_of_neg]
        simpa using hx
      rw [hf] at hl hz
      have ih := zeroRun_of_getD l k (m + 1) hl hz
      cases k <;> simpa [zeroRun, hx] using ih
    · have hf : ((x :: l).filter fun w => decide (w.val < q))
          = x :: l.filter fun w => decide (w.val < q) := by
        rw [List.filter_cons_of_pos]
        simpa using hx
      rw [hf] at hl hz
      simp only [List.length_cons] at hl
      cases k with
      | zero =>
        have h0 := hz 0 (Nat.succ_pos m)
        simp only [Nat.add_zero, List.getD_cons_zero] at h0
        have ih := zeroRun_of_getD l 0 m (by omega) (fun c hc => by
          have := hz (c + 1) (by omega)
          simpa [Nat.zero_add] using this)
        simp only [zeroRun, hx, ↓reduceIte]
        exact ⟨h0, ih⟩
      | succ k =>
        have ih := zeroRun_of_getD l k (m + 1) (by omega) (fun c hc => by
          have := hz c hc
          rw [show k + 1 + c = (k + c) + 1 by omega, List.getD_cons_succ] at this
          exact this)
        simpa [zeroRun, hx] using ih

/-- Under independent uniform candidates, `m` prescribed accepted positions are all zero with
probability at most `q^-m`: given the acceptance pattern, accepted values are uniform below `q`
(the codec comment cited in Section 6.1). -/
theorem zeroRun_le : ∀ n k m : ℕ,
    uPr (Fin n → Fin (2 ^ 32)) (fun a => zeroRun (List.ofFn a) k m) ≤ (1 / (q : ℝ)) ^ m
  | n, k, 0 => by
    simpa using uPr_le_one _
  | 0, k, m + 1 => by
    have h : ∀ a : Fin 0 → Fin (2 ^ 32), zeroRun (List.ofFn a) k (m + 1) ↔ False := by
      intro a
      simp [zeroRun]
    rw [uPr_congr h, uPr_false]
    positivity
  | n + 1, 0, m + 1 => by
    rw [uPr_cons]
    have hstep := avg_le (M := 2 ^ 32) (q := q) (by norm_num) (by norm_num [q])
      (fun x => uPr (Fin n → Fin (2 ^ 32))
        (fun t => zeroRun (List.ofFn (Fin.cons x t : Fin (n + 1) → Fin (2 ^ 32))) 0 (m + 1)))
      ((1 / (q : ℝ)) ^ (m + 1)) 0 ((1 / (q : ℝ)) ^ m)
      (fun x => by
        have hA : (0 : ℝ) ≤ (1 / (q : ℝ)) ^ (m + 1) := by positivity
        have hC : (0 : ℝ) ≤ (1 / (q : ℝ)) ^ m := by positivity
        by_cases hx : q ≤ x.val
        · have h : ∀ t : Fin n → Fin (2 ^ 32),
              zeroRun (List.ofFn (Fin.cons x t : Fin (n + 1) → Fin (2 ^ 32))) 0 (m + 1)
                ↔ zeroRun (List.ofFn t) 0 (m + 1) := by
            intro t
            rw [List.ofFn_cons]
            simp [zeroRun, hx]
          rw [uPr_congr h]
          have h1 := zeroRun_le n 0 (m + 1)
          simp only [hx, ↓reduceIte]
          split_ifs <;> linarith
        · by_cases hx0 : x.val = 0
          · have h1 := zeroRun_le n 0 m
            have h2 : uPr (Fin n → Fin (2 ^ 32))
                (fun t => zeroRun (List.ofFn (Fin.cons x t : Fin (n + 1) → Fin (2 ^ 32))) 0 (m + 1))
                ≤ uPr (Fin n → Fin (2 ^ 32)) (fun t => zeroRun (List.ofFn t) 0 m) :=
              uPr_mono fun t ht => by
                rw [List.ofFn_cons] at ht
                simp only [zeroRun, hx, ↓reduceIte] at ht
                exact ht.2
            split_ifs
            linarith
          · have h : ∀ t : Fin n → Fin (2 ^ 32),
                zeroRun (List.ofFn (Fin.cons x t : Fin (n + 1) → Fin (2 ^ 32))) 0 (m + 1)
                  ↔ False := by
              intro t
              rw [List.ofFn_cons]
              simp [zeroRun, hx, hx0]
            rw [uPr_congr h, uPr_false]
            split_ifs
            linarith)
    simp only [Fintype.card_fin]
    refine hstep.trans (le_of_eq ?_)
    have hq : (q : ℝ) ≠ 0 := by norm_num [q]
    rw [pow_succ (1 / (q : ℝ)) m]
    generalize (1 / (q : ℝ)) ^ m = t
    push_cast
    field_simp
    ring
  | n + 1, k + 1, m + 1 => by
    rw [uPr_cons]
    have hterm : ∀ x : Fin (2 ^ 32), uPr (Fin n → Fin (2 ^ 32))
        (fun t => zeroRun (List.ofFn (Fin.cons x t : Fin (n + 1) → Fin (2 ^ 32))) (k + 1) (m + 1))
        ≤ (1 / (q : ℝ)) ^ (m + 1) := by
      intro x
      by_cases hx : q ≤ x.val
      · have h : ∀ t : Fin n → Fin (2 ^ 32),
            zeroRun (List.ofFn (Fin.cons x t : Fin (n + 1) → Fin (2 ^ 32))) (k + 1) (m + 1)
              ↔ zeroRun (List.ofFn t) (k + 1) (m + 1) := by
          intro t
          rw [List.ofFn_cons]
          simp [zeroRun, hx]
        rw [uPr_congr h]
        exact zeroRun_le n (k + 1) (m + 1)
      · have h : ∀ t : Fin n → Fin (2 ^ 32),
            zeroRun (List.ofFn (Fin.cons x t : Fin (n + 1) → Fin (2 ^ 32))) (k + 1) (m + 1)
              ↔ zeroRun (List.ofFn t) k (m + 1) := by
          intro t
          rw [List.ofFn_cons]
          simp [zeroRun, hx]
        rw [uPr_congr h]
        exact zeroRun_le n k (m + 1)
    calc ∑ x : Fin (2 ^ 32), 1 / (Fintype.card (Fin (2 ^ 32)) : ℝ) * _
        ≤ ∑ _x : Fin (2 ^ 32), 1 / (Fintype.card (Fin (2 ^ 32)) : ℝ) * (1 / (q : ℝ)) ^ (m + 1) :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hterm x) (by positivity)
      _ = (1 / (q : ℝ)) ^ (m + 1) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
          field_simp

/-- If the pool does not run out and element `j < len` of the message is the zero of `F_{q^4}`,
then accepted candidates `4j, ..., 4j + 3` are zero. -/
theorem zeroRun_of_elt (len : ℕ) (a : PoolAns len) (hok : poolOK len a) (j : ℕ) (hj : j < len)
    (hz : ∀ c, poolElt len a j c = 0) : zeroRun (List.ofFn a) (4 * j) 4 := by
  have hlen : 4 * len ≤ ((List.ofFn a).filter fun w => decide (w.val < q)).length := by
    unfold poolOK at hok
    rw [← List.countP_eq_length_filter, List.countP_ofFn]
    refine hok.trans (le_of_eq ?_)
    congr 1
  refine zeroRun_of_getD _ _ _ (by omega) fun c hc => ?_
  have hz' := hz ⟨c, hc⟩
  unfold poolElt at hz'
  have hi : 4 * j + c < ((List.ofFn a).filter fun w => decide (w.val < q)).length := by omega
  have hmem := List.getElem_mem hi
  rw [List.mem_filter] at hmem
  have hlt : (((List.ofFn a).filter fun w => decide (w.val < q))[4 * j + c]).val < q := by
    simpa using hmem.2
  rw [List.getD_eq_getElem _ _ hi] at hz' ⊢
  rw [ZMod.natCast_eq_zero_iff] at hz'
  exact Nat.eq_zero_of_dvd_of_lt hz' hlt

/-- **Sections 6.1 and 6.3 at one site.** The pool runs out, or (at a site that carries
tensor-factor challenges) one of its `len` elements is zero: probability at most
`poolBound len + len/q^4`. -/
theorem site_le (len : ℕ) (E : Prop) [Decidable E] :
    uPr (PoolAns len)
        (fun a => ¬ poolOK len a ∨ (E ∧ ∃ j < len, ∀ c, poolElt len a j c = 0))
      ≤ poolBound len + ((if E then len else 0 : ℕ) : ℝ) * (1 / (q : ℝ)) ^ 4 := by
  have hcov : ∀ a : PoolAns len,
      (¬ poolOK len a ∨ (E ∧ ∃ j < len, ∀ c, poolElt len a j c = 0)) →
      ¬ poolOK len a ∨ (E ∧ ∃ j : Fin len, zeroRun (List.ofFn a) (4 * j.val) 4) := by
    intro a ha
    by_cases hok : poolOK len a
    · rcases ha with ha | ⟨hE, j, hj, hz⟩
      · exact Or.inl ha
      · exact Or.inr ⟨hE, ⟨j, hj⟩, zeroRun_of_elt len a hok j hj hz⟩
    · exact Or.inl hok
  refine (uPr_le_add_of_imp hcov).trans (add_le_add (pool_fail_le len) ?_)
  by_cases hE : E
  · simp only [hE, true_and, ↓reduceIte]
    refine (uPr_exists_le _).trans ?_
    calc ∑ j : Fin len, uPr (PoolAns len) (fun a => zeroRun (List.ofFn a) (4 * j.val) 4)
        ≤ ∑ _j : Fin len, (1 / (q : ℝ)) ^ 4 := sum_le_sum fun j _ => zeroRun_le _ _ _
      _ = (len : ℝ) * (1 / (q : ℝ)) ^ 4 := by simp
  · simp only [hE, false_and, ↓reduceIte, Nat.cast_zero, zero_mul]
    exact (uPr_false).le

/-! ### The δ row -/

/-- The number of tensor-factor challenge elements at site `i` of block `h`. -/
def eorLen (h : Fin 7) (i : Fin (sites h.val).length) : ℕ :=
  if (sites h.val).length - eorSites h.val ≤ i.val then ((sites h.val)[i.val]).2 else 0

/-- The tensor-factor challenge elements of a root phase: 22 + 20 + 18 + 17 + 17 = 94. -/
theorem eorLen_total : ∑ h : Fin 7, ∑ i : Fin (sites h.val).length, eorLen h i = 94 := by
  decide +kernel

/-- Every field message of a root phase has one of nine lengths (K1). -/
theorem sites_len : ∀ h : Fin 7, ∀ t ∈ sites h.val,
    t.2 ∈ ([1, 2, 4, 5, 17, 18, 20, 22, 26] : List ℕ) := by decide

/-- **Section 6.1 at C1**: each of those lengths has failure probability at most `2^-161`. -/
theorem poolBound_le (len : ℕ) (h : len ∈ ([1, 2, 4, 5, 17, 18, 20, 22, 26] : List ℕ)) :
    poolBound len ≤ (1 / 2) ^ 161 := by
  have hc : ∀ l ∈ ([1, 2, 4, 5, 17, 18, 20, 22, 26] : List ℕ),
      (poolCands l).choose (poolCands l + 1 - 4 * l) * 99 ^ (poolCands l + 1 - 4 * l) * 2 ^ 161
        ≤ (2 ^ 32) ^ (poolCands l + 1 - 4 * l) := by
    decide +kernel
  have h1 := hc len h
  unfold poolBound
  rw [div_pow, div_pow, one_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  exact_mod_cast h1

/-- **The δ row, exact form (Sections 6.1 to 6.3).** In one root phase a field pool runs out or
one of the 94 tensor-factor challenge elements is zero with probability at most
`94/q^4 + M_1·2^-161`, with `M_1 = 498`. -/
theorem frontZF_le : uPr Front frontZF ≤ 94 / (q : ℝ) ^ 4 + 498 * (1 / 2) ^ 161 := by
  unfold frontZF
  refine (uPr_exists_le _).trans ?_
  have h1 : ∀ hh : Fin 7,
      uPr Front (fun f => ∃ i, ¬ poolOK _ (f hh i).2 ∨ tensorZero hh i (f hh i).2)
      ≤ ∑ i : Fin (sites hh.val).length,
          ((1 / 2 : ℝ) ^ 161 + (eorLen hh i : ℝ) * (1 / (q : ℝ)) ^ 4) := by
    intro hh
    refine (uPr_exists_le _).trans (sum_le_sum fun i _ => ?_)
    have hs := site_le ((sites hh.val)[i.val]).2 ((sites hh.val).length - eorSites hh.val ≤ i.val)
    have hb := poolBound_le _ (sites_len hh _ (List.getElem_mem i.2))
    refine (uPr_comp_le (A := fun a => ¬ poolOK _ a ∨
          ((sites hh.val).length - eorSites hh.val ≤ i.val ∧
            ∃ j < ((sites hh.val)[i.val]).2, ∀ c, poolElt _ a j c = 0))
        ((bal_snd (α := Search ((sites hh.val)[i.val]).1)
            (β := PoolAns ((sites hh.val)[i.val]).2)).comp
          ((bal_eval (W := fun i : Fin (sites hh.val).length =>
              Search ((sites hh.val)[i.val]).1 × PoolAns ((sites hh.val)[i.val]).2) i).comp
            (bal_eval (W := fun h : Fin 7 => (i : Fin (sites h.val).length) →
              Search ((sites h.val)[i.val]).1 × PoolAns ((sites h.val)[i.val]).2) hh)))
        (fun _ hw => hw) hs).trans ?_
    unfold eorLen
    linarith
  calc ∑ hh : Fin 7, uPr Front (fun f => ∃ i, ¬ poolOK _ (f hh i).2 ∨ tensorZero hh i (f hh i).2)
      ≤ ∑ hh : Fin 7, ∑ i : Fin (sites hh.val).length,
          ((1 / 2 : ℝ) ^ 161 + (eorLen hh i : ℝ) * (1 / (q : ℝ)) ^ 4) :=
        sum_le_sum fun hh _ => h1 hh
    _ = 94 / (q : ℝ) ^ 4 + 498 * (1 / 2) ^ 161 := by
        have ht : ((∑ hh : Fin 7, ∑ i : Fin (sites hh.val).length, eorLen hh i : ℕ) : ℝ) = 94 := by
          exact_mod_cast eorLen_total
        have hl : ((∑ hh : Fin 7, (sites hh.val).length : ℕ) : ℝ) = 498 := by
          exact_mod_cast sites_total
        push_cast at ht hl
        simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← sum_mul]
        rw [ht, hl]
        ring

/-- **The δ row of Section 7.** -/
theorem rowDelta : RowDelta 0.000000000001 := by
  refine frontZF_le.trans ?_
  norm_num [q]

/-! ### Section 6.2: no pre-root event (`M_0 = 0`) -/

/-- K5 in the model: no once-only site, so no field message and no search, before the attempts
of fold 0. -/
theorem sites_zero : sites 0 = [] := by decide

/-- The number of field messages before the root loop. -/
theorem M0_eq_zero : (sites 0).length = 0 := by decide

/-- The block before fold 0 reads no answer and cannot fail. -/
theorem block_zero (f : Front) : block 0 f = .ok () := by
  have h : List.finRange (sites 0).length = [] := by decide
  unfold block
  simp only [Nat.ofNat_pos, ↓reduceDIte, h, siteScan]

/-- **Lemma 4.1 at C1 with an empty `Pre` event.** For every request and every value of the
answers outside the root phases, an abort of P_256 is a failing proof-of-work search or the
failure of all 256 candidate chains. No third event is needed: `Pr[Pre] = M_0·2^-161 = 0`. -/
theorem abort_inclusion (x : Request) (g : Pre) (ω : Fin 256 → C1Spec.Phase)
    (h : C1Ideal.run x g ω = none) :
    C1Spec.Pow x g 256 ω ∨ ∀ n, C1Spec.chain x g (ω n) = .fail :=
  C1Spec.inclusion x g 256 ω h

/-- **Assembly with the small terms discharged.** The eleven numeric rows of Section 7 give
`AbortBoundIdeal C1Ideal`; the δ row and the proof-of-work row are proved above. -/
theorem abortBoundIdeal_of_eleven_rows (e4 e5 θ5 xT : ℝ) (h0 : Row0 0.003279282600)
    (h1 : Row1 0.000000001500) (h2 : Row2 0.008561429385) (h3 : Row3 0.119194)
    (h4i : Row4in e4 0.089525291961) (h4x : Row4ex e4 0.000000000001)
    (h5e : Row5inE e4 e5 0.001466622266) (h5s : Row5inS e4 θ5 0.229019266418)
    (h5x : Row5ex e5 θ5 0.000441711531) (hTi : RowTin e5 θ5 xT 0.000000000001)
    (hTx : RowTex xT 0.000000000001) : AbortBoundIdeal C1Ideal :=
  abortBoundIdeal_of_rows e4 e5 θ5 xT h0 h1 h2 h3 h4i h4x h5e h5s h5x hTi hTx rowDelta rowPow

end C1

end AkitaOffset

end

#print axioms AkitaOffset.C1.search_fail_le
#print axioms AkitaOffset.C1.rowPow
#print axioms AkitaOffset.C1.pool_fail_le
#print axioms AkitaOffset.C1.zeroRun_le
#print axioms AkitaOffset.C1.site_le
#print axioms AkitaOffset.C1.frontZF_le
#print axioms AkitaOffset.C1.rowDelta
#print axioms AkitaOffset.C1.block_zero
#print axioms AkitaOffset.C1.abort_inclusion
#print axioms AkitaOffset.C1.abortBoundIdeal_of_eleven_rows
