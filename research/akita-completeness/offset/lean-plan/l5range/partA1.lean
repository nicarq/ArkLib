
/-! ## Kernel recursions -/

/-- `∑ i < n, f i` as a recursion the kernel evaluates. -/
def ksum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => ksum f n + f n

theorem ksum_eq_range (f : ℕ → ℕ) (n : ℕ) : ksum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [ksum]
  | succ n ih => rw [ksum, ih, sum_range_succ]

theorem ksum_eq (f : ℕ → ℕ) (n : ℕ) : ksum f n = ∑ i : Fin n, f i.val := by
  rw [ksum_eq_range, Fin.sum_univ_eq_sum_range f n]

/-- `∑ d < n, β ^ d`. -/
def gsum (β : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => gsum β n + β ^ n

theorem gsum_eq (β n : ℕ) : gsum β n = pack β (univ : Finset (Fin n)) (fun _ => 1) Fin.val := by
  simp only [pack, one_mul]
  rw [Fin.sum_univ_eq_sum_range (fun d => β ^ d) n]
  induction n with
  | zero => simp [gsum]
  | succ n ih => rw [gsum, ih, sum_range_succ]

/-- `n.choose k` by factorials, which the kernel evaluates in linear time. -/
def chooseK (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

theorem chooseK_eq (n k : ℕ) : chooseK n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

/-- Evaluates `n` to a numeral before `f` reads it. The kernel reduces lazily and keeps every
intermediate numeral it computes, so the recursions below force their arguments. -/
def strictN {α : Type} (n : ℕ) (f : ℕ → α) : α := Nat.rec (f 0) (fun k _ => f (k + 1)) n

theorem strictN_eq {α : Type} (n : ℕ) (f : ℕ → α) : strictN n f = f n := by
  cases n <;> rfl

/-- Reads `2^d` digits in base `β₁` and writes them in base `β₂`, by halving. -/
def trepack (β₁ β₂ : ℕ) : ℕ → ℕ → ℕ
  | 0, M => M % β₁
  | d + 1, M => strictN M fun M =>
    trepack β₁ β₂ d (M % β₁ ^ 2 ^ d) + β₂ ^ 2 ^ d * trepack β₁ β₂ d (M / β₁ ^ 2 ^ d)

theorem trepack_pack {α : Type*} [DecidableEq α] {β₁ : ℕ} (β₂ d : ℕ) (s : Finset α)
    (w g : α → ℕ) (hg : ∀ a ∈ s, g a < 2 ^ d) (hw : ∑ a ∈ s, w a < β₁) :
    trepack β₁ β₂ d (pack β₁ s w g) = pack β₂ s w g := by
  induction d generalizing s g with
  | zero =>
    have h1 : ∀ β, pack β s w g = ∑ a ∈ s, w a := fun β => sum_congr rfl fun a ha => by
      have : g a = 0 := by have := hg a ha; omega
      rw [this, pow_zero, mul_one]
    rw [trepack, h1, h1, Nat.mod_eq_of_lt hw]
  | succ d ih =>
    have hlow := ih (s.filter fun a => g a < 2 ^ d) g (fun a ha => (mem_filter.mp ha).2)
      ((sum_le_sum_of_subset (filter_subset _ _)).trans_lt hw)
    have hhigh := ih (s.filter fun a => 2 ^ d ≤ g a) (fun a => g a - 2 ^ d)
      (fun a ha => by
        have h := mem_filter.mp ha
        have := hg a h.1
        rw [pow_succ] at this
        show g a - 2 ^ d < 2 ^ d
        omega)
      ((sum_le_sum_of_subset (filter_subset _ _)).trans_lt hw)
    rw [trepack, strictN_eq, pack_mod s w g (2 ^ d) hw, pack_div s w g (2 ^ d) hw, hlow, hhigh,
      ← pack_split β₂ s w g (2 ^ d)]

theorem sum_range_ite_add (a k n : ℕ) (f : ℕ → ℕ) :
    ∑ m ∈ range n, (if a + m = k then f m else 0) =
      if a ≤ k ∧ k - a < n then f (k - a) else 0 := by
  split_ifs with h
  · rw [sum_eq_single (k - a)]
    · exact ite_eq_left_of_eq_true _ _ (eq_true (by omega))
    · intro m _ hm
      exact ite_eq_right_of_eq_false _ _ (eq_false (by omega))
    · intro hk
      exact absurd (mem_range.2 h.2) hk
  · refine sum_eq_zero fun m hm => ite_eq_right_of_eq_false _ _ (eq_false ?_)
    have := mem_range.1 hm
    omega

/-! ## Weighted families with a hit marker

`gf β s w g h` is the generating polynomial `∑ a ∈ s, w a · β^(g a) · X^(h a)`: the hit count `h`
is the degree and the grade `g` is packed in base `β` inside the coefficient. -/

section GF

open Polynomial

variable {α α' : Type*}

noncomputable def gf (β : ℕ) (s : Finset α) (w g h : α → ℕ) : ℕ[X] :=
  ∑ a ∈ s, monomial (h a) (w a * β ^ g a)

theorem gf_coeff (β : ℕ) (s : Finset α) (w g h : α → ℕ) (k : ℕ) :
    (gf β s w g h).coeff k = pack β (s.filter fun a => h a = k) w g := by
  simp only [gf, finsetSum_coeff, coeff_monomial_apply, pack, sum_filter]

theorem gf_mul (β : ℕ) (s : Finset α) (s' : Finset α') (w g h : α → ℕ) (w' g' h' : α' → ℕ) :
    gf β s w g h * gf β s' w' g' h' =
      gf β (s ×ˢ s') (fun p => w p.1 * w' p.2) (fun p => g p.1 + g' p.2)
        (fun p => h p.1 + h' p.2) := by
  unfold gf
  rw [sum_mul_sum, ← sum_product']
  refine sum_congr rfl fun p _ => ?_
  rw [monomial_mul_monomial, pow_add]
  congr 1
  ring

theorem prod_monomial {ι : Type*} (s : Finset ι) (e c : ι → ℕ) :
    ∏ i ∈ s, (monomial (e i) (c i) : ℕ[X]) = monomial (∑ i ∈ s, e i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, prod_insert ha, ih, monomial_mul_monomial]

theorem gf_pi {ι : Type*} [Fintype ι] [DecidableEq ι] (β : ℕ) (s : ι → Finset α)
    (w g h : ι → α → ℕ) :
    ∏ i, gf β (s i) (w i) (g i) (h i) =
      gf β (Fintype.piFinset s) (fun x => ∏ i, w i (x i)) (fun x => ∑ i, g i (x i))
        (fun x => ∑ i, h i (x i)) := by
  unfold gf
  rw [prod_univ_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_monomial, prod_mul_distrib, prod_pow_eq_pow_sum]

theorem binom_monomial (a b n : ℕ) :
    (monomial 0 a + monomial 1 b : ℕ[X]) ^ n =
      ∑ m ∈ range (n + 1), monomial m (b ^ m * a ^ (n - m) * n.choose m) := by
  rw [add_comm, add_pow]
  refine sum_congr rfl fun m _ => ?_
  rw [monomial_pow, monomial_pow, monomial_mul_monomial, ← C_eq_natCast, ← monomial_zero_left,
    monomial_mul_monomial]
  simp

theorem trinom_monomial (a b c n : ℕ) :
    (monomial 0 a + monomial 1 b + monomial 2 c : ℕ[X]) ^ n =
      ∑ j ∈ range (n + 1), ∑ m ∈ range (j + 1),
        monomial (j + m) (c ^ m * b ^ (j - m) * j.choose m * a ^ (n - j) * n.choose j) := by
  have hsplit : (monomial 0 a + monomial 1 b + monomial 2 c : ℕ[X]) =
      monomial 1 1 * (monomial 0 b + monomial 1 c) + monomial 0 a := by
    rw [mul_add, monomial_mul_monomial, monomial_mul_monomial]
    simp only [one_mul, add_zero]
    abel
  rw [hsplit, add_pow]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_pow, binom_monomial, monomial_pow, monomial_pow, ← C_eq_natCast, ← monomial_zero_left,
    mul_sum, sum_mul, sum_mul]
  refine sum_congr rfl fun m _ => ?_
  rw [monomial_mul_monomial, monomial_mul_monomial, monomial_mul_monomial]
  simp

end GF
