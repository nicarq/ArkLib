section Pack

variable {α α' : Type*}

/-- The packed number of the weighted family `(s, w, g)` in base `β`. -/
def pack (β : ℕ) (s : Finset α) (w g : α → ℕ) : ℕ := ∑ a ∈ s, w a * β ^ g a

theorem pack_congr {β : ℕ} {s s' : Finset α} {w g g' : α → ℕ} (hs : s = s')
    (hg : ∀ a ∈ s', g a = g' a) : pack β s w g = pack β s' w g' := by
  subst hs
  exact sum_congr rfl fun a ha => by rw [hg a ha]

theorem pack_split (β : ℕ) (s : Finset α) (w g : α → ℕ)
    (t : ℕ) [DecidablePred fun a => g a < t] [DecidablePred fun a => t ≤ g a] :
    pack β s w g = pack β (s.filter fun a => g a < t) w g +
      β ^ t * pack β (s.filter fun a => t ≤ g a) w (fun a => g a - t) := by
  unfold pack
  rw [← sum_filter_add_sum_filter_not s (fun a => g a < t)]
  congr 1
  rw [mul_sum]
  have hf : (s.filter fun a => ¬ g a < t) = s.filter fun a => t ≤ g a :=
    filter_congr fun a _ => not_lt
  rw [hf]
  refine sum_congr rfl fun a ha => ?_
  have h := (mem_filter.mp ha).2
  rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' h]

theorem pack_lt_pow {β : ℕ} (s : Finset α) (w g : α → ℕ) (n : ℕ) (hg : ∀ a ∈ s, g a < n)
    (hw : ∑ a ∈ s, w a < β) : pack β s w g < β ^ n := by
  classical
  induction n generalizing s with
  | zero =>
    have hs : s = ∅ := eq_empty_of_forall_notMem fun a ha => absurd (hg a ha) (Nat.not_lt_zero _)
    subst hs
    simp [pack]
  | succ n ih =>
    have hlow : pack β (s.filter fun a => g a < n) w g < β ^ n :=
      ih _ (fun a ha => (mem_filter.mp ha).2)
        ((sum_le_sum_of_subset (filter_subset _ _)).trans_lt hw)
    have hhigh : pack β (s.filter fun a => n ≤ g a) w (fun a => g a - n) ≤ β - 1 := by
      have h1 : pack β (s.filter fun a => n ≤ g a) w (fun a => g a - n) =
          ∑ a ∈ s.filter fun a => n ≤ g a, w a := by
        refine sum_congr rfl fun a ha => ?_
        have h := mem_filter.mp ha
        have : g a - n = 0 := by have := hg a h.1; omega
        show w a * β ^ (g a - n) = w a
        rw [this, pow_zero, mul_one]
      have h2 : ∑ a ∈ s.filter (fun a => n ≤ g a), w a ≤ ∑ a ∈ s, w a :=
        sum_le_sum_of_subset (filter_subset _ _)
      omega
    rw [pack_split β s w g n]
    obtain ⟨c, rfl⟩ : ∃ c, β = c + 1 := ⟨β - 1, by omega⟩
    calc _ < (c + 1) ^ n + (c + 1) ^ n * c :=
          add_lt_add_of_lt_of_le hlow (Nat.mul_le_mul_left _ hhigh)
      _ = (c + 1) ^ (n + 1) := by ring

theorem pack_div [DecidableEq α] {β : ℕ} (s : Finset α) (w g : α → ℕ) (t : ℕ)
    (hw : ∑ a ∈ s, w a < β) :
    pack β s w g / β ^ t = pack β (s.filter fun a => t ≤ g a) w (fun a => g a - t) := by
  have hlow : pack β (s.filter fun a => g a < t) w g < β ^ t :=
    pack_lt_pow _ w g t (fun a ha => (mem_filter.mp ha).2)
      ((sum_le_sum_of_subset (filter_subset _ _)).trans_lt hw)
  rw [pack_split β s w g t, Nat.add_mul_div_left _ _ (pow_pos (by omega : 0 < β) t),
    Nat.div_eq_of_lt hlow, zero_add]

theorem pack_mod [DecidableEq α] {β : ℕ} (s : Finset α) (w g : α → ℕ) (n : ℕ)
    (hw : ∑ a ∈ s, w a < β) :
    pack β s w g % β ^ n = pack β (s.filter fun a => g a < n) w g := by
  have hlow : pack β (s.filter fun a => g a < n) w g < β ^ n :=
    pack_lt_pow _ w g n (fun a ha => (mem_filter.mp ha).2)
      ((sum_le_sum_of_subset (filter_subset _ _)).trans_lt hw)
  rw [pack_split β s w g n, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlow]

theorem pack_mod_pred {β : ℕ} (hβ : 1 ≤ β) (s : Finset α) (w g : α → ℕ) :
    pack β s w g % (β - 1) = (∑ a ∈ s, w a) % (β - 1) := by
  have h1 : ((β : ℕ) : ZMod (β - 1)) = 1 := by
    have h : (1 : ℕ) ≡ β [MOD β - 1] := (Nat.modEq_iff_dvd' hβ).2 dvd_rfl
    simpa using ((ZMod.natCast_eq_natCast_iff _ _ _).2 h).symm
  refine (ZMod.natCast_eq_natCast_iff' _ _ _).1 ?_
  simp [pack, h1]

/-- A tail weight of a packed family is one division and one remainder. -/
theorem tail_weight [DecidableEq α] {β : ℕ} (s : Finset α) (w g : α → ℕ) (t : ℕ)
    (hw : ∑ a ∈ s, w a + 1 < β) :
    pack β s w g / β ^ t % (β - 1) = ∑ a ∈ s.filter fun a => t ≤ g a, w a := by
  rw [pack_div s w g t (by omega), pack_mod_pred (by omega)]
  refine Nat.mod_eq_of_lt ?_
  have : ∑ a ∈ s.filter (fun a => t ≤ g a), w a ≤ ∑ a ∈ s, w a :=
    sum_le_sum_of_subset (filter_subset _ _)
  omega

end Pack

/-! ### Digits of a packed number -/

section Digits

/-- Digits `t, …, t + m - 1` of a packed number, after an optional truncation to `N` digits. -/
theorem pack_window {β : ℕ} (a : ℕ → ℕ) (n N t m : ℕ) (hn : t + m ≤ n) (hN : t + m ≤ N)
    (hw : ∑ i ∈ range n, a i < β) :
    pack β (range n) a id % β ^ N / β ^ t % β ^ m = pack β (range m) (fun i => a (t + i)) id := by
  have h1 := (sum_le_sum_of_subset (f := a) (filter_subset (fun i => id i < N) (range n))).trans_lt hw
  have h2 := (sum_le_sum_of_subset (f := a)
    (filter_subset (fun i => t ≤ id i) ((range n).filter fun i => id i < N))).trans_lt h1
  rw [pack_mod _ _ _ _ hw, pack_div _ _ _ _ h1, pack_mod _ _ _ _ h2]
  unfold pack
  refine sum_nbij' (fun i => i - t) (fun j => t + j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter, mem_range, id] at hi ⊢
    exact hi.2
  · intro j hj
    simp only [mem_filter, mem_range, id] at hj ⊢
    omega
  · intro i hi
    simp only [mem_filter, mem_range, id] at hi
    omega
  · intro j _
    simp
  · intro i hi
    simp only [mem_filter, mem_range, id] at hi
    simp only [id]
    rw [Nat.add_sub_cancel' hi.1.2]

theorem pack_range_succ (β : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    pack β (range (n + 1)) a id = a 0 + β * pack β (range n) (fun i => a (i + 1)) id := by
  unfold pack
  rw [sum_range_succ', mul_sum]
  simp only [id, pow_zero, mul_one]
  rw [add_comm]
  congr 1
  exact sum_congr rfl fun i _ => by rw [pow_succ]; ring

/-- Reads `n` digits in base `β`, divides each by `2 ^ r` rounding up, writes them in base `γ`. -/
def repackUp (β γ r : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, M => (M % β + (2 ^ r - 1)) / 2 ^ r + γ * repackUp β γ r n (M / β)

theorem repackUp_pack {β : ℕ} (γ r : ℕ) (n : ℕ) (a : ℕ → ℕ) (ha : ∀ i < n, a i < β) :
    repackUp β γ r n (pack β (range n) a id) =
      pack γ (range n) (fun i => (a i + (2 ^ r - 1)) / 2 ^ r) id := by
  induction n generalizing a with
  | zero => simp [repackUp, pack]
  | succ n ih =>
    have h0 := ha 0 (Nat.succ_pos n)
    have hβ : 0 < β := by omega
    rw [pack_range_succ, pack_range_succ, repackUp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0,
      Nat.add_mul_div_left _ _ hβ, Nat.div_eq_of_lt h0, zero_add,
      ih (fun i => a (i + 1)) fun i hi => ha (i + 1) (by omega)]

theorem ceil_shift_le (x r : ℕ) : x ≤ 2 ^ r * ((x + (2 ^ r - 1)) / 2 ^ r) := by
  have hp : 0 < 2 ^ r := by positivity
  have h := Nat.div_add_mod (x + (2 ^ r - 1)) (2 ^ r)
  have := Nat.mod_lt (x + (2 ^ r - 1)) hp
  omega

/-- A polynomial with natural coefficients, evaluated at `β`, is the packed number of its
coefficients. -/
theorem eval_eq_pack (q : ℕ[X]) (β n : ℕ) (hn : q.natDegree < n) :
    q.eval β = pack β (range n) q.coeff id := by
  rw [eval_eq_sum_range' hn]
  rfl

theorem sum_coeff_eq_eval_one (q : ℕ[X]) (n : ℕ) (hn : q.natDegree < n) :
    ∑ i ∈ range n, q.coeff i = q.eval 1 := by
  rw [eval_eq_sum_range' hn]
  simp

end Digits

