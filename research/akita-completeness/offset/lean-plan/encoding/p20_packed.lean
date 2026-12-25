namespace AkitaOffset

namespace Enc

open PackedConv

/-! ## The law of seven shell rows at a vertex, as packed natural numbers -/

section Packed

variable {d : ℕ}

/-- The number of nonzero entries of a mask with entries in `{0, 1, -1}`. -/
def hits (c : Fin d → ℤ) : ℕ := ∑ p, (c p).natAbs

/-- The pairing of a mask with the nonnegative vector `u`, shifted by `2` per position. -/
def Vn (u : Fin d → ℕ) (c : Fin d → ℤ) : ℕ := ∑ p, (2 + c p * u p).toNat

/-- The exponent of one position: its shifted contribution, and `L` if it is hit. -/
def gcell (L a : ℕ) (e : ℤ) : ℕ := (2 + e * a).toNat + e.natAbs * L

/-- The packed law of one position whose coefficient has magnitude `a`. -/
def cellNum (β L a : ℕ) : ℕ := β ^ 2 + β ^ (2 + a + L) + β ^ (2 - a + L)

theorem cellNum_eq (β L a : ℕ) :
    cellNum β L a = pack β ({0, 1, -1} : Finset ℤ) (fun _ => 1) (gcell L a) := by
  have h0 : gcell L a 0 = 2 := by simp [gcell]
  have h1 : gcell L a 1 = 2 + a + L := by
    simp only [gcell, one_mul, Int.natAbs_one]
    omega
  have h2 : gcell L a (-1) = 2 - a + L := by
    simp only [gcell, Int.natAbs_neg, Int.natAbs_one, one_mul]
    omega
  simp only [pack, one_mul]
  rw [sum_insert (by decide), sum_insert (by decide), sum_singleton, h0, h1, h2, cellNum]
  ring

theorem prod_cell_eq (β L : ℕ) (u : Fin d → ℕ) :
    ∏ p, cellNum β L (u p) =
      pack β (Fintype.piFinset fun _ : Fin d => ({0, 1, -1} : Finset ℤ)) (fun _ => 1)
        (fun c => Vn u c + hits c * L) := by
  have h := pack_pi β (fun _ : Fin d => ({0, 1, -1} : Finset ℤ)) (fun _ _ => 1)
    (fun p e => gcell L (u p) e)
  simp only [← cellNum_eq] at h
  rw [h]
  refine sum_congr rfl fun c _ => ?_
  simp [Vn, hits, gcell, sum_add_distrib, sum_mul]

theorem mem_three {e : ℤ} (h : e ∈ ({0, 1, -1} : Finset ℤ)) : e = 0 ∨ e = 1 ∨ e = -1 := by
  simpa using h

theorem Vn_le (u : Fin d → ℕ) (hu : ∀ p, u p ≤ 2) (c : Fin d → ℤ)
    (hc : ∀ p, c p = 0 ∨ c p = 1 ∨ c p = -1) : Vn u c ≤ 4 * d := by
  have h : ∀ p ∈ (univ : Finset (Fin d)), (2 + c p * u p).toNat ≤ 4 := fun p _ => by
    have := hu p
    rcases hc p with h | h | h <;> rw [h] <;> omega
  have := sum_le_card_nsmul univ (fun p => (2 + c p * u p).toNat) 4 h
  simpa [Vn, mul_comm] using this

theorem hits_eq (c : Fin d → ℤ) (hc : ∀ p, c p = 0 ∨ c p = 1 ∨ c p = -1) :
    hits c = #{i | c i ≠ 0} := by
  rw [card_filter]
  refine sum_congr rfl fun p _ => ?_
  rcases hc p with h | h | h <;> simp [h]

theorem Vn_cast (u : Fin d → ℕ) (hu : ∀ p, u p ≤ 2) (c : Fin d → ℤ)
    (hc : ∀ p, c p = 0 ∨ c p = 1 ∨ c p = -1) :
    (Vn u c : ℤ) = 2 * d + dot c (fun p => (u p : ℤ)) := by
  unfold Vn dot
  rw [Nat.cast_sum]
  have h : ∀ p ∈ (univ : Finset (Fin d)),
      (((2 + c p * u p).toNat : ℕ) : ℤ) = 2 + c p * (u p : ℤ) := fun p _ => by
    have := hu p
    rcases hc p with h | h | h <;> rw [h] <;> omega
  rw [sum_congr rfl h, sum_add_distrib]
  simp [mul_comm]

/-- The slice of a packed row at exactly `W` hits is the packed shell. -/
theorem slice_shell {β L : ℕ} (u : Fin d → ℕ) (hu : ∀ p, u p ≤ 2) (W : ℕ) (hL : 4 * d < L)
    (hβ : 3 ^ d < β) :
    (∏ p, cellNum β L (u p)) / β ^ (W * L) % β ^ L = pack β (shell d W) (fun _ => 1) (Vn u) := by
  have hcard : ∑ _c ∈ Fintype.piFinset fun _ : Fin d => ({0, 1, -1} : Finset ℤ), 1 < β := by
    rw [sum_const, Fintype.card_piFinset, smul_eq_mul, mul_one]
    simpa using hβ
  rw [prod_cell_eq, pack_div _ _ _ _ hcard,
    pack_mod _ _ _ _ ((sum_le_sum_of_subset (filter_subset _ _)).trans_lt hcard)]
  refine pack_congr ?_ ?_
  · ext c
    simp only [mem_filter, Fintype.mem_piFinset, mem_shell]
    constructor
    · rintro ⟨⟨hc, h1⟩, h2⟩
      have hc' := fun p => mem_three (hc p)
      have hV := Vn_le u hu c hc'
      refine ⟨hc', ?_⟩
      rw [← hits_eq c hc']
      rcases lt_trichotomy (hits c) W with h | h | h
      · have := Nat.mul_le_mul_right L (Nat.succ_le_of_lt h)
        rw [Nat.succ_mul] at this
        omega
      · exact h
      · have := Nat.mul_le_mul_right L (Nat.succ_le_of_lt h)
        rw [Nat.succ_mul] at this
        omega
    · intro h
      have hV := Vn_le u hu c h.1
      have hh := hits_eq c h.1
      rw [h.2] at hh
      rw [hh]
      refine ⟨⟨fun p => ?_, by omega⟩, by omega⟩
      rcases h.1 p with h' | h' | h' <;> simp [h']
  · intro c hc
    have hc' := (mem_shell.1 (by simpa using hc)).1
    have hh := hits_eq c hc'
    rw [(mem_shell.1 (by simpa using hc)).2] at hh
    rw [hh, Nat.add_sub_cancel]

theorem card_shell_le (W : ℕ) : #(shell d W) ≤ 3 ^ d := by
  refine (card_filter_le _ _).trans_eq ?_
  rw [Fintype.card_piFinset]
  simp

/-- `R` independent shell rows, in base `β`. -/
theorem rows_pack {β₁ β L : ℕ} (u : Fin d → ℕ) (hu : ∀ p, u p ≤ 2) (W R : ℕ) (hL : 4 * d < L)
    (hβ1 : 3 ^ d < β₁) :
    repack β₁ β L ((∏ p, cellNum β₁ L (u p)) / β₁ ^ (W * L) % β₁ ^ L) ^ R =
      pack β (Fintype.piFinset fun _ : Fin R => shell d W) (fun _ => 1)
        (fun M => ∑ r, Vn u (M r)) := by
  have hre : repack β₁ β L ((∏ p, cellNum β₁ L (u p)) / β₁ ^ (W * L) % β₁ ^ L) =
      pack β (shell d W) (fun _ => 1) (Vn u) := by
    rw [slice_shell u hu W hL hβ1]
    refine repack_pack β L (shell d W) _ (Vn u)
      (fun c hc => (Vn_le u hu c (mem_shell.1 hc).1).trans_lt hL) ?_
    rw [← card_eq_sum_ones]
    exact (card_shell_le W).trans_lt hβ1
  have h := pack_pi β (fun _ : Fin R => shell d W) (fun _ _ => 1) (fun _ c => Vn u c)
  rw [prod_const, card_univ, Fintype.card_fin, ← hre] at h
  rw [h]
  exact sum_congr rfl fun M _ => by simp

/-- A weighted sum over the digits of a packed number. -/
def wsum (β : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, t, M => M % β * f t + wsum β f n (t + 1) (M / β)

theorem wsum_pack {α : Type*} [DecidableEq α] {β : ℕ} (f : ℕ → ℕ) (n : ℕ) :
    ∀ (t : ℕ) (s : Finset α) (g : α → ℕ), (∀ a ∈ s, g a < n) → #s < β →
      wsum β f n t (pack β s (fun _ => 1) g) = ∑ a ∈ s, f (t + g a) := by
  induction n with
  | zero =>
    intro t s g hg _
    have hs : s = ∅ := eq_empty_of_forall_notMem fun a ha => absurd (hg a ha) (Nat.not_lt_zero _)
    subst hs
    simp [wsum]
  | succ n ih =>
    intro t s g hg hs
    have hw : ∑ _a ∈ s, 1 < β := by rwa [← card_eq_sum_ones]
    have hm := pack_mod s (fun _ => 1) g 1 hw
    have hd := pack_div s (fun _ => 1) g 1 hw
    rw [pow_one] at hm hd
    have hlow : pack β (s.filter fun a => g a < 1) (fun _ => 1) g = #(s.filter fun a => g a < 1) := by
      rw [card_eq_sum_ones]
      refine sum_congr rfl fun a ha => ?_
      have : g a = 0 := by have := (mem_filter.mp ha).2; omega
      show 1 * β ^ g a = 1
      rw [this, pow_zero, mul_one]
    have hrec := ih (t + 1) (s.filter fun a => 1 ≤ g a) (fun a => g a - 1)
      (fun a ha => by
        have h := mem_filter.mp ha
        have := hg a h.1
        show g a - 1 < n
        omega)
      ((card_filter_le _ _).trans_lt hs)
    rw [wsum, hm, hd, hrec, hlow, ← sum_filter_add_sum_filter_not s (fun a => g a < 1)]
    congr 1
    · rw [card_eq_sum_ones, sum_mul]
      refine sum_congr rfl fun a ha => ?_
      have : g a = 0 := by have := (mem_filter.mp ha).2; omega
      rw [this, one_mul, add_zero]
    · have hf : (s.filter fun a => ¬ g a < 1) = s.filter fun a => 1 ≤ g a :=
        filter_congr fun a _ => not_lt
      rw [hf]
      refine sum_congr rfl fun a ha => ?_
      have := (mem_filter.mp ha).2
      congr 1
      omega

/-- **The kernel computes weighted sums over seven shell rows.** -/
theorem sum_rows_eq {β₁ β L : ℕ} (u : Fin d → ℕ) (hu : ∀ p, u p ≤ 2) (W R : ℕ) (hL : 4 * d < L)
    (hβ1 : 3 ^ d < β₁) (hβ : (3 ^ d) ^ R < β) (f : ℕ → ℕ) :
    ∑ M ∈ Fintype.piFinset fun _ : Fin R => shell d W, f (∑ r, Vn u (M r)) =
      wsum β f (R * L + 1) 0
        (repack β₁ β L ((∏ p, cellNum β₁ L (u p)) / β₁ ^ (W * L) % β₁ ^ L) ^ R) := by
  rw [rows_pack u hu W R hL hβ1, wsum_pack f (R * L + 1) 0]
  · simp
  · intro M hM
    have h : ∀ r ∈ (univ : Finset (Fin R)), Vn u (M r) ≤ L := fun r _ =>
      ((Vn_le u hu (M r) (mem_shell.1 (Fintype.mem_piFinset.1 hM r)).1).trans_lt hL).le
    have := sum_le_card_nsmul univ (fun r => Vn u (M r)) L h
    simp only [card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega
  · rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    exact (Nat.pow_le_pow_left (card_shell_le W) R).trans_lt hβ

end Packed

/- A hypothesis `c ∈ shell 128 31` is reduced by the elaborator and by a linter when it is named;
with `shell` reducible that walks the `3^128` functions of `Fintype.piFinset`. -/
attribute [irreducible] shell

end Enc

end AkitaOffset
