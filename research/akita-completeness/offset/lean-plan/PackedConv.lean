import Mathlib

/-! Exact laws of sums of independent finite variables, computed by the Lean kernel on packed
natural numbers. Feasibility test for the numeric rows `π_3` and `T_5in` (range state) of
`offset/completeness-final.md` Section 7, whose source is `offset/hr.md` Lemma 3.2 and Lemma 4.1.

A weighted finite family `(s, w, g)` is packed as `∑ a ∈ s, w a * β ^ g a`. Products of packed
numbers are packed convolutions (`pack_mul`, `pack_pi`). When the total weight is below `β`,
division and remainder by powers of `β` select exponent ranges (`pack_div`, `pack_mod`), and the
remainder modulo `β - 1` is the total weight (`pack_mod_pred`). So a tail count of a convolution is
one multiplication, one division and one remainder of natural numbers, which the kernel evaluates
with its built-in arithmetic. -/

open Finset

namespace PackedConv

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

/-- Reads `n` digits in base `β₁` and writes them in base `β₂`. -/
def repack (β₁ β₂ : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, M => M % β₁ + β₂ * repack β₁ β₂ n (M / β₁)

theorem repack_pack [DecidableEq α] {β₁ : ℕ} (β₂ n : ℕ) (s : Finset α) (w g : α → ℕ)
    (hg : ∀ a ∈ s, g a < n) (hw : ∑ a ∈ s, w a < β₁) :
    repack β₁ β₂ n (pack β₁ s w g) = pack β₂ s w g := by
  induction n generalizing s g with
  | zero =>
    have hs : s = ∅ := eq_empty_of_forall_notMem fun a ha => absurd (hg a ha) (Nat.not_lt_zero _)
    subst hs
    simp [repack, pack]
  | succ n ih =>
    have hm := pack_mod s w g 1 hw
    have hd := pack_div s w g 1 hw
    rw [pow_one] at hm hd
    have hlow : pack β₁ (s.filter fun a => g a < 1) w g =
        pack β₂ (s.filter fun a => g a < 1) w g := by
      refine sum_congr rfl fun a ha => ?_
      have : g a = 0 := by have := (mem_filter.mp ha).2; omega
      rw [this, pow_zero, pow_zero]
    have hrec := ih (s.filter fun a => 1 ≤ g a) (fun a => g a - 1)
      (fun a ha => by
        have h := mem_filter.mp ha
        have := hg a h.1
        show g a - 1 < n
        omega)
      ((sum_le_sum_of_subset (filter_subset _ _)).trans_lt hw)
    rw [repack, hm, hd, hrec, hlow, pack_split β₂ s w g 1, pow_one]

theorem pack_mul (β : ℕ) (s : Finset α) (s' : Finset α') (w g : α → ℕ) (w' g' : α' → ℕ) :
    pack β s w g * pack β s' w' g' =
      pack β (s ×ˢ s') (fun p => w p.1 * w' p.2) (fun p => g p.1 + g' p.2) := by
  unfold pack
  rw [sum_mul_sum, ← sum_product']
  exact sum_congr rfl fun p _ => by rw [pow_add]; ring

theorem pack_pi {ι : Type*} [Fintype ι] [DecidableEq ι] (β : ℕ) (s : ι → Finset α)
    (w g : ι → α → ℕ) :
    ∏ i, pack β (s i) (w i) (g i) =
      pack β (Fintype.piFinset s) (fun x => ∏ i, w i (x i)) (fun x => ∑ i, g i (x i)) := by
  unfold pack
  rw [prod_univ_sum]
  exact sum_congr rfl fun x _ => by rw [prod_mul_distrib, prod_pow_eq_pow_sum]

end Pack

/-! ## A fold coefficient under the shell law

`D` positions, a row is hit at exactly `W` of them, each hit carries a uniform balanced base-`b`
digit with a fair sign, `R` independent rows, and one uniform offset in a window of `bu` values.
This is the shape of one coefficient of an even position at L5 (`hr.md` Lemma 4.1) with single
packing units only. -/

section Model

variable {b D : ℕ}

/-- A position of a row: not hit, or hit with a digit index and a sign. -/
abbrev Cell (b : ℕ) := Option (Fin b × Bool)

def hit : Cell b → ℕ
  | none => 0
  | some _ => 1

/-- The signed digit of a cell plus `b / 2`. -/
def sv : Cell b → ℕ
  | none => b / 2
  | some (d, false) => d.val
  | some (d, true) => b - d.val

/-- The signed digit of a cell: digit index `d` is the balanced digit `d - b / 2`. -/
def zval : Cell b → ℤ
  | none => 0
  | some (d, false) => (d.val : ℤ) - (b / 2 : ℕ)
  | some (d, true) => (b / 2 : ℕ) - (d.val : ℤ)

theorem sv_le (o : Cell b) : sv o ≤ b := by
  rcases o with _ | ⟨d, _ | _⟩ <;> simp only [sv] <;> omega

theorem sv_eq_zval (hb : Even b) (o : Cell b) : (sv o : ℤ) = zval o + (b / 2 : ℕ) := by
  obtain ⟨c, rfl⟩ := hb
  have hc : (c + c) / 2 = c := by omega
  rcases o with _ | ⟨d, _ | _⟩ <;> simp only [sv, zval, hc]
  · simp
  · simp
  · have := d.isLt
    push_cast [Nat.cast_sub this.le]
    ring

def hits (f : Fin D → Cell b) : ℕ := ∑ i, hit (f i)

def V (f : Fin D → Cell b) : ℕ := ∑ i, sv (f i)

def Z (f : Fin D → Cell b) : ℤ := ∑ i, zval (f i)

theorem V_le (f : Fin D → Cell b) : V f ≤ D * b := by
  simpa [V] using sum_le_card_nsmul univ (fun i => sv (f i)) b fun i _ => sv_le (f i)

theorem V_eq_Z (hb : Even b) (f : Fin D → Cell b) : (V f : ℤ) = Z f + (D * (b / 2) : ℕ) := by
  simp [V, Z, sv_eq_zval hb, sum_add_distrib]

/-- `∑ d < n, β ^ d`. -/
def gsum (β : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => gsum β n + β ^ n

/-- The packed law of one cell, as a kernel-computable recursion on the digit index. -/
def cellSum (β L b : ℕ) : ℕ → ℕ
  | 0 => β ^ (b / 2)
  | n + 1 => cellSum β L b n + β ^ (n + L) + β ^ (b - n + L)

/-- The number of outcomes of `R` rows with exactly `W` hits each and one offset whose shifted
total is at least `τ`, as natural-number arithmetic. A row is packed in base `β₁`, its slice at
`W` hits is rewritten in base `β`, and the rows and the offset are multiplied in base `β`. -/
def tailNum (β₁ β L b D W R bu τ : ℕ) : ℕ :=
  repack β₁ β L (cellSum β₁ L b b ^ D / β₁ ^ (W * L) % β₁ ^ L) ^ R * gsum β bu / β ^ τ % (β - 1)

theorem gsum_eq (β n : ℕ) : gsum β n = pack β (univ : Finset (Fin n)) (fun _ => 1) Fin.val := by
  simp only [pack, one_mul]
  rw [Fin.sum_univ_eq_sum_range (fun d => β ^ d) n]
  induction n with
  | zero => simp [gsum]
  | succ n ih => rw [gsum, ih, sum_range_succ]

theorem cellSum_eq (β L b : ℕ) :
    cellSum β L b b = pack β (univ : Finset (Cell b)) (fun _ => 1) (fun o => sv o + hit o * L) := by
  have hrec : ∀ n, cellSum β L b n =
      β ^ (b / 2) + ∑ d ∈ range n, (β ^ (d + L) + β ^ (b - d + L)) := by
    intro n
    induction n with
    | zero => simp [cellSum]
    | succ n ih => rw [cellSum, ih, sum_range_succ]; ring
  rw [hrec, ← Fin.sum_univ_eq_sum_range (fun d => β ^ (d + L) + β ^ (b - d + L)) b]
  simp only [pack, one_mul, Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool, sv, hit,
    zero_mul, add_zero]
  congr 1
  exact sum_congr rfl fun d _ => by rw [add_comm]

theorem card_cell : Fintype.card (Cell b) = 2 * b + 1 := by
  simp [Cell, mul_comm]

theorem row_eq (β L : ℕ) :
    cellSum β L b b ^ D =
      pack β (univ : Finset (Fin D → Cell b)) (fun _ => 1) (fun f => V f + hits f * L) := by
  have h := pack_pi β (fun _ : Fin D => (univ : Finset (Cell b))) (fun _ _ => 1)
    (fun _ o => sv o + hit o * L)
  rw [prod_const, card_univ, Fintype.card_fin, Fintype.piFinset_univ, ← cellSum_eq] at h
  rw [h]
  refine sum_congr rfl fun f _ => ?_
  simp [V, hits, sum_add_distrib, sum_mul]

/-- The slice of a packed row at exactly `W` hits. -/
theorem slice_eq {β L : ℕ} (W : ℕ) (hL : D * b < L) (hβ : (2 * b + 1) ^ D < β) :
    cellSum β L b b ^ D / β ^ (W * L) % β ^ L =
      pack β ((univ : Finset (Fin D → Cell b)).filter fun f => hits f = W) (fun _ => 1) V := by
  have hcard : ∑ _f : Fin D → Cell b, 1 < β := by
    rw [sum_const, card_univ, Fintype.card_fun, card_cell, Fintype.card_fin, smul_eq_mul, mul_one]
    exact hβ
  rw [row_eq, pack_div _ _ _ _ hcard,
    pack_mod _ _ _ _ ((sum_le_sum_of_subset (filter_subset _ _)).trans_lt hcard)]
  refine pack_congr ?_ ?_
  · ext f
    have hV := V_le f
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_trichotomy (hits f) W with h | h | h
      · have := Nat.mul_le_mul_right L (Nat.succ_le_of_lt h)
        rw [Nat.succ_mul] at this
        omega
      · exact h
      · have := Nat.mul_le_mul_right L (Nat.succ_le_of_lt h)
        rw [Nat.succ_mul] at this
        omega
    · rintro h
      rw [h]
      constructor <;> omega
  · intro f hf
    rw [(mem_filter.mp hf).2, Nat.add_sub_cancel]

/-- **The kernel computes the tail count.** The number of outcomes with exactly `W` hits in every
row whose shifted total `∑ r, V (rows r) + u` is at least `τ` equals `tailNum`. -/
theorem card_tail {β₁ β L : ℕ} (W R bu τ : ℕ) (hL : D * b < L) (hβ1 : (2 * b + 1) ^ D < β₁)
    (hβ : ((2 * b + 1) ^ D) ^ R * bu + 1 < β) :
    #{ω : (Fin R → Fin D → Cell b) × Fin bu |
        (∀ r, hits (ω.1 r) = W) ∧ τ ≤ ∑ r, V (ω.1 r) + ω.2.val} =
      tailNum β₁ β L b D W R bu τ := by
  classical
  set FW : Finset (Fin D → Cell b) := univ.filter fun f => hits f = W with hFW
  have hcardFW : #FW ≤ (2 * b + 1) ^ D := by
    refine (card_filter_le _ _).trans_eq ?_
    rw [card_univ, Fintype.card_fun, card_cell, Fintype.card_fin]
  have hre : repack β₁ β L (cellSum β₁ L b b ^ D / β₁ ^ (W * L) % β₁ ^ L) =
      pack β FW (fun _ => 1) V := by
    rw [slice_eq W hL hβ1]
    refine repack_pack β L FW _ V (fun f _ => (V_le f).trans_lt hL) ?_
    rw [← card_eq_sum_ones]
    exact hcardFW.trans_lt hβ1
  have hpow : repack β₁ β L (cellSum β₁ L b b ^ D / β₁ ^ (W * L) % β₁ ^ L) ^ R =
      pack β (Fintype.piFinset fun _ : Fin R => FW) (fun _ => 1) (fun φ => ∑ r, V (φ r)) := by
    have h := pack_pi β (fun _ : Fin R => FW) (fun _ _ => 1) (fun _ f => V f)
    rw [prod_const, card_univ, Fintype.card_fin, ← hre] at h
    rw [h]
    exact sum_congr rfl fun φ _ => by simp
  have hw : ∑ p ∈ (Fintype.piFinset fun _ : Fin R => FW) ×ˢ (univ : Finset (Fin bu)),
      (1 * 1 : ℕ) + 1 < β := by
    have h1 : #((Fintype.piFinset fun _ : Fin R => FW) ×ˢ (univ : Finset (Fin bu))) ≤
        ((2 * b + 1) ^ D) ^ R * bu := by
      rw [card_product, Fintype.card_piFinset, prod_const, card_univ, card_univ,
        Fintype.card_fin, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcardFW _)
    simp only [mul_one, sum_const, smul_eq_mul]
    omega
  unfold tailNum
  rw [hpow, gsum_eq, pack_mul, tail_weight _ _ _ _ hw]
  simp only [mul_one, sum_const, smul_eq_mul]
  congr 1
  ext ω
  simp [hFW, Fintype.mem_piFinset]

/-- The coefficient: the signed digits of all hit cells plus the centred offset. -/
def total {R bu : ℕ} (ω : (Fin R → Fin D → Cell b) × Fin bu) : ℤ :=
  ∑ r, Z (ω.1 r) + ((ω.2.val : ℤ) - (bu / 2 : ℕ))

theorem shifted_eq_total {R bu : ℕ} (hb : Even b) (ω : (Fin R → Fin D → Cell b) × Fin bu) :
    ((∑ r, V (ω.1 r) + ω.2.val : ℕ) : ℤ) = total ω + (R * (D * (b / 2)) + bu / 2 : ℕ) := by
  simp only [total]
  push_cast
  simp only [V_eq_Z hb, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- The outcomes with exactly `W` hits in every row. -/
def good (b D W R bu : ℕ) : Finset ((Fin R → Fin D → Cell b) × Fin bu) :=
  univ.filter fun ω => ∀ r, hits (ω.1 r) = W

/-- The good outcomes whose shifted total is at least `τ`. -/
def shiftedGe (b D W R bu τ : ℕ) : Finset ((Fin R → Fin D → Cell b) × Fin bu) :=
  univ.filter fun ω => (∀ r, hits (ω.1 r) = W) ∧ τ ≤ ∑ r, V (ω.1 r) + ω.2.val

/-- The good outcomes whose coefficient lies outside `[lo, hi]`. -/
def outside (b D W R bu : ℕ) (lo hi : ℤ) : Finset ((Fin R → Fin D → Cell b) × Fin bu) :=
  univ.filter fun ω => (∀ r, hits (ω.1 r) = W) ∧ ¬ (lo ≤ total ω ∧ total ω ≤ hi)

theorem card_shiftedGe {β₁ β L : ℕ} (W R bu τ : ℕ) (hL : D * b < L)
    (hβ1 : (2 * b + 1) ^ D < β₁) (hβ : ((2 * b + 1) ^ D) ^ R * bu + 1 < β) :
    #(shiftedGe b D W R bu τ) = tailNum β₁ β L b D W R bu τ :=
  card_tail W R bu τ hL hβ1 hβ

theorem good_eq_shiftedGe (W R bu : ℕ) : good b D W R bu = shiftedGe b D W R bu 0 :=
  filter_congr fun _ _ => ⟨fun h => ⟨h, Nat.zero_le _⟩, fun h => h.1⟩

/-- The outside count from three tail counts: with `s = R * (D * (b / 2)) + bu / 2`, the lower
threshold `lo + s` and the upper threshold `hi + 1 + s`. -/
theorem card_outside_add_le (hb : Even b) (W R bu τlo τhi : ℕ) (lo hi : ℤ)
    (hlo : (τlo : ℤ) = lo + (R * (D * (b / 2)) + bu / 2 : ℕ))
    (hhi : (τhi : ℤ) = hi + 1 + (R * (D * (b / 2)) + bu / 2 : ℕ)) :
    #(outside b D W R bu lo hi) + #(shiftedGe b D W R bu τlo) ≤
      #(shiftedGe b D W R bu τhi) + #(shiftedGe b D W R bu 0) := by
  have hsub : shiftedGe b D W R bu τlo ⊆ shiftedGe b D W R bu 0 := fun ω hω => by
    simp only [shiftedGe, mem_filter, mem_univ, true_and] at hω ⊢
    exact ⟨hω.1, Nat.zero_le _⟩
  have hout : outside b D W R bu lo hi ⊆
      shiftedGe b D W R bu τhi ∪ (shiftedGe b D W R bu 0 \ shiftedGe b D W R bu τlo) := by
    intro ω hω
    simp only [outside, shiftedGe, mem_filter, mem_univ, true_and, mem_union, mem_sdiff] at hω ⊢
    obtain ⟨hg, hnot⟩ := hω
    have hS := shifted_eq_total (R := R) (bu := bu) hb ω
    by_cases h : τhi ≤ ∑ r, V (ω.1 r) + ω.2.val
    · exact Or.inl ⟨hg, h⟩
    · refine Or.inr ⟨⟨hg, Nat.zero_le _⟩, fun hB => hnot ⟨?_, ?_⟩⟩
      · have := hB.2
        omega
      · omega
  have hcard := (card_le_card hout).trans (card_union_le _ _)
  have := card_sdiff_add_card_eq_card hsub
  omega

end Model

/-! ## A small checked instance

`D = 16` positions, `W = 4` hits per row, base `b = 16`, `R = 3` rows, an offset window of 16
values, interval `[-72, 63]`. The shift is `3 * (16 * 8) + 8 = 392`, so the thresholds are `320`
and `456`. -/

section Small

theorem small_all :
    tailNum (2 ^ 81) (2 ^ 250) 257 16 16 4 3 16 0 = 111207451026955044166565888000 := by decide +kernel

theorem small_lower :
    tailNum (2 ^ 81) (2 ^ 250) 257 16 16 4 3 16 320 = 111207283800603924324180608000 := by decide +kernel

theorem small_upper :
    tailNum (2 ^ 81) (2 ^ 250) 257 16 16 4 3 16 456 = 2848278518915795207424000 := by decide +kernel

theorem small_card (τ : ℕ) :
    #(shiftedGe 16 16 4 3 16 τ) = tailNum (2 ^ 81) (2 ^ 250) 257 16 16 4 3 16 τ :=
  card_shiftedGe 4 3 16 τ (by norm_num) (by norm_num) (by norm_num)

/-- The count of good outcomes agrees with its closed form. -/
theorem small_card_good : #(good 16 16 4 3 16) = (Nat.choose 16 4 * 32 ^ 4) ^ 3 * 16 := by
  rw [good_eq_shiftedGe, small_card, small_all]
  decide

/-- **With exactly 4 hits per row, the coefficient leaves `[-72, 63]` with probability at most
`2.72 * 10^-5`.** Both counts are exact and come from the kernel. -/
theorem small_outside : #(outside 16 16 4 3 16 (-72) 63) * 10 ^ 7 ≤ 272 * #(good 16 16 4 3 16) := by
  have h := card_outside_add_le (b := 16) (D := 16) (by decide) 4 3 16 320 456 (-72) 63
    (by norm_num) (by norm_num)
  rw [small_card, small_card, small_card, small_all, small_lower, small_upper] at h
  rw [good_eq_shiftedGe, small_card, small_all]
  generalize #(outside 16 16 4 3 16 (-72) 63) = x at h ⊢
  omega

end Small

/-! ## The same statement at the size of an L5 coefficient

`D = 128` positions, `W = 31` hits per row, base `b = 64`, `R = 7` rows, an offset window of 64
values, interval `[-2080, 2015]` of `completeness-final.md` Section 2.5. The shift is
`7 * (128 * 32) + 32 = 28704`, so the thresholds are `26624` and `30720`. The packed row has
`128 * 8257` slots of `898` bits, and the product of the seven slices has slots of `6290` bits. -/

section Full

def fullAll : ℕ := 7703976867317584796547331440854928410120096254115833084631947694129576465892026577400784809142314791711885589668947804847217597730085678069189107977028714124532190090234277592354986172789215941451528188928704614983524107084202583541804147776755077378725852487962077225181873892587783673496946740819844527038564975173556873393509752904084940788759977034624225529155132632742702060825834567505363037030692723432469034577725502157031050218172452916692215003457361396530645032122882773149443962734269940240136313634207304490137098784722451973202692360465008849854508341862155158922920710728900728429674232639395227907743635246494967102667284004404185163366400000000000000

def fullLower : ℕ := 7703976867317541582301848862259775671032688142333691033574482896869868065058579849126973031900416803630658657891563859811794846885929891753507682036129108168836771010680146127060980243884329868727045055963224960680984415704720997626507972361671896041174962914863809176655559603358788960428528274532371077122113156943021482972562396180796530013501605426594171545385652826835457856870472262794490184220715418585453521839418457013153840502886122132289695198785152614031179887565857097933600195830009024313803233174167703034287734369662271661846036716329577614105840705982273006398466826651717091224283946984797613821397060876705297854413299514927687191756800000000000000

def fullUpper : ℕ := 285492439338168521128188081638773727445658024778568624571908043215268318518845292792313225174766060080354197961188035456684928993752874287795448692489210686120212387117850772646082129739054422336737071397943814143548275001354041200040377950986714484147701326972713810090398862419614815442851146052948408581506637915630437886467843228913524855278967907658466072475048278618153632233393857265714902499934589674103179531288963762644349048702432602755732276134879435902470295191716865376948110866716533847310918188098252114216212580268427217610042794234286217362674498605169030487838599019404973508374086072549990004956811273556064800721181081600000000000000

theorem full_all : tailNum (2 ^ 898) (2 ^ 6290) 8193 64 128 31 7 64 0 = fullAll := by decide +kernel

theorem full_lower : tailNum (2 ^ 898) (2 ^ 6290) 8193 64 128 31 7 64 26624 = fullLower := by decide +kernel

theorem full_upper : tailNum (2 ^ 898) (2 ^ 6290) 8193 64 128 31 7 64 30720 = fullUpper := by decide +kernel

theorem full_card (τ : ℕ) :
    #(shiftedGe 64 128 31 7 64 τ) = tailNum (2 ^ 898) (2 ^ 6290) 8193 64 128 31 7 64 τ :=
  card_shiftedGe 31 7 64 τ (by norm_num) (by decide +kernel) (by decide +kernel)

/-- The count of good outcomes agrees with its closed form. -/
theorem full_card_good : #(good 64 128 31 7 64) = (Nat.choose 128 31 * 128 ^ 31) ^ 7 * 64 := by
  rw [good_eq_shiftedGe, full_card, full_all]
  decide +kernel

/-- **With exactly 31 hits in each of 7 rows of 128 base-64 cells, the coefficient leaves
`[-2080, 2015]` with probability at most `4.27 * 10^-14`.** -/
theorem full_outside :
    #(outside 64 128 31 7 64 (-2080) 2015) * 10 ^ 16 ≤ 427 * #(good 64 128 31 7 64) := by
  have h := card_outside_add_le (b := 64) (D := 128) (by decide) 31 7 64 26624 30720 (-2080) 2015
    (by norm_num) (by norm_num)
  rw [full_card, full_card, full_card, full_all, full_lower, full_upper] at h
  rw [good_eq_shiftedGe, full_card, full_all]
  have hnum : fullUpper * 10 ^ 16 + fullAll * 10 ^ 16 ≤ 427 * fullAll + fullLower * 10 ^ 16 := by
    decide +kernel
  generalize #(outside 64 128 31 7 64 (-2080) 2015) = x at h ⊢
  generalize fullAll = A at h hnum ⊢
  generalize fullLower = B at h hnum
  generalize fullUpper = C at h hnum
  linarith

end Full

end PackedConv

#print axioms PackedConv.tail_weight
#print axioms PackedConv.pack_pi
#print axioms PackedConv.card_tail
#print axioms PackedConv.card_outside_add_le
#print axioms PackedConv.small_all
#print axioms PackedConv.small_card_good
#print axioms PackedConv.small_outside
#print axioms PackedConv.full_all
#print axioms PackedConv.full_lower
#print axioms PackedConv.full_upper
#print axioms PackedConv.full_card_good
#print axioms PackedConv.full_outside
